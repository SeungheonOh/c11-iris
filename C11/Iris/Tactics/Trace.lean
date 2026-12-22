module

public import C11.Iris.Tactics.Core

@[expose] public section

/-!
# `c11_fault_trace` — Kernel-Checked Automatic UB Counterexample Prover

Builds the static `Simp.Context` ONCE per tactic invocation (rather than once
per step), uses `@[c11_trace_simp]` plus `c11ProgExt` atomic lookup lemmas
(including `flattenTupleN` and `readBytesFromHeap_writeBytesToHeap_disjoint`),
and emits clear diagnostics distinguishing fuel exhaustion, stuck normalization,
invalid branch indices, and non-fault completion.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta

/-- Precomputed per-program lookup lemmas keeping `P` atomic inside `σ.prog`. -/
structure ProgTraceLemmas where
  prog : Expr
  tagEnvEq : Expr
  funByNameEqs : Array Expr
  funByIdEqs : Array Expr

/-- Build `P.tagEnv = <concrete>` and `lookupFunBy{Name,Id} P ... = some <reduced FunDef>`
    proofs once, keeping `P` itself atomic inside `σ.prog`. -/
def buildProgTraceLemmas (prog : Expr) : MetaM ProgTraceLemmas := do
  let tagEnv ← whnf (← mkAppM ``C11.Program.tagEnv #[prog])
  let tagEnvEq ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.Program.tagEnv #[prog]) tagEnv)
  tagEnvEq.mvarId!.assign (← mkEqRefl tagEnv)
  let funs ← whnf (← mkAppM ``C11.Program.funs #[prog])
  let mut funByNameEqs : Array Expr := #[]
  let mut funByIdEqs : Array Expr := #[]
  let mut cur := funs
  let mut idx : Nat := 0
  while cur.isAppOfArity ``List.cons 3 do
    let fdef ← whnf (cur.getArg! 1)
    let name ← whnf (← mkAppM ``C11.FunDef.name #[fdef])
    let fidExpr := mkNatLit idx
    let pair ← mkAppM ``Prod.mk #[fidExpr, fdef]
    let somePair ← mkAppM ``Option.some #[pair]
    let lhsName ← mkAppM ``C11.lookupFunByName #[prog, name]
    let eqNameTy ← mkEq lhsName somePair
    let mName ← mkFreshExprMVar eqNameTy
    mName.mvarId!.assign (← mkEqRefl somePair)
    funByNameEqs := funByNameEqs.push mName
    let someFdef ← mkAppM ``Option.some #[fdef]
    let lhsId ← mkAppM ``C11.lookupFunById #[prog, fidExpr]
    let eqIdTy ← mkEq lhsId someFdef
    let mId ← mkFreshExprMVar eqIdTy
    mId.mvarId!.assign (← mkEqRefl someFdef)
    funByIdEqs := funByIdEqs.push mId
    cur := cur.getArg! 2
    idx := idx + 1
  return { prog, tagEnvEq, funByNameEqs, funByIdEqs }

/-- Build the static `Simp.Context` ONCE for an entire fault trace replay. -/
def buildTraceSimpCtx (progLemmas : ProgTraceLemmas) : MetaM Simp.Context := do
  let mut thms : SimpTheorems ←
    match ← Meta.getSimpExtension? `c11_trace_simp with
    | some ext => ext.getTheorems
    | none => getSimpTheorems
  let addEq (ts : SimpTheorems) (pf : Expr) (i : Nat) : MetaM SimpTheorems := do
    ts.add (.other (Name.mkNum `_c11_pl i)) #[] pf
  let mut i := 0
  thms ← addEq thms progLemmas.tagEnvEq i; i := i + 1
  for pf in progLemmas.funByNameEqs do
    thms ← addEq thms pf i; i := i + 1
  for pf in progLemmas.funByIdEqs do
    thms ← addEq thms pf i; i := i + 1
  let lctx ← getLCtx
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, _) := ty.eq? then
      let lhs := lhs.consumeMData
      if lhs.isAppOf ``C11.Config.strictAliasing || lhs.isAppOf ``C11.Config.nondetMalloc then
        thms ← thms.add (.fvar decl.fvarId) #[] decl.toExpr
  let defaultThms ← getSimpTheorems
  Simp.mkContext
    (config := { decide := true, failIfUnchanged := false })
    (simpTheorems := #[defaultThms, thms])
    (congrTheorems := ← getSimpCongrTheorems)

/-- Reduce `stepList e σ` to a concrete `List (ExecExpr × State)` using the cached context. -/
def simpStepListCached (ctx : Simp.Context) (simprocs : Simprocs) (e σ : Expr) :
    MetaM (List (Expr × Expr) × Expr × Expr) := do
  let stepCall ← mkAppM ``C11.stepList #[e, σ]
  let (res, _) ← Meta.simp stepCall ctx (simprocs := #[simprocs])
  let pf ← res.getProof
  let rhs := res.expr.consumeMData
  let mut items : List (Expr × Expr) := []
  let mut cur := rhs
  while cur.isAppOfArity ``List.cons 3 do
    let pair := cur.getArg! 1
    let pW ← whnf pair
    if pW.isAppOfArity ``Prod.mk 4 then
      items := items ++ [(pW.getArg! 2, pW.getArg! 3)]
    else
      break
    cur := cur.getArg! 2
  return (items, rhs, pf)

/-- Structured trace replay failure for clear user diagnostics. -/
inductive TraceFail where
  | fuelExhausted (step : Nat) (expr : Expr)
  | cannotNormalize (step : Nat) (rhs : Expr)
  | badBranch (step : Nat) (idx : Nat) (len : Nat)
  | noFault (step : Nat) (expr : Expr)

/-- Build `Language.NSteps` from a fault trace using the cached `Simp.Context`. -/
partial def buildFaultNSteps (ctx : Simp.Context) (simprocs : Simprocs)
    (e σ : Expr) (fuel step : Nat) (choices : Option (List Nat)) :
    MetaM (Except TraceFail (Nat × Expr × Expr)) := do
  let eW ← whnfHead e
  if eW.isAppOfArity ``C11.ExecExpr.fault 1 then
    let nilExec := mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.ExecExpr)
    let singleton := mkAppN (mkConst ``List.cons [.zero]) #[mkConst ``C11.ExecExpr, eW, nilExec]
    let pair ← mkAppM ``Prod.mk #[singleton, σ]
    let reflPf ← mkAppM ``Iris.ProgramLogic.Language.NSteps.refl #[pair]
    return .ok (0, σ, reflPf)
  if fuel == 0 then
    return .error (.fuelExhausted step eW)
  let (succs, rhsList, hStepEq) ← simpStepListCached ctx simprocs e σ
  if succs.isEmpty then
    if rhsList.isAppOf ``List.nil then
      return .error (.noFault step eW)
    return .error (.cannotNormalize step rhsList)
  let tryBranch (idx : Nat) (rest : Option (List Nat)) : MetaM (Except TraceFail (Nat × Expr × Expr)) := do
    let some (e', σ') := succs[idx]?
      | return .error (.badBranch step idx succs.length)
    match ← buildFaultNSteps ctx simprocs e' σ' (fuel - 1) (step + 1) rest with
    | .error err => return .error err
    | .ok (nRest, σf, hRest) =>
      let pair ← mkAppM ``Prod.mk #[e', σ']
      let somePair ← mkAppM ``Option.some #[pair]
      let getExpr ← mkAppM ``GetElem?.getElem? #[rhsList, mkNatLit idx]
      let hGetTy ← mkEq getExpr somePair
      let hGet ← mkFreshExprMVar hGetTy
      hGet.mvarId!.assign (← mkEqRefl somePair)
      let hStepEq' := mkAppN (mkConst ``id [.zero]) #[← mkEq (← mkAppM ``C11.stepList #[e, σ]) rhsList, hStepEq]
      let hMem := mkAppN (mkConst ``C11.IrisLogic.mem_of_stepList_eq_getElem?)
        #[e, e', σ, σ', rhsList, mkNatLit idx, hStepEq', hGet]
      let hStep ← mkAppM ``C11.IrisLogic.prim_of_mem_tac #[hMem]
      let hCons ← mkAppM ``Iris.ProgramLogic.Language.NSteps.cons #[hStep, hRest]
      return .ok (nRest + 1, σf, hCons)
  match choices with
  | some [] => return .error (.noFault step eW)
  | some (idx :: rest) => tryBranch idx (some rest)
  | none =>
    let mut lastErr : TraceFail := .noFault step eW
    for idx in [0:succs.length] do
      match ← tryBranch idx none with
      | .ok res => return .ok res
      | .error err => lastErr := err
    return .error lastErr

def formatTraceFail : TraceFail → MessageData
  | .fuelExhausted st e => m!"trace fuel exhausted at step {st}; remaining expression:\n{e}"
  | .cannotNormalize st rhs => m!"cannot normalize `stepList` at step {st}; residual term:\n{rhs}"
  | .badBranch st idx len => m!"requested successor {idx} does not exist at step {st} (only {len} successor(s))"
  | .noFault st e => m!"trace completed at step {st} without reaching a fault; expression:\n{e}"

syntax "c11_fault_trace" : tactic
syntax "c11_fault_trace" " [" term,* "]" : tactic
syntax "c11_fault_trace" "with_fuel" num : tactic

/-- Intro `∀`-quantifiers while stopping before `¬ adequate ...` (never unfolding `Not`). -/
def introUntilNot : TacticM Unit := do
  for _ in [0:16] do
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    if t0.isAppOfArity ``Not 1 then break
    let tW ← g0.withContext do whnf t0
    if tW.isAppOfArity ``Not 1 then break
    if t0.isForall then
      let (_, g1) ← g0.intro1
      replaceMainGoal [g1]
    else
      break

/-- Rewrite and eliminate any `hinit : initState P cfg = .ok σ0` hypothesis, keeping `P` atomic. -/
def elimInitStateHyps : TacticM Unit := do
  let g0 ← getMainGoal
  let found? ← g0.withContext do
    let lctx ← getLCtx
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        if lhs.isAppOfArity ``C11.initState 2 && rhs.isAppOfArity ``Except.ok 3 then
          return some (decl.fvarId, lhs.getArg! 0, lhs.getArg! 1, rhs.getArg! 2)
    return none
  let some (hinitId, prog, cfg, σ0) := found? | return ()
  let globalsW ← g0.withContext do whnf (← mkAppM ``C11.Program.globals #[prog])
  let hinit0? ← g0.withContext do
    if globalsW.isAppOf ``List.nil then
      let initStateLhs ← mkAppM ``C11.initState #[prog, cfg]
      let stateVal ← mkAppM ``C11.State.mk #[prog, cfg, mkConst ``C11.MemState.empty]
      let okState := mkAppN (mkConst ``Except.ok [.zero, .zero]) #[mkConst ``C11.FaultReason, mkConst ``C11.State, stateVal]
      let eqTy ← mkEq initStateLhs okState
      let m ← mkFreshExprMVar eqTy
      m.mvarId!.assign (← mkEqRefl okState)
      return some m
    else
      return none
  let some hinit0 := hinit0? | return ()
  let hinitIdIdent := mkIdent (← g0.withContext do hinitId.getUserName)
  let g1 ← g0.assert `_c11_init0 (← g0.withContext do inferType hinit0) hinit0
  let (h0FVar, g2) ← g1.intro1
  let h0Ident := mkIdent (← g2.withContext do h0FVar.getUserName)
  replaceMainGoal [g2]
  evalTactic (← `(tactic| rw [$h0Ident:ident] at $hinitIdIdent:ident))
  evalTactic (← `(tactic| injection $hinitIdIdent:ident with _c11_σeq))
  if σ0.isFVar then
    evalTactic (← `(tactic| subst _c11_σeq))
  else
    try evalTactic (← `(tactic| rw [← _c11_σeq])) catch _ => pure ()

/-- Attempt to close the current main goal `¬ adequate NotStuck e0 σ0 φ`. -/
def tryCloseFaultGoal (fuel : Nat) (choices : Option (List Nat)) : TacticM (Except TraceFail Unit) := do
  let g0 ← getMainGoal
  let t0 ← instantiateMVars (← g0.getType)
  let tW ← if t0.isAppOfArity ``Not 1 then pure t0 else g0.withContext do whnf t0
  unless tW.isAppOfArity ``Not 1 do
    return .error (.noFault 0 tW)
  let inner := tW.getArg! 0
  unless inner.isAppOf ``Iris.ProgramLogic.adequate && inner.getAppArgs.size ≥ 9 do
    return .error (.noFault 0 inner)
  let args := inner.getAppArgs
  let e0 := args[6]!
  let σ0 := args[7]!
  let φ := args[8]!
  let s ← saveState
  try
    let σ0W ← g0.withContext do whnf σ0
    let prog ←
      if σ0W.isAppOfArity ``C11.State.mk 3 then
        pure (σ0W.getArg! 0)
      else
        g0.withContext do whnf (← mkAppM ``C11.State.prog #[σ0])
    let progLemmas ← g0.withContext do buildProgTraceLemmas prog
    let ctx ← g0.withContext do buildTraceSimpCtx progLemmas
    let simprocs ← Simp.getSimprocs
    match ← g0.withContext do buildFaultNSteps ctx simprocs e0 σ0 fuel 0 choices with
    | .error err =>
      restoreState s
      return .error err
    | .ok (_, _, hNSteps) =>
      let pf ← g0.withContext do
        mkAppOptM ``C11.IrisLogic.not_adequate_of_nsteps_fault_tac
          #[none, none, none, none, none, some φ, some hNSteps]
      g0.assign pf
      setGoals (← getGoals).tail!
      return .ok ()
  catch _ =>
    restoreState s
    return .error (.cannotNormalize 0 e0)

def elabFaultTrace (fuel : Nat) (choices : Option (List Nat)) : TacticM Unit := do
  introUntilNot
  elimInitStateHyps
  let g0 ← getMainGoal
  let t0 ← instantiateMVars (← g0.getType)
  let tW ← if t0.isAppOfArity ``Not 1 then pure t0 else g0.withContext do whnf t0
  unless tW.isAppOfArity ``Not 1 do
    throwError "c11_fault_trace: expected goal `¬ adequate NotStuck e0 σ0 φ`, got {tW}"
  let inner := tW.getArg! 0
  unless inner.isAppOf ``Iris.ProgramLogic.adequate && inner.getAppArgs.size ≥ 9 do
    throwError "c11_fault_trace: expected `adequate` inside negation, got {inner}"
  match ← tryCloseFaultGoal fuel choices with
  | .ok () => return ()
  | .error firstErr =>
    let σ0 := inner.getAppArgs[7]!
    let cfgExpr ← g0.withContext do whnf (← mkAppM ``C11.State.cfg #[σ0])
    if cfgExpr.isFVar then
      let cfgIdent := mkIdent (← g0.withContext do cfgExpr.fvarId!.getUserName)
      let restGoals := (← getGoals).tail!
      setGoals [g0]
      evalTactic (← `(tactic| cases $cfgIdent:ident with | mk _c11_sa _c11_nm => cases _c11_sa))
      let subgoals ← getGoals
      let mut remaining : List MVarId := []
      let mut lastErr := firstErr
      for sg in subgoals do
        setGoals [sg]
        try evalTactic (← `(tactic| (simp_all; try contradiction))) catch _ => pure ()
        for g' in (← getGoals) do
          setGoals [g']
          match ← tryCloseFaultGoal fuel choices with
          | .ok () => continue
          | .error e1 =>
            lastErr := e1
            try
              evalTactic (← `(tactic| cases _c11_nm))
              for ng in (← getGoals) do
                setGoals [ng]
                try evalTactic (← `(tactic| (simp_all; try contradiction))) catch _ => pure ()
                for ng' in (← getGoals) do
                  setGoals [ng']
                  match ← tryCloseFaultGoal fuel choices with
                  | .ok () => pure ()
                  | .error e2 =>
                    lastErr := e2
                    remaining := remaining ++ [ng']
            catch _ =>
              remaining := remaining ++ [g']
      setGoals (remaining ++ restGoals)
      unless remaining.isEmpty do
        throwError "c11_fault_trace: {formatTraceFail lastErr}"
    else
      throwError "c11_fault_trace: {formatTraceFail firstErr}"

elab_rules : tactic
  | `(tactic| c11_fault_trace) => elabFaultTrace 40 none
  | `(tactic| c11_fault_trace with_fuel $n:num) => elabFaultTrace n.getNat none
  | `(tactic| c11_fault_trace [ $idxs,* ]) => do
    let mut ns : List Nat := []
    for stx in idxs.getElems do
      let some k := stx.raw.isNatLit?
        | throwErrorAt stx "c11_fault_trace: branch index must be a natural number literal"
      ns := ns ++ [k]
    elabFaultTrace (ns.length + 1) (some ns)

end

end C11.IrisLogic
