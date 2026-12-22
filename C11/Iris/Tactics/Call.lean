module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step
public import C11.Iris.Tactics.Eval

@[expose] public section

/-!
# Spec-Driven Call Tactic (`c11_call`)

Mirrors HeapLang's `wp_apply`:
- For direct calls `ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) args none) ks`
  (0, 1, 2, or 3 args), resolves `lookupFunByName G.prog name` via `c11ProgExt`,
  evaluates all arguments read-only via `synthROEval` (restoring argument resources
  intact into `Δ`), reduces `bindParams` using concrete `params`/`entry`/`constParams`,
  and applies `<spec>`.
- Also preserves fallbacks for already-evaluated `callFn`, `callTuple`, and `c11_bind`.
-/

namespace C11.IrisLogic

section CallTacHelpers

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType DeclId BlockId FunId FunDef Activation Frame ExecExpr Val Term finish)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem tac_c11_call0_ro {s : Iris.Stuckness} {Δ : IProp GF}
    (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType))
    (entry : BlockId) (constParams : List DeclId) (ks : List Frame)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hsig : C11.sigMatches fdef sig? = true)
    (hparams : fdef.params = [])
    (hentry : fdef.entry = entry)
    (hconst : fdef.constParams = constParams)
    (hcont : Δ ⊢ WP (ExecExpr.bindParams fid [] [] entry [] constParams)
        @ s; E {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [] sig?) ks)
      @ s; E {{ Φ }} := by
  iintro HΔ
  iapply wp_term_call
  iintro !>
  iapply wp_term_val
  iintro !>
  dsimp only [finish]
  iapply wp_call_direct_apply a name fid fdef sig? ks _ hlk hsig hparams $$ [HΔ] []
  · rw [hentry, hconst]
    iapply hcont $$ HΔ
  · iintro %v Hv
    iexact Hv

theorem tac_c11_call_n_ro {s : Iris.Stuckness} {Δ Δ' R : IProp GF}
    (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType))
    (params : List (DeclId × CType)) (entry : BlockId) (constParams : List DeclId)
    (args : List Term) (argsVal : Val) (argVals : List Val) (ks : List Frame)
    (hne : args ≠ [])
    (hflat : C11.flattenTupleN args.length argsVal = some argVals)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hsig : C11.sigMatches fdef sig? = true)
    (hparams : fdef.params = params)
    (hlen : argVals.length = params.length)
    (hentry : fdef.entry = entry)
    (hconst : fdef.constParams = constParams)
    (hbi : Δ ⊣⊢ Δ' ∗ R)
    (hargs : ⊢ ROEval (GF := GF) E a (C11.mkUnseqArgs args) argsVal R)
    (hcont : Δ ⊢ WP (ExecExpr.bindParams fid
        ((params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] entry [] constParams) @ s; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) args sig?) ks)
      @ s; E {{ Φ }} := by
  iintro HΔ
  icases hbi.mp $$ HΔ with ⟨HΔ', HR⟩
  iapply wp_call_n_ro_apply a name fid fdef sig? args argsVal argVals R ks _
    hne hflat hlk hsig (by rw [hparams, hlen]) hargs $$ HR [HΔ'] []
  · iintro HR'
    rw [hparams, hentry, hconst]
    iapply hcont
    iapply hbi.mpr
    iframe HΔ' HR'
  · iintro %v Hv
    iexact Hv

theorem tac_c11_call_n_ro_emp {s : Iris.Stuckness} {Δ : IProp GF}
    (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType))
    (params : List (DeclId × CType)) (entry : BlockId) (constParams : List DeclId)
    (args : List Term) (argsVal : Val) (argVals : List Val) (ks : List Frame)
    (hne : args ≠ [])
    (hflat : C11.flattenTupleN args.length argsVal = some argVals)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hsig : C11.sigMatches fdef sig? = true)
    (hparams : fdef.params = params)
    (hlen : argVals.length = params.length)
    (hentry : fdef.entry = entry)
    (hconst : fdef.constParams = constParams)
    (hargs : ⊢ ROEval (GF := GF) E a (C11.mkUnseqArgs args) argsVal emp)
    (hcont : Δ ⊢ WP (ExecExpr.bindParams fid
        ((params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] entry [] constParams) @ s; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) args sig?) ks)
      @ s; E {{ Φ }} := by
  iintro HΔ
  iapply wp_call_n_ro_apply a name fid fdef sig? args argsVal argVals emp ks _
    hne hflat hlk hsig (by rw [hparams, hlen]) hargs $$ [] [HΔ] []
  · itrivial
  · iintro _
    rw [hparams, hentry, hconst]
    iapply hcont $$ HΔ
  · iintro %v Hv
    iexact Hv

theorem tac_c11_call3_ro {Δ Δ' R1 R2 R3 : IProp GF}
    (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (params : List (DeclId × CType)) (entry : BlockId) (constParams : List DeclId)
    (e1 e2 e3 : Term) (v1 v2 v3 : Val) (ks : List Frame)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hparams : fdef.params = params)
    (hlen : params.length = 3)
    (hentry : fdef.entry = entry)
    (hconst : fdef.constParams = constParams)
    (hbi : Δ ⊣⊢ Δ' ∗ (R1 ∗ (R2 ∗ R3)))
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 R2)
    (h3 : ⊢ ROEval (GF := GF) E a e3 v3 R3)
    (hcont : Δ ⊢ WP (ExecExpr.bindParams fid
        ((params.zip [v1, v2, v3]).map fun ((did, ty), v) => (did, ty, v))
        [] entry [] constParams) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1, e2, e3] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HΔ
  icases hbi.mp $$ HΔ with ⟨HΔ', HR1, HR2, HR3⟩
  iapply wp_call3_ro_apply a name fid fdef e1 e2 e3 v1 v2 v3 R1 R2 R3 ks _ hlk (by rw [hparams, hlen]) h1 h2 h3
    $$ HR1 HR2 HR3 [HΔ'] []
  · iintro HR1' HR2' HR3'
    rw [hparams, hentry, hconst]
    iapply hcont
    iapply hbi.mpr
    iframe HΔ' HR1' HR2' HR3'
  · iintro %v Hv
    iexact Hv

end CallTacHelpers

public meta section

open Lean Elab Tactic Meta Qq Iris Iris.ProofMode

/-- Decode a `List Expr` from a `List.cons`/`List.nil` chain. -/
def decodeExprList? (e : Expr) : MetaM (Option (List Expr)) := do
  let mut cur ← whnf e
  let mut acc : Array Expr := #[]
  while cur.isAppOfArity ``List.cons 3 do
    acc := acc.push (cur.getArg! 1)
    cur ← whnf (cur.getArg! 2)
  if cur.isAppOf ``List.nil then
    return some acc.toList
  return none

/-- Try extracting `(name, args, sig?)` from `ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) args sig?) ks`. -/
def parseDirectCallExpr? (e : Expr) : MetaM (Option (Expr × String × List Expr × Expr × Expr)) := do
  let e ← whnfHead e
  unless e.isAppOfArity ``C11.ExecExpr.expr 3 do return none
  let a := e.getArg! 0
  let ks := e.getArg! 2
  let term ← whnf (e.getArg! 1)
  unless term.isAppOfArity ``C11.Term.call 3 do return none
  let sigOpt := term.getArg! 2
  let fnTerm ← whnf (term.getArg! 0)
  unless fnTerm.isAppOfArity ``C11.Term.val 1 do return none
  let fnVal ← whnf (fnTerm.getArg! 0)
  let some ptrE ← extractPtrVal? fnVal | return none
  let ptrW ← whnf ptrE
  unless ptrW.isAppOfArity ``C11.PtrVal.funPtr 1 do return none
  let nameE ← whnf (ptrW.getArg! 0)
  let name ← match nameE.consumeMData with
    | .lit (.strVal s) => pure s
    | _ => return none
  let some args ← decodeExprList? (term.getArg! 1) | return none
  return some (a, name, args, sigOpt, ks)

/-- Construct the concrete `bindParams` expression produced by `tac_c11_call*_ro`,
    folding to the registered `P_entry_f argVals...` abbreviation when available. -/
def mkBindParamsGoal (GF _hlc G : Expr) (name : String) (wpFn instWp sWp E ks fid params entry constParams : Expr)
    (argVals : List Expr) (Φ : Expr) : MetaM Expr := do
  let paramsList ← decodeExprList? params
  let zipped : Expr ← (do
    match paramsList with
    | some ps =>
      let mut items : List Expr := []
      for (p, v) in ps.zip argVals do
        let pW ← whnf p
        let did := pW.getArg! 2
        let ty := pW.getArg! 3
        let inner ← mkAppM ``Prod.mk #[ty, v]
        items := items ++ [← mkAppM ``Prod.mk #[did, inner]]
      let elemTy ← mkAppM ``Prod #[mkConst ``C11.DeclId, ← mkAppM ``Prod #[mkConst ``C11.CType, mkConst ``C11.Val]]
      items.foldrM (fun x acc => mkAppOptM ``List.cons #[some elemTy, some x, some acc])
        (mkApp (mkConst ``List.nil [Level.zero]) elemTy)
    | none =>
      throwError "c11_call: callee params list is not concrete")
  let nilCreated := mkApp (mkConst ``List.nil [Level.zero])
    (← mkAppM ``Prod #[mkConst ``C11.DeclId, mkConst ``C11.AllocId])
  let nilFrames := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.Frame)
  let rawCall ← mkAppM ``C11.ExecExpr.bindParams #[fid, zipped, nilCreated, entry, nilFrames, constParams]
  -- Fold `ExecExpr.bindParams ...` back to `P_entry_f argVals...` when registered in `c11ProgExt`
  let mut eCall := rawCall
  let gTy ← whnf (← inferType G)
  let gTyArgs := gTy.getAppArgs
  let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
  let env ← getEnv
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      if ← isDefEq lhs gProg then
        if let .const pName _ := rhs.consumeMData then
          if let some info := C11.Frontend.Macros.Meta.findC11FunByName? env pName name then
            let entryApp := mkAppN (mkConst info.entryConst) argVals.toArray
            if ← isDefEq rawCall entryApp then
              eCall := entryApp
              break
  let ipropGF ← mkAppM ``Iris.IProp #[GF]
  let outerPost ← withLocalDeclD `v (mkConst ``C11.Val) fun v => do
    let f ← mkAppM ``C11.finish #[v, ks]
    let wpF := mkAppN wpFn #[ipropGF, mkConst ``C11.ExecExpr, mkConst ``C11.Val,
      mkConst ``Iris.Stuckness, instWp, sWp, E, f, Φ]
    mkLambdaFVars #[v] wpF
  return mkAppN wpFn #[ipropGF, mkConst ``C11.ExecExpr, mkConst ``C11.Val,
    mkConst ``Iris.Stuckness, instWp, sWp, E, eCall, outerPost]

/-- Recursively synthesize `ROEval E a (mkUnseqArgs args) tupleVal R` for any non-empty `args`. -/
partial def synthROEvalArgsTuple {u : Level} {prop : Q(Type u)}
    (GF : Q(BundledGFunctors.{0, 0, 0})) (hlc : Q(HasLC)) (G : Expr) (E : Expr) (a : Expr)
    (hfn? : Option (Expr × Expr)) (bi : Q(BI $prop)) (ehyps : Q($prop)) (hyps : Hyps bi ehyps)
    (args : List Expr) :
    ProofModeM (ROEvalResult GF bi ehyps × List Expr) := do
  match args with
  | [] => throwIPMError "c11_call: internal error (empty arg list)"
  | [e] =>
    let r ← synthROEval GF hlc G E a hfn? bi ehyps hyps e
    let lem ← mkAppOptM ``C11.IrisLogic.roEval_mkUnseqArgs_singleton
      #[some GF, some hlc, some G, some E, some a, some e, some r.val, some r.res]
    let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r.pfRO, lem]
    return ({ r with pfRO }, [r.val])
  | e :: es =>
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e
    let (r2, vs2) ← synthROEvalArgsTuple GF hlc G E a hfn? bi r1.eΔ' r1.hyps' es
    let esE ← es.foldrM (fun x acc => mkAppOptM ``List.cons #[some (mkConst ``C11.Term), some x, some acc])
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Term))
    let hne ← mkAppOptM ``List.cons_ne_nil #[some (mkConst ``C11.Term), some es.head!, some (← es.tail!.foldrM
      (fun x acc => mkAppOptM ``List.cons #[some (mkConst ``C11.Term), some x, some acc])
      (mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Term)))]
    let valList ← mkAppM ``List.cons #[r1.val, ← mkAppM ``List.cons #[r2.val, mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Val)]]
    let tupVal ← mkAppM ``C11.Val.tuple #[valList]
    let pfBi ← mkAppOptM ``C11.IrisLogic.bi_split_append
      #[some GF, some ehyps, some r1.eΔ', some r2.eΔ', some r1.res, some r2.res,
        some r1.pfBi, some r2.pfBi]
    let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
    let pfRO ← mkAppOptM ``C11.IrisLogic.tac_roEval_mkUnseqArgs_cons
      #[some GF, some hlc, some G, some E, some a, some e, some esE,
        some r1.val, some r2.val, some r1.res, some r2.res, some hne,
        some r1.pfRO, some r2.pfRO]
    return ({ val := tupVal, res := both, isEmp := false, pfRO,
              eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi }, r1.val :: vs2)

/-- Lower a direct `call` expression (ANY arity and ANY `expectedSig?`), returning the
    exact continuation `MVarId` along with any side-condition goals and original sibling goals. -/
def elabC11CallLower : TacticM (Option (MVarId × List MVarId × List MVarId)) := do
  let g0 ← getMainGoal
  let some (_, name, args, sigOpt, _) ← g0.withContext do
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | return none
    let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
    parseDirectCallExpr? eRaw
    | return none
  let origTail := (← getGoals).tail!
  let contRef ← IO.mkRef (none : Option MVarId)
  let s ← saveState
  try
    runC11Wp `c11_call fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
      let .wp wpFn instWp sWp E eRaw Φ := kind
        | throwIPMError "`c11_call` requires a `WP` goal"
      let some (a, _, _, _, ks) ← parseDirectCallExpr? eRaw
        | throwIPMError "expected direct call expression"
      let some (fid, fdef, hlk) ← resolveFunLookupByNameMeta? G name
        | throwIPMError m!"cannot resolve function `{name}` in `G.prog`"
      let params ← whnf (← mkAppM ``C11.FunDef.params #[fdef])
      let entry ← whnf (← mkAppM ``C11.FunDef.entry #[fdef])
      let constParams ← whnf (← mkAppM ``C11.FunDef.constParams #[fdef])
      let hparams ← mkEqRefl params
      let hentry ← mkEqRefl entry
      let hconst ← mkEqRefl constParams
      let hsigLhs ← mkAppM ``C11.sigMatches #[fdef, sigOpt]
      let hsigW ← whnf hsigLhs
      unless hsigW.isConstOf ``Bool.true do
        throwIPMError m!"c11_call: signature mismatch for `{name}`"
      let hsig ← mkEqRefl hsigLhs
      let hfn? ← resolveFnPair? G a
      let nameE := mkStrLit name
      match args with
      | [] =>
        let midGoal : Q(IProp $GF) ← mkBindParamsGoal GF hlc G name wpFn instWp sWp E ks fid params entry constParams [] Φ
        let pfCont ← addBIGoal hyps midGoal
        contRef.set (some pfCont.mvarId!)
        let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_call0_ro
          #[some GF, some hlc, some G, some E, some Φ, some sWp, some ehyps,
            some a, some nameE, some fid, some fdef, some sigOpt, some entry, some constParams, some ks,
            some hlk, some hsig, some hparams, some hentry, some hconst, some pfCont]
        mvar.assign pf
      | _ =>
        let (rArgs, argVals) ← synthROEvalArgsTuple GF hlc G E a hfn? bi ehyps hyps args
        let argsE ← args.foldrM (fun x acc => mkAppOptM ``List.cons #[some (mkConst ``C11.Term), some x, some acc])
          (mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Term))
        let argValsE ← argVals.foldrM (fun x acc => mkAppOptM ``List.cons #[some (mkConst ``C11.Val), some x, some acc])
          (mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Val))
        let flatLhs ← mkAppM ``C11.flattenTupleN #[← mkAppM ``List.length #[argsE], rArgs.val]
        let someArgVals ← mkAppM ``Option.some #[argValsE]
        unless ← isDefEq flatLhs someArgVals do
          throwIPMError "c11_call: flattenTupleN mismatch"
        let hflat ← mkEqRefl flatLhs
        let hlenLhs ← mkAppM ``Eq #[← mkAppM ``List.length #[argValsE], ← mkAppM ``List.length #[params]]
        let hlenW ← whnf (← mkAppM ``List.length #[params])
        let hlen ← mkEqRefl (mkNatLit argVals.length)
        let _ := (hlenLhs, hlenW)
        let hne ← mkAppOptM ``List.cons_ne_nil #[some (mkConst ``C11.Term), some args.head!,
          some (← args.tail!.foldrM (fun x acc => mkAppOptM ``List.cons #[some (mkConst ``C11.Term), some x, some acc])
            (mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.Term)))]
        let midGoal : Q(IProp $GF) ← mkBindParamsGoal GF hlc G name wpFn instWp sWp E ks fid params entry constParams argVals Φ
        let pfCont ← addBIGoal hyps midGoal
        contRef.set (some pfCont.mvarId!)
        let pf ← if rArgs.isEmp then
            mkAppOptM ``C11.IrisLogic.tac_c11_call_n_ro_emp
              #[some GF, some hlc, some G, some E, some Φ, some sWp, some ehyps,
                some a, some nameE, some fid, some fdef, some sigOpt, some params, some entry, some constParams,
                some argsE, some rArgs.val, some argValsE, some ks,
                some hne, some hflat, some hlk, some hsig, some hparams, some hlen, some hentry, some hconst,
                some rArgs.pfRO, some pfCont]
          else
            mkAppOptM ``C11.IrisLogic.tac_c11_call_n_ro
              #[some GF, some hlc, some G, some E, some Φ, some sWp, some ehyps, some rArgs.eΔ', some rArgs.res,
                some a, some nameE, some fid, some fdef, some sigOpt, some params, some entry, some constParams,
                some argsE, some rArgs.val, some argValsE, some ks,
                some hne, some hflat, some hlk, some hsig, some hparams, some hlen, some hentry, some hconst,
                some rArgs.pfBi, some rArgs.pfRO, some pfCont]
        mvar.assign pf
    let some contMv ← contRef.get | return none
    let allGoals ← getGoals
    let sideGoals := allGoals.filter (fun g => g != contMv && !origTail.contains g)
    setGoals [contMv]
    runC11Norm
    let contOut := (← getGoals).headD contMv
    let extra := (← getGoals).tail!
    setGoals (contOut :: extra ++ sideGoals ++ origTail)
    return some (contOut, extra ++ sideGoals, origTail)
  catch _ =>
    restoreState s
    return none

syntax "c11_call " pmTerm : tactic
syntax "c11_call " term " with " "[" specPat* "]" : tactic

elab_rules : tactic
  | `(tactic| c11_call $spec:pmTerm) => do
    let wandId := mkIdent ``Iris.wp_wand
    if let some (contMv, sideGoals, origTail) ← elabC11CallLower then
      setGoals [contMv]
      evalTactic (← `(tactic| (
        first
        | (iapply $spec)
        | (iapply $wandId:ident
           · iapply $spec
           · iintro %_v _Hpost; c11_norm))))
      let contOut ← getGoals
      setGoals (contOut ++ sideGoals ++ origTail)
      return
    evalTactic (← `(tactic| (
      first
      | (iapply C11.IrisLogic.wp_call_direct_apply _ _ _ _ _ _ _ (by assumption) rfl rfl
         · iapply $spec
         · iintro %_v _Hpost; c11_norm)
      | (iapply C11.IrisLogic.wp_call_tuple_apply _ _ _ _ _ _ _ _ _ _ rfl (by assumption) rfl (by decide)
         · iapply $spec
         · iintro %_v _Hpost; c11_norm)
      | (c11_bind
         iapply $wandId:ident
         · iapply $spec
         · iintro %_v _Hpost; try (iapply C11.IrisLogic.wp_resume_call; iintro !>; c11_norm)))))
  | `(tactic| c11_call $spec:term with [ $hs:specPat* ]) => do
    let wandId := mkIdent ``Iris.wp_wand
    let spArr : Array (TSyntax `specPat) := hs
    let appSpec : TSyntax `pmTerm ←
      if spArr.isEmpty then `(pmTerm| $spec:term)
      else `(pmTerm| $spec:term $$ $spArr*)
    let applySpec ← `(tactic| (
      first
      | (iapply $appSpec)
      | (iapply $wandId:ident
         · iapply $appSpec
         · iintro %_v _Hpost; c11_norm)))
    if let some (contMv, sideGoals, origTail) ← elabC11CallLower then
      setGoals [contMv]
      evalTactic applySpec
      let contOut ← getGoals
      setGoals (contOut ++ sideGoals ++ origTail)
      return
    evalTactic (← `(tactic| (
      first
      | (iapply C11.IrisLogic.wp_call_direct_apply _ _ _ _ _ _ _ (by assumption) rfl rfl
         · $applySpec:tactic
         · iintro %_v _Hpost; c11_norm)
      | (iapply C11.IrisLogic.wp_call_tuple_apply _ _ _ _ _ _ _ _ _ _ rfl (by assumption) rfl (by decide)
         · $applySpec:tactic
         · iintro %_v _Hpost; c11_norm)
      | (c11_bind
         iapply $wandId:ident
         · iapply $appSpec
         · iintro %_v _Hpost; try (iapply C11.IrisLogic.wp_resume_call; iintro !>; c11_norm)))))

end

end C11.IrisLogic
