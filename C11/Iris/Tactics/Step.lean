module

public import C11.Iris.Tactics.Core

@[expose] public section

/-!
# Stepping, Continuation-Framing, Arithmetic & Branch Tactics

Provides:
- `c11_val`, `c11_step`, `c11_steps`, `c11_pures`
- `c11_cfg_step`, `c11_cfg`
- `c11_bind`
- `c11_arith` — exposes C11 integer range bounds, sizes, alignments, and runs `omega`/`decide`.
- `c11_branch` — cleanly splits symbolic branches on a `Prop` condition and steps both arms.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta Qq Iris.ProofMode

/-- Close `WP (.val v) @ s; E {{ Φ }}` or `WPΔ δ E (.val v) Φ` to `Φ v`. -/
elab "c11_val" : tactic => do
  stripLaters
  try evalTactic (← `(tactic| rw [C11.IrisLogic.finish_nil])) catch _ => pure ()
  try evalTactic (← `(tactic| dsimp only [C11.finish])) catch _ => pure ()
  evalTactic (← `(tactic| first | iapply C11.IrisLogic.wp_val | iapply C11.IrisLogic.wpΔ_val))

/-- Apply a single pure/expression/CFG step lemma, stripping `▷` and running `c11_norm`. -/
elab "c11_step" : tactic => do
  stripLaters
  let g0 ← getMainGoal
  let t0 ← instantiateMVars (← g0.getType)
  let some irisG := parseIrisGoal? t0
    | throwError "c11_step: not in Iris ProofMode (use `istart` or `iintro` first)"
  let goalExpr := irisG.goal.consumeMData
  let isWPΔ := goalExpr.isAppOfArity ``C11.IrisLogic.WPΔ 7
  let done ← g0.withContext do
    if isWPΔ then
      let args := goalExpr.getAppArgs
      let G := args[2]!
      let e ← whnfHead args[5]!
      match e.getAppFn.constName? with
      | some ``C11.ExecExpr.expr =>
        let term ← whnf (e.getArg! 1)
        match term.getAppFn.constName? with
        | some ``C11.Term.val
        | some ``C11.Term.unOp
        | some ``C11.Term.binOp
        | some ``C11.Term.load
        | some ``C11.Term.convInt
        | some ``C11.Term.convPtr
        | some ``C11.Term.memberShift
        | some ``C11.Term.arrayDecay
        | some ``C11.Term.arrayShift
        | some ``C11.Term.ptrDiff
        | some ``C11.Term.ptrCmp
        | some ``C11.Term.ite
        | some ``C11.Term.seq =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>; c11_norm)))
        | some ``C11.Term.globalAddr =>
          tryTac (← `(tactic| (first
            | (iapply C11.IrisLogic.wpΔ_term_globalAddr _ _ _ _ (by assumption); iintro !>; c11_norm)
            | (iapply C11.IrisLogic.wpΔ_term_globalAddr _ _ _ _ (by rfl); iintro !>; c11_norm)
            | (iapply C11.IrisLogic.wpΔ_term_globalAddr _ _ _ _ (by simp only [*]; rfl); iintro !>; c11_norm))))
        | some ``C11.Term.localAddr =>
          withFunLookup G (e.getArg! 0) do
            tryTac (← `(tactic| (first
              | (iapply C11.IrisLogic.wpΔ_term_localAddr _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)
              | (iapply C11.IrisLogic.wpΔ_term_localAddr _ _ _ _ _ _ (by rw [‹_ = _›]; rfl) rfl rfl; iintro !>; c11_norm))))
        | _ => return false
      | some ``C11.ExecExpr.resume =>
        let k ← whnf (e.getArg! 0)
        if k.isAppOfArity ``C11.Frame.expr 2 then
          let ei ← whnf (k.getArg! 1)
          match ei.getAppFn.constName? with
          | some ``C11.EItem.seq =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>; c11_norm)))
          | some ``C11.EItem.convPtr =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_convNull; iintro !>; c11_norm)))
          | some ``C11.EItem.convInt =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_resume_convInt _ _ _ _ _ (by decide); iintro !>; c11_norm)))
          | some ``C11.EItem.binOpJoin =>
            tryTac (← `(tactic| (
              iapply C11.IrisLogic.wpΔ_resume_binOpJoin _ _ _ _ _ _ _ (by simp [C11.evalTermBinOp, C11.valAsInt?, Val.ofInt]; rfl)
              iintro !>; c11_norm)))
          | some ``C11.EItem.unOp =>
            if !(e.getArg! 1).hasFVar && !(ei.getArg! 1).hasFVar then
              tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_resume_unOp _ _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm)))
            else return false
          | some ``C11.EItem.ite =>
            if !(e.getArg! 1).hasFVar then
              if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_resume_ite_true _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm))) then
                return true
              tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_resume_ite_false _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm)))
            else return false
          | _ => return false
        else return false
      | some ``C11.ExecExpr.unseq =>
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_unseq_expr_vals _ _ _ _ _ _ _ _ _ _ (by decide); iintro !> !>; c11_norm))) then
          return true
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_unseq_expr_val_l _ _ _ _ _ _ _ _ _ (by decide); iintro !>; c11_norm))) then
          return true
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_unseq_expr_val_r _ _ _ _ _ _ _ _ _ (by decide); iintro !>; c11_norm))) then
          return true
        tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_unseq_none_val _ _ _ _ _ _ _ (by simp [C11.Bound.allowed, C11.Footprint.empty, C11.Footprint.union]); iintro !>; c11_norm)))
      | _ => return false
    else
      let some (_, _, _, _, eRaw, _) := parseWpApp? goalExpr | return false
      let foundG ← extractC11GSFromGoal? goalExpr
      let e ← whnfHead eRaw
      match e.getAppFn.constName? with
      | some ``C11.ExecExpr.expr =>
        let term ← whnf (e.getArg! 1)
        match term.getAppFn.constName? with
        | some ``C11.Term.val =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_val; iintro !>; c11_norm)))
        | some ``C11.Term.unOp =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_unOp; iintro !>; c11_norm)))
        | some ``C11.Term.binOp =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_binOp; iintro !>; c11_norm)))
        | some ``C11.Term.load =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_load; iintro !>; c11_norm)))
        | some ``C11.Term.store =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_store; iintro !>; c11_norm)))
        | some ``C11.Term.free =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_free; iintro !>; c11_norm)))
        | some ``C11.Term.ite =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_ite; iintro !>; c11_norm)))
        | some ``C11.Term.seq =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_seq; iintro !>; c11_norm)))
        | some ``C11.Term.convInt
        | some ``C11.Term.convPtr
        | some ``C11.Term.memberShift
        | some ``C11.Term.arrayDecay
        | some ``C11.Term.arrayShift
        | some ``C11.Term.ptrDiff
        | some ``C11.Term.ptrCmp =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_step_det_pure rfl (fun _ _ _ => rfl); iintro !>; c11_norm)))
        | some ``C11.Term.call =>
          if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_call; iintro !>; c11_norm))) then
            return true
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_term_call_args; iintro !>; c11_norm)))
        | some ``C11.Term.globalAddr =>
          tryTac (← `(tactic| (first
            | (iapply C11.IrisLogic.wp_term_globalAddr _ _ _ _ _ (by assumption); iintro !>; c11_norm)
            | (iapply C11.IrisLogic.wp_term_globalAddr _ _ _ _ _ (by rfl); iintro !>; c11_norm)
            | (iapply C11.IrisLogic.wp_term_globalAddr _ _ _ _ _ (by simp only [*]; rfl); iintro !>; c11_norm))))
        | some ``C11.Term.localAddr =>
          let k := tryTac (← `(tactic| (first
            | (iapply C11.IrisLogic.wp_term_localAddr _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)
            | (iapply C11.IrisLogic.wp_term_localAddr _ _ _ _ _ _ (by rw [‹_ = _›]; rfl) rfl rfl; iintro !>; c11_norm))))
          match foundG with
          | some G => withFunLookup G (e.getArg! 0) k
          | none => k
        | _ => return false
      | some ``C11.ExecExpr.resume =>
        let k ← whnf (e.getArg! 0)
        match k.getAppFn.constName? with
        | some ``C11.Frame.call =>
          tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_call; iintro !>; c11_norm)))
        | some ``C11.Frame.stmt =>
          let sk ← whnf (k.getArg! 1)
          match sk.getAppFn.constName? with
          | some ``C11.StmtCont.next =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_stmt_next; iintro !>; c11_norm)))
          | some ``C11.StmtCont.ret =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_stmt_ret; iintro !>; c11_norm)))
          | some ``C11.StmtCont.branch =>
            if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_branch_true _ _ _ _ _ (fun _ => by first | (simp [C11.valAsTruthy, C11.valAsInt?, Val.ofInt]; done) | rfl); iintro !>; c11_norm))) then
              return true
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_branch_false _ _ _ _ _ (fun _ => by first | (simp [C11.valAsTruthy, C11.valAsInt?, Val.ofInt]; done) | rfl); iintro !>; c11_norm)))
          | _ => return false
        | some ``C11.Frame.expr =>
          let ei ← whnf (k.getArg! 1)
          match ei.getAppFn.constName? with
          | some ``C11.EItem.callFn =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_call_direct _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)))
          | some ``C11.EItem.seq =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_seq; iintro !>; c11_norm)))
          | some ``C11.EItem.convPtr =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_convNull; iintro !>; c11_norm)))
          | some ``C11.EItem.convInt =>
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_convInt _ _ _ _ _ (by decide); iintro !>; c11_norm)))
          | some ``C11.EItem.binOpJoin =>
            tryTac (← `(tactic| (
              iapply C11.IrisLogic.wp_resume_binOpJoin _ _ _ _ _ _ _ (by simp [C11.evalTermBinOp, C11.valAsInt?, Val.ofInt]; rfl)
              iintro !>; c11_norm)))
          | some ``C11.EItem.unOp =>
            if !(e.getArg! 1).hasFVar && !(ei.getArg! 1).hasFVar then
              tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_unOp _ _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm)))
            else return false
          | some ``C11.EItem.ite =>
            if !(e.getArg! 1).hasFVar then
              if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_ite_true _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm))) then
                return true
              tryTac (← `(tactic| (iapply C11.IrisLogic.wp_resume_ite_false _ _ _ _ _ (fun _ => by decide); iintro !>; c11_norm)))
            else return false
          | _ => return false
        | _ => return false
      | some ``C11.ExecExpr.unseq =>
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_unseq_expr_vals _ _ _ _ _ _ _ _ _ _ (by decide); iintro !> !>; c11_norm))) then
          return true
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_unseq_expr_val_l _ _ _ _ _ _ _ _ _ (by decide); iintro !>; c11_norm))) then
          return true
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_unseq_expr_val_r _ _ _ _ _ _ _ _ _ (by decide); iintro !>; c11_norm))) then
          return true
        tryTac (← `(tactic| (iapply C11.IrisLogic.wp_unseq_none_val; iintro !>; c11_norm)))
      | some ``C11.ExecExpr.enterScope =>
        let constDeclsE := e.getArg! 6
        let constDeclsStx ← Term.exprToSyntax constDeclsE
        tryTac (← `(tactic| (iapply C11.IrisLogic.wp_enterScope_nil _ _ _ _ _ $constDeclsStx; iintro !>; c11_norm)))
      | some ``C11.ExecExpr.bindParams =>
        tryTac (← `(tactic| (iapply C11.IrisLogic.wp_bindParams_nil_any; iintro !>; c11_norm)))
      | some ``C11.ExecExpr.transfer =>
        let dst ← whnf (e.getArg! 1)
        let k := do
          if dst.isAppOfArity ``C11.Target.ret 1 then
            if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_transfer_ret_done _ _ _ rfl rfl; iintro !>; c11_norm))) then
              return true
            tryTac (← `(tactic| (iapply C11.IrisLogic.wp_transfer_pop_empty _ _ _ _ _ _ _ (by assumption) rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]; done); iintro !>; c11_norm)))
          else
            let tacs : List (TSyntax `tactic) := [
              ← `(tactic| (iapply C11.IrisLogic.wp_transfer_block _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
              ← `(tactic| (iapply C11.IrisLogic.wp_transfer_enter_empty_tac _ _ _ _ _ _ _ (by assumption) rfl rfl rfl rfl rfl rfl; iintro !> !>; c11_norm)),
              ← `(tactic| (iapply C11.IrisLogic.wp_transfer_enter_tac _ _ _ _ _ _ _ (by assumption) rfl rfl rfl rfl; iintro !>; c11_norm)),
              ← `(tactic| (iapply C11.IrisLogic.wp_transfer_pop_empty _ _ _ _ _ _ _ (by assumption) rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]; done); iintro !>; c11_norm))
            ]
            for t in tacs do
              if ← tryTac t then return true
            return false
        match foundG with
        | some G => withFunLookup G (e.getArg! 0) k
        | none => k
      | some ``C11.ExecExpr.stmt =>
        let k := do
          let tacs : List (TSyntax `tactic) := [
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_jump _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_eval _ _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_branch _ _ _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_init _ _ _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_ret_some _ _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm)),
            ← `(tactic| (iapply C11.IrisLogic.wp_stmt_ret_none _ _ _ _ _ (by assumption) rfl rfl; iintro !>; c11_norm))
          ]
          for t in tacs do
            if ← tryTac t then return true
          return false
        match foundG with
        | some G => withFunLookup G (e.getArg! 0) k
        | none => k
      | _ => return false
  unless done do
    throwError "c11_step: no matching pure/CFG step rule for goal:\n{goalExpr}"

/-- Take one or more pure/CFG steps. -/
macro "c11_steps" : tactic => `(tactic| (c11_step; repeat c11_step))

/-- Take all pure/CFG steps and strip `WP` / `WPΔ` if reduced to a value. -/
macro "c11_pures" : tactic =>
  `(tactic| first | (c11_step; repeat c11_step; try c11_val) | c11_val)

/-- Take a single pure CFG/frame step, stopping before `ExecExpr.expr` / `unseq` / `val`. -/
elab "c11_cfg_step" : tactic => do
  stripLaters
  let g0 ← getMainGoal
  let t0 ← instantiateMVars (← g0.getType)
  let some irisG := parseIrisGoal? t0
    | throwError "c11_cfg_step: not in Iris ProofMode"
  let goalExpr := irisG.goal.consumeMData
  let some (_, _, _, _, eRaw, _) := parseWpApp? goalExpr
    | throwError "c11_cfg_step: goal is not a `WP`"
  let e ← g0.withContext do whnfHead eRaw
  let isCfg ← g0.withContext do
    match e.getAppFn.constName? with
    | some ``C11.ExecExpr.bindParams
    | some ``C11.ExecExpr.enterScope
    | some ``C11.ExecExpr.transfer
    | some ``C11.ExecExpr.stmt => pure true
    | some ``C11.ExecExpr.resume =>
      let k ← whnf (e.getArg! 0)
      match k.getAppFn.constName? with
      | some ``C11.Frame.call
      | some ``C11.Frame.stmt => pure true
      | some ``C11.Frame.expr =>
        let ei ← whnf (k.getArg! 1)
        pure (ei.getAppFn.constName? == some ``C11.EItem.callFn)
      | _ => pure false
    | _ => pure false
  unless isCfg do
    throwError "c11_cfg_step: stopping at non-CFG expression:\n{e}"
  evalTactic (← `(tactic| c11_step))

/-- Take all pure CFG/frame steps, stopping cleanly at `ExecExpr.expr` / `unseq` / `val`. -/
macro "c11_cfg" : tactic => `(tactic| (c11_cfg_step; repeat c11_cfg_step))

/-- Peel a non-empty continuation frame stack `ks` off a `WP` or `WPΔ` goal. -/
elab "c11_bind" : tactic => do
  let g0 ← getMainGoal
  let t0 ← instantiateMVars (← g0.getType)
  let some irisG := parseIrisGoal? t0
    | throwError "c11_bind: not in Iris ProofMode"
  let goalExpr := irisG.goal.consumeMData
  let (isWPΔ, eRaw) ← (do
    if goalExpr.isAppOfArity ``C11.IrisLogic.WPΔ 7 then
      return (true, goalExpr.getAppArgs[5]!)
    else
      let some (_, _, _, _, eRaw, _) := parseWpApp? goalExpr
        | throwError "c11_bind: goal is not a WP or WPΔ"
      return (false, eRaw))
  let e ← g0.withContext do whnfHead eRaw
  let (ks, rwLemma) ← match e.getAppFn.constName? with
    | some ``C11.ExecExpr.expr => pure (e.getArg! 2, ``C11.IrisLogic.plugList_expr)
    | some ``C11.ExecExpr.resume => pure (e.getArg! 2, ``C11.IrisLogic.plugList_resume)
    | some ``C11.ExecExpr.stmt => pure (e.getArg! 2, ``C11.IrisLogic.plugList_stmt)
    | some ``C11.ExecExpr.transfer => pure (e.getArg! 2, ``C11.IrisLogic.plugList_transfer)
    | some ``C11.ExecExpr.bindParams => pure (e.getArg! 4, ``C11.IrisLogic.plugList_bindParams)
    | some ``C11.ExecExpr.unseq => pure (e.getArg! 4, ``C11.IrisLogic.plugList_unseq)
    | _ => throwError "c11_bind: unsupported expression shape {e}"
  let ksW ← whnf ks
  if ksW.isAppOf ``List.nil then
    throwError "c11_bind: continuation stack is empty"
  let lemId := mkIdent rwLemma
  if isWPΔ then
    evalTactic (← `(tactic| conv => rhs; rw [← $lemId:ident]))
    evalTactic (← `(tactic| iapply C11.IrisLogic.wpΔ_bind_list))
    runC11Norm
  else
    evalTactic (← `(tactic| conv => rhs; rw [← $lemId:ident]))
    evalTactic (← `(tactic| iapply C11.IrisLogic.wp_bind_list))
    runC11Norm

/-- Discharge common ISO C11 integer range, comparison, size, and alignment goals.
    Rewrites any local `G.prog = P` hypothesis so struct/union `sizeof`/`alignof` reduce. -/
syntax "c11_arith" : tactic
elab_rules : tactic
  | `(tactic| c11_arith) => do
    let core ← `(tactic| (
      first
      | (with_reducible assumption)
      | rfl
      | assumption
      | decide
      | omega
      | (simp only [C11.encodeInt_length, C11.encodePtr_length, List.length_replicate,
           C11.sizeof, C11.sizeofInt];
         first | (with_reducible assumption) | rfl | decide | omega)
      | (simp only [c11_simp,
           C11.inRange, C11.intMin, C11.intMax, C11.intWidthBits,
           C11.sizeof, C11.sizeofInt, C11.alignof, C11.alignofInt, C11.promoteInt,
           C11.wrapSigned, C11.wrapUnsigned, Bool.and_eq_true, decide_eq_true_eq];
         first | (with_reducible assumption) | rfl | decide | omega)
      | (simp only [c11_simp,
           C11.intWidthBits,
           C11.sizeof, C11.sizeofInt, C11.alignof, C11.alignofInt, C11.promoteInt,
           C11.wrapSigned, C11.wrapUnsigned, Bool.and_eq_true, decide_eq_true_eq] at *;
         first | (with_reducible assumption) | rfl | assumption | decide | omega)))
    let s ← saveState
    try
      evalTactic core
      return
    catch _ =>
      restoreState s
    -- Fallback: rewrite local `G.prog = P` hypothesis if present
    let g ← getMainGoal
    let progHyps ← g.withContext do
      let mut hs : Array Name := #[]
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let ty ← instantiateMVars decl.type
        if let some (_, lhs, _) := ty.eq? then
          if lhs.isAppOf ``C11.IrisLogic.C11GS.prog then
            hs := hs.push decl.userName
      return hs
    if progHyps.isEmpty then
      evalTactic core
    else
      for hName in progHyps do
        let s' ← saveState
        try
          let hId := mkIdent hName
          evalTactic (← `(tactic| (try rw [$hId:ident])))
          evalTactic core
          return
        catch _ =>
          restoreState s'
      evalTactic core

/-- Split a symbolic branch `resume (.stmt a (.branch yes no)) (.ofInt τi (if P then 1 else 0)) ks`
    using `wp_resume_branch_cond`, yielding clean `⌜P⌝` and `⌜¬ P⌝` hypotheses in each arm. -/
syntax "c11_branch" (colGt ident)? : tactic
macro_rules
  | `(tactic| c11_branch) =>
    `(tactic| (
      iapply C11.IrisLogic.wp_resume_branch_cond
      isplit <;> (iintro %_hcond !>; c11_norm)))
  | `(tactic| c11_branch $h:ident) =>
    `(tactic| (
      iapply C11.IrisLogic.wp_resume_branch_cond
      isplit <;> (iintro %$h:ident !>; c11_norm)))

end

end C11.IrisLogic
