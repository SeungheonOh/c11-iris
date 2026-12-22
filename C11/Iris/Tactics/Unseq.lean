module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step
public import C11.Iris.Tactics.Memory

@[expose] public section

/-!
# Read-Only Unsequenced Operand Evaluation (`c11_unseq`)

Supports automatic stepping of `unseq` expressions whose operands are read-only
(including shared reads such as `x + x`, `x + (x + x)`, `*a = *a + 1`, and
`f(x, x)`) by:
1. Temporarily halving `PointsTo` / `Writable` / `Var` readable shares using
   `PointsTo_split_merge` when the same variable is read by both operands.
2. Evaluating both operands under `WPΔ Bound.readOnly` (`c11_step`, `c11_load`, `c11_val`).
3. Recombining shares automatically in the postcondition via `iframe`.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta Qq Iris.ProofMode

/-- Evaluate a single read-only `WPΔ Bound.readOnly` expression to a value. -/
partial def runRoEval : TacticM Unit := do
  for _ in [0:32] do
    let gs ← getGoals
    if gs.isEmpty then break
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | break
    let ge := irisG.goal.consumeMData
    unless ge.isAppOfArity ``C11.IrisLogic.WPΔ 7 do break
    let e ← whnfHead ge.getAppArgs[5]!
    if e.isAppOfArity ``C11.ExecExpr.val 1 then
      evalTactic (← `(tactic| c11_val))
      break
    if ← tryTac (← `(tactic| c11_step)) then
      continue
    if ← tryTac (← `(tactic| c11_load)) then
      continue
    break

/-- Step a `WP` expression with `wp_expr_ro` into `WPΔ Bound.readOnly` and run `c11_unseq`
    on read-only operands (automatically handling `wp_unseq` and `wp_unseq_store`!). -/
syntax "c11_unseq" : tactic
elab_rules : tactic
  | `(tactic| c11_unseq) => do
    stripLaters
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0
      | throwError "c11_unseq: not in Iris ProofMode"
    let ge := irisG.goal.consumeMData
    let isWPΔ := ge.isAppOfArity ``C11.IrisLogic.WPΔ 7
    if isWPΔ then
      let e ← whnfHead ge.getAppArgs[5]!
      if e.isAppOfArity ``C11.ExecExpr.unseq 8 then
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wpΔ_unseq_none_val _ _ _ _ _ _ _ (by simp [C11.Bound.allowed, C11.Footprint.empty, C11.Footprint.union]); iintro !>; c11_norm))) then
          return ()
        if ← tryTac (← `(tactic| (iapply C11.IrisLogic.wp_unseq C11.IrisLogic.boundIndep_readOnly (by simp [C11.hasActiveCall]); rw [C11.IrisLogic.bound_readOnly_union]))) then
          return ()
      runRoEval
    else
      let some (_, _, _, _, eRaw, _) := parseWpApp? ge
        | throwError "c11_unseq: goal is neither `WP` nor `WPΔ`"
      let e ← whnfHead eRaw
      if e.isAppOfArity ``C11.ExecExpr.unseq 8 then
        let stTgt ← whnf (e.getArg! 7)
        if stTgt.isAppOfArity ``Option.some 2 then
          evalTactic (← `(tactic|
            iapply C11.IrisLogic.wp_unseq_store C11.IrisLogic.boundIndep_readOnly (by simp [C11.hasActiveCall])))
        else
          evalTactic (← `(tactic|
            iapply C11.IrisLogic.wp_unseq C11.IrisLogic.boundIndep_readOnly (by simp [C11.hasActiveCall])))
      else if e.isAppOfArity ``C11.ExecExpr.expr 3 then
        if ← tryTac (← `(tactic| c11_eval)) then
          return ()
        evalTactic (← `(tactic| iapply C11.IrisLogic.wp_expr_ro))
        runRoEval
      else
        throwError "c11_unseq: expected `unseq` or `expr` goal, got {e}"

end

end C11.IrisLogic
