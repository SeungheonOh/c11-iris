module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step

@[expose] public section

/-!
# Spec-Driven Call Tactic (`c11_call`)

Mirrors HeapLang's `wp_apply`: wraps `wp_call_direct_apply` / `wp_call_tuple_apply`,
binds caller continuation `ks`, applies `<spec>` via `wp_wand`, and resumes the caller.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta Iris.ProofMode

syntax "c11_call " pmTerm : tactic
syntax "c11_call " pmTerm " with " "[" selPat* "]" : tactic

elab_rules : tactic
  | `(tactic| c11_call $spec:pmTerm) => do
    evalTactic (← `(tactic| (
      first
      | (iapply C11.IrisLogic.wp_call_direct_apply _ _ _ _ _ _ _ (by assumption) rfl rfl
         · iapply $spec
         · iintro %_v _Hpost; c11_norm)
      | (iapply C11.IrisLogic.wp_call_tuple_apply _ _ _ _ _ _ _ _ _ _ rfl (by assumption) rfl (by decide)
         · iapply $spec
         · iintro %_v _Hpost; c11_norm)
      | (c11_bind
         iapply Iris.ProgramLogic.wp_wand
         · iapply $spec
         · iintro %_v _Hpost; try (iapply C11.IrisLogic.wp_resume_call; iintro !>; c11_norm)))))
  | `(tactic| c11_call $spec:pmTerm with [ $hs:selPat* ]) => do
    evalTactic (← `(tactic| (
      first
      | (iapply C11.IrisLogic.wp_call_direct_apply _ _ _ _ _ _ _ (by assumption) rfl rfl
         · iapply $spec; try iframe $hs*
         · iintro %_v _Hpost; c11_norm)
      | (iapply C11.IrisLogic.wp_call_tuple_apply _ _ _ _ _ _ _ _ _ _ rfl (by assumption) rfl (by decide)
         · iapply $spec; try iframe $hs*
         · iintro %_v _Hpost; c11_norm)
      | (c11_bind
         iapply Iris.ProgramLogic.wp_wand
         · iapply $spec; try iframe $hs*
         · iintro %_v _Hpost; try (iapply C11.IrisLogic.wp_resume_call; iintro !>; c11_norm)))))

end

end C11.IrisLogic
