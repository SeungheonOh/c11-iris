module

public import C11.Iris.Rules

@[expose] public section

/-!
# Control-Flow Derived Rules for C11 + Iris

Provides:
- `wp_header` / `wp_header_ks` — ergonomic single-header loop rules derived from
  `wp_cfg_invariants_ks`, eliminating manual block-equality boilerplate.
- `wp_resume_branch_bool` — clean symbolic branch split over a `Prop` condition.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic
open C11 (BlockId Activation Frame ExecExpr Val IntType)

section ControlRules

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Single-header loop rule (via Löb induction) with arbitrary continuation stack `ks`. -/
theorem wp_header_ks (ks : List Frame) (pc : BlockId) (a : Activation) (I : IProp GF)
    (hstep :
      ▷ (I -∗ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }}) -∗
      I -∗ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }}) :
    I ⊢ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} := by
  let J : BlockId → Activation → IProp GF :=
    fun pc' a' => iprop(⌜pc' = pc ∧ a' = a⌝ ∗ I)
  have hgen : J pc a ⊢ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} := by
    apply wp_cfg_invariants_ks ks J
    intro pc' a'
    iintro IH ⟨%⟨hpc, ha⟩, HI⟩
    subst hpc ha
    iapply hstep $$ [IH] HI
    iintro !> HI'
    iapply IH $$ %pc' %a' [HI']
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    · iexact HI'
  iintro HI
  iapply hgen
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  · iexact HI

/-- Single-header loop rule with empty continuation (`ks = []`). -/
theorem wp_header (pc : BlockId) (a : Activation) (I : IProp GF)
    (hstep :
      ▷ (I -∗ WP (ExecExpr.stmt a pc []) @ s; E {{ Φ }}) -∗
      I -∗ WP (ExecExpr.stmt a pc []) @ s; E {{ Φ }}) :
    I ⊢ WP (ExecExpr.stmt a pc []) @ s; E {{ Φ }} :=
  wp_header_ks [] pc a I hstep

/-- Symbolic branch rule over a `Prop` condition `P` for `if (cond ? 1 : 0)`. -/
theorem wp_resume_branch_cond (a : Activation) (yes no : BlockId) (τi : IntType)
    (P : Prop) [Decidable P] (ks : List Frame) :
    ((⌜P⌝ -∗ ▷ WP (ExecExpr.transfer a (.block yes) ks) @ s; E {{ Φ }}) ∧
     (⌜¬ P⌝ -∗ ▷ WP (ExecExpr.transfer a (.block no) ks) @ s; E {{ Φ }})) ⊢
      WP (ExecExpr.resume (.stmt a (.branch yes no)) (.ofInt τi (if P then 1 else 0)) ks) @ s; E {{ Φ }} := by
  by_cases hP : P
  · simp only [hP, ↓reduceIte]
    iintro H
    ihave Hyes : (True : IProp GF) -∗ ▷ WP (ExecExpr.transfer a (.block yes) ks) @ s; E {{ Φ }} $$ [H]
    · iapply and_elim_l; iexact H
    iapply wp_resume_branch_true a yes no (.ofInt τi 1) ks (by simp [C11.valAsTruthy, Val.ofInt])
    iapply Hyes
    itrivial
  · simp only [hP, ↓reduceIte]
    iintro H
    ihave Hno : ⌜¬ False⌝ -∗ ▷ WP (ExecExpr.transfer a (.block no) ks) @ s; E {{ Φ }} $$ [H]
    · iapply and_elim_r; iexact H
    iapply wp_resume_branch_false a yes no (.ofInt τi 0) ks (by simp [C11.valAsTruthy, Val.ofInt])
    iapply Hno
    ipureintro; exact not_false

end ControlRules

end C11.IrisLogic
