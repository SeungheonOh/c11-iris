module

public import Examples.Common

@[expose] public section

/-!
# Example: `abs_diff.c` — Conditional Branching & Function Call

Loads `examples/abs_diff.c` via `#c11_load_c`, proves the general contract `abs_diff_spec`,
and derives `abs_diff_adequate` showing `main()` returns `17`.
-/

namespace Examples.AbsDiff

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (callMain)

#c11_load_c absDiffProg "examples/abs_diff.c"

/-- General specification for `abs_diff(int a, int b)`. -/
theorem abs_diff_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = absDiffProg) (a b : Int)
    (ha : C11.inRange tInt a = true) (hb : C11.inRange tInt b = true)
    (hdiff : C11.inRange tInt (if a ≥ b then a - b else b - a) = true) :
    ∀ (Φ : Val → IProp GF),
      Φ (.ofInt tInt (if a ≥ b then a - b else b - a)) ⊢
        WP (absDiffProg_entry_abs_diff (.ofInt tInt a) (.ofInt tInt b))
          @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  iintro HΦ
  dsimp only [absDiffProg_entry_abs_diff]
  c11_enter_fn [HvarA, HvarB]
  -- Evaluate condition `a >= b` and split on the branch
  c11_eval
  c11_branch hcond
  · simp only [hcond, ↓reduceIte] at hdiff ⊢
    c11_step; c11_cfg; c11_eval
    c11_return; c11_val
    iexact HΦ
  · simp only [hcond, ↓reduceIte] at hdiff ⊢
    c11_step; c11_cfg; c11_eval
    c11_return; c11_val
    iexact HΦ

/-- Adequacy: `main()` safely returns `17`. -/
theorem abs_diff_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState absDiffProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain absDiffProg) σ0 (fun v _ => v = .ofInt tInt 17) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S absDiffProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, absDiffProg_fn_main) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct_apply _ "main" 1 absDiffProg_fn_main none []
    (fun v => iprop(⌜v = .ofInt tInt 17⌝)) hlkM rfl rfl
  · dsimp only [absDiffProg_fn_main]
    c11_enter_fn
    c11_call (abs_diff_spec hprog 10 27 (by decide) (by decide) (by decide))
    · have h17 : (if (10 : Int) ≥ 27 then (10 : Int) - 27 else 27 - 10) = 17 := by decide
      simp only [h17]
      c11_return; c11_val
      ipureintro; rfl
  · iintro %v %hv
    subst hv
    c11_val
    ipureintro; rfl

end Examples.AbsDiff

#print axioms Examples.AbsDiff.absDiffProg_lower
#print axioms Examples.AbsDiff.absDiffProg_wf
#print axioms Examples.AbsDiff.abs_diff_spec
#print axioms Examples.AbsDiff.abs_diff_adequate
