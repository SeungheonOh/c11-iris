module

public import Examples.Common

@[expose] public section

/-!
# Example: `swap_ints.c` — Separation-Logic Pointer Swap

Loads `examples/swap_ints.c` via `#c11_load_c`, proves the general separation-logic
contract `swap_spec` using `Place`, `x ↦ᵢ a`, and `swapIntsProg_entry_swap`, and
derives `swap_ints_adequate` showing `main()` returns `3111`.
-/

namespace Examples.SwapInts

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (qNone pInt callMain)

#c11_load_c swapIntsProg "examples/swap_ints.c"

/-- General separation-logic specification for `void swap(int *a, int *b)`. -/
theorem swap_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = swapIntsProg)
    (x y : Place) (a b : Int)
    (ha : C11.inRange tInt a = true) (hb : C11.inRange tInt b = true) :
    ∀ (Φ : Val → IProp GF),
      x ↦ᵢ a -∗
      y ↦ᵢ b -∗
      (x ↦ᵢ b -∗ y ↦ᵢ a -∗ Φ .unit) -∗ -- Texan triple!
      WP (swapIntsProg_entry_swap (.ofPtr x.ptr) (.ofPtr y.ptr))
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  iintro Hx Hy HΦ
  dsimp only [swapIntsProg_entry_swap]
  c11_enter_fn [HvarA, HvarB] [HrawT]
  -- int tmp = *a;
  c11_eval; c11_init as HvarT
  -- *a = *b;
  c11_cfg; c11_store; c11_norm
  -- *b = tmp;
  c11_cfg; c11_store; c11_norm
  -- return;
  c11_cfg; c11_pop_scope; c11_cfg; c11_return
  c11_val
  iapply HΦ $$ Hx Hy

/-- Adequacy: `main()` allocates locals `x = 11`, `y = 31`, calls `swap(&x, &y)`,
    and returns `3111`. -/
theorem swap_ints_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState swapIntsProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain swapIntsProg) σ0 (fun v _ => v = .ofInt tInt 3111) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S swapIntsProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, swapIntsProg_fn_main) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct_apply _ "main" 1 swapIntsProg_fn_main none []
    (fun v => iprop(⌜v = .ofInt tInt 3111⌝)) hlkM rfl rfl
  · -- enter main, allocate x and y, initialize x = 11 and y = 31
    dsimp only [swapIntsProg_fn_main]
    c11_enter_fn [] [HrawX, HrawY]
    c11_eval; c11_init as HvarX
    c11_cfg; c11_eval; c11_init as HvarY
    -- split Vars into (SlotLife, Writable) for swap(&x, &y)
    c11_open_var HvarX as [HlX, Hx]
    c11_open_var HvarY as [HlY, Hy]
    c11_cfg
    c11_call (swap_spec hprog _ _ 11 31 (by decide) (by decide) _) with [Hx Hy]
    iintro Hx Hy
    -- reassemble Vars, evaluate x * 100 + y, and return
    c11_close_var HlX Hx as HvarX
    c11_close_var HlY Hy as HvarY
    c11_cfg; c11_eval
    c11_return
    c11_val
    ipureintro; rfl
  · iintro %v %hv
    subst hv
    c11_val
    ipureintro; rfl

end Examples.SwapInts

#print axioms Examples.SwapInts.swapIntsProg_lower
#print axioms Examples.SwapInts.swapIntsProg_wf
#print axioms Examples.SwapInts.swap_spec
#print axioms Examples.SwapInts.swap_ints_adequate
