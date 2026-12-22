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
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hge_eval : C11.evalTermBinOp .ge tInt (.ofInt tInt a) (.ofInt tInt b) =
      .ok (.ofInt tInt (if a ≥ b then 1 else 0)) := by
    by_cases h : a ≥ b <;>
      (simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, tInt, h]; exact ⟨⟨⟨ha, hb⟩, ha⟩, hb⟩)
  iintro HΦ
  dsimp only [absDiffProg_entry_abs_diff]
  have htInt_eq : ({ signedness := .signed, rank := .int, isPlainChar := false } : IntType) = tInt := rfl
  simp only [htInt_eq]
  iapply wp_bindParams_cons_var 0 1 (.int tInt) (.ofInt tInt a) (.specified (.int tInt a))
    [(2, .int tInt, .ofInt tInt b)] [] 3 [] [] (encodeInt tInt a)
    rfl (by omega) (encodeObj_int_ok _ _ _ ha) (by simp [encodeInt_length, hsz4]; rfl)
    (represents_int_ok _ _ _ ha)
  iintro !> %slA %⟨hdA, htA, _⟩ HvarA
  iapply wp_bindParams_cons_var 0 2 (.int tInt) (.ofInt tInt b) (.specified (.int tInt b))
    [] [(1, slA.aid)] 3 [] [] (encodeInt tInt b)
    rfl (by omega) (encodeObj_int_ok _ _ _ hb) (by simp [encodeInt_length, hsz4]; rfl)
    (represents_int_ok _ _ _ hb)
  iintro !> %slB %⟨hdB, htB, _⟩ HvarB
  c11_cfg
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(2, slB.aid), (1, slA.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some absDiffProg_fn_abs_diff := by
    rw [hprog]; rfl
  have hloadA (act : Activation) (hfn : act.fn.bind (C11.lookupFunById G.prog) = some absDiffProg_fn_abs_diff)
      (hslot : C11.lookupSlot act 1 = some slA.aid) :
      ⊢ ROEval (GF := GF) ⊤ act (.load (.int tInt) (.localAddr 1)) (.ofInt tInt a)
          (Var slA (.specified (.int tInt a))) := by
    simpa only [hdA] using roEval_load_var_int act slA tInt a absDiffProg_fn_abs_diff htA hfn
      (by simpa only [hdA] using hslot) (by rw [hdA]; rfl)
  have hloadB (act : Activation) (hfn : act.fn.bind (C11.lookupFunById G.prog) = some absDiffProg_fn_abs_diff)
      (hslot : C11.lookupSlot act 2 = some slB.aid) :
      ⊢ ROEval (GF := GF) ⊤ act (.load (.int tInt) (.localAddr 2)) (.ofInt tInt b)
          (Var slB (.specified (.int tInt b))) := by
    simpa only [hdB] using roEval_load_var_int act slB tInt b absDiffProg_fn_abs_diff htB hfn
      (by simpa only [hdB] using hslot) (by rw [hdB]; rfl)
  -- Evaluate condition `a >= b`
  iapply wp_expr_ro a1 _ _
  iapply wpΔ_binOp_ro a1 .ge tInt _ _ (.ofInt tInt a) (.ofInt tInt b)
    (.ofInt tInt (if a ≥ b then 1 else 0)) _ _ hge_eval
    $$ HvarA HvarB [] [] [HΦ]
  · iapply hloadA a1 hfn1 rfl
  · iapply hloadB a1 hfn1 rfl
  · iintro HvarA HvarB
    by_cases hcmp : a ≥ b
    · simp only [hcmp, ↓reduceIte] at hdiff ⊢
      dsimp only [finish]
      c11_cfg
      let a1t : Activation := { a1 with scopes := ⟨2, []⟩ :: a1.scopes }
      have hsub : C11.evalTermBinOp .sub tInt (.ofInt tInt a) (.ofInt tInt b) =
          .ok (.ofInt tInt (a - b)) := Examples.Common.evalTermBinOp_sub_int a b ha hb hdiff
      iapply wp_expr_ro a1t _ _
      iapply wpΔ_binOp_ro a1t .sub tInt _ _ (.ofInt tInt a) (.ofInt tInt b)
        (.ofInt tInt (a - b)) _ _ hsub
        $$ HvarA HvarB [] [] [HΦ]
      · iapply hloadA a1t hfn1 rfl
      · iapply hloadB a1t hfn1 rfl
      · iintro HvarA HvarB
        c11_return
        c11_val
        iexact HΦ
    · simp only [hcmp, ↓reduceIte] at hdiff ⊢
      dsimp only [finish]
      c11_cfg
      let a1e : Activation := { a1 with scopes := ⟨3, []⟩ :: a1.scopes }
      have hsub : C11.evalTermBinOp .sub tInt (.ofInt tInt b) (.ofInt tInt a) =
          .ok (.ofInt tInt (b - a)) := Examples.Common.evalTermBinOp_sub_int b a hb ha hdiff
      iapply wp_expr_ro a1e _ _
      iapply wpΔ_binOp_ro a1e .sub tInt _ _ (.ofInt tInt b) (.ofInt tInt a)
        (.ofInt tInt (b - a)) _ _ hsub
        $$ HvarB HvarA [] [] [HΦ]
      · iapply hloadB a1e hfn1 rfl
      · iapply hloadA a1e hfn1 rfl
      · iintro HvarB HvarA
        c11_return
        c11_val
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
  have hlkA : C11.lookupFunByName G.prog "abs_diff" = some (0, absDiffProg_fn_abs_diff) := by rw [hprog]; rfl
  unfold callMain
  c11_cfg
  iapply wp_call2_ro_apply ⟨some 1, [⟨4, []⟩], []⟩ "abs_diff" 0 absDiffProg_fn_abs_diff
    (.val (.ofInt tInt 10)) (.val (.ofInt tInt 27))
    (.ofInt tInt 10) (.ofInt tInt 27) iprop(True) iprop(True) _
    (fun v => iprop(⌜v = .ofInt tInt 17⌝)) hlkA rfl
    (roEval_val _ _ _) (roEval_val _ _ _)
  · itrivial
  · itrivial
  · iintro _ _
    simp only [absDiffProg_fn_abs_diff, List.zip, List.map, List.zipWith]
    iapply abs_diff_spec hprog 10 27 (by decide) (by decide) (by decide)
    have h17 : (if (10 : Int) ≥ 27 then (10 : Int) - 27 else 27 - 10) = 17 := by decide
    simp only [h17]
    itrivial
  · iintro %v %hv
    subst hv
    dsimp only [finish]
    c11_return
    c11_pures
    c11_val
    ipureintro; rfl

end Examples.AbsDiff

#print axioms Examples.AbsDiff.absDiffProg_lower
#print axioms Examples.AbsDiff.absDiffProg_wf
#print axioms Examples.AbsDiff.abs_diff_spec
#print axioms Examples.AbsDiff.abs_diff_adequate
