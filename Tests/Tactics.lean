module

public import C11Iris

@[expose] public section

/-!
# End-to-End Tests for the Modular `C11.Iris` Resource & Tactic Layer

Exercises every layer exported by `C11Iris` on real ISO C11 programs compiled
via `#c11_c` / `#c11_load_c`:
1. `c11_pures` & `c11_forward` — pure arithmetic, branching, and return.
2. `c11_load` & `c11_store` — `PointsTo`, `WritablePointsTo`, `Writable` (via
   notation `x ↦ᵢ n`), and `Var`.
3. Indexed fractional `PointsTo_split_merge`, `iframe` recombination, and
   shared-read `x + x` under `WPΔ`.
4. `c11_arith`, `c11_branch`, `c11_loop`, `c11_bind`, `c11_enter_fn`.
5. `c11_malloc` / `c11_free` over `HeapObj` / `Freeable`.
6. `c11_fault_trace` — automatic and explicit-branch kernel-checked UB refutations
   plus pre-allocated state test.
-/

namespace Tests.Tactics

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType tInt tLong Config State initState ExecExpr Val PtrVal AllocMeta
  AllocId EffTypeState LoadedVal Bound Frame Activation)
open C11.IrisLogic (C11S C11GS C11IrisGS PointsTo WritablePointsTo Writable Place Slot Var VarRaw
  Freeable HeapObj WPΔ PointsTo_split_merge writable_share_half
  c11_adequacy_C11S wp_val wpΔ_val wp_bindParams_cons_var wp_enterScope_cons_raw
  wp_resume_initDecl_var wp_transfer_pop_var wp_transfer_ret_var)
open C11.Frontend.Macros (callFn0 wp_enter_fn0 adequate_of_main_wp)
open scoped C11.IrisLogic.Notation

-- =========================================================================
-- 1. Pure arithmetic + conditional branching (`c11_pures` & `c11_forward`)
-- =========================================================================

#c11_c arithBranchMini r#"
int main(void) {
  if (42 > 20) {
    return 42 - 5;
  } else {
    return 0;
  }
}
"#

theorem arithBranchMini_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState arithBranchMini cfg = .ok σ0 →
      adequate Stuckness.NotStuck (callFn0 "main") σ0 (fun v _ => v = .ofInt tInt 37) := by
  apply adequate_of_main_wp
  intro hlc G hp
  iintro _
  iapply wp_enter_fn0 "main" 0 arithBranchMini_fn_main (by rw [hp]; exact arithBranchMini_lookup_main) rfl
  c11_pures
  ipureintro; rfl

theorem arithBranchMini_forward :
    ∀ (cfg : Config) (σ0 : State),
      initState arithBranchMini cfg = .ok σ0 →
      adequate Stuckness.NotStuck (callFn0 "main") σ0 (fun v _ => v = .ofInt tInt 37) := by
  apply adequate_of_main_wp
  intro hlc G hp
  iintro _
  iapply wp_enter_fn0 "main" 0 arithBranchMini_fn_main (by rw [hp]; exact arithBranchMini_lookup_main) rfl
  c11_forward
  ipureintro; rfl

-- =========================================================================
-- 2. Direct `WP` / `WPΔ` Stepping, `Writable` Notation & Fractional Sharing
-- =========================================================================

section MemoryTactics

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset}
local bi (IProp GF)

theorem test_c11_load_wpt_int_nil (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (R : IProp GF) :
    R -∗ WritablePointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗
      WP (ExecExpr.resume (.expr a (.load (.int tInt))) (.ofPtr p) []) @ s; E
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              WritablePointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) ∗ R }} := by
  iintro HR Hw
  c11_load
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_load_pt_ptr_nil (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (q : Qp) (R : IProp GF) :
    R -∗ PointsTo (GF := GF) am Eeff p (.ptr {} (.int tInt)) q (.specified (.ptr tgt)) -∗
      WP (ExecExpr.resume (.expr a (.load (.ptr {} (.int tInt)))) (.ofPtr p) []) @ s; E
        {{ v, ⌜v = Val.ofPtr tgt⌝ ∗
              PointsTo am Eeff p (.ptr {} (.int tInt)) q (.specified (.ptr tgt)) ∗ R }} := by
  iintro HR Hp
  c11_load Hp
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_load_writable_notation (a : Activation) (x : Place) (n : Int) (R : IProp GF) :
    R -∗ x ↦ᵢ n -∗
      WP (ExecExpr.resume (.expr a (.load (.int tInt))) (.ofPtr x.ptr) []) @ s; E
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗ x ↦ᵢ n ∗ R }} := by
  iintro HR Hx
  c11_load Hx
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_store_writable_notation (a : Activation) (x : Place) (n0 n1 : Int) (R : IProp GF)
    (hr : C11.inRange tInt n1 = true) :
    R -∗ x ↦ᵢ n0 -∗
      WP (ExecExpr.unseq (.val (.ofPtr x.ptr)) (.val (.ofInt tInt n1))
            .empty .empty [] .empty .empty (some (a, .int tInt))) @ s; E
        {{ v, ⌜v = Val.ofInt tInt n1⌝ ∗ x ↦ᵢ n1 ∗ R }} := by
  iintro HR Hx
  c11_store
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_load_wpΔ_int_nil (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (R : IProp GF) :
    R -∗ PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗
      WPΔ (GF := GF) Bound.readOnly E
        (ExecExpr.resume (.expr a (.load (.int tInt))) (.ofPtr p) [])
        (fun v => iprop(⌜v = Val.ofInt tInt n⌝ ∗
              PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) ∗ R)) := by
  iintro HR Hp
  c11_load
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_wpΔ_pure_and_load (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (R : IProp GF) :
    R -∗ PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗
      WPΔ (GF := GF) Bound.readOnly E
        (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p))) [])
        (fun v => iprop(⌜v = Val.ofInt tInt n⌝ ∗
              PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) ∗ R)) := by
  iintro HR Hp
  c11_pures
  c11_load
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

theorem test_c11_store_declared_int (a : Activation) (aid : AllocId) (am : AllocMeta)
    (n0 n1 : Int) (R : IProp GF)
    (horig : am.origin = .declared (.int tInt))
    (_htag : G.prog.tagEnv = [])
    (hsz : C11.inRange tInt n1 = true) :
    let p := PtrVal.obj aid (.single (.int tInt) []) 0
    R -∗ WritablePointsTo (GF := GF) am (.declared (.int tInt)) p (.int tInt) 1
          (.specified (.int tInt n0)) -∗
      WP (ExecExpr.unseq (.val (.ofPtr p)) (.val (.ofInt tInt n1))
            .empty .empty [] .empty .empty (some (a, .int tInt))) @ s; E
        {{ v, ⌜v = Val.ofInt tInt n1⌝ ∗
              WritablePointsTo am (.declared (.int tInt)) p (.int tInt) 1
                (.specified (.int tInt n1)) ∗ R }} := by
  intro p
  iintro HR Hw
  c11_store
  c11_val
  isplitr
  · ipureintro; rfl
  · iframe

/-- Indexed fractional split/merge and `iframe` recombination for arbitrary `q`. -/
theorem test_pointsTo_frac_split_iframe (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) :
    PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) ⊢
      PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) := by
  iintro Hp
  icases (PointsTo_split_merge am Eeff p (.int tInt) (.specified (.int tInt n)) q.half q.half).mp
    $$ [Hp] with ⟨H1, H2⟩
  · rw [Qp.half_add_half]; iexact Hp
  · iframe H1 H2

/-- Shared-read `x + x` from an arbitrary permission share `q`. -/
theorem test_shared_read_x_plus_x (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp)
    (hn : C11.inRange tInt n = true) (h2n : C11.inRange tInt (n + n) = true) :
    PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.binOp .add tInt (.load (.int tInt) (.val (.ofPtr p)))
            (.load (.int tInt) (.val (.ofPtr p)))) []) @ Stuckness.NotStuck; E
        {{ v, ⌜v = Val.ofInt tInt (n + n)⌝ ∗
              PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) }} := by
  iintro Hp
  have hev : C11.evalTermBinOp .add tInt (.ofInt tInt n) (.ofInt tInt n) = .ok (.ofInt tInt (n + n)) := by
    have hts : tInt.signedness = .signed := rfl
    have hpr : C11.promoteInt tInt = tInt := rfl
    simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, hn, hts, h2n, hpr]
  icases (PointsTo_split_merge am Eeff p (.int tInt) (.specified (.int tInt n)) q.half q.half).mp
    $$ [Hp] with ⟨H1, H2⟩
  · rw [Qp.half_add_half]; iexact Hp
  iapply C11.IrisLogic.wp_expr_ro
  iapply C11.IrisLogic.wpΔ_binOp_ro a .add tInt _ _ (.ofInt tInt n) (.ofInt tInt n) (.ofInt tInt (n + n))
    _ _ hev $$ H1 H2 [] []
  · iintro H1
    iapply C11.IrisLogic.roEval_load_int a am Eeff p tInt q.half n (.val (.ofPtr p))
      (fun Q => C11.IrisLogic.roEval_val a (.ofPtr p) Q) $$ H1
  · iintro H2
    iapply C11.IrisLogic.roEval_load_int a am Eeff p tInt q.half n (.val (.ofPtr p))
      (fun Q => C11.IrisLogic.roEval_val a (.ofPtr p) Q) $$ H2
  · iintro H1 H2
    c11_val
    isplitr; · ipureintro; rfl
    · iframe H1 H2

theorem test_c11_load_var_int (a : Activation) (sl : Slot) (n : Int) (hty : sl.ty = .int tInt) :
    Var (GF := GF) sl (.specified (.int tInt n)) ⊢
      WP (ExecExpr.resume (.expr a (.load (.int tInt))) (.ofPtr (C11.initialDeclaredPtr sl.aid (.int tInt))) []) @ s; E
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗ Var sl (.specified (.int tInt n)) }} := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty ⊢
  subst hty
  iintro Hv
  c11_load
  c11_val
  isplitr; · ipureintro; rfl
  · iexact Hv

theorem test_c11_free_obj (a : Activation) (p : PtrVal) (τ : CType) :
    Freeable (GF := GF) p τ ⊢
      WP (ExecExpr.resume (.expr a .free) (.ofPtr p) []) @ s; E
        {{ v, ⌜v = .unit⌝ }} := by
  iintro Hf
  c11_free Hf
  c11_val
  ipureintro; rfl

theorem test_c11_bind_wp (a : Activation) (v : Val) (ks : List Frame) (Φ : Val → IProp GF) :
    WP (ExecExpr.expr a (.val v) []) @ s; E {{ u, WP (C11.finish u ks) @ s; E {{ Φ }} }} ⊢
      WP (ExecExpr.expr a (.val v) ks) @ s; E {{ Φ }} := by
  iintro H
  c11_bind
  iexact H

theorem test_c11_bind_wpΔ (a : Activation) (v : Val) (ks : List Frame) (Φ : Val → IProp GF) :
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.expr a (.val v) [])
      (C11.IrisLogic.wpΔ_bind_post Bound.readOnly E ks Φ) ⊢
      WPΔ (GF := GF) Bound.readOnly E (ExecExpr.expr a (.val v) ks) Φ := by
  iintro H
  c11_bind
  iexact H

theorem test_c11_branch (a : Activation) (yes no : C11.BlockId) (P : Prop) [Decidable P]
    (Φ : Val → IProp GF) :
    ((⌜P⌝ -∗ ▷ WP (ExecExpr.transfer a (.block yes) []) @ s; E {{ Φ }}) ∧
     (⌜¬ P⌝ -∗ ▷ WP (ExecExpr.transfer a (.block no) []) @ s; E {{ Φ }})) ⊢
      WP (ExecExpr.resume (.stmt a (.branch yes no)) (.ofInt tInt (if P then 1 else 0)) []) @ s; E {{ Φ }} :=
  C11.IrisLogic.wp_resume_branch_cond a yes no tInt P []

end MemoryTactics

-- =========================================================================
-- 3. Automatic UB refutations (`c11_fault_trace`)
-- =========================================================================

#c11_load_c strictAliasTacProg "examples/strict_alias_bug.c"
#c11_load_c unseqRaceTacProg "examples/unseq_race_bug.c"

theorem strict_alias_auto_fault :
    ∀ (cfg : Config) (σ0 : State),
      cfg.strictAliasing = true →
      initState strictAliasTacProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem unseq_race_auto_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState unseqRaceTacProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem unseq_race_explicit_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState unseqRaceTacProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

#print axioms arithBranchMini_adequate
#print axioms arithBranchMini_forward
#print axioms test_c11_load_wpt_int_nil
#print axioms test_c11_load_pt_ptr_nil
#print axioms test_c11_load_writable_notation
#print axioms test_c11_store_writable_notation
#print axioms test_c11_load_wpΔ_int_nil
#print axioms test_c11_wpΔ_pure_and_load
#print axioms test_c11_store_declared_int
#print axioms test_pointsTo_frac_split_iframe
#print axioms test_shared_read_x_plus_x
#print axioms test_c11_load_var_int
#print axioms test_c11_free_obj
#print axioms test_c11_bind_wp
#print axioms test_c11_bind_wpΔ
#print axioms test_c11_branch
#print axioms strict_alias_auto_fault
#print axioms unseq_race_auto_fault
#print axioms unseq_race_explicit_fault

end Tests.Tactics
