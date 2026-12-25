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
  AllocId EffTypeState LoadedVal Bound Frame Activation encodeInt sizeof)
open C11.IrisLogic (C11S C11GS C11IrisGS PointsTo WritablePointsTo Writable Place Slot Var VarRaw
  Slice ArraySlice Freeable HeapObj WPΔ PointsTo_split_merge writable_share_half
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

-- =========================================================================
-- 4. Next-gen tactics (`c11_enter_fn`, `c11_init`, `c11_eval`, `c11_store`
--    on `Var`, `c11_open_var`/`c11_close_var`, `c11_call`)
-- =========================================================================

#c11_c localMutMini r#"
int bump(int x) {
  int t = x + 1;
  t = t * 2;
  return t;
}

int zero(void) {
  return 0;
}

int main(void) {
  int z = zero();
  int y = bump(z + 4);
  return y;
}
"#

theorem localMutMini_zero_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = localMutMini) :
    ∀ (Φ : Val → IProp GF),
      Φ (.ofInt tInt 0) ⊢
        WP localMutMini_entry_zero @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ; iintro HΦ
  dsimp only [localMutMini_entry_zero]
  c11_enter_fn
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem localMutMini_bump_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = localMutMini) (x : Int)
    (hx : C11.inRange tInt x = true)
    (hx1 : C11.inRange tInt (x + 1) = true)
    (hx2 : C11.inRange tInt ((x + 1) * 2) = true) :
    ∀ (Φ : Val → IProp GF),
      Φ (.ofInt tInt ((x + 1) * 2)) ⊢
        WP (localMutMini_entry_bump (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ; iintro HΦ
  dsimp only [localMutMini_entry_bump]
  c11_enter_fn [HvarX] [HrawT]
  c11_eval; c11_init as HvarT
  c11_cfg; c11_store; c11_norm
  c11_cfg; c11_eval
  c11_return; c11_val
  iexact HΦ

theorem localMutMini_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState localMutMini cfg = .ok σ0 →
      adequate Stuckness.NotStuck (callFn0 "main") σ0 (fun v _ => v = .ofInt tInt 10) := by
  apply adequate_of_main_wp
  intro hlc G hp
  iintro _
  iapply wp_enter_fn0 "main" 2 localMutMini_fn_main (by rw [hp]; exact localMutMini_lookup_main) rfl
  dsimp only [localMutMini_fn_main]
  c11_enter_fn [] [HrawZ, HrawY]
  c11_call (localMutMini_zero_spec hp)
  c11_init as HvarZ
  c11_cfg
  c11_call (localMutMini_bump_spec hp (0 + 4) (by decide) (by decide) (by decide))
  c11_init as HvarY
  c11_cfg; c11_eval
  c11_return; c11_step; c11_val
  ipureintro; rfl

theorem test_c11_open_close_var {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (sl : Slot) (v : LoadedVal) (hro : sl.ro = false) :
    Var (GF := GF) sl v ⊢ Var (GF := GF) sl v := by
  cases sl with
  | mk did aid ty ro =>
    dsimp only at hro
    subst hro
    iintro Hv
    c11_open_var Hv as [Hl, Hw]
    c11_close_var Hl Hw as Hv'
    iexact Hv'

theorem test_c11_eval_shared_read {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {E : CoPset} (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp)
    (hn : C11.inRange tInt n = true) (h2n : C11.inRange tInt (n + n) = true) :
    PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.binOp .add tInt (.load (.int tInt) (.val (.ofPtr p)))
            (.load (.int tInt) (.val (.ofPtr p)))) []) @ Stuckness.NotStuck; E
        {{ v, ⌜v = Val.ofInt tInt (n + n)⌝ ∗
              PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) }} := by
  iintro Hp
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  · iexact Hp

-- =========================================================================
-- 5. Struct/Array Addressing, Fractional Borrowing, Unsigned `%`, `ptrCmp`,
--    `convPtr`, and Array Loop Tactics
-- =========================================================================

#c11_c structArrayTacProg r#"
#include <stddef.h>

struct Pair {
  int x;
  int y;
};

int read_sum_pair(struct Pair *p) {
  if (!p) return -1;
  return p->x + p->y;
}

void bump_pair_x(struct Pair *p) {
  p->x = p->x + 1;
}

size_t ring_idx(size_t head, size_t count) {
  return (head + count) % 8;
}

int ptr_ne_null(struct Pair *p) {
  return p != NULL;
}

int sum_arr_at(int a[4], int k) {
  return a[k];
}
"#

private theorem inRange_tULong_nat (n : Nat) (h : n ≤ 18446744073709551615) :
    C11.inRange C11.tULong (Int.ofNat n) = true := by
  unfold C11.inRange C11.intMin C11.intMax C11.intWidthBits C11.tULong
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  exact ⟨Int.natCast_nonneg n, by change (n : Int) ≤ 18446744073709551615; omega⟩

theorem test_c11_eval_unsigned_mod_conv {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (head count : Nat)
    (hh : head < 8) (hc : count ≤ 8) :
    ∀ (Φ : Val → IProp GF),
      Φ (.ofInt C11.tULong ((Int.ofNat head + Int.ofNat count) % 8)) ⊢
        WP (structArrayTacProg_entry_ring_idx (.ofInt C11.tULong (Int.ofNat head)) (.ofInt C11.tULong (Int.ofNat count)))
          @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ; iintro HΦ
  have h1 : C11.inRange C11.tULong (Int.ofNat head) = true := inRange_tULong_nat head (by omega)
  have h2 : C11.inRange C11.tULong (Int.ofNat count) = true := inRange_tULong_nat count (by omega)
  have h12 : C11.inRange C11.tULong (Int.ofNat head + Int.ofNat count) = true :=
    inRange_tULong_nat (head + count) (by omega)
  dsimp only [structArrayTacProg_entry_ring_idx]
  c11_enter_fn [HvarH, HvarC] []
  c11_eval
  c11_return
  c11_val
  iexact HΦ

theorem test_c11_eval_struct_shared_and_not {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (aidH : AllocId) (amH : AllocMeta) (hsz : amH.size = 8)
    (x y : Int) (hx : C11.inRange tInt x = true) (hy : C11.inRange tInt y = true)
    (hxy : C11.inRange tInt (x + y) = true) (Φ : Val → IProp GF) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) -∗
    Slice (GF := GF) aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt y) -∗
    (Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) -∗
     Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt y) -∗
     Φ (.ofInt tInt (x + y))) -∗
    WP (structArrayTacProg_entry_read_sum_pair (.ofPtr pH)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro pH; iintro HsX HsY HΦ
  dsimp only [structArrayTacProg_entry_read_sum_pair]
  c11_enter_fn [HvarP] []
  c11_eval
  iapply C11.IrisLogic.wp_resume_branch_false _ _ _ (.ofInt tInt 0) _ (fun _ => rfl)
  iintro !>
  c11_cfg
  c11_eval
  c11_return
  c11_val
  iapply HΦ $$ HsX HsY

theorem test_c11_eval_struct_shared_read_slices {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidH : AllocId) (amH : AllocMeta) (hsz : amH.size = 8)
    (x y : Int) (hx : C11.inRange tInt x = true) (hy : C11.inRange tInt y = true)
    (hxy : C11.inRange tInt (x + y) = true) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ∗
    Slice (GF := GF) aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt y) ⊢
      WP (ExecExpr.expr a (.binOp .add tInt
            (.load (.int tInt) (.memberShift (.val (.ofPtr pH)) "Pair" "x"))
            (.load (.int tInt) (.memberShift (.val (.ofPtr pH)) "Pair" "y"))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (x + y)⌝ ∗
              Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ∗
              Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt y) }} := by
  intro pH; iintro ⟨HsX, HsY⟩
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iframe HsX HsY

theorem test_c11_store_struct_self_inc {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidH : AllocId) (amH : AllocMeta) (hsz : amH.size = 8)
    (hro : amH.readOnly = false) (horig : amH.origin = .heap (some (.struct "Pair")))
    (x : Int) (hx : C11.inRange tInt x = true) (hx1 : C11.inRange tInt (x + 1) = true) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ⊢
      WP (ExecExpr.expr a (.store (.int tInt)
            (.memberShift (.val (.ofPtr pH)) "Pair" "x")
            (.binOp .add tInt (.load (.int tInt) (.memberShift (.val (.ofPtr pH)) "Pair" "x")) (.val (.ofInt tInt 1)))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (x + 1)⌝ ∗
              Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt (x + 1)) }} := by
  intro pH; iintro HsX
  c11_store HsX
  c11_val
  isplitr; · ipureintro; rfl
  iexact HsX

theorem test_c11_eval_ptrCmp_and_logNot_live {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidH : AllocId) (amH : AllocMeta) (_hsz : amH.size = 8) (x : Int) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ⊢
      WP (ExecExpr.expr a (.ptrCmp .ne (.val (.ofPtr pH)) (.val (.ofPtr .null))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 1⌝ ∗
              Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) }} := by
  intro pH; iintro HsX
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iexact HsX

theorem test_c11_eval_logNot_live {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidH : AllocId) (amH : AllocMeta) (_hsz : amH.size = 8) (x : Int) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ⊢
      WP (ExecExpr.expr a (.unOp .logNot tInt (.val (.ofPtr pH))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 0⌝ ∗
              Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) }} := by
  intro pH; iintro HsX
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iexact HsX

theorem test_c11_eval_convPtr_void_live {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidH : AllocId) (amH : AllocMeta) (_hsz : amH.size = 8) (x : Int) :
    let pH : PtrVal := .obj aidH (.single (.struct "Pair") []) 0
    Slice (GF := GF) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) ⊢
      WP (ExecExpr.expr a (.convPtr .void (.val (.ofPtr pH))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr pH⌝ ∗
              Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt x) }} := by
  intro pH; iintro HsX
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iexact HsX

theorem test_c11_eval_arraySlice_symbolic {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = structArrayTacProg) (a : Activation)
    (aidA : AllocId) (amA : AllocMeta) (hsz : amA.size = 16)
    (arr : Nat → Int) (k : Nat) (hk : k < 4)
    (hir : C11.inRange tInt (arr k) = true) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let pArr : PtrVal := .obj aidA (.single arr4 []) 0
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.arrayShift (.arrayDecay (.val (.ofPtr pArr))) (.val (.ofInt tInt (Int.ofNat k))))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (arr k)⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr }} := by
  intro arr4 pArr; iintro Harr
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_c11_array_acc_close {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (aidA : AllocId) (amA : AllocMeta) (Eeff : EffTypeState)
    (arr : Nat → Int) (k : Nat) (hk : k < 4) :
    ArraySlice (GF := GF) aidA amA Eeff 0 4 1 (encodeInt tInt) 4 arr ⊢
      ArraySlice aidA amA Eeff 0 4 1 (encodeInt tInt) 4 arr := by
  iintro Harr
  c11_array_acc_same Harr at k as [Hsk Hclose]
  c11_array_close Hclose with Hsk

-- =========================================================================
-- 6. Generality & Negative Tests
-- =========================================================================

#c11_c genTacProg r#"
#include <stddef.h>
#include <stdlib.h>
#include <stdbool.h>

int g_val = 7;

struct GBox {
  int x;
  int y;
};

union UVal {
  int i;
  unsigned u;
};

int neg_sym(int x) {
  return -x;
}

unsigned neg_u(unsigned x) {
  return -x;
}

unsigned bit_not_u(unsigned x) {
  return ~x;
}

int log_not_i(int x) {
  return !x;
}

_Bool to_bool_i(int x) {
  return (_Bool)x;
}

int bool_init(void) {
  _Bool b = 1;
  return b;
}

int (*const p_arr_const)[3] = 0;

int read_const_ptr_to_array(void) {
  int (*const q)[3] = 0;
  return q == 0;
}

int log_not_u(unsigned x) {
  return !x;
}

int shr_signed(int x) {
  return x >> 1;
}

int bit_and_const(void) {
  return 6 & 3;
}

int bit_and_sym(int x, int y) {
  return x & y;
}

int addr_of_field(struct GBox *p) {
  int *q = &p->x;
  return *q;
}

int deref_twice(int *p) {
  return *p + *p;
}

void inc_deref(int *p) {
  *p = *p + 1;
}

int const_local(void) {
  const int x = 3;
  return x;
}

int var_raw_first_store(void) {
  int x;
  x = 3;
  return x;
}

int read_global(void) {
  return g_val;
}

int read_union_i(union UVal *u) {
  return u->i;
}

int add4(int a, int b, int c, int d) {
  return a + b + c + d;
}

int call_add4(void) {
  return add4(1, 2, 3, 4);
}

int malloc_establish(void) {
  int *p = malloc(sizeof *p);
  if (p) {
    *p = 7;
    int v = *p;
    free(p);
    return v;
  }
  return 0;
}

int ptr_rel_lt(int a[4]) {
  return a < a + 1;
}

ptrdiff_t ptr_diff_one(int a[4]) {
  return (a + 1) - a;
}

int count_to_n(int n) {
  int i = 0;
  while (i < n) {
    i = i + 1;
  }
  return i;
}
"#

-- 6a. Symbolic negation with explicit range obligation (no dangling mvars)
theorem test_neg_sym {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int)
    (hx : C11.inRange tInt x = true)
    (hnx : C11.inRange tInt (-x) = true) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt (-x)) ⊢
      WP (genTacProg_entry_neg_sym (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_neg_sym]
  c11_enter_fn [HvarX] []
  c11_eval
  c11_return
  c11_val
  iexact HΦ

-- 6b. Unsolved pure obligation preserved while continuation stays focused (`*p = *p + 1`)
theorem test_store_unsolved_pure_obligation {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (x : Place) (n : Int) (hn : C11.inRange tInt n = true)
    (hn1_wrap : Unit → C11.inRange tInt (n + 1) = true) :
    Writable (GF := GF) x (.int tInt) (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr x.ptr))
            (.binOp .add tInt (.load (.int tInt) (.val (.ofPtr x.ptr))) (.val (.ofInt tInt 1)))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (n + 1)⌝ ∗
              Writable x (.int tInt) (.specified (.int tInt (n + 1))) }} := by
  iintro Hw
  c11_store Hw
  · -- Goal 1 is the continuation (store completed)
    c11_val
    isplitr; · ipureintro; rfl
    iexact Hw
  · -- Goal 2 is the preserved pure arithmetic obligation
    exact hn1_wrap ()
  · exact hn1_wrap ()

-- 6c. Unsolved pure obligation preserved on `c11_call` (`bump(x + 1)`)
theorem test_call_unsolved_pure_obligation {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = localMutMini) (a : Activation) (x : Int)
    (hx : C11.inRange tInt x = true)
    (_hfn : a.fn.bind (C11.lookupFunById G.prog) = some localMutMini_fn_main)
    (hspec : ∀ y, C11.inRange tInt y = true → ∀ (Ψ : Val → IProp GF),
      Ψ (.ofInt tInt y) ⊢ WP (localMutMini_entry_bump (.ofInt tInt y)) @ Stuckness.NotStuck; ⊤ {{ Ψ }})
    (hx1_wrap : Unit → C11.inRange tInt (x + 1) = true) :
    (emp : IProp GF) ⊢
      WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr "bump")))
            [.binOp .add tInt (.val (.ofInt tInt x)) (.val (.ofInt tInt 1))] none) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (x + 1)⌝ }} := by
  iintro _
  c11_call (hspec (x + 1) (hx1_wrap ()))
  · c11_val; ipureintro; rfl
  · exact hx1_wrap ()

-- 6d. Symbolic stuckness `s` and `MaybeStuck` preserved across `c11_eval`, `c11_store`, `c11_call`
theorem test_stuckness_sym_eval_store_call {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {s : Stuckness} (_hp : G.prog = localMutMini) (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (_hn : C11.inRange tInt n = true)
    (_hfn : a.fn.bind (C11.lookupFunById G.prog) = some localMutMini_fn_main)
    (_hzero : ∀ (Ψ : Val → IProp GF), Ψ (.ofInt tInt 0) ⊢ WP localMutMini_entry_zero @ s; ⊤ {{ Ψ }}) :
    WritablePointsTo (GF := GF) am Eeff p (.int tInt) 1 (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.binOp .add tInt (.val (.ofInt tInt 1)) (.val (.ofInt tInt 2))) []) @ s; ⊤
        {{ v, ⌜v = Val.ofInt tInt 3⌝ ∗
              WritablePointsTo am Eeff p (.int tInt) 1 (.specified (.int tInt n)) }} := by
  iintro Hw
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iexact Hw

theorem test_stuckness_maybe_store {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (x : Place) (n : Int) :
    Writable (GF := GF) x (.int tInt) (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr x.ptr)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.MaybeStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 5⌝ ∗
              Writable x (.int tInt) (.specified (.int tInt 5)) }} := by
  iintro Hw
  c11_store Hw
  c11_val
  isplitr; · ipureintro; rfl
  iexact Hw

theorem test_stuckness_sym_call {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {s : Stuckness} (hp : G.prog = localMutMini) (a : Activation)
    (hzero : ∀ (Ψ : Val → IProp GF), Ψ (.ofInt tInt 0) ⊢ WP localMutMini_entry_zero @ s; ⊤ {{ Ψ }}) :
    (emp : IProp GF) ⊢
      WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr "zero"))) [] none) []) @ s; ⊤
        {{ v, ⌜v = Val.ofInt tInt 0⌝ }} := by
  iintro _
  c11_call hzero
  c11_val
  ipureintro; rfl

-- 6e. Bitwise `&` (constant and symbolic with local hyp) and `&p->x` with local layout hyp
theorem test_bit_and_const {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 2) ⊢ WP genTacProg_entry_bit_and_const @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_bit_and_const]
  c11_enter_fn
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_bit_and_sym {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x y r : Int)
    (hx : C11.inRange tInt x = true) (hy : C11.inRange tInt y = true)
    (hev : C11.evalTermBinOp .bitAnd tInt (.ofInt tInt x) (.ofInt tInt y) = .ok (.ofInt tInt r))
    (Φ : Val → IProp GF) :
    Φ (.ofInt tInt r) ⊢
      WP (genTacProg_entry_bit_and_sym (.ofInt tInt x) (.ofInt tInt y)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_bit_and_sym]
  c11_enter_fn [HvarX, HvarY] []
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_memberShift_local_hyp {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (aidH : AllocId) (amH : AllocMeta)
    (x : Int) (_hx : C11.inRange tInt x = true)
    (pH pX : PtrVal)
    (hpH : pH = .obj aidH (.single (.struct "GBox") []) 0)
    (hms : ∀ m, C11.requireLive m aidH = .ok amH →
      C11.memberShift G.prog.tagEnv m pH "GBox" "x" = .ok pX) :
    PointsTo (GF := GF) amH (.declared (.struct "GBox")) pH (.struct "GBox") 1 (.unspecified (.struct "GBox")) -∗
    PointsTo (GF := GF) amH (.declared (.struct "GBox")) pX (.int tInt) 1 (.specified (.int tInt x)) -∗
    WP (ExecExpr.expr a (.load (.int tInt) (.memberShift (.val (.ofPtr pH)) "GBox" "x")) [])
        @ Stuckness.NotStuck; ⊤
      {{ v, ⌜v = Val.ofInt tInt x⌝ ∗
            PointsTo amH (.declared (.struct "GBox")) pH (.struct "GBox") 1 (.unspecified (.struct "GBox")) ∗
            PointsTo amH (.declared (.struct "GBox")) pX (.int tInt) 1 (.specified (.int tInt x)) }} := by
  iintro HpH HpX
  subst hpH
  c11_eval
  c11_val
  isplitr; · ipureintro; rfl
  iframe HpH HpX

-- 6f. `return *p + *p;` via `c11_forward` and `c11_unseq`
theorem test_deref_twice_forward {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (n : Int)
    (hn : C11.inRange tInt n = true) (h2n : C11.inRange tInt (n + n) = true) :
    PointsTo (GF := GF) am Eeff p (.int tInt) 1 (.specified (.int tInt n)) ⊢
      WP (genTacProg_entry_deref_twice (.ofPtr p)) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (n + n)⌝ ∗
              PointsTo am Eeff p (.int tInt) 1 (.specified (.int tInt n)) }} := by
  iintro Hp
  dsimp only [genTacProg_entry_deref_twice]
  c11_enter_fn [HvarP] []
  c11_forward
  c11_return
  c11_val
  isplitr; · ipureintro; rfl
  iexact Hp

-- 6g. `const int x = 3; return x;` and `int x; x = 3; return x;` (`VarRaw` first store)
theorem test_const_local {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 3) ⊢ WP genTacProg_entry_const_local @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_const_local]
  c11_enter_fn [] [HrawX]
  c11_eval; c11_init as HvarX
  c11_cfg; c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_var_raw_first_store {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 3) ⊢ WP genTacProg_entry_var_raw_first_store @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_var_raw_first_store]
  c11_enter_fn [] [HrawX]
  c11_store HrawX
  c11_cfg; c11_eval; c11_return; c11_val
  iexact HΦ

-- 6h. Unsigned `-x`, `~x`, `!x`, and `_Bool` conversion
theorem test_unsigned_neg {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange C11.tUInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt C11.tUInt (C11.wrapUnsigned (C11.intWidthBits C11.tUInt) (-x))) ⊢
      WP (genTacProg_entry_neg_u (.ofInt C11.tUInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_neg_u]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_bit_not_u {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange C11.tUInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt C11.tUInt (C11.convInt C11.tUInt
        (BitVec.not (BitVec.ofNat (C11.intWidthBits C11.tUInt)
          (C11.wrapUnsigned (C11.intWidthBits C11.tUInt) x).toNat)).toNat)) ⊢
      WP (genTacProg_entry_bit_not_u (.ofInt C11.tUInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_bit_not_u]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_log_not_i {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange tInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt tInt (if x == 0 then 1 else 0)) ⊢
      WP (genTacProg_entry_log_not_i (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_log_not_i]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_to_bool_i {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange tInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt C11.tBool (if (x == 0) = true then 0 else 1)) ⊢
      WP (genTacProg_entry_to_bool_i (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_to_bool_i]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  iexact HΦ

-- 6i. 4-argument direct call `add4(1, 2, 3, 4)`
theorem test_call4_direct {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 10) ⊢ WP genTacProg_entry_call_add4 @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have hadd4 : ∀ (a b c d : Int) (_ha : C11.inRange tInt a = true) (_hb : C11.inRange tInt b = true)
      (_hc : C11.inRange tInt c = true) (_hd : C11.inRange tInt d = true)
      (_hab : C11.inRange tInt (a + b) = true) (_habc : C11.inRange tInt (a + b + c) = true)
      (_habcd : C11.inRange tInt (a + b + c + d) = true) (Ψ : Val → IProp GF),
      Ψ (.ofInt tInt (a + b + c + d)) ⊢
        WP (genTacProg_entry_add4 (.ofInt tInt a) (.ofInt tInt b) (.ofInt tInt c) (.ofInt tInt d))
          @ Stuckness.NotStuck; ⊤ {{ Ψ }} := by
    intro a b c d ha hb hc hd hab habc habcd Ψ; iintro HΨ
    dsimp only [genTacProg_entry_add4]
    c11_enter_fn [Hva, Hvb, Hvc, Hvd] []
    c11_eval; c11_return; c11_val
    iexact HΨ
  iintro HΦ
  dsimp only [genTacProg_entry_call_add4]
  c11_enter_fn
  c11_call (hadd4 1 2 3 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
  c11_return; c11_val
  have h10 : (1 + 2 + 3 + 4 : Int) = 10 := by decide
  rw [h10]
  iexact HΦ

-- 6j. Global variable load, union field access, fractional Slice pointer load
theorem test_read_global {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (am : AllocMeta) (n : Int) (_hn : C11.inRange tInt n = true) :
    let pG := C11.initialDeclaredPtr (.global "g_val") (.int tInt)
    PointsTo (GF := GF) am (.declared (.int tInt)) pG (.int tInt) 1 (.specified (.int tInt n)) ⊢
      WP genTacProg_entry_read_global @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              PointsTo am (.declared (.int tInt)) pG (.int tInt) 1 (.specified (.int tInt n)) }} := by
  intro pG; iintro Hg
  dsimp only [genTacProg_entry_read_global]
  c11_enter_fn
  c11_eval; c11_return; c11_val
  isplitr; · ipureintro; rfl
  iexact Hg

theorem test_union_field_load {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (aidU : AllocId) (amU : AllocMeta) (hsz : amU.size = 4)
    (n : Int) (hn : C11.inRange tInt n = true) :
    let pU : PtrVal := .obj aidU (.single (.union "UVal") []) 0
    Slice (GF := GF) aidU 0 1 amU (.declared (.union "UVal")) (encodeInt tInt n) ⊢
      WP (genTacProg_entry_read_union_i (.ofPtr pU)) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              Slice aidU 0 1 amU (.declared (.union "UVal")) (encodeInt tInt n) }} := by
  intro pU; iintro Hu
  dsimp only [genTacProg_entry_read_union_i]
  c11_enter_fn [HvarU] []
  c11_eval; c11_return; c11_val
  isplitr; · ipureintro; rfl
  iexact Hu

theorem test_slice_ptr_load_frac {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aidH : AllocId) (amH : AllocMeta)
    (hsz : amH.size = 8) (tgt : PtrVal) (q : Qp) :
    let pTy : CType := .ptr {} (.int tInt)
    let pH : PtrVal := .obj aidH (.single pTy []) 0
    Slice (GF := GF) aidH 0 q amH (.declared pTy) (C11.encodePtr tgt) ⊢
      WP (ExecExpr.expr a (.load pTy (.val (.ofPtr pH))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr tgt⌝ ∗
              Slice aidH 0 q amH (.declared pTy) (C11.encodePtr tgt) }} := by
  intro pTy pH; iintro Hs
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hs

-- 6k. `convPtr .void` on array pointer, `ptrCmp <` and `ptrDiff`
theorem test_convPtr_array_void {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aidA : AllocId) (amA : AllocMeta)
    (arr : Nat → Int) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let pElem : PtrVal := .obj aidA (.array arr4 []) 0
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr ⊢
      WP (ExecExpr.expr a (.convPtr .void (.val (.ofPtr pElem))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr pElem⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr }} := by
  intro arr4 pElem; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_ptr_rel_lt_and_diff {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aidA : AllocId) (amA : AllocMeta)
    (arr : Nat → Int) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let p0 : PtrVal := .obj aidA (.array arr4 []) 0
    let p1 : PtrVal := .obj aidA (.array arr4 []) 1
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr ⊢
      WP (ExecExpr.expr a (.ptrCmp .lt (.val (.ofPtr p0)) (.val (.ofPtr p1))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 1⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr }} := by
  intro arr4 p0 p1; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_ptr_diff_one {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aidA : AllocId) (amA : AllocMeta)
    (arr : Nat → Int) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let p0 : PtrVal := .obj aidA (.array arr4 []) 0
    let p1 : PtrVal := .obj aidA (.array arr4 []) 1
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr ⊢
      WP (ExecExpr.expr a (.ptrDiff (.val (.ofPtr p1)) (.val (.ofPtr p0))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt C11.tPtrdiff 1⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr }} := by
  intro arr4 p0 p1; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

-- 6l. Hypothesis-order independence with two fractional shares
theorem test_frac_order_indep {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (am : AllocMeta) (Eeff : EffTypeState) (p1 p2 : PtrVal) (n1 n2 : Int)
    (q1 q2 : Qp) (h1 : C11.inRange tInt n1 = true) (h2 : C11.inRange tInt n2 = true)
    (h12 : C11.inRange tInt (n1 + n2) = true) :
    PointsTo (GF := GF) am Eeff p2 (.int tInt) q2 (.specified (.int tInt n2)) ∗
    PointsTo (GF := GF) am Eeff p1 (.int tInt) q1 (.specified (.int tInt n1)) ⊢
      WP (ExecExpr.expr a (.binOp .add tInt (.load (.int tInt) (.val (.ofPtr p1)))
            (.load (.int tInt) (.val (.ofPtr p2)))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (n1 + n2)⌝ ∗
              PointsTo am Eeff p2 (.int tInt) q2 (.specified (.int tInt n2)) ∗
              PointsTo am Eeff p1 (.int tInt) q1 (.specified (.int tInt n1)) }} := by
  iintro ⟨Hp2, Hp1⟩
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iframe Hp2 Hp1

-- 6m. Negative `fail_if_success` tests (fractional write & concrete `const` vs mutable local mutation)
theorem test_neg_guards {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (n : Int)
    (_hp : G.prog = genTacProg) :
    let constSlot : Slot := ⟨1, .stack 1, .int tInt, true⟩
    let mutSlot : Slot := ⟨1, .stack 1, .int tInt, false⟩
    ((WritablePointsTo (GF := GF) am Eeff p (.int tInt) (Qp.half 1) (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤ {{ _v, True }}) →
     (WritablePointsTo (GF := GF) am Eeff p (.int tInt) (Qp.half 1) (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤ {{ _v, True }})) ∧
    ((Var (GF := GF) constSlot (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr (C11.initialDeclaredPtr constSlot.aid (.int tInt)))) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤ {{ _v, True }}) →
     (Var (GF := GF) constSlot (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr (C11.initialDeclaredPtr constSlot.aid (.int tInt)))) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤ {{ _v, True }})) ∧
    (Var (GF := GF) mutSlot (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr (C11.initialDeclaredPtr mutSlot.aid (.int tInt)))) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤ {{ _v, True }}) := by
  intro constSlot mutSlot
  refine ⟨?_, ?_, ?_⟩
  · intro hwp
    iintro Hw
    fail_if_success c11_store Hw
    iapply hwp $$ Hw
  · intro hwp
    iintro Hc
    fail_if_success c11_store Hc
    iapply hwp $$ Hc
  · iintro Hm
    c11_store Hm
    c11_val
    itrivial

-- 6n. `c11_store` establishes a `.planned` `malloc` `Slice`, and `c11_loop` with non-empty `ks`
theorem test_malloc_establish {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hro : am.readOnly = false) (hsz : am.size = 4) (hal : am.align = 4) :
    let p : PtrVal := .obj aid (.raw 4) 0
    Slice (GF := GF) aid 0 1 am (.planned (.int tInt)) (List.replicate 4 .unspec) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 7))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 7⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) (encodeInt tInt 7) }} := by
  intro p; iintro Hs
  c11_store Hs
  c11_val
  isplitr; · ipureintro; rfl
  iexact Hs

theorem test_loop_nonempty_ks {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (ks : List Frame) (pc : C11.BlockId) (a : Activation) (I : IProp GF) (Φ : Val → IProp GF)
    (hstep :
      ▷ (I -∗ WP (ExecExpr.stmt a pc ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      I -∗ WP (ExecExpr.stmt a pc ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) :
    I ⊢ WP (ExecExpr.stmt a pc ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  c11_loop I
  exact hstep

-- 6o. Edge-Case & Generalization Tests
theorem test_untyped_slice_establish {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hro : am.readOnly = false) (hsz : am.size = 4) (hal : am.align = 4) :
    let p : PtrVal := .obj aid (.raw 4) 0
    Slice (GF := GF) aid 0 1 am .untyped (List.replicate 4 .unspec) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 9))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 9⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) (encodeInt tInt 9) }} := by
  intro p; iintro Hs
  c11_store Hs
  c11_val
  isplitr; · ipureintro; rfl
  iexact Hs

theorem test_slice_load_unsolved_inrange {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (_hal : am.align = 4) (n : Int)
    (hn_wrap : Unit → C11.inRange tInt n = true) :
    let p : PtrVal := .obj aid (.raw 4) 0
    Slice (GF := GF) aid 0 1 am (.established (.int tInt)) (encodeInt tInt n) ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) (encodeInt tInt n) }} := by
  intro p; iintro Hs
  c11_eval
  · c11_val
    isplitr; · ipureintro; rfl
    iexact Hs
  · exact hn_wrap ()

theorem test_slice_null_zeros_frac_load {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 8) (q : Qp) :
    let pTy : CType := .ptr {} (.int tInt)
    let p : PtrVal := .obj aid (.single pTy []) 0
    Slice (GF := GF) aid 0 q am (.declared pTy) (List.replicate 8 (.byte 0)) ⊢
      WP (ExecExpr.expr a (.load pTy (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr .null⌝ ∗
              Slice aid 0 q am (.declared pTy) (List.replicate 8 (.byte 0)) }} := by
  intro pTy p; iintro Hs
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hs

theorem test_ptrCmp_null_eq_loaded_null {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (_hp : G.prog = genTacProg) (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (q : Qp) :
    let pTy : CType := .ptr {} (.int tInt)
    PointsTo (GF := GF) am Eeff p pTy q (.specified (.ptr .null)) ⊢
      WP (ExecExpr.expr a (.ptrCmp .eq (.val (.ofPtr .null)) (.load pTy (.val (.ofPtr p)))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 1⌝ ∗
              PointsTo am Eeff p pTy q (.specified (.ptr .null)) }} := by
  intro pTy; iintro Hp
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hp

theorem test_ptrCmp_same_array_ne {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aidA : AllocId) (amA : AllocMeta)
    (arr : Nat → Int) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let p0 : PtrVal := .obj aidA (.array arr4 []) 0
    let p1 : PtrVal := .obj aidA (.array arr4 []) 1
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr ⊢
      WP (ExecExpr.expr a (.ptrCmp .ne (.val (.ofPtr p0)) (.val (.ofPtr p1))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 1⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arr }} := by
  intro arr4 p0 p1; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_convPtr_scalar_void {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (aid : AllocId) (am : AllocMeta)
    (n : Int) :
    let p : PtrVal := .obj aid (.single (.int tInt) []) 0
    PointsTo (GF := GF) am (.declared (.int tInt)) p (.int tInt) 1 (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.convPtr .void (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr p⌝ ∗
              PointsTo am (.declared (.int tInt)) p (.int tInt) 1 (.specified (.int tInt n)) }} := by
  intro p; iintro Hp
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hp

theorem test_log_not_u {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange C11.tUInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt tInt (if (x == 0) = true then 1 else 0)) ⊢
      WP (genTacProg_entry_log_not_u (.ofInt C11.tUInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_log_not_u]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_shr_signed {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange tInt x = true)
    (Φ : Val → IProp GF) :
    Φ (.ofInt tInt (if x < 0 then Int.fdiv x 2 else Int.tdiv x 2)) ⊢
      WP (genTacProg_entry_shr_signed (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_shr_signed]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  simp only [show (2 : Int) ^ Int.toNat 1 = 2 by decide]
  iexact HΦ

theorem test_wpΔ_globalAddr_step {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (a : Activation) (Φ : Val → IProp GF) :
    Φ (.ofPtr (C11.initialDeclaredPtr (.global "g_val") (.int tInt))) ⊢
      WPΔ (GF := GF) Bound.readOnly ⊤
        (ExecExpr.expr a (.globalAddr "g_val" (.int tInt)) []) Φ := by
  iintro HΦ
  c11_step
  c11_val
  iexact HΦ

theorem test_forward_var_raw_first_store {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 3) ⊢ WP genTacProg_entry_var_raw_first_store @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_var_raw_first_store]
  c11_enter_fn [] [HrawX]
  c11_forward
  c11_return; c11_val
  iexact HΦ

theorem test_bool_init {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 1) ⊢ WP genTacProg_entry_bool_init @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_bool_init]
  c11_enter_fn [] [HrawB]
  c11_eval; c11_init as HvarB
  c11_cfg; c11_eval; c11_return; c11_val
  have h1 : (if ((1 : Int) == 0) = true then (0 : Int) else 1) = 1 := by decide
  rw [h1]
  iexact HΦ

-- 6p. Additional Evaluation & Layout Tests
theorem test_let_bound_slice_and_encoder {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (n : Int) (hn_wrap : Unit → C11.inRange tInt n = true) :
    let p : PtrVal := .obj aid (.raw 4) 0
    let bs : List C11.MemByte := encodeInt tInt n
    Slice (GF := GF) aid 0 1 am (.established (.int tInt)) bs ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) bs }} := by
  intro p bs; iintro Hs
  c11_eval
  · c11_val
    isplitr; · ipureintro; rfl
    iexact Hs
  · exact hn_wrap ()

theorem test_aliased_array_encoder_no_panic {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aidA : AllocId) (amA : AllocMeta) (hsz : amA.size = 16)
    (arr : Nat → Int) (h0 : C11.inRange tInt (arr 0) = true) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let p0 : PtrVal := .obj aidA (.array arr4 []) 0
    let enc := encodeInt tInt
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 enc 4 arr ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p0))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (arr 0)⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 enc 4 arr }} := by
  intro arr4 p0 enc; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_read_const_ptr_to_array {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (Φ : Val → IProp GF) :
    Φ (.ofInt tInt 1) ⊢ WP genTacProg_entry_read_const_ptr_to_array @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_read_const_ptr_to_array]
  c11_enter_fn [] [HrawQ]
  c11_eval; c11_init as HvarQ
  c11_cfg; c11_eval; c11_return; c11_val
  iexact HΦ

theorem test_ordinary_slice_store_wrapped_ro {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (horig : am.origin = .declared (.int tInt))
    (hro_wrap : Unit → am.readOnly = false) :
    let p : PtrVal := .obj aid (.single (.int tInt) []) 0
    Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) (List.replicate 4 .unspec) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 5⌝ ∗
              Slice aid 0 1 am (.declared (.int tInt)) (encodeInt tInt 5) }} := by
  intro p; iintro Hs
  c11_store Hs
  · c11_val
    isplitr; · ipureintro; rfl
    iexact Hs
  · exact hro_wrap ()

theorem test_slice_null_explicit_zeros_frac {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta) (hsz : am.size = 8) (q : Qp) :
    let pTy : CType := .ptr {} (.int tInt)
    let p : PtrVal := .obj aid (.single pTy []) 0
    let z8 : List C11.MemByte := [.byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0]
    Slice (GF := GF) aid 0 q am (.declared pTy) z8 ⊢
      WP (ExecExpr.expr a (.load pTy (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr .null⌝ ∗
              Slice aid 0 q am (.declared pTy) z8 }} := by
  intro pTy p z8; iintro Hs
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hs

theorem test_no_hp_void_and_raw {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta) (_hsz : am.size = 4) (n : Int)
    (_hn : C11.inRange tInt n = true) :
    let pS : PtrVal := .obj aid (.single (.int tInt) []) 0
    PointsTo (GF := GF) am (.declared (.int tInt)) pS (.int tInt) 1 (.specified (.int tInt n)) ⊢
      WP (ExecExpr.expr a (.convPtr .void (.val (.ofPtr pS))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofPtr pS⌝ ∗
              PointsTo am (.declared (.int tInt)) pS (.int tInt) 1 (.specified (.int tInt n)) }} := by
  intro pS; iintro Hp
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Hp

theorem test_shr_signed_nonneg {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hp : G.prog = genTacProg) (x : Int) (hx : C11.inRange tInt x = true) (hx0 : 0 ≤ x)
    (Φ : Val → IProp GF) :
    Φ (.ofInt tInt (Int.tdiv x 2)) ⊢
      WP (genTacProg_entry_shr_signed (.ofInt tInt x)) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [genTacProg_entry_shr_signed]
  c11_enter_fn [HvarX] []
  c11_eval; c11_return; c11_val
  simp only [show (2 : Int) ^ Int.toNat 1 = 2 by decide]
  iexact HΦ

theorem test_wpΔ_globalAddr_any_bound {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {δ : Bound} (hp : G.prog = genTacProg) (a : Activation) (Φ : Val → IProp GF) :
    Φ (.ofPtr (C11.initialDeclaredPtr (.global "g_val") (.int tInt))) ⊢
      WPΔ (GF := GF) δ ⊤
        (ExecExpr.expr a (.globalAddr "g_val" (.int tInt)) []) Φ := by
  iintro HΦ
  c11_step
  c11_val
  iexact HΦ

theorem test_doubly_let_bound_slice_and_encoder {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (n : Int) (hn_wrap : Unit → C11.inRange tInt n = true) :
    let p : PtrVal := .obj aid (.raw 4) 0
    let bs1 : List C11.MemByte := encodeInt tInt n
    let bs2 : List C11.MemByte := bs1
    Slice (GF := GF) aid 0 1 am (.established (.int tInt)) bs2 ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt n⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) bs2 }} := by
  intro p bs1 bs2; iintro Hs
  c11_eval
  · c11_val
    isplitr; · ipureintro; rfl
    iexact Hs
  · exact hn_wrap ()

theorem test_doubly_let_bound_array_encoder {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aidA : AllocId) (amA : AllocMeta) (hsz : amA.size = 16)
    (arr : Nat → Int) (h0 : C11.inRange tInt (arr 0) = true) :
    let arr4 : CType := .array (.int tInt) (some 4)
    let p0 : PtrVal := .obj aidA (.array arr4 []) 0
    let enc1 := encodeInt tInt
    let enc2 := enc1
    ArraySlice (GF := GF) aidA amA (.declared arr4) 0 4 1 enc2 4 arr ⊢
      WP (ExecExpr.expr a (.load (.int tInt) (.val (.ofPtr p0))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (arr 0)⌝ ∗
              ArraySlice aidA amA (.declared arr4) 0 4 1 enc2 4 arr }} := by
  intro arr4 p0 enc1 enc2; iintro Harr
  c11_eval; c11_val
  isplitr; · ipureintro; rfl
  iexact Harr

theorem test_bare_store_skips_empty_slice_after {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (horig : am.origin = .declared (.int tInt)) (hro : am.readOnly = false) :
    let p : PtrVal := .obj aid (.single (.int tInt) []) 0
    Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) (encodeInt tInt 1) ∗
      Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) [] ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 5⌝ ∗
              Slice aid 0 1 am (.declared (.int tInt)) (encodeInt tInt 5) ∗
              Slice aid 0 1 am (.declared (.int tInt)) [] }} := by
  intro p; iintro ⟨Hgood, Hempty⟩
  c11_store; c11_val
  isplitr; · ipureintro; rfl
  iframe

theorem test_bare_store_skips_empty_slice_before {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (horig : am.origin = .declared (.int tInt)) (hro : am.readOnly = false) :
    let p : PtrVal := .obj aid (.single (.int tInt) []) 0
    Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) [] ∗
      Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) (encodeInt tInt 1) ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 5))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 5⌝ ∗
              Slice aid 0 1 am (.declared (.int tInt)) [] ∗
              Slice aid 0 1 am (.declared (.int tInt)) (encodeInt tInt 5) }} := by
  intro p; iintro ⟨Hempty, Hgood⟩
  c11_store; c11_val
  isplitr; · ipureintro; rfl
  iframe

theorem test_bare_store_establish_untyped_skips_empty_slice {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (hal : am.align = 4) (hro : am.readOnly = false) :
    let p : PtrVal := .obj aid (.raw 4) 0
    Slice (GF := GF) aid 0 1 am .untyped (List.replicate 4 .unspec) ∗
      Slice (GF := GF) aid 0 1 am .untyped [] ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 9))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 9⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) (encodeInt tInt 9) ∗
              Slice aid 0 1 am .untyped [] }} := by
  intro p; iintro ⟨Hgood, Hempty⟩
  c11_store; c11_val
  isplitr; · ipureintro; rfl
  iframe

theorem test_bare_store_establish_planned_skips_empty_slice {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta)
    (hsz : am.size = 4) (hal : am.align = 4) (hro : am.readOnly = false) :
    let p : PtrVal := .obj aid (.raw 4) 0
    Slice (GF := GF) aid 0 1 am (.planned (.int tInt)) (List.replicate 4 .unspec) ∗
      Slice (GF := GF) aid 0 1 am (.planned (.int tInt)) [] ⊢
      WP (ExecExpr.expr a (.store (.int tInt) (.val (.ofPtr p)) (.val (.ofInt tInt 9))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 9⌝ ∗
              Slice aid 0 1 am (.established (.int tInt)) (encodeInt tInt 9) ∗
              Slice aid 0 1 am (.planned (.int tInt)) [] }} := by
  intro p; iintro ⟨Hgood, Hempty⟩
  c11_store; c11_val
  isplitr; · ipureintro; rfl
  iframe

theorem test_bare_store_symbolic_size_skips_empty_slice {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta) (τi : C11.IntType)
    (oldBs : List C11.MemByte) (hlen : oldBs.length = C11.sizeof G.prog.tagEnv (.int τi))
    (hro : am.readOnly = false) (hn : C11.inRange τi 5 = true)
    (hnc : ∀ a' dom idx,
      PtrVal.obj aid (.single (.int τi) []) 0 = PtrVal.obj a' dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am (.declared (.int τi))
      (.obj aid (.single (.int τi) []) 0) (.int τi) aid 0) :
    let p : PtrVal := .obj aid (.single (.int τi) []) 0
    Slice (GF := GF) aid 0 1 am (.declared (.int τi)) [] ∗
      Slice (GF := GF) aid 0 1 am (.declared (.int τi)) oldBs ⊢
      WP (ExecExpr.expr a (.store (.int τi) (.val (.ofPtr p)) (.val (.ofInt τi 5))) [])
          @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt τi 5⌝ ∗
              Slice aid 0 1 am (.declared (.int τi)) [] ∗
              Slice aid 0 1 am (.declared (.int τi)) (encodeInt τi 5) }} := by
  intro p; iintro ⟨Hempty, Hgood⟩
  c11_store; c11_val
  isplitr; · ipureintro; rfl
  iframe

-- 6q. Slice split/merge, convPtr-malloc, free-with-slices, and FullBlock slot pop
theorem test_c11_split_merge_fullblock {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (hsz : am.size = 16) :
    Slice (GF := GF) aid 0 1 am Eeff (List.replicate 16 .unspec) ⊢
      C11.IrisLogic.FullBlock aid am Eeff := by
  iintro Hs
  c11_split_slice Hs at [4, 4] as [H0, H1, H2]
  c11_merge_fullblock [H0, H1, H2] as Hfb
  iexact Hfb

theorem test_c11_malloc_convPtr_and_free_slices {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (_hprog : G.prog = genTacProg) :
    (emp : IProp GF) ⊢
      WP (ExecExpr.expr a (.convPtr (.int tInt) (.malloc (some (.int tInt)) 8 8)) [])
          @ Stuckness.NotStuck; ⊤ {{ v, ⌜∃ p, v = Val.ofPtr p⌝ }} := by
  iintro _
  c11_malloc
  · c11_val; ipureintro; exact ⟨.null, rfl⟩
  · iintro %aid %p %am Hheap %⟨hsz, hal⟩
    unfold HeapObj
    icases Hheap with ⟨%aid', %am', %⟨hp_eq, _, _, _, _, _, _⟩, Hm, #Hinfo, %⟨hsz', _⟩, Hs⟩
    c11_val; ipureintro; exact ⟨p, rfl⟩

theorem test_c11_free_null_bare {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) :
    (emp : IProp GF) ⊢
      WP (ExecExpr.expr a (.free (.val (.ofPtr .null))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .unit⌝ }} := by
  iintro _
  c11_free
  c11_val
  ipureintro; rfl

theorem test_c11_free_with_slices {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (aid : AllocId) (am : AllocMeta) (hsz : am.size = 8) :
    let p : PtrVal := C11.initialHeapPtr aid (some (.int tInt)) am.size
    C11.IrisLogic.malloced (GF := GF) p (.int tInt) ∗
      Slice (GF := GF) aid 0 1 am (.planned (.int tInt)) (List.replicate 4 .unspec) ∗
      Slice (GF := GF) aid 4 1 am (.planned (.int tInt)) (List.replicate 4 .unspec) ⊢
      WP (ExecExpr.expr a (.free (.val (.ofPtr p))) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .unit⌝ }} := by
  intro p
  iintro ⟨Hm, Hs0, Hs1⟩
  c11_free Hm with [Hs0, Hs1]
  c11_val
  ipureintro; rfl

theorem test_c11_pop_slot_fullblock {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = genTacProg) (aid : AllocId) :
    let sl : Slot := ⟨1, aid, .int tInt, false⟩
    let am : AllocMeta := sl.meta G.prog.tagEnv
    let a : Activation := ⟨some 0, [⟨1, [(1, aid)]⟩], []⟩
    C11.IrisLogic.SlotLife (GF := GF) sl ∗
      C11.IrisLogic.FullBlock (GF := GF) aid am (.declared (.int tInt)) ⊢
      WP (ExecExpr.transfer a (.ret (Val.ofInt tInt 7)) []) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt 7⌝ }} := by
  intro sl am a
  have hsz : am.size = 4 := by simp [am, Slot.meta, sl, hprog]; decide
  iintro ⟨Hl, Hfb⟩
  c11_pop_scope
  c11_return
  c11_val
  ipureintro; rfl

/-- Symbolic `SubobjDomain` `arrayShift` + `ArraySlice` load resolves via local
    `resolveDomain` and `validTypedAccess` hypotheses. -/
theorem test_c11_eval_arraySlice_symbolic_domain {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = genTacProg)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (q : Qp) (n idx : Nat) (arr : Nat → Int) (hdom : C11.SubobjDomain)
    (hd : C11.resolveDomain G.prog.tagEnv hdom =
      some { base := 0, elem := .int tInt, stride := 4, count := n })
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (.obj aid hdom idx) (.int tInt) aid (idx * 4))
    (hidx : idx < n) (hir : C11.inRange tInt (arr idx) = true) :
    let a : Activation := ⟨some 0, [], []⟩
    ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr ⊢
      WP (ExecExpr.expr a
            (.load (.int tInt) (.arrayShift (.val (.ofPtr (.obj aid hdom 0))) (.val (.ofInt tULong (Int.ofNat idx))))) [])
        @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = Val.ofInt tInt (arr idx)⌝ ∗
              ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr }} := by
  intro a
  iintro Harr
  c11_eval
  c11_val
  isplitr
  · ipureintro; rfl
  · iexact Harr

-- Automated axiom gate for all tests in `Tests.Tactics`
#eval show Lean.MetaM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    ``arithBranchMini_adequate,
    ``arithBranchMini_forward,
    ``test_c11_load_wpt_int_nil,
    ``test_c11_load_pt_ptr_nil,
    ``test_c11_load_writable_notation,
    ``test_c11_store_writable_notation,
    ``test_c11_load_wpΔ_int_nil,
    ``test_c11_wpΔ_pure_and_load,
    ``test_c11_store_declared_int,
    ``test_pointsTo_frac_split_iframe,
    ``test_shared_read_x_plus_x,
    ``test_c11_load_var_int,
    ``test_c11_free_obj,
    ``test_c11_bind_wp,
    ``test_c11_bind_wpΔ,
    ``test_c11_branch,
    ``strict_alias_auto_fault,
    ``unseq_race_auto_fault,
    ``unseq_race_explicit_fault,
    ``localMutMini_adequate,
    ``test_c11_open_close_var,
    ``test_c11_eval_shared_read,
    ``test_c11_eval_unsigned_mod_conv,
    ``test_c11_eval_struct_shared_and_not,
    ``test_c11_eval_struct_shared_read_slices,
    ``test_c11_store_struct_self_inc,
    ``test_c11_eval_ptrCmp_and_logNot_live,
    ``test_c11_eval_logNot_live,
    ``test_c11_eval_convPtr_void_live,
    ``test_c11_eval_arraySlice_symbolic,
    ``test_c11_array_acc_close,
    ``test_neg_sym,
    ``test_store_unsolved_pure_obligation,
    ``test_call_unsolved_pure_obligation,
    ``test_stuckness_sym_eval_store_call,
    ``test_stuckness_maybe_store,
    ``test_stuckness_sym_call,
    ``test_bit_and_const,
    ``test_bit_and_sym,
    ``test_memberShift_local_hyp,
    ``test_deref_twice_forward,
    ``test_const_local,
    ``test_var_raw_first_store,
    ``test_unsigned_neg,
    ``test_bit_not_u,
    ``test_log_not_i,
    ``test_to_bool_i,
    ``test_call4_direct,
    ``test_read_global,
    ``test_union_field_load,
    ``test_slice_ptr_load_frac,
    ``test_convPtr_array_void,
    ``test_ptr_rel_lt_and_diff,
    ``test_ptr_diff_one,
    ``test_frac_order_indep,
    ``test_neg_guards,
    ``test_malloc_establish,
    ``test_loop_nonempty_ks,
    ``test_untyped_slice_establish,
    ``test_slice_load_unsolved_inrange,
    ``test_slice_null_zeros_frac_load,
    ``test_ptrCmp_null_eq_loaded_null,
    ``test_ptrCmp_same_array_ne,
    ``test_convPtr_scalar_void,
    ``test_log_not_u,
    ``test_shr_signed,
    ``test_wpΔ_globalAddr_step,
    ``test_forward_var_raw_first_store,
    ``test_bool_init,
    ``test_let_bound_slice_and_encoder,
    ``test_aliased_array_encoder_no_panic,
    ``test_read_const_ptr_to_array,
    ``test_ordinary_slice_store_wrapped_ro,
    ``test_slice_null_explicit_zeros_frac,
    ``test_no_hp_void_and_raw,
    ``test_shr_signed_nonneg,
    ``test_wpΔ_globalAddr_any_bound,
    ``test_doubly_let_bound_slice_and_encoder,
    ``test_doubly_let_bound_array_encoder,
    ``test_bare_store_skips_empty_slice_after,
    ``test_bare_store_skips_empty_slice_before,
    ``test_bare_store_establish_untyped_skips_empty_slice,
    ``test_bare_store_establish_planned_skips_empty_slice,
    ``test_bare_store_symbolic_size_skips_empty_slice,
    ``test_c11_split_merge_fullblock,
    ``test_c11_malloc_convPtr_and_free_slices,
    ``test_c11_free_null_bare,
    ``test_c11_free_with_slices,
    ``test_c11_pop_slot_fullblock,
    ``test_c11_eval_arraySlice_symbolic_domain
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      unless allowed.contains ax do
        throwError "DISALLOWED AXIOM in {nm}: {ax}"

end Tests.Tactics
