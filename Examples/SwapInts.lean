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
open Examples.Common (qNone pInt callMain evalTermBinOp_add_int evalTermBinOp_mul_int)

#c11_load_c swapIntsProg "examples/swap_ints.c"

/-- General separation-logic specification for `void swap(int *a, int *b)`. -/
theorem swap_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = swapIntsProg)
    (x y : Place) (a b : Int)
    (ha : C11.inRange tInt a = true) (hb : C11.inRange tInt b = true) :
    ∀ (Φ : Val → IProp GF),
      x ↦ᵢ a -∗
      y ↦ᵢ b -∗
      (x ↦ᵢ b -∗ y ↦ᵢ a -∗ Φ .unit) -∗
      WP (swapIntsProg_entry_swap (.ofPtr x.ptr) (.ofPtr y.ptr))
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hsz8 : C11.sizeof G.prog.tagEnv pInt = 8 := by rw [htag]; decide
  have hlenPA : (C11.encodePtr x.ptr).length = 8 := C11.encodePtr_length x.ptr
  have hlenPB : (C11.encodePtr y.ptr).length = 8 := C11.encodePtr_length y.ptr
  have hencA := encodeObj_int_ok G.prog.tagEnv tInt a ha
  have hencB := encodeObj_int_ok G.prog.tagEnv tInt b hb
  have hrepA := represents_int_ok G.prog.tagEnv tInt a ha
  have hrepB := represents_int_ok G.prog.tagEnv tInt b hb
  have htInt_eq : ({ signedness := .signed, rank := .int, isPlainChar := false } : IntType) = tInt := rfl
  have hq_eq : C11.qNone = qNone := rfl
  iintro Hx Hy HΦ
  dsimp only [swapIntsProg_entry_swap]
  simp only [htInt_eq, hq_eq]
  iapply wp_bindParams_cons_var 0 1 pInt (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [(2, pInt, .ofPtr y.ptr)] [] 3 [] [] (C11.encodePtr x.ptr)
    rfl (by omega) (encodeObj_ptr_ok _ _ _ _) (by rw [hlenPA, hsz8])
    (represents_ptr_ok _ _ _ _ hsz8)
  iintro !> %slA %⟨hdA, htA, _⟩ HvarA
  iapply wp_bindParams_cons_var 0 2 pInt (.ofPtr y.ptr) (.specified (.ptr y.ptr))
    [] [(1, slA.aid)] 3 [] [] (C11.encodePtr y.ptr)
    rfl (by omega) (encodeObj_ptr_ok _ _ _ _) (by rw [hlenPB, hsz8])
    (represents_ptr_ok _ _ _ _ hsz8)
  iintro !> %slB %⟨hdB, htB, _⟩ HvarB
  c11_cfg
  let a0 : Activation := ⟨some 0, [], [(2, slB.aid), (1, slA.aid)]⟩
  iapply wp_enterScope_cons_raw a0 1 3 (.int tInt) [] [] (.block 3) [] (by omega)
  iintro !> %slT %⟨hdT, htT, _⟩ HrawT
  c11_cfg
  let a1 : Activation := ⟨some 0, [⟨1, [(3, slT.aid)]⟩], [(2, slB.aid), (1, slA.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some swapIntsProg_fn_swap := by
    rw [hprog]; rfl
  have hloadPtrA : ⊢ ROEval (GF := GF) ⊤ a1 (.load pInt (.localAddr 1)) (.ofPtr x.ptr)
      (Var slA (.specified (.ptr x.ptr))) := by
    simpa only [hdA] using roEval_load_var_ptr a1 slA qNone (.int tInt) x.ptr swapIntsProg_fn_swap
      htA hfn1 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
  have hloadPtrB : ⊢ ROEval (GF := GF) ⊤ a1 (.load pInt (.localAddr 2)) (.ofPtr y.ptr)
      (Var slB (.specified (.ptr y.ptr))) := by
    simpa only [hdB] using roEval_load_var_ptr a1 slB qNone (.int tInt) y.ptr swapIntsProg_fn_swap
      htB hfn1 (by rw [hdB]; rfl) (by rw [hdB]; rfl)
  have hloadDeref (didP : C11.DeclId) (slP : Slot) (pl : Place) (v : Int)
      (hptr : ⊢ ROEval (GF := GF) ⊤ a1 (.load pInt (.localAddr didP)) (.ofPtr pl.ptr)
          (Var slP (.specified (.ptr pl.ptr)))) :
      ⊢ ROEval (GF := GF) ⊤ a1 (.load (.int tInt) (.load pInt (.localAddr didP))) (.ofInt tInt v)
          iprop(Var slP (.specified (.ptr pl.ptr)) ∗ pl ↦ᵢ v) := by
    iintro ⟨Hp, Hv⟩
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (.expr a1 (.load (.int tInt))) (.expr a1 (.load pInt (.localAddr didP)) [])
      (Φ := fun w => iprop(⌜w = .ofInt tInt v⌝ ∗ Var slP (.specified (.ptr pl.ptr)) ∗ pl ↦ᵢ v))
    dsimp only [plug, List.nil_append] at hb
    iapply hb
    iapply wpΔ_wand $$ [Hp] [Hv]
    · iapply hptr $$ Hp
    · iintro %w ⟨%hw, Hp'⟩
      subst hw
      unfold Writable WritablePointsTo
      icases Hv with ⟨%hro, %hok, Hpt⟩
      iapply wpΔ_load_int a1 pl.am pl.eff pl.ptr tInt 1 v [] $$ Hpt
      iintro !> Hpt'
      c11_val
      isplitr; · ipureintro; rfl
      iframe Hp' Hpt'
      ipureintro; exact ⟨hro, hok⟩
  -- Block 3: int tmp = *a;
  iapply wp_expr_ro a1 _ _
  simp only [hq_eq]
  iapply wpΔ_wand $$ [HvarA Hx] [HΦ HrawT HvarB Hy]
  · iapply hloadDeref 1 slA x a hloadPtrA $$ [HvarA Hx]
    iframe HvarA Hx
  · iintro %v ⟨%hv, HvarA, Hx⟩
    subst hv
    dsimp only [finish]
    have hinitT := wp_resume_initDecl_var (GF := GF) (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
      a1 slT 2 swapIntsProg_fn_swap
      (.specified (.int tInt a)) (encodeInt tInt a) []
      hfn1 (by rw [hdT]; rfl) (by rw [hdT, htT]; rfl) (by rw [htT]; exact hencA)
      (by simp [htT, encodeInt_length, hsz4]; rfl)
      (by rw [htT]; exact hrepA)
    rw [hdT] at hinitT
    dsimp only [a1] at hinitT
    rw [show Val.ofInt tInt a = .loaded (.specified (.int tInt a)) from rfl]
    iapply hinitT $$ HrawT
    iintro !> HvarT
    -- Block 2: *a = *b;
    c11_cfg
    simp only [hq_eq]
    iapply wp_store_ro_eval a1 (.int tInt) x.ptr (.specified (.int tInt b))
      (.load pInt (.localAddr 1)) (.load (.int tInt) (.load pInt (.localAddr 2))) _
      (Var slA (.specified (.ptr x.ptr)))
      iprop(Var slB (.specified (.ptr y.ptr)) ∗ y ↦ᵢ b)
      $$ [] [] HvarA [HvarB Hy] [HΦ HvarT Hx]
    · iapply hloadPtrA
    · rw [show Val.loaded (.specified (.int tInt b)) = Val.ofInt tInt b from rfl]
      iapply hloadDeref 2 slB y b hloadPtrB
    · iframe HvarB Hy
    · iintro HvarA ⟨HvarB, Hy⟩
      c11_store Hx
      c11_val
      -- Block 1: *b = tmp;
      c11_cfg
      simp only [hq_eq]
      have hloadT : ⊢ ROEval (GF := GF) ⊤ a1 (.load (.int tInt) (.localAddr 3)) (.ofInt tInt a)
          (Var slT (.specified (.int tInt a))) := by
        simpa only [hdT] using roEval_load_var_int a1 slT tInt a swapIntsProg_fn_swap
          htT hfn1 (by rw [hdT]; rfl) (by rw [hdT]; rfl)
      iapply wp_store_ro_eval a1 (.int tInt) y.ptr (.specified (.int tInt a))
        (.load pInt (.localAddr 2)) (.load (.int tInt) (.localAddr 3)) _
        (Var slB (.specified (.ptr y.ptr)))
        (Var slT (.specified (.int tInt a)))
        $$ [] [] HvarB HvarT [HΦ Hx Hy HvarA]
      · iapply hloadPtrB
      · rw [show Val.loaded (.specified (.int tInt a)) = Val.ofInt tInt a from rfl]
        iapply hloadT
      · iintro HvarB HvarT
        c11_store Hy
        c11_val
        c11_step
        -- Block 0: return;
        c11_pop_scope
        c11_cfg
        c11_return
        c11_val
        iapply HΦ $$ Hx Hy

/-- Adequacy: `main()` safely returns `3111`. -/
theorem swap_ints_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState swapIntsProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain swapIntsProg) σ0 (fun v _ => v = .ofInt tInt 3111) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S swapIntsProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, swapIntsProg_fn_main) := by rw [hprog]; rfl
  have hlkS : C11.lookupFunByName G.prog "swap" = some (0, swapIntsProg_fn_swap) := by rw [hprog]; rfl
  unfold callMain
  c11_cfg
  have hentryM : swapIntsProg_fn_main.entry = 4 := rfl
  rw [hentryM]
  let am0 : Activation := ⟨some 1, [], []⟩
  let kOut := Frame.call Activation.empty
  iapply wp_enterScope_cons_raw am0 2 4 (.int tInt) [(5, .int tInt)] [] (.block 4) [kOut] (by omega)
  iintro !> %slX %⟨hdX, htX, hroX⟩ HrawX
  iapply wp_enterScope_cons_raw am0 2 5 (.int tInt) [] [(4, slX.aid)] (.block 4) [kOut] (by omega)
  iintro !> %slY %⟨hdY, htY, hroY⟩ HrawY
  c11_cfg
  let am1 : Activation := ⟨some 1, [⟨2, [(5, slY.aid), (4, slX.aid)]⟩], []⟩
  have hfnM1 : am1.fn.bind (C11.lookupFunById G.prog) = some swapIntsProg_fn_main := by
    rw [hprog]; rfl
  -- Block 4: int x = 11;
  c11_step
  have hinitX := wp_resume_initDecl_var (GF := C11S) (s := Stuckness.NotStuck) (E := ⊤)
    (Φ := fun v => iprop(⌜v = Val.ofInt tInt 3111⌝)) am1 slX 3 swapIntsProg_fn_main
    (.specified (.int tInt 11)) (encodeInt tInt 11) [kOut]
    hfnM1 (by rw [hdX]; rfl) (by rw [hdX, htX]; rfl)
    (by rw [htX]; exact encodeObj_int_ok G.prog.tagEnv tInt 11 (by decide))
    (by simp [htX, encodeInt_length, hsz4]; rfl)
    (by rw [htX]; exact represents_int_ok G.prog.tagEnv tInt 11 (by decide))
  rw [hdX] at hinitX
  dsimp only [am1] at hinitX
  rw [show Val.ofInt tInt 11 = .loaded (.specified (.int tInt 11)) from rfl]
  iapply hinitX $$ HrawX
  iintro !> HvarX
  -- Block 3: int y = 31;
  c11_pures
  have hinitY := wp_resume_initDecl_var (GF := C11S) (s := Stuckness.NotStuck) (E := ⊤)
    (Φ := fun v => iprop(⌜v = Val.ofInt tInt 3111⌝)) am1 slY 2 swapIntsProg_fn_main
    (.specified (.int tInt 31)) (encodeInt tInt 31) [kOut]
    hfnM1 (by rw [hdY]; rfl) (by rw [hdY, htY]; rfl)
    (by rw [htY]; exact encodeObj_int_ok G.prog.tagEnv tInt 31 (by decide))
    (by simp [htY, encodeInt_length, hsz4]; rfl)
    (by rw [htY]; exact represents_int_ok G.prog.tagEnv tInt 31 (by decide))
  rw [hdY] at hinitY
  dsimp only [am1] at hinitY
  rw [show Val.ofInt tInt 31 = .loaded (.specified (.int tInt 31)) from rfl]
  iapply hinitY $$ HrawY
  iintro !> HvarY
  -- Split `Var` into `(SlotLife, Writable)` so `swap_spec` receives `x ↦ᵢ 11` and `y ↦ᵢ 31`
  have hroXf : slX.ro = false := hroX
  have hroYf : slY.ro = false := hroY
  unfold Var VarPts
  simp only [htX, htY, hroXf, hroYf, Bool.false_eq_true, ↓reduceIte]
  icases HvarX with ⟨HlX, Hx⟩
  icases HvarY with ⟨HlY, Hy⟩
  let x := slX.place G.prog.tagEnv
  let y := slY.place G.prog.tagEnv
  -- Block 2: swap(&x, &y);
  c11_cfg
  iapply wp_call2_ro_apply am1 "swap" 0 swapIntsProg_fn_swap (.localAddr 4) (.localAddr 5)
    (.ofPtr x.ptr) (.ofPtr y.ptr) iprop(True) iprop(True) _
    (fun v => iprop(⌜v = .unit⌝ ∗ x ↦ᵢ 31 ∗ y ↦ᵢ 11)) hlkS rfl
    (by simpa only [x, Slot.place, htX] using roEval_localAddr am1 4 swapIntsProg_fn_main slX.aid (.int tInt) iprop(True) hfnM1 rfl rfl)
    (by simpa only [y, Slot.place, htY] using roEval_localAddr am1 5 swapIntsProg_fn_main slY.aid (.int tInt) iprop(True) hfnM1 rfl rfl)
    $$ [] [] [Hx Hy] [HlX HlY]
  · itrivial
  · itrivial
  · iintro _ _
    simp only [swapIntsProg_fn_swap, List.zip, List.map, List.zipWith]
    iapply swap_spec hprog x y 11 31 (by decide) (by decide) $$ Hx Hy
    iintro Hx' Hy'
    isplitr; · ipureintro; rfl
    iframe Hx' Hy'
  · iintro %v ⟨%hv, Hx', Hy'⟩
    subst hv
    dsimp only [finish]
    -- Reassemble `Var`s for clean `c11_return`
    ihave HvarX' : Var slX (.specified (.int tInt 31)) $$ [HlX Hx']
    · unfold Var VarPts; simp only [htX, hroXf, Bool.false_eq_true, ↓reduceIte]; iframe HlX Hx'
    ihave HvarY' : Var slY (.specified (.int tInt 11)) $$ [HlY Hy']
    · unfold Var VarPts; simp only [htY, hroYf, Bool.false_eq_true, ↓reduceIte]; iframe HlY Hy'
    -- Block 1: return x * 100 + y;
    c11_cfg
    have hloadX : ⊢ ROEval (GF := C11S) ⊤ am1 (.load (.int tInt) (.localAddr 4)) (.ofInt tInt 31)
        (Var slX (.specified (.int tInt 31))) := by
      simpa only [hdX] using roEval_load_var_int am1 slX tInt 31 swapIntsProg_fn_main
        htX hfnM1 (by rw [hdX]; rfl) (by rw [hdX]; rfl)
    have hloadY : ⊢ ROEval (GF := C11S) ⊤ am1 (.load (.int tInt) (.localAddr 5)) (.ofInt tInt 11)
        (Var slY (.specified (.int tInt 11))) := by
      simpa only [hdY] using roEval_load_var_int am1 slY tInt 11 swapIntsProg_fn_main
        htY hfnM1 (by rw [hdY]; rfl) (by rw [hdY]; rfl)
    iapply wp_expr_ro am1 _ _
    iapply wpΔ_binOp_ro am1 .add tInt _ _ (.ofInt tInt 3100) (.ofInt tInt 11) (.ofInt tInt 3111) _ _
      (evalTermBinOp_add_int 3100 11 (by decide) (by decide) (by decide))
      $$ HvarX' HvarY' [] [] []
    · iintro Hvx
      iapply wpΔ_binOp_ro am1 .mul tInt _ _ (.ofInt tInt 31) (.ofInt tInt 100) (.ofInt tInt 3100) _ iprop(True)
        (evalTermBinOp_mul_int 31 100 (by decide) (by decide) (by decide))
        $$ Hvx [] [] [] []
      · itrivial
      · iapply hloadX
      · iapply roEval_val
      · iintro Hvx' _
        isplitr
        · ipureintro; rfl
        · iexact Hvx'
    · iapply hloadY
    · iintro Hvx' Hvy'
      dsimp only [am1, kOut]
      c11_return
      c11_pures
      c11_val
      ipureintro; rfl

end Examples.SwapInts

#print axioms Examples.SwapInts.swapIntsProg_lower
#print axioms Examples.SwapInts.swapIntsProg_wf
#print axioms Examples.SwapInts.swap_spec
#print axioms Examples.SwapInts.swap_ints_adequate
