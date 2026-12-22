module

public import Examples.Common

@[expose] public section

/-!
# Example: `sum_array.c` — Array `for`-Loop Invariant

Loads `examples/sum_array.c` via `#c11_load_c`, proves `sum_array_spec` using
`ArraySliceFrom` / `ArraySliceFrom_acc` / `ArraySliceFrom_split_merge` (zero
4-way element case split), `Var`/`VarRaw`, `wp_header`, `c11_return`, and
derives `sum_array_adequate` showing `main()` returns `100`.
-/

namespace Examples.SumArray

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (callMain evalTermBinOp_add_int evalTermBinOp_lt_int)

#c11_load_c sumArrayExProg "examples/sum_array.c"

abbrev arr4 : CType := .array (.int tInt) (some 4)
abbrev sumArrayExFun : FunDef := sumArrayExProg_fn_sum_array
abbrev sumArrayExMainFun : FunDef := sumArrayExProg_fn_main

private def sumFirst : Nat → Int
  | 0 => 0
  | 1 => 10
  | 2 => 30
  | 3 => 60
  | _ => 100

private def arrElemVal : Nat → Int
  | 0 => 10
  | 1 => 20
  | 2 => 30
  | _ => 40

/-- Merge a nonempty `ArraySliceFrom` of 4-byte encoded `int`s into one contiguous `Slice`. -/
private theorem arraySliceFrom_merge_succ {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (arr : Nat → Int) :
    ∀ (m start : Nat),
      ∃ bs : List MemByte,
        bs.length = (m + 1) * 4 ∧
        (ArraySliceFrom (GF := GF) aid am Eeff 0 4 1 (encodeInt tInt) arr start (m + 1) ⊢
          Slice aid (start * 4) 1 am Eeff bs)
  | 0, start => ⟨encodeInt tInt (arr start), by rw [encodeInt_length]; decide, by
      dsimp only [ArraySliceFrom]
      iintro ⟨Hhd, _⟩
      rw [Nat.zero_add]
      iexact Hhd⟩
  | m + 1, start => by
      obtain ⟨tl, htl_len, htl⟩ := arraySliceFrom_merge_succ aid am Eeff arr m (start + 1)
      refine ⟨encodeInt tInt (arr start) ++ tl,
        by rw [List.length_append, encodeInt_length, htl_len]; show 4 + (m + 1) * 4 = (m + 2) * 4; omega, ?_⟩
      rw [ArraySliceFrom.eq_2]
      iintro ⟨Hhd, Htl⟩
      ihave Htl' : Slice aid ((start + 1) * 4) 1 am Eeff tl $$ [Htl]
      · iapply htl $$ Htl
      have happ := (Slice_append (GF := GF) aid (start * 4) 1 am Eeff (encodeInt tInt (arr start)) tl).mpr
      have hoff : start * 4 + (encodeInt tInt (arr start)).length = (start + 1) * 4 := by
        rw [encodeInt_length]; show start * 4 + 4 = (start + 1) * 4; omega
      rw [hoff] at happ
      iapply happ
      isplitl [Hhd]
      · rw [Nat.zero_add]; iexact Hhd
      · iexact Htl'

theorem sum_array_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = sumArrayExProg) :
    ⊢ (WP (ExecExpr.transfer ⟨some 0, [], []⟩ (.block sumArrayExFun.entry) [])
        @ Iris.Stuckness.NotStuck; ⊤ {{ v, ⌜v = Val.ofInt tInt 100⌝ }} : IProp GF) := by
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hsz16 : C11.sizeof G.prog.tagEnv arr4 = 16 := by rw [htag]; decide
  have hfn0 : (⟨some 0, [], []⟩ : Activation).fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by
    rw [hprog]; rfl
  let post : Val → IProp GF := fun v => iprop(⌜v = Val.ofInt tInt 100⌝)
  have hentry : sumArrayExFun.entry = 10 := rfl
  istart
  rw [hentry]
  c11_cfg
  iapply wp_enterScope_cons_raw ⟨some 0, [], []⟩ 1 1 arr4 [(2, .int tInt)] [] (.block 10) [] (by omega)
  iintro !> %slA %⟨hdA, htA, hroA⟩ HrawA
  iapply wp_enterScope_cons_raw ⟨some 0, [], []⟩ 1 2 (.int tInt) [] [(1, slA.aid)] (.block 10) [] (by omega)
  iintro !> %slT %⟨hdT, htT, hroT⟩ HrawT
  c11_cfg
  let am1 : Activation := ⟨some 0, [⟨1, [(2, slT.aid), (1, slA.aid)]⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
  have hroAf : slA.ro = false := hroA
  have hroTf : slT.ro = false := hroT
  ihave ⟨HlA, HsA⟩ : SlotLife slA ∗ Slice slA.aid 0 1 (slA.meta G.prog.tagEnv) (.declared slA.ty)
      (List.replicate (C11.sizeof G.prog.tagEnv slA.ty) .unspec) $$ [HrawA]
  · unfold VarRaw; iexact HrawA
  let amA : AllocMeta := slA.meta G.prog.tagEnv
  have hszA_eq : amA.size = 16 := by simp [amA, Slot.meta, htA, hsz16]
  have hroAmA : amA.readOnly = false := by simp [amA, Slot.meta, hroAf]
  have horigA : amA.origin = .declared arr4 := by simp [amA, Slot.meta, htA]
  -- Split 16-byte array Slice into four 4-byte element Slices
  have hsp0 := Slice_split_at (GF := GF) slA.aid 0 1 amA (.declared arr4) (List.replicate 16 .unspec) 4
  rw [show (List.replicate 16 MemByte.unspec).take 4 = List.replicate 4 .unspec from rfl,
      show (List.replicate 16 MemByte.unspec).drop 4 = List.replicate 12 .unspec from rfl,
      show (0 : Nat) + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp0
  ihave HsA16 : Slice slA.aid 0 1 amA (.declared arr4) (List.replicate 16 .unspec) $$ [HsA]
  · simp only [htA, hsz16]; iexact HsA
  icases hsp0.mp $$ HsA16 with ⟨Hs0, HsR1⟩
  have hsp1 := Slice_split_at (GF := GF) slA.aid 4 1 amA (.declared arr4) (List.replicate 12 .unspec) 4
  rw [show (List.replicate 12 MemByte.unspec).take 4 = List.replicate 4 .unspec from rfl,
      show (List.replicate 12 MemByte.unspec).drop 4 = List.replicate 8 .unspec from rfl,
      show (4 : Nat) + (List.replicate 4 MemByte.unspec).length = 8 by decide] at hsp1
  icases hsp1.mp $$ HsR1 with ⟨Hs1, HsR2⟩
  have hsp2 := Slice_split_at (GF := GF) slA.aid 8 1 amA (.declared arr4) (List.replicate 8 .unspec) 4
  rw [show (List.replicate 8 MemByte.unspec).take 4 = List.replicate 4 .unspec from rfl,
      show (List.replicate 8 MemByte.unspec).drop 4 = List.replicate 4 .unspec from rfl,
      show (8 : Nat) + (List.replicate 4 MemByte.unspec).length = 12 by decide] at hsp2
  icases hsp2.mp $$ HsR2 with ⟨Hs2, Hs3⟩
  -- Generic element place, validity, StoreOK, and address-formation lemmas
  let pElem : Nat → PtrVal := fun k => .obj slA.aid (.array arr4 []) k
  let plElem : Nat → Place := fun k => ⟨pElem k, amA, .declared arr4⟩
  have hvtaE : ∀ k, k < 4 → validTypedAccess G.prog.tagEnv amA (.declared arr4) (pElem k) (.int tInt) slA.aid (k * 4) := by
    intro k hk
    have hstep : C11.resolvePath G.prog.tagEnv arr4 [.index k] = some (0 + k * C11.sizeof G.prog.tagEnv (.int tInt), .int tInt) := by
      rw [htag]; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
    have hv := validTypedAccess_array_elem (te := G.prog.tagEnv) (aid := slA.aid) (am := amA)
      (Eeff := .declared arr4) (root := arr4) (elemTy := .int tInt) (basePath := [])
      (baseOff := 0) (len := 4) (idx := k)
      (.inl rfl) (by rw [htag]; decide) hk (by rw [htag]; decide)
      (by rw [hsz4, hszA_eq]; omega) (by rw [htag]; simp [C11.alignof, C11.alignofInt, C11.sizeof, C11.sizeofInt, tInt])
      hstep
    simpa [hsz4, pElem] using hv
  have hokE : ∀ k (hk : k < 4), StoreOK G.prog.tagEnv G.cfg.strictAliasing (plElem k) (.int tInt) := by
    intro k hk
    constructor
    · intro a d i hp; simp only [plElem, pElem, PtrVal.obj.injEq] at hp; rcases hp with ⟨_, rfl, rfl⟩
      rw [htag, horigA]; simp [C11.pathIsConst, C11.pathIsConst.go, C11.accessPathOf, arr4]
    · intro σ₁ a d i off hp hdom heff
      simp only [plElem, pElem, PtrVal.obj.injEq] at hp; rcases hp with ⟨rfl, rfl, rfl⟩
      obtain ⟨di, hdi, rfl⟩ := hdom; rw [htag] at hdi
      have hd : C11.resolveDomain [] (.array arr4 []) = some ⟨0, .int tInt, 4, 4⟩ := by decide
      rw [hd] at hdi; have := (Option.some.inj hdi).symm; subst this; simp at *
      have hsub : C11.resolveEffSubobj [] arr4 [.index k] (k * 4) (.int tInt) = true := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hnc : C11.isCharacterType (.int tInt) = false := by decide
      cases hst : G.cfg.strictAliasing <;>
        (unfold C11.checkEffectiveWrite; simp [Std.ExtTreeMap.get?_eq_getElem?, heff, htag, hnc, C11.accessPathOf, plElem, hsub])
  have hadA : ∀ m, C11.requireLive m slA.aid = .ok amA →
      C11.arrayDecay G.prog.tagEnv m (C11.initialDeclaredPtr slA.aid arr4) = .ok (pElem 0) := by
    intro m hreq; rw [htag]
    simp [C11.arrayDecay, C11.initialDeclaredPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
      C11.SubobjDomain.elemPath, pElem, show C11.sizeof [] arr4 = 16 by decide, bind, Except.bind]
  have hasA : ∀ k (hk : k < 4) m, C11.requireLive m slA.aid = .ok amA →
      C11.arrayShift G.prog.tagEnv m (pElem 0) (Int.ofNat k) = .ok (pElem k) := by
    intro k hk m hreq; rw [htag]
    simp [C11.arrayShift, pElem, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
      show C11.sizeof [] (.int tInt) = 4 by decide, bind, Except.bind]; omega
  have haddrA (a : Activation) (hfn : a.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun)
      (hslot : C11.lookupSlot a 1 = some slA.aid) (Q : IProp GF) :
      ⊢ ROEval (GF := GF) ⊤ a (.localAddr 1) (.ofPtr (C11.initialDeclaredPtr slA.aid arr4)) Q := by
    simpa only [hdA] using roEval_localAddr a 1 sumArrayExFun slA.aid arr4 Q hfn hslot rfl
  -- Generic init helper for `a[k] = val` (Blocks 10, 9, 8, 7)
  have hwriteInit (pc next k : Nat) (val : Int) (wOff : Nat) (wBs : List MemByte)
      (hk : k < 4) (hir : C11.inRange tInt val = true) (hwlen : wBs.length > 0) :
      ⊢ Slice (GF := GF) slA.aid (k * 4) 1 amA (.declared arr4) (List.replicate 4 .unspec) -∗
        Slice slA.aid wOff 1 amA (.declared arr4) wBs -∗
        (Slice slA.aid (k * 4) 1 amA (.declared arr4) (encodeInt tInt val) -∗
         Slice slA.aid wOff 1 amA (.declared arr4) wBs -∗
         WP (ExecExpr.transfer am1 (.block next) []) @ Iris.Stuckness.NotStuck; ⊤ {{ post }}) -∗
        WP (ExecExpr.expr am1 (.store (.int tInt) (.arrayShift (.arrayDecay (.localAddr 1)) (.val (.ofInt tInt (Int.ofNat k)))) (.val (.ofInt tInt val)))
              [Frame.stmt am1 (.next next)]) @ Iris.Stuckness.NotStuck; ⊤ {{ post }} := by
    iintro HsK HsW Hcont
    ihave HwK : (plElem k) ↦? (.int tInt) $$ [HsK]
    · iapply slice_to_writable (hvtaE k hk)
        (by simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux, hsz4]) hroAmA (hokE k hk) $$ HsK
    have hsm := Slice_split_merge (GF := GF) slA.aid wOff amA (.declared arr4) wBs (Qp.half 1) (Qp.half 1)
    rw [Qp.half_add_half 1] at hsm
    icases hsm.mp $$ HsW with ⟨Hw1, Hw2⟩
    iapply wp_store_ro_eval am1 (.int tInt) (pElem k) (.specified (.int tInt val))
      (.arrayShift (.arrayDecay (.localAddr 1)) (.val (.ofInt tInt (Int.ofNat k))))
      (.val (.ofInt tInt val)) _
      (Slice slA.aid wOff 1 amA (.declared arr4) wBs) iprop(True)
      $$ [] [] [Hw1 Hw2] [] [HwK Hcont]
    · iintro Hw
      icases hsm.mp $$ Hw with ⟨Ha, Hb⟩
      iapply wpΔ_arrayShift_ro_sep am1 _ _ (pElem 0) (pElem k) tInt (Int.ofNat k)
        slA.aid wOff (Qp.half 1) amA (.declared arr4) wBs
        (Slice slA.aid wOff (Qp.half 1) amA (.declared arr4) wBs) iprop(True)
        hwlen (hasA k hk) $$ Ha [] Hb
      · itrivial
      · iintro Ha'
        iapply wpΔ_arrayDecay_ro am1 _ (C11.initialDeclaredPtr slA.aid arr4) (pElem 0)
          slA.aid wOff (Qp.half 1) amA (.declared arr4) wBs hwlen hadA
          (haddrA am1 hfn1 rfl) $$ Ha'
        iintro Ha''
        isplitr
        · ipureintro; rfl
        · iexact Ha''
      · iapply roEval_val
      · iintro Ha' _ Hb'
        isplitr; · ipureintro; rfl
        iapply hsm.mpr; iframe Ha' Hb'
    · rw [show Val.loaded (.specified (.int tInt val)) = Val.ofInt tInt val from rfl]
      iapply roEval_val
    · iapply hsm.mpr; iframe Hw1 Hw2
    · itrivial
    · iintro HsW _
      c11_store HwK
      c11_val
      c11_step
      ihave HptK : PointsTo amA (.declared arr4) (pElem k) (.int tInt) 1 (.specified (.int tInt val)) $$ [HwK]
      · iapply writable_to_pt $$ HwK
      unfold PointsTo
      icases HptK with ⟨%a', %o', %bs', %⟨hv', _, hr'⟩, HsK'⟩
      have huniq := validTypedAccess_unique_loc hv' (hvtaE k hk)
      have ha_eq : a' = slA.aid := huniq.1
      have ho_eq : o' = k * 4 := huniq.2.1
      subst ha_eq ho_eq
      have := rep_int_bytes hr'; subst bs'
      iapply Hcont $$ HsK' HsW
  -- Blocks 10, 9, 8, 7: initialize a[0..3] = {10, 20, 30, 40}
  iapply hwriteInit 10 9 0 10 4 (List.replicate 4 .unspec) (by omega) (by decide) (by decide) $$ Hs0 Hs1
  iintro Hs0 Hs1
  c11_cfg
  iapply hwriteInit 9 8 1 20 0 (encodeInt tInt 10) (by omega) (by decide) (by rw [encodeInt_length]; decide) $$ Hs1 Hs0
  iintro Hs1 Hs0
  c11_cfg
  iapply hwriteInit 8 7 2 30 0 (encodeInt tInt 10) (by omega) (by decide) (by rw [encodeInt_length]; decide) $$ Hs2 Hs0
  iintro Hs2 Hs0
  c11_cfg
  iapply hwriteInit 7 6 3 40 0 (encodeInt tInt 10) (by omega) (by decide) (by rw [encodeInt_length]; decide) $$ Hs3 Hs0
  iintro Hs3 Hs0
  -- Bundle a[0..3] into `ArraySlice`!
  ihave Harr : ArraySlice slA.aid amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arrElemVal $$ [Hs0 Hs1 Hs2 Hs3]
  · simp only [ArraySlice, ArraySliceFrom, arrElemVal, Nat.zero_add]
    iframe Hs0 Hs1 Hs2 Hs3
  -- Block 6: int total = 0;
  c11_cfg; c11_step
  have hinitT := wp_resume_initDecl_var (GF := GF) (s := Iris.Stuckness.NotStuck) (E := ⊤) (Φ := post)
    am1 slT 3 sumArrayExFun (.specified (.int tInt 0)) (encodeInt tInt 0) []
    hfn1 (by rw [hdT]; rfl) (by rw [hdT, htT]; rfl)
    (by rw [htT]; exact encodeObj_int_ok G.prog.tagEnv tInt 0 (by decide))
    (by rw [htT, encodeInt_length, hsz4]; rfl)
    (by rw [htT]; exact represents_int_ok G.prog.tagEnv tInt 0 (by decide))
  rw [hdT] at hinitT; dsimp only [am1] at hinitT
  rw [show Val.ofInt tInt 0 = .loaded (.specified (.int tInt 0)) from rfl]
  iapply hinitT $$ HrawT
  iintro !> HvarT
  -- Enter scope 3: int i = 0;
  c11_cfg
  iapply wp_enterScope_cons_raw am1 3 3 (.int tInt) [] [] (.block 3) [] (by omega)
  iintro !> %slI %⟨hdI, htI, hroI⟩ HrawI
  c11_cfg; c11_step
  let amLoop : Activation := ⟨some 0, [⟨3, [(3, slI.aid)]⟩, ⟨1, [(2, slT.aid), (1, slA.aid)]⟩], []⟩
  have hfnL : amLoop.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
  have hinitI := wp_resume_initDecl_var (GF := GF) (s := Iris.Stuckness.NotStuck) (E := ⊤) (Φ := post)
    amLoop slI 2 sumArrayExFun (.specified (.int tInt 0)) (encodeInt tInt 0) []
    hfnL (by rw [hdI]; rfl) (by rw [hdI, htI]; rfl)
    (by rw [htI]; exact encodeObj_int_ok G.prog.tagEnv tInt 0 (by decide))
    (by rw [htI, encodeInt_length, hsz4]; rfl)
    (by rw [htI]; exact represents_int_ok G.prog.tagEnv tInt 0 (by decide))
  rw [hdI] at hinitI; dsimp only [amLoop] at hinitI
  rw [show Val.ofInt tInt 0 = .loaded (.specified (.int tInt 0)) from rfl]
  iapply hinitI $$ HrawI
  iintro !> HvarI
  -- Loop invariant using `ArraySlice` + `Var` (zero 4-way case split!)
  let Inv : IProp GF := iprop(
    ∃ k : Nat, ⌜k ≤ 4⌝ ∗
      SlotLife slA ∗
      ArraySlice slA.aid amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arrElemVal ∗
      Var slT (.specified (.int tInt (sumFirst k))) ∗
      Var slI (.specified (.int tInt (Int.ofNat k))))
  c11_step
  iapply (wp_header 2 amLoop Inv)
  · iintro IH HI
    icases HI with ⟨%k, %hk, HlA, Harr, HvarT, HvarI⟩
    c11_cfg
    have hk_ir : C11.inRange tInt (Int.ofNat k) = true := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    have hloadI (act : Activation) (hfn : act.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun)
        (hslot : C11.lookupSlot act 3 = some slI.aid) :
        ⊢ ROEval (GF := GF) ⊤ act (.load (.int tInt) (.localAddr 3)) (.ofInt tInt (Int.ofNat k))
            (Var slI (.specified (.int tInt (Int.ofNat k)))) := by
      simpa only [hdI] using roEval_load_var_int act slI tInt (Int.ofNat k) sumArrayExFun
        htI hfn (by rw [hdI]; exact hslot) (by rw [hdI]; rfl)
    iapply wp_expr_ro amLoop _ _
    iapply wpΔ_binOp_ro amLoop .lt tInt _ _ (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 4)
      (.ofInt tInt (if Int.ofNat k < 4 then 1 else 0)) _ iprop(True)
      (evalTermBinOp_lt_int (Int.ofNat k) 4 hk_ir (by decide))
      $$ HvarI [] [] [] [IH HlA Harr HvarT]
    · itrivial
    · iapply hloadI amLoop hfnL (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amLoop])
    · iapply roEval_val
    · iintro HvarI _
      dsimp only [finish]
      by_cases hlt : k < 4
      · have hcond : (if Int.ofNat k < 4 then (1 : Int) else 0) = 1 := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        rw [hcond]
        iapply wp_resume_branch_true amLoop 5 1 (.ofInt tInt 1) [] (fun _ => rfl)
        iintro !>
        c11_cfg
        let amBody : Activation := { amLoop with scopes := ⟨2, []⟩ :: amLoop.scopes }
        have hfnB : amBody.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
        have hsum_step : sumFirst k + arrElemVal k = sumFirst (k + 1) := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have hsum_ir : C11.inRange tInt (sumFirst k) = true := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have helem_ir : C11.inRange tInt (arrElemVal k) = true := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have hsum1_ir : C11.inRange tInt (sumFirst (k + 1)) = true := by
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
        have hadd_ok : C11.evalTermBinOp .add tInt (.ofInt tInt (sumFirst k)) (.ofInt tInt (arrElemVal k)) =
            .ok (.ofInt tInt (sumFirst (k + 1))) := by
          rw [← hsum_step]
          exact evalTermBinOp_add_int (sumFirst k) (arrElemVal k) hsum_ir helem_ir (by rwa [hsum_step])
        -- Split `ArraySlice` into two 1/2-share copies so `a[k]` reads from half 1 with zero case split!
        have hsmArr := ArraySliceFrom_split_merge (GF := GF) slA.aid amA (.declared arr4) 0 4 (encodeInt tInt) arrElemVal 0 4 (Qp.half 1) (Qp.half 1)
        rw [Qp.half_add_half 1] at hsmArr
        unfold ArraySlice at *
        icases hsmArr.mp $$ Harr with ⟨Harr1, Harr2⟩
        -- Block 5: total = total + a[k];
        have hloadT : ⊢ ROEval (GF := GF) ⊤ amBody (.load (.int tInt) (.localAddr 2)) (.ofInt tInt (sumFirst k))
            (Var slT (.specified (.int tInt (sumFirst k)))) := by
          simpa only [hdT] using roEval_load_var_int amBody slT tInt (sumFirst k) sumArrayExFun
            htT hfnB (by rw [hdT]; rfl) (by rw [hdT]; rfl)
        iapply wp_store_ro_eval amBody (.int tInt) (slT.place G.prog.tagEnv).ptr (.specified (.int tInt (sumFirst (k + 1))))
          (.localAddr 2)
          (.binOp .add tInt (.load (.int tInt) (.localAddr 2))
            (.load (.int tInt) (.arrayShift (.arrayDecay (.localAddr 1)) (.load (.int tInt) (.localAddr 3)))))
          _ iprop(True)
          iprop(ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                Var slT (.specified (.int tInt (sumFirst k))) ∗
                Var slI (.specified (.int tInt (Int.ofNat k))))
          $$ [] [] [] [Harr1 Harr2 HvarT HvarI] [IH HlA]
        · rw [show (slT.place G.prog.tagEnv).ptr = C11.initialDeclaredPtr slT.aid (.int tInt) by simp [Slot.place, htT]]
          exact roEval_localAddr amBody 2 sumArrayExFun slT.aid (.int tInt) iprop(True) hfnB (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amBody, amLoop]) rfl
        · iintro ⟨Harr1, Harr2, HvarT, HvarI⟩
          iapply wpΔ_binOp_ro amBody .add tInt _ _ (.ofInt tInt (sumFirst k)) (.ofInt tInt (arrElemVal k))
            (.ofInt tInt (sumFirst (k + 1)))
            (Var slT (.specified (.int tInt (sumFirst k))))
            iprop(ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                  ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                  Var slI (.specified (.int tInt (Int.ofNat k))))
            hadd_ok $$ HvarT [Harr1 Harr2 HvarI] [] [] []
          · iframe Harr1 Harr2 HvarI
          · iapply hloadT
          · iintro ⟨Harr1, Harr2, HvarI⟩
            iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
            iintro !>
            have hbl := wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
              (.expr amBody (.load (.int tInt)))
              (.expr amBody (.arrayShift (.arrayDecay (.localAddr 1)) (.load (.int tInt) (.localAddr 3))) [])
              (Φ := fun v => iprop(⌜v = .ofInt tInt (arrElemVal k)⌝ ∗
                ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 ∗
                Var slI (.specified (.int tInt (Int.ofNat k)))))
            dsimp only [plug, List.nil_append] at hbl; iapply hbl
            -- Extract slot 0 from `Harr2` and split in two quarters as liveness witnesses for `arrayDecay`/`arrayShift`
            icases (ArraySliceFrom_acc slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 0 (by omega) (by omega)) $$ Harr2
              with ⟨Hs0w, Hclose0⟩
            have hsm0 := Slice_split_merge (GF := GF) slA.aid 0 amA (.declared arr4) (encodeInt tInt (arrElemVal 0)) (Qp.half (Qp.half 1)) (Qp.half (Qp.half 1))
            rw [Qp.half_add_half (Qp.half 1)] at hsm0
            icases hsm0.mp $$ Hs0w with ⟨Hs0a, Hs0b⟩
            iapply wpΔ_arrayShift_ro_sep amBody _ _ (pElem 0) (pElem k) tInt (Int.ofNat k)
              slA.aid 0 (Qp.half (Qp.half 1)) amA (.declared arr4) (encodeInt tInt (arrElemVal 0))
              (Slice slA.aid 0 (Qp.half (Qp.half 1)) amA (.declared arr4) (encodeInt tInt (arrElemVal 0)))
              (Var slI (.specified (.int tInt (Int.ofNat k))))
              (by rw [encodeInt_length]; decide) (hasA k hlt) $$ Hs0a HvarI Hs0b [] [] [Harr1 Hclose0]
            · iintro Ha
              iapply wpΔ_arrayDecay_ro amBody _ (C11.initialDeclaredPtr slA.aid arr4) (pElem 0)
                slA.aid 0 (Qp.half (Qp.half 1)) amA (.declared arr4) (encodeInt tInt (arrElemVal 0))
                (by rw [encodeInt_length]; decide) hadA (haddrA amBody hfnB (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amBody, amLoop])) $$ Ha
              iintro Ha'
              isplitr
              · ipureintro; rfl
              · iexact Ha'
            · iapply hloadI amBody hfnB (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amBody, amLoop])
            · iintro Hs0a HvarI Hs0b
              ihave Hs0w : Slice slA.aid 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt (arrElemVal 0)) $$ [Hs0a Hs0b]
              · iapply hsm0.mpr; iframe Hs0a Hs0b
              -- Symbolic index access into `Harr1` for ANY `k < 4` (ZERO case split!)
              icases (ArraySliceFrom_acc slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 k (by omega) (by omega)) $$ Harr1
                with ⟨HsK, HcloseK⟩
              ihave HptK : PointsTo amA (.declared arr4) (pElem k) (.int tInt) (Qp.half 1) (.specified (.int tInt (arrElemVal k))) $$ [HsK]
              · unfold PointsTo; iexists slA.aid, k * 4, encodeInt tInt (arrElemVal k)
                isplitr; · ipureintro; exact ⟨hvtaE k hlt, by rw [encodeInt_length, hsz4]; rfl, represents_int_ok G.prog.tagEnv tInt (arrElemVal k) helem_ir⟩
                rw [Nat.zero_add]; iexact HsK
              iapply wpΔ_load_int amBody amA (.declared arr4) (pElem k) tInt (Qp.half 1) (arrElemVal k) [] $$ HptK
              iintro !> HptK'; c11_val
              unfold PointsTo; icases HptK' with ⟨%a', %o', %bs', %⟨hv', _, hr'⟩, HsK'⟩
              have huniq := validTypedAccess_unique_loc hv' (hvtaE k hlt)
              have ha_eq : a' = slA.aid := huniq.1
              have ho_eq : o' = k * 4 := huniq.2.1
              subst ha_eq ho_eq
              have := rep_int_bytes hr'; subst bs'
              ihave Harr1' : ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 $$ [HcloseK HsK']
              · have hfun : (fun j => if j = k then arrElemVal k else arrElemVal j) = arrElemVal := by funext j; split <;> simp_all
                have heq : ArraySliceFrom (GF := GF) slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 =
                    ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) (fun j => if j = k then arrElemVal k else arrElemVal j) 0 4 := by rw [hfun]
                rw [heq]
                iapply HcloseK $$ %(arrElemVal k) [HsK']
                rw [Nat.zero_add]; iexact HsK'
              ihave Harr2' : ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 $$ [Hclose0 Hs0w]
              · have hfun : (fun j => if j = 0 then arrElemVal 0 else arrElemVal j) = arrElemVal := by funext j; split <;> simp_all
                have heq : ArraySliceFrom (GF := GF) slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) arrElemVal 0 4 =
                    ArraySliceFrom slA.aid amA (.declared arr4) 0 4 (Qp.half 1) (encodeInt tInt) (fun j => if j = 0 then arrElemVal 0 else arrElemVal j) 0 4 := by rw [hfun]
                rw [heq]
                iapply Hclose0 $$ %(arrElemVal 0) [Hs0w]
                rw [Nat.zero_mul, Nat.zero_add]; iexact Hs0w
              isplitr; · ipureintro; rfl
              iframe Harr1' Harr2' HvarI
          · iintro HvarT' ⟨Harr1', Harr2', HvarI'⟩
            isplitr; · ipureintro; rfl
            iframe Harr1' Harr2' HvarT' HvarI'
        · itrivial
        · iframe Harr1 Harr2 HvarT HvarI
        · iintro _ ⟨Harr1, Harr2, HvarT, HvarI⟩
          ihave Harr' : ArraySlice slA.aid amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arrElemVal $$ [Harr1 Harr2]
          · unfold ArraySlice; iapply hsmArr.mpr; iframe Harr1 Harr2
          -- Update `Var slT` cleanly (keep `Var slI` folded!)
          have hroTf' : slT.ro = false := hroT
          ihave ⟨HlT, HwT⟩ : SlotLife slT ∗ (slT.place G.prog.tagEnv ↦[.int tInt] ObjVal.int tInt (sumFirst k)) $$ [HvarT]
          · unfold Var VarPts; simp only [htT, hroTf', Bool.false_eq_true, ↓reduceIte]; iexact HvarT
          c11_store HwT
          c11_val
          c11_step
          ihave HvarT1 : Var slT (.specified (.int tInt (sumFirst (k + 1)))) $$ [HlT HwT]
          · unfold Var VarPts; simp only [htT, hroTf', Bool.false_eq_true, ↓reduceIte]; iframe HlT HwT
          -- Pop empty scope 2, go to Block 4: i = i + 1;
          dsimp only [amLoop]
          c11_pop_scope
          c11_cfg
          have hk1_ir : C11.inRange tInt (Int.ofNat (k + 1)) = true := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
          have hinc_ok : C11.evalTermBinOp .add tInt (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 1) =
              .ok (.ofInt tInt (Int.ofNat (k + 1))) := by
            simpa using evalTermBinOp_add_int (Int.ofNat k) 1 hk_ir (by decide) (by simpa using hk1_ir)
          iapply wp_store_ro_eval amLoop (.int tInt) (slI.place G.prog.tagEnv).ptr (.specified (.int tInt (Int.ofNat (k + 1))))
            (.localAddr 3) (.binOp .add tInt (.load (.int tInt) (.localAddr 3)) (.val (.ofInt tInt 1)))
            _ iprop(True) (Var slI (.specified (.int tInt (Int.ofNat k))))
            $$ [] [] [] HvarI [IH HlA Harr' HvarT1]
          · rw [show (slI.place G.prog.tagEnv).ptr = C11.initialDeclaredPtr slI.aid (.int tInt) by simp [Slot.place, htI]]
            exact roEval_localAddr amLoop 3 sumArrayExFun slI.aid (.int tInt) iprop(True) hfnL (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amLoop]) rfl
          · iintro HvarI
            iapply wpΔ_binOp_ro amLoop .add tInt _ _ (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 1)
              (.ofInt tInt (Int.ofNat (k + 1))) _ iprop(True) hinc_ok $$ HvarI [] [] [] []
            · itrivial
            · iapply hloadI amLoop hfnL (by simp [C11.lookupSlot, C11.lookupSlotInScopes, amLoop])
            · iapply roEval_val
            · iintro HvarI _
              isplitr
              · ipureintro; rfl
              · iexact HvarI
          · itrivial
          · iintro _ HvarI
            have hroIf' : slI.ro = false := hroI
            ihave ⟨HlI, HwI⟩ : SlotLife slI ∗ (slI.place G.prog.tagEnv ↦[.int tInt] ObjVal.int tInt (Int.ofNat k)) $$ [HvarI]
            · unfold Var VarPts; simp only [htI, hroIf', Bool.false_eq_true, ↓reduceIte]; iexact HvarI
            iapply wp_store_writable amLoop (slI.place G.prog.tagEnv) (.int tInt)
              (.specified (.int tInt (Int.ofNat k))) (.specified (.int tInt (Int.ofNat (k + 1))))
              (encodeInt tInt (Int.ofNat (k + 1))) []
              (encodeObj_int_ok G.prog.tagEnv tInt (Int.ofNat (k + 1)) hk1_ir)
              (by rw [encodeInt_length, hsz4]; rfl)
              (represents_int_ok G.prog.tagEnv tInt (Int.ofNat (k + 1)) hk1_ir) $$ HwI
            iintro !> HwI
            c11_val
            ihave HvarI1 : Var slI (.specified (.int tInt (Int.ofNat (k + 1)))) $$ [HlI HwI]
            · unfold Var VarPts; simp only [htI, hroIf', Bool.false_eq_true, ↓reduceIte]; iframe HlI HwI
            iapply wp_resume_stmt_next
            iintro !>
            iapply wp_transfer_block amLoop 2 [] sumArrayExFun sumArrayExFun.blocks[2] hfnL rfl rfl
            iintro !>
            iapply IH
            iexists (k + 1); isplitr; · ipureintro; omega
            iframe HlA Harr' HvarT1 HvarI1
      · -- Exit loop: k = 4, sumFirst 4 = 100
        have hk4 : k = 4 := by omega
        subst hk4
        have hcond : (if Int.ofNat 4 < 4 then (1 : Int) else 0) = 0 := by decide
        rw [hcond]
        iapply wp_resume_branch_false amLoop 5 1 (.ofInt tInt 0) [] (fun _ => rfl)
        iintro !>
        dsimp only [amLoop]
        c11_pop_scope
        c11_cfg
        dsimp only [sumFirst]
        have hretLoad : ⊢ ROEval (GF := GF) ⊤ am1 (.load (.int tInt) (.localAddr 2)) (.ofInt tInt 100)
            (Var slT (.specified (.int tInt 100))) := by
          simpa only [hdT] using roEval_load_var_int am1 slT tInt 100 sumArrayExFun
            htT hfn1 (by rw [hdT]; rfl) (by rw [hdT]; rfl)
        iapply wp_expr_ro am1 _ _
        iapply (wpΔ_wand (Φ := fun v => iprop(⌜v = Val.ofInt tInt 100⌝ ∗ Var slT (.specified (.int tInt 100))))) $$ [HvarT] [HlA Harr]
        · iapply hretLoad $$ HvarT
        · iintro %vr ⟨%hvr, HvarT⟩
          subst hvr
          -- Reassemble `VarRaw`/`FullBlock` for `slA` from `ArraySlice` using `arraySliceFrom_merge_succ`!
          obtain ⟨bsAll, hbsLen, hmerge⟩ := arraySliceFrom_merge_succ (GF := GF) slA.aid amA (.declared arr4) arrElemVal 3 0
          ihave HsAll : Slice slA.aid 0 1 amA (.declared arr4) bsAll $$ [Harr]
          · unfold ArraySlice; iapply hmerge $$ Harr
          ihave HfbA : FullBlock slA.aid amA (.declared arr4) $$ [HsAll]
          · unfold FullBlock; iexists bsAll; isplitr; · ipureintro; rw [hbsLen, hszA_eq]
            iexact HsAll
          dsimp only [am1, finish]
          c11_return
          -- Pop final `slA` via `wp_transfer_pop_slot` using merged `FullBlock`
          iapply wp_transfer_pop_slot ⟨some 0, [⟨1, [(1, slA.aid)]⟩], []⟩ 1 slA.did slA.aid [] []
            (.ret (.ofInt tInt 100)) [] sumArrayExFun [] arr4 amA (.declared arr4)
            (by rw [hszA_eq]; decide) hfn1 (by simp [hdA]) rfl Nat.zero_lt_one $$ [HlA] HfbA
          · rw [← htA]; iapply slotLife_to_stackAlloc $$ HlA
          · iintro !>
            c11_pures
            ipureintro; rfl
  · iexists 0
    isplitr
    · ipureintro; omega
    · dsimp only [sumFirst]; iframe HlA Harr HvarT HvarI

theorem sum_array_adequate (cfg : Config) (σ0 : State)
    (hinit : initState sumArrayExProg cfg = .ok σ0) :
    adequate Iris.Stuckness.NotStuck (callMain sumArrayExProg) σ0 (fun v _ => v = .ofInt tInt 100) := by
  apply c11_adequacy_C11S sumArrayExProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, sumArrayExMainFun) := by rw [hprog]; rfl
  have hlkS : C11.lookupFunByName G.prog "sum_array" = some (0, sumArrayExFun) := by rw [hprog]; rfl
  unfold callMain
  c11_cfg
  c11_step; c11_step
  iapply wp_call_direct_apply ⟨some 1, [⟨3, []⟩], []⟩ "sum_array" 0 sumArrayExFun
    none _ (fun v => iprop(⌜v = .ofInt tInt 100⌝)) hlkS rfl rfl
  · c11_step
    iapply sum_array_spec hprog
  · iintro %v %hv
    subst hv
    dsimp only [finish]
    c11_return
    c11_pures
    c11_val
    ipureintro; rfl

end Examples.SumArray

#print axioms Examples.SumArray.sumArrayExProg_lower
#print axioms Examples.SumArray.sumArrayExProg_wf
#print axioms Examples.SumArray.sum_array_spec
#print axioms Examples.SumArray.sum_array_adequate
