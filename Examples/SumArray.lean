module

public import Examples.Common

@[expose] public section

/-!
# Example: `sum_array.c` — Array `for`-Loop Invariant

Loads `examples/sum_array.c` via `#c11_load_c`, proves `sum_array_spec` using
`ArraySlice`, `c11_eval` (automatic `arrayDecay`/`arrayShift` and symbolic
`ArraySlice` reads), `c11_store` (direct `Slice` element initialization and
self-updating `total = total + a[k]` with zero manual splitting), `c11_loop`,
`c11_return`, and derives `sum_array_adequate` showing `main()` returns `100`.
-/

namespace Examples.SumArray

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (callMain evalTermBinOp_add_int)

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
  have hsz16 : C11.sizeof G.prog.tagEnv arr4 = 16 := by rw [htag]; decide
  have hentry : sumArrayExFun.entry = 10 := rfl
  istart
  rw [hentry]
  c11_cfg
  c11_alloc_locals [HrawA, HrawT]
  rename_i aid_1 aid_2
  c11_cfg
  let slA : Slot := ⟨1, aid_1, arr4, false⟩
  let slT : Slot := ⟨2, aid_2, .int tInt, false⟩
  let am1 : Activation := ⟨some 0, [⟨1, [(2, aid_2), (1, aid_1)]⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
  ihave ⟨HlA, HsA⟩ : SlotLife slA ∗ Slice slA.aid 0 1 (slA.meta G.prog.tagEnv) (.declared arr4)
      (List.replicate (C11.sizeof G.prog.tagEnv arr4) .unspec) $$ [HrawA]
  · unfold VarRaw; iexact HrawA
  let amA : AllocMeta := slA.meta G.prog.tagEnv
  have hszA_eq : amA.size = 16 := by simp [amA, Slot.meta, slA, hsz16]
  have hroAmA : amA.readOnly = false := by simp [amA, Slot.meta, slA]
  have horigA : amA.origin = .declared arr4 := by simp [amA, Slot.meta, slA]
  -- Split 16-byte array Slice into four 4-byte element Slices
  have hsp0 := Slice_split_at (GF := GF) slA.aid 0 1 amA (.declared arr4) (List.replicate 16 .unspec) 4
  rw [show (List.replicate 16 MemByte.unspec).take 4 = List.replicate 4 .unspec from rfl,
      show (List.replicate 16 MemByte.unspec).drop 4 = List.replicate 12 .unspec from rfl,
      show (0 : Nat) + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp0
  ihave HsA16 : Slice slA.aid 0 1 amA (.declared arr4) (List.replicate 16 .unspec) $$ [HsA]
  · simp only [hsz16]; iexact HsA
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
  -- Blocks 10, 9, 8, 7: initialize a[0..3] = {10, 20, 30, 40} directly via `c11_store`
  c11_store Hs0; c11_step
  c11_cfg; c11_store Hs1; c11_step
  c11_cfg; c11_store Hs2; c11_step
  c11_cfg; c11_store Hs3; c11_step
  -- Bundle a[0..3] into `ArraySlice`
  ihave Harr : ArraySlice slA.aid amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arrElemVal $$ [Hs0 Hs1 Hs2 Hs3]
  · simp only [ArraySlice, ArraySliceFrom, arrElemVal, Nat.zero_add]
    iframe Hs0 Hs1 Hs2 Hs3
  -- Block 6: int total = 0;
  c11_cfg; c11_eval; c11_init as HvarT
  -- Enter scope 3: int i = 0;
  c11_cfg
  c11_alloc_locals [HrawI]
  rename_i aid_3
  c11_cfg; c11_eval; c11_init as HvarI
  let slI : Slot := ⟨3, aid_3, .int tInt, false⟩
  let amLoop : Activation := ⟨some 0, [⟨3, [(3, aid_3)]⟩, ⟨1, [(2, aid_2), (1, aid_1)]⟩], []⟩
  have hfnL : amLoop.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
  -- Loop invariant using `ArraySlice` + `Var` (zero 4-way case split)
  let Inv : IProp GF := iprop(
    ∃ k : Nat, ⌜k ≤ 4⌝ ∗
      SlotLife slA ∗
      ArraySlice slA.aid amA (.declared arr4) 0 4 1 (encodeInt tInt) 4 arrElemVal ∗
      Var slT (.specified (.int tInt (sumFirst k))) ∗
      Var slI (.specified (.int tInt (Int.ofNat k))))
  c11_step
  c11_loop Inv
  · iintro IH HI
    icases HI with ⟨%k, %hk, HlA, Harr, HvarT, HvarI⟩
    c11_cfg
    have hk_ir : C11.inRange tInt (Int.ofNat k) = true := by
      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl <;> decide
    c11_eval
    c11_branch hlt
    · -- Continue loop: k < 4
      have hlt_k : k < 4 := Int.ofNat_lt.mp hlt
      c11_step; c11_cfg
      have hsum_step : sumFirst k + arrElemVal k = sumFirst (k + 1) := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hsum_ir : C11.inRange tInt (sumFirst k) = true := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have helem_ir : C11.inRange tInt (arrElemVal k) = true := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hsum1_ir : C11.inRange tInt (sumFirst (k + 1)) = true := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      have hsum_add_ir : C11.inRange tInt (sumFirst k + arrElemVal k) = true := by
        rw [hsum_step]; exact hsum1_ir
      -- Block 5: total = total + a[k];
      c11_store HvarT
      c11_step
      -- Pop empty scope 2, go to Block 4: i = i + 1;
      c11_pop_scope
      c11_cfg
      have hk1_ir : C11.inRange tInt (Int.ofNat k + 1) = true := by
        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
      c11_store HvarI
      c11_step
      iapply wp_transfer_block amLoop 2 [] sumArrayExFun sumArrayExFun.blocks[2] hfnL rfl rfl
      iintro !>
      iapply IH
      iexists (k + 1); isplitr; · ipureintro; omega
      rw [hsum_step, show Int.ofNat (k + 1) = Int.ofNat k + 1 from rfl]
      iframe HlA Harr HvarT HvarI
    · -- Exit loop: k = 4, sumFirst 4 = 100
      have hge_k : ¬ k < 4 := fun h => hlt (Int.ofNat_lt.mpr h)
      have hk4 : k = 4 := by omega
      subst hk4
      c11_pop_scope
      c11_cfg
      dsimp only [sumFirst]
      c11_eval
      -- Reassemble `FullBlock` for `slA` from `ArraySlice` using `arraySliceFrom_merge_succ`
      obtain ⟨bsAll, hbsLen, hmerge⟩ := arraySliceFrom_merge_succ (GF := GF) slA.aid amA (.declared arr4) arrElemVal 3 0
      ihave HsAll : Slice slA.aid 0 1 amA (.declared arr4) bsAll $$ [Harr]
      · unfold ArraySlice; iapply hmerge $$ Harr
      ihave HfbA : FullBlock slA.aid amA (.declared arr4) $$ [HsAll]
      · unfold FullBlock; iexists bsAll; isplitr; · ipureintro; rw [hbsLen, hszA_eq]
        iexact HsAll
      c11_return
      iapply wp_transfer_pop_slot ⟨some 0, [⟨1, [(1, slA.aid)]⟩], []⟩ 1 slA.did slA.aid [] []
        (.ret (.ofInt tInt 100)) [] sumArrayExFun [] arr4 amA (.declared arr4)
        (by rw [hszA_eq]; decide) hfn1 (by simp [slA]) rfl Nat.zero_lt_one $$ [HlA] HfbA
      · iapply slotLife_to_stackAlloc $$ HlA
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
