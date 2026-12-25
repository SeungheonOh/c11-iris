module

public import Examples.Common

@[expose] public section

/-!
# Example: `binary_search.c` — Symbolic-Length Binary Search

Loads `examples/binary_search.c` via `#c11_load_c` and verifies:
- `binary_search_spec`: parametric over arbitrary symbolic length `n`, arbitrary
  fractional permission `q : Qp`, any sorted `arr : Nat → Int`, and any target
  `target : Int`. Preserves `ArraySlice` unchanged and returns either a valid
  index `idx < n` with `arr idx = target`, or `-1` when `target` does not occur
  in `[0, n)`.
- `binary_search_adequate`: closed, Iris-free adequacy theorem proving `main()`
  returns `51` (`5 * 10 + (-1 + 2)`).
-/

namespace Examples.BinarySearch

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (callMain)

#c11_load_c binSearchProg "examples/binary_search.c"

/-- Pure sortedness predicate over the first `n` elements of `arr`. -/
def SortedOn (arr : Nat → Int) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → arr i ≤ arr j

/-- Pure postcondition for `binary_search`. -/
def SearchPost (arr : Nat → Int) (n : Nat) (target : Int) (v : Val) : Prop :=
  (∃ idx : Nat, idx < n ∧ arr idx = target ∧ v = Val.ofInt tInt (Int.ofNat idx)) ∨
  ((∀ i, i < n → arr i ≠ target) ∧ v = Val.ofInt tInt (-1))

/-- Pure sortedness exclusion lemmas for the binary-search invariant. -/
theorem search_go_right {arr : Nat → Int} {n lo hi mid : Nat} {target : Int}
    (hsort : SortedOn arr n) (hhi : hi ≤ n) (hlo_mid : lo ≤ mid) (hmid_hi : mid < hi)
    (habs : ∀ i, i < n → (i < lo ∨ hi ≤ i) → arr i ≠ target)
    (hlt : arr mid < target) :
    ∀ i, i < n → (i < mid + 1 ∨ hi ≤ i) → arr i ≠ target := by
  intro i hi_n hside heq
  rcases hside with hleft | hright
  · by_cases h1 : i < lo
    · exact habs i hi_n (.inl h1) heq
    · have hle : arr i ≤ arr mid := by
        by_cases h2 : i = mid
        · subst h2; exact Int.le_refl _
        · exact hsort i mid (by omega) (by omega)
      omega
  · exact habs i hi_n (.inr hright) heq

theorem search_go_left {arr : Nat → Int} {n lo hi mid : Nat} {target : Int}
    (hsort : SortedOn arr n) (_hhi : hi ≤ n) (hlo_mid : lo ≤ mid) (hmid_hi : mid < hi)
    (habs : ∀ i, i < n → (i < lo ∨ hi ≤ i) → arr i ≠ target)
    (hgt : arr mid > target) :
    ∀ i, i < n → (i < lo ∨ mid ≤ i) → arr i ≠ target := by
  intro i hi_n hside heq
  rcases hside with hleft | hright
  · exact habs i hi_n (.inl hleft) heq
  · by_cases h1 : hi ≤ i
    · exact habs i hi_n (.inr h1) heq
    · have hle : arr mid ≤ arr i := by
        by_cases h2 : i = mid
        · subst h2; exact Int.le_refl _
        · exact hsort mid i (by omega) hi_n
      omega

private theorem inRange_tULong_of_le (k : Nat) (hk : k ≤ 2147483647) :
    C11.inRange tULong (Int.ofNat k) = true := by
  unfold C11.inRange
  refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
  · exact decide_eq_true (by
      rw [show C11.intMin tULong = 0 by decide, show Int.ofNat k = (k : Int) from rfl]; omega)
  · exact decide_eq_true (by
      rw [show C11.intMax tULong = 18446744073709551615 by decide, show Int.ofNat k = (k : Int) from rfl]; omega)

private theorem inRange_tInt_of_le (k : Nat) (hk : k ≤ 2147483647) :
    C11.inRange tInt (Int.ofNat k) = true := by
  unfold C11.inRange
  refine Bool.and_eq_true _ _ |>.mpr ⟨?_, ?_⟩
  · exact decide_eq_true (by
      rw [show C11.intMin tInt = -2147483648 by decide, show Int.ofNat k = (k : Int) from rfl]; omega)
  · exact decide_eq_true (by
      rw [show C11.intMax tInt = 2147483647 by decide, show Int.ofNat k = (k : Int) from rfl]; omega)

section Spec

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- General specification for `int binary_search(const int *arr, size_t n, int target)`.
    Works for any symbolic length `n ≤ 2147483647`, any fractional permission `q : Qp`,
    and any sorted `arr : Nat → Int`, preserving `ArraySlice` unchanged. -/
theorem binary_search_spec (hprog : G.prog = binSearchProg)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (q : Qp) (n : Nat) (arr : Nat → Int) (target : Int)
    (hdom : C11.SubobjDomain)
    (hd : C11.resolveDomain G.prog.tagEnv hdom =
      some { base := 0, elem := .int tInt, stride := 4, count := n })
    (hvta : ∀ i, i < n →
      validTypedAccess G.prog.tagEnv am Eeff (.obj aid hdom i) (.int tInt) aid (i * 4))
    (hn_bound : n ≤ 2147483647)
    (htgt_ir : C11.inRange tInt target = true)
    (hvals_ir : ∀ i, i < n → C11.inRange tInt (arr i) = true)
    (hsort : SortedOn arr n)
    (Φ : Val → IProp GF) :
    ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr -∗
    (∀ v : Val, ⌜SearchPost arr n target v⌝ -∗
      ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr -∗ Φ v) -∗
    WP (binSearchProg_entry_binary_search
          (.ofPtr (.obj aid hdom 0)) (.ofInt tULong (Int.ofNat n)) (.ofInt tInt target))
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Harr HΦ
  dsimp only [binSearchProg_entry_binary_search]
  have hn_ir : C11.inRange tULong (Int.ofNat n) = true := inRange_tULong_of_le n hn_bound
  c11_enter_fn [HvarArr, HvarN, HvarTgt] [HrawLo, HrawHi]
  -- size_t lo = 0; size_t hi = n;
  c11_eval; c11_init as HvarLo
  c11_cfg; c11_eval; c11_init as HvarHi
  rename_i aid_arr aid_n aid_tgt aid_lo aid_hi
  let slArr : Slot := ⟨1, aid_arr, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.int tInt), false⟩
  let slN : Slot := ⟨2, aid_n, .int tULong, false⟩
  let slTgt : Slot := ⟨3, aid_tgt, .int tInt, false⟩
  let slLo : Slot := ⟨4, aid_lo, .int tULong, false⟩
  let slHi : Slot := ⟨5, aid_hi, .int tULong, false⟩
  c11_cfg_step
  let Inv : IProp GF := iprop(
    ∃ (lo hi : Nat),
      ⌜lo ≤ hi ∧ hi ≤ n ∧ (∀ i, i < n → (i < lo ∨ hi ≤ i) → arr i ≠ target)⌝ ∗
      ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr ∗
      Var slArr (.specified (.ptr (.obj aid hdom 0))) ∗
      Var slN (.specified (.int tULong (Int.ofNat n))) ∗
      Var slTgt (.specified (.int tInt target)) ∗
      Var slLo (.specified (.int tULong (Int.ofNat lo))) ∗
      Var slHi (.specified (.int tULong (Int.ofNat hi))) ∗
      (∀ v : Val, ⌜SearchPost arr n target v⌝ -∗
        ArraySlice (GF := GF) aid am Eeff 0 4 q (encodeInt tInt) n arr -∗ Φ v))
  c11_loop Inv
  · iintro IH ⟨%lo, %hi, %⟨hlo_hi, hhi_n, habs⟩, Harr, HvarArr, HvarN, HvarTgt, HvarLo, HvarHi, HΦ⟩
    have hlo_ir : C11.inRange tULong (Int.ofNat lo) = true := inRange_tULong_of_le lo (by omega)
    have hhi_ir : C11.inRange tULong (Int.ofNat hi) = true := inRange_tULong_of_le hi (by omega)
    -- while (lo < hi)
    c11_cfg; c11_eval
    c11_branch hlt
    · -- Continue loop: lo < hi
      have hlt_nat : lo < hi := Int.ofNat_lt.mp hlt
      generalize hmid_def : lo + (hi - lo) / 2 = mid
      have hmid_lo : lo ≤ mid := by omega
      have hmid_hi : mid < hi := by omega
      have hmid_n : mid < n := by omega
      have hsub : Int.ofNat hi - Int.ofNat lo = Int.ofNat (hi - lo) := by
        change (hi : Int) - (lo : Int) = ((hi - lo : Nat) : Int); omega
      have hdiv : Int.ofNat (hi - lo) / (2 : Int) = Int.ofNat ((hi - lo) / 2) :=
        (Int.natCast_ediv (hi - lo) 2).symm
      have hdiff_ir : C11.inRange tULong (Int.ofNat hi - Int.ofNat lo) = true := by
        rw [hsub]
        exact inRange_tULong_of_le (hi - lo) (by omega)
      have hdiv_ir : C11.inRange tULong ((Int.ofNat hi - Int.ofNat lo) / 2) = true := by
        rw [hsub, hdiv]
        exact inRange_tULong_of_le ((hi - lo) / 2) (by omega)
      have hmid_eq : Int.ofNat lo + (Int.ofNat hi - Int.ofNat lo) / 2 = Int.ofNat mid := by
        rw [hsub, hdiv]
        change (lo : Int) + (((hi - lo) / 2 : Nat) : Int) = (mid : Int)
        omega
      have hmid_ir : C11.inRange tULong (Int.ofNat mid) = true := inRange_tULong_of_le mid (by omega)
      have hmid_expr_ir : C11.inRange tULong (Int.ofNat lo + (Int.ofNat hi - Int.ofNat lo) / 2) = true := by
        rw [hmid_eq]; exact hmid_ir
      have hmid_int_ir : C11.inRange tInt (Int.ofNat mid) = true := inRange_tInt_of_le mid (by omega)
      have hx_ir : C11.inRange tInt (arr mid) = true := hvals_ir mid hmid_n
      c11_cfg_step
      c11_alloc_locals [HrawMid, HrawX]
      -- size_t mid = lo + (hi - lo) / 2;
      c11_cfg; c11_eval; c11_init as HvarMid
      rw [hmid_eq]
      have hvta_mid : validTypedAccess G.prog.tagEnv am Eeff (.obj aid hdom mid) (.int tInt) aid (mid * 4) :=
        hvta mid hmid_n
      -- int x = arr[mid];
      c11_cfg; c11_eval; c11_init as HvarX
      -- if (x < target)
      c11_cfg; c11_eval
      c11_branch hxt
      · -- lo = mid + 1;
        c11_step
        c11_cfg_step
        c11_cfg_step
        have h1_ir : C11.inRange tULong 1 = true := by decide
        have hmid1_ir : C11.inRange tULong (Int.ofNat mid + 1) = true := by
          rw [show Int.ofNat mid + 1 = Int.ofNat (mid + 1) from rfl]
          exact inRange_tULong_of_le (mid + 1) (by omega)
        c11_store HvarLo
        clear h1_ir hmid1_ir
        rw [show Int.ofNat mid + 1 = Int.ofNat (mid + 1) from rfl]
        c11_cfg_step
        c11_pop_scope
        c11_pop_scope
        c11_cfg_step
        iapply IH
        iexists (mid + 1), hi
        isplitr
        · ipureintro
          exact ⟨by omega, hhi_n, search_go_right hsort hhi_n hmid_lo hmid_hi habs hxt⟩
        iframe Harr HvarArr HvarN HvarTgt HvarLo HvarHi HΦ
      · -- else if (x > target)
        c11_step; c11_cfg; c11_eval
        c11_branch hxgt
        · -- hi = mid;
          c11_step; c11_cfg; c11_store HvarHi
          c11_cfg_step
          c11_pop_scope
          c11_pop_scope
          c11_cfg_step
          iapply IH
          iexists lo, mid
          isplitr
          · ipureintro
            exact ⟨hmid_lo, by omega, search_go_left hsort hhi_n hmid_lo hmid_hi habs hxgt⟩
          iframe Harr HvarArr HvarN HvarTgt HvarLo HvarHi HΦ
        · -- else: arr[mid] = target, return (int)mid;
          have heq : arr mid = target := by omega
          c11_step; c11_cfg; c11_eval; c11_return; c11_val
          iapply HΦ $$ %_ %(.inl ⟨mid, hmid_n, heq, rfl⟩) Harr
    · -- Exit loop: lo = hi, target absent
      have hge_nat : hi ≤ lo := Int.ofNat_le.mp (Int.not_lt.mp hlt)
      have hnot : ∀ i, i < n → arr i ≠ target := fun i hi_n => habs i hi_n (by omega)
      c11_cfg; c11_eval; c11_return; c11_val
      iapply HΦ $$ %_ %(.inr ⟨hnot, rfl⟩) Harr
  · iexists 0, n
    isplitr
    · ipureintro; exact ⟨Nat.zero_le n, Nat.le_refl n, fun i hi h => by omega⟩
    iframe Harr HvarArr HvarN HvarTgt HvarLo HvarHi HΦ

end Spec

/-- Closed, Iris-free adequacy theorem for `binary_search.c`: `main()` returns `51`. -/
theorem binary_search_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState binSearchProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain binSearchProg) σ0
        (fun v _ => v = .ofInt tInt 51) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S binSearchProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz28 : C11.sizeof G.prog.tagEnv (.array (.int tInt) (some 7)) = 28 := by rw [htag]; decide
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, binSearchProg_fn_main) := by rw [hprog]; rfl
  let arrVal : Nat → Int
    | 0 => 2 | 1 => 5 | 2 => 8 | 3 => 12 | 4 => 16 | 5 => 23 | _ => 38
  have hsort : SortedOn arrVal 7 := by
    intro i j hij hj
    have hcases : i < 6 ∧ j < 7 := by omega
    have hi := hcases.1
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | omega | decide
  have hvals_ir : ∀ i, i < 7 → C11.inRange tInt (arrVal i) = true := by
    intro i hi
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  unfold callMain
  iapply wp_call_direct_apply _ "main" 1 binSearchProg_fn_main none []
    (fun v => iprop(⌜v = .ofInt tInt 51⌝)) hlkM rfl rfl
  · dsimp only [binSearchProg_fn_main]
    c11_enter_fn [] [HrawArr, HrawI1, HrawI2]
    rename_i aid_arr aid_i1 aid_i2
    let arr7 : CType := .array (.int tInt) (some 7)
    let slArr : Slot := ⟨8, aid_arr, arr7, false⟩
    let amArr : AllocMeta := slArr.meta G.prog.tagEnv
    have hszArr : amArr.size = 28 := by simp [amArr, Slot.meta, slArr, arr7, hsz28]
    ihave ⟨HlArr, HsArr⟩ : SlotLife slArr ∗ Slice slArr.aid 0 1 amArr (.declared arr7)
        (List.replicate (C11.sizeof G.prog.tagEnv arr7) .unspec) $$ [HrawArr]
    · unfold VarRaw; iexact HrawArr
    ihave HsArr28 : Slice slArr.aid 0 1 amArr (.declared arr7) (List.replicate 28 .unspec) $$ [HsArr]
    · simp only [arr7, hsz28]; iexact HsArr
    c11_split_slice HsArr28 at [4, 4, 4, 4, 4, 4] as [Hs0, Hs1, Hs2, Hs3, Hs4, Hs5, Hs6]
    c11_store Hs0; c11_cfg
    c11_store Hs1; c11_cfg
    c11_store Hs2; c11_cfg
    c11_store Hs3; c11_cfg
    c11_store Hs4; c11_cfg
    c11_store Hs5; c11_cfg
    c11_store Hs6; c11_cfg
    ihave Harr : ArraySlice slArr.aid amArr (.declared arr7) 0 4 1 (encodeInt tInt) 7 arrVal
        $$ [Hs0 Hs1 Hs2 Hs3 Hs4 Hs5 Hs6]
    · simp only [ArraySlice, ArraySliceFrom, arrVal, Nat.zero_add]
      iframe Hs0 Hs1 Hs2 Hs3 Hs4 Hs5 Hs6
    have hdArr : C11.resolveDomain G.prog.tagEnv (.array arr7 []) =
        some { base := 0, elem := .int tInt, stride := 4, count := 7 } := by
      rw [htag]; decide
    have hvtaArr : ∀ i, i < 7 →
        validTypedAccess G.prog.tagEnv amArr (.declared arr7) (.obj slArr.aid (.array arr7 []) i) (.int tInt) slArr.aid (i * 4) := by
      intro i hi
      rw [htag]
      have hres : C11.resolvePath [] arr7 [] = some (0, .array (.int tInt) (some 7)) := by decide
      have hstep : C11.resolvePath [] arr7 ([] ++ [.index i]) = some (0 + i * C11.sizeof [] (.int tInt), .int tInt) :=
        resolvePath_append_index [] arr7 [] 0 (.int tInt) 7 i (by decide) hres hi
      have hsz : amArr.size = 28 := by rw [hszArr]
      have hsz4 : C11.sizeof [] (.int tInt) = 4 := by decide
      have hal4 : C11.alignof [] (.int tInt) = 4 := by decide
      have hv := validTypedAccess_array_elem (aid := slArr.aid)
        (.inl rfl) hres hi (by rw [hsz4]; decide)
        (by rw [hsz, hsz4]; omega)
        (by rw [hsz4, hal4]; change (0 + i * 4) % 4 = 0; omega) hstep
      simpa [hsz4] using hv
    -- int idx1 = binary_search(arr, 7, 23);
    c11_call (binary_search_spec hprog slArr.aid amArr (.declared arr7) 1 7 arrVal 23
      (.array arr7 []) hdArr hvtaArr (by decide) (by decide) hvals_ir hsort _) with [Harr]
    iintro %v1 %hp1 Harr
    have hv1 : v1 = Val.ofInt tInt 5 := by
      rcases hp1 with ⟨idx, hidx, harr, rfl⟩ | ⟨habs, _⟩
      · have h5 : idx = 5 := by
          rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [arrVal] at harr
          rfl
        subst h5; rfl
      · exact absurd rfl (habs 5 (by decide))
    subst hv1
    c11_init as HvarI1
    -- int idx2 = binary_search(arr, 7, 15);
    c11_cfg
    c11_call (binary_search_spec hprog slArr.aid amArr (.declared arr7) 1 7 arrVal 15
      (.array arr7 []) hdArr hvtaArr (by decide) (by decide) hvals_ir hsort _) with [Harr]
    iintro %v2 %hp2 Harr
    have hv2 : v2 = Val.ofInt tInt (-1) := by
      rcases hp2 with ⟨idx, hidx, harr, _⟩ | ⟨_, rfl⟩
      · rcases (show idx = 0 ∨ idx = 1 ∨ idx = 2 ∨ idx = 3 ∨ idx = 4 ∨ idx = 5 ∨ idx = 6 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [arrVal] at harr
      · rfl
    subst hv2
    c11_init as HvarI2
    -- return idx1 * 10 + (idx2 + 2);
    c11_cfg; c11_eval
    -- Reassemble FullBlock for arr so `c11_return` pops `(HlArr, HfbArr)` automatically
    dsimp only [ArraySlice, ArraySliceFrom, arrVal, Nat.zero_add]
    icases Harr with ⟨Hs0, Hs1, Hs2, Hs3, Hs4, Hs5, Hs6, _⟩
    c11_merge_fullblock [Hs0, Hs1, Hs2, Hs3, Hs4, Hs5, Hs6] as HfbArr
    c11_return; c11_val
    ipureintro; rfl
  · iintro %v %hv
    c11_val; ipureintro; exact hv

end Examples.BinarySearch

#print axioms Examples.BinarySearch.binSearchProg_lower
#print axioms Examples.BinarySearch.binSearchProg_wf
#print axioms Examples.BinarySearch.binary_search_spec
#print axioms Examples.BinarySearch.binary_search_adequate
