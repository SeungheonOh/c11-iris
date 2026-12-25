module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step

@[expose] public section

/-!
# Array, Slice & Loop Layout Tactics for C11 + Iris

Provides ergonomic tactics eliminating manual `ArraySliceFrom_acc`,
`funext j; split <;> simp_all`, `ArrayInitLoop` unfolding, and `Slice_split_at` /
`Slice_append` / `FullBlock` boilerplate:
- `c11_array_acc H at k as [Hs Hclose]` — extract element `k` from `ArraySlice` /
  `ArraySliceFrom` as `Hs` and closing wand `Hclose`.
- `c11_array_acc_same H at k as [Hs Hclose]` — extract element `k` keeping values unchanged.
- `c11_array_close Hclose with Hs` — restore `ArraySliceFrom`.
- `c11_array_init_step H as [Hslot Hclose]` — decompose `ArrayInitLoop ... k`.
- `c11_split_slice H at [sz1, ...] as [H1, H2, ...]` — split a contiguous `Slice`
  (including `List.replicate N .unspec` for padded structs/arrays) into sub-slices.
- `c11_merge_slices [H1, H2, ...] as Hout` — concatenate contiguous `Slice`s.
- `c11_merge_fullblock [H1, H2, ...] as Hfb` — concatenate contiguous `Slice`s and
  bundle them into `FullBlock aid am Eeff`.
-/

namespace C11.IrisLogic

section SliceLayoutHelpers

open Iris Iris.BI
open C11 (AllocId AllocMeta EffTypeState MemByte)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
local bi (IProp GF)

theorem Slice_split_at_eq (aid : AllocId) (start nextStart : Nat) (q : Qp)
    (am : AllocMeta) (E : EffTypeState) (bs xs ys : List MemByte)
    (hbs : bs = xs ++ ys) (hnext : start + xs.length = nextStart) :
    Slice (GF := GF) aid start q am E bs ⊢
      Slice aid start q am E xs ∗ Slice aid nextStart q am E ys := by
  subst hbs
  have h := (Slice_append (GF := GF) aid start q am E xs ys).mp
  rwa [hnext] at h

theorem Slice_split_replicate_k (aid : AllocId) (start k n : Nat) (q : Qp)
    (am : AllocMeta) (E : EffTypeState) (b : MemByte) (hle : k ≤ n) :
    Slice (GF := GF) aid start q am E (List.replicate n b) ⊢
      Slice aid start q am E (List.replicate k b) ∗
      Slice aid (start + k) q am E (List.replicate (n - k) b) := by
  have hrep_gen : ∀ a c : Nat, List.replicate (a + c) b = List.replicate a b ++ List.replicate c b := by
    intro a c; induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, List.cons_append, ih]
  have hrep : List.replicate n b = List.replicate k b ++ List.replicate (n - k) b := by
    rw [← hrep_gen, show k + (n - k) = n by omega]
  refine Slice_split_at_eq aid start (start + k) q am E (List.replicate n b)
    (List.replicate k b) (List.replicate (n - k) b) hrep ?_
  rw [List.length_replicate]

theorem Slice_merge_eq (aid : AllocId) (start nextStart : Nat) (q : Qp)
    (am : AllocMeta) (E : EffTypeState) (xs ys : List MemByte)
    (hnext : start + xs.length = nextStart) :
    Slice (GF := GF) aid start q am E xs -∗
    Slice aid nextStart q am E ys -∗
    Slice aid start q am E (xs ++ ys) := by
  iintro Hxs Hys
  iapply (Slice_append (GF := GF) aid start q am E xs ys).mpr
  rw [hnext]
  iframe Hxs Hys

theorem Slice_to_FullBlock_eq (aid : AllocId) (am : AllocMeta) (E : EffTypeState)
    (bs : List MemByte) (hlen : bs.length = am.size) :
    Slice (GF := GF) aid 0 1 am E bs ⊢ FullBlock aid am E := by
  iintro Hbs
  unfold FullBlock
  iexists bs
  isplitr; · ipureintro; exact hlen
  iexact Hbs

end SliceLayoutHelpers

/-- Extract element `k` from `ArraySlice` or `ArraySliceFrom` hypothesis `H`. -/
syntax "c11_array_acc" specPat "at" term "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_acc $h:specPat at $k:term as [$hs:ident $hc:ident]) =>
    `(tactic| (
      try unfold C11.IrisLogic.ArraySlice at *
      icases (C11.IrisLogic.ArraySliceFrom_acc _ _ _ _ _ _ _ _ _ _ $k (by c11_arith) (by c11_arith)) $$ $h
        with ⟨$hs:ident, $hc:ident⟩
      try dsimp only [Nat.zero_add] at $hs:ident $hc:ident))

/-- Extract element `k` from `ArraySlice` or `ArraySliceFrom` hypothesis `H`,
    with a closing wand specialized to restore the exact original array unchanged. -/
syntax "c11_array_acc_same" specPat "at" term "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_acc_same $h:specPat at $k:term as [$hs:ident $hc:ident]) =>
    `(tactic| (
      try unfold C11.IrisLogic.ArraySlice at *
      icases (C11.IrisLogic.ArraySliceFrom_acc_same _ _ _ _ _ _ _ _ _ _ $k (by c11_arith) (by c11_arith)) $$ $h
        with ⟨$hs:ident, $hc:ident⟩
      try dsimp only [Nat.zero_add] at $hs:ident $hc:ident))

/-- Step an `ArrayInitLoop` hypothesis `H` at index `k < len`, exposing slot `k`
    as a writable cell and returning a closing wand advancing the prefix to `k + 1`. -/
syntax "c11_array_init_step" specPat "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_init_step $h:specPat as [$hslot:ident $hc:ident]) =>
    `(tactic| (
      icases (C11.IrisLogic.ArrayInitLoop_step _ _ _ _ _ _ _ _ _ _ _ _ (by c11_arith)) $$ $h
        with ⟨$hslot:ident, $hc:ident⟩))

/-- Step an `ArrayInitLoop` hypothesis `H` using `ArrayInitLoop_step_wpt` so the
    closing wand accepts an updated `WritablePointsTo` cell directly. -/
syntax "c11_array_init_step_wpt" specPat "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_init_step_wpt $h:specPat as [$hslot:ident $hc:ident]) =>
    `(tactic| (
      icases (C11.IrisLogic.ArrayInitLoop_step_wpt _ _ _ _ _ _ _ _ _ _ _ (by c11_arith) (by assumption)) $$ $h
        with ⟨$hslot:ident, $hc:ident⟩))

/-- Close an array element accessor wand `Hclose` with slice `Hs` (for either
    same-value or updated-value wands). -/
syntax "c11_array_close" ident "with" specPat : tactic
macro_rules
  | `(tactic| c11_array_close $hc:ident with $hs:specPat) =>
    `(tactic| (
      first
      | (iapply $hc:ident $$ $hs)
      | (iapply $hc:ident $$ %_ $hs)))

/-- Split a contiguous `Slice` into sub-slices at the given byte lengths.
    Examples:
    - `c11_split_slice H at 4 as [H1, H2]`
    - `c11_split_slice H at [4, 4] as [H1, H2, H3]` -/
syntax "c11_split_slice " ident " at " term " as " "[" ident "," ident "]" : tactic
syntax "c11_split_slice " ident " at " "[" term,+ "]" " as " "[" ident,+ "]" : tactic

macro_rules
  | `(tactic| c11_split_slice $h:ident at $k:term as [$h1:ident, $h2:ident]) => do
    let sp : Lean.TSyntax `specPat ← `(specPat| $h:ident)
    `(tactic| (
      first
      | icases (C11.IrisLogic.Slice_split_replicate_k _ _ $k _ _ _ _ _
          (by first | decide | omega)) $$ $sp with ⟨$h1:ident, $h2:ident⟩
      | (icases (C11.IrisLogic.Slice_split_at _ _ _ _ _ _ $k).mp $$ $sp with ⟨$h1:ident, $h2:ident⟩
         try simp only [List.take_replicate, List.drop_replicate, List.length_replicate,
           Nat.min_def, Nat.reduceLE, Nat.reduceLT, ↓reduceIte, Nat.reduceAdd, Nat.reduceSub,
           Nat.zero_add, Nat.add_zero])))
  | `(tactic| c11_split_slice $h:ident at [$ks:term,*] as [$hs:ident,*]) => do
    let kArr := ks.getElems
    let hArr := hs.getElems
    if hArr.size != kArr.size + 1 then
      Lean.Macro.throwError "c11_split_slice: expected {kArr.size + 1} output names for {kArr.size} split lengths"
    let mut cur := h
    let mut stmts : Array (Lean.TSyntax `tactic) := #[]
    for i in [0:kArr.size] do
      let leftName := hArr[i]!
      let rightName := hArr[i + 1]!
      stmts := stmts.push (← `(tactic| c11_split_slice $cur at $(kArr[i]!) as [$leftName, $rightName]))
      cur := rightName
    `(tactic| ($stmts;*))

/-- Merge two or more contiguous `Slice` hypotheses (in byte-offset order) into one `Slice`. -/
syntax "c11_merge_slices " "[" ident,+ "]" " as " ident : tactic

macro_rules
  | `(tactic| c11_merge_slices [$h1:ident] as $hout:ident) =>
    if h1.getId == hout.getId then
      `(tactic| skip)
    else
      `(tactic| irename $h1 => $hout)
  | `(tactic| c11_merge_slices [$h1:ident, $h2:ident] as $hout:ident) => do
    let sp1 : Lean.TSyntax `specPat ← `(specPat| $h1:ident)
    let sp2 : Lean.TSyntax `specPat ← `(specPat| $h2:ident)
    `(tactic| (
      ihave $hout:ident := (C11.IrisLogic.Slice_merge_eq _ _ _ _ _ _ _ _ (by
        simp only [List.length_append, C11.encodeInt_length, C11.encodePtr_length,
          List.length_replicate, C11.sizeofInt, C11.tInt, C11.tUInt, C11.tLong, C11.tULong,
          C11.tShort, C11.tUShort, C11.tChar, C11.tUChar, C11.tBool, C11.tLLong, C11.tULLong, *]
        try (first | rfl | decide | omega))) $$ $sp1 $sp2))
  | `(tactic| c11_merge_slices [$h1:ident, $h2:ident, $hs:ident,*] as $hout:ident) => do
    let tmp := Lean.mkIdent `__c11_ms_tmp
    `(tactic| (
      c11_merge_slices [$h1, $h2] as $tmp
      c11_merge_slices [$tmp, $hs,*] as $hout))

/-- Merge one or more contiguous `Slice` hypotheses covering `[0, am.size)` into `FullBlock`. -/
syntax "c11_merge_fullblock " "[" ident,+ "]" " as " ident : tactic

macro_rules
  | `(tactic| c11_merge_fullblock [$hs:ident,*] as $hfb:ident) => do
    let tmp := Lean.mkIdent `__c11_fb_tmp
    let spTmp : Lean.TSyntax `specPat ← `(specPat| $tmp:ident)
    `(tactic| (
      c11_merge_slices [$hs,*] as $tmp
      ihave $hfb:ident := (C11.IrisLogic.Slice_to_FullBlock_eq _ _ _ _ (by
        simp only [List.length_append, C11.encodeInt_length, C11.encodePtr_length,
          List.length_replicate, C11.sizeofInt, *]; try (first | rfl | decide | omega))) $$ $spTmp))

end C11.IrisLogic
