module

public import Examples.Basic
public import C11.Frontend.Macros

@[expose] public section

/-!
# Ring Buffer Formal Verification (`docs.harmonic.fun/software/c#example-workflow`)

Models and formally verifies Harmonic's official C verification example:
- `examples/ring_buffer.h` / `examples/ring_buffer.c` (`RB_CAPACITY = 8`,
  `struct ring_buffer`, `rb_init`, `rb_size`, `rb_push`, `rb_pop`), loaded
  directly via `#c11_load_c` with zero `main()` harness.
- Pure FIFO specification and trace theorem (`rb_fifo_order`).
- Modular Iris separation-logic contracts for all 4 functions:
  `rb_size_spec`, `rb_init_spec`, `rb_push_spec`, and `rb_pop_spec`
  (covering both stack-declared and heap-allocated `struct ring_buffer`s).
- Direct, universally quantified, Iris-free adequacy theorems for every
  function (`rb_init_adequate`, `rb_size_adequate`, `rb_push_adequate`,
  `rb_pop_adequate`) discharged via `c11_strong_adequacy_state_C11S`.
- Formal counterexample refutation (`rb_push_buggy_not_adequate`) for Harmonic's
  buggy `rb_push` missing `% RB_CAPACITY`, calling `rb_push_buggy` directly on
  a well-formed `ring_buffer` state (`head = 1, count = 7`) and reaching
  `ExecExpr.fault .outOfBounds` at `rb->data[8]`.

All proofs are checked in `iris-lean` against the full ISO C11 small-step
semantics under strict aliasing with zero custom axioms.
-/

namespace Examples.RingBuffer

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic (C11S C11GS Slice PointsTo WritablePointsTo
  malloced stackAlloc FullBlock c11_adequacy_C11S c11_strong_adequacy_state_C11S
  initialMemMaps initialMemMaps_extract_slice ghost_lookup_slice Slice_split_merge
  wp_val wp_term_val wp_bind_list plugList_expr plugList_unseq
  wp_enterScope_cons wp_enterScope_nil
  wp_transfer_block wp_transfer_pop_slot wp_transfer_pop_empty wp_transfer_ret_param wp_transfer_ret_done
  wp_stmt_init wp_stmt_eval wp_stmt_branch wp_stmt_ret_none wp_stmt_ret_some
  wp_resume_initDecl wp_resume_stmt_next wp_resume_stmt_ret
  wp_resume_branch_true wp_resume_branch_false wp_resume_call wp_resume_convInt
  wp_call_direct wp_call_tuple wp_bindParams_nil_any wp_bindParams_cons
  wp_cfg_invariants wp_step_det_pure wpΔ_step_det_pure wpΔ_step_det_slice
  wpΔ_bind_frame wpΔ_erase wpΔ_wand wpΔ_val wpΔ_load_int
  wp_term_call_args
  boundIndep_readOnly bound_readOnly_union wp_unseq)
open Examples.Basic (qNone encodeObj_int_ok represents_int_ok rep_int_bytes
  slice_int_to_wpt wp_store_ro_sep wp_store_self_ro wpΔ_val_ro wpΔ_localAddr_ro
  wp_transfer_enter wpΔ_load_int_ro wpΔ_load_ptr_ro wpΔ_binOp_ro
  wpΔ_memberShift_ro_sep wpΔ_arrayShift_ro_sep wp_call2_ro wp_expr_ro
  not_adequate_of_nsteps_fault prim_of_mem)
open C11.Frontend.Macros (callFn)

-- =========================================================================
-- Section 1: Program Definition via `#c11_load_c` (Real Clang 23 C11 Frontend)
-- =========================================================================

def RB_CAPACITY : Nat := 8

#c11_load_c ringBufProg "examples/ring_buffer.c"

-- =========================================================================
-- Section 2: Types, Layout, Pure FIFO Trace Model & Representation Predicates
-- =========================================================================

abbrev tUInt32 : CType := .int tUInt
abbrev tSize   : CType := .int tULong
abbrev tData   : CType := .array tUInt32 (some 8)
abbrev tRB     : CType := .struct "ring_buffer"
abbrev pRB     : CType := .ptr qNone tRB
abbrev pUInt   : CType := .ptr qNone tUInt32

private theorem tULong_eq :
    ({ signedness := .unsigned, rank := .long, isPlainChar := false } : IntType) = tULong := rfl
private theorem tUInt_eq :
    ({ signedness := .unsigned, rank := .int, isPlainChar := false } : IntType) = tUInt := rfl
private theorem tInt_eq :
    ({ signedness := .signed, rank := .int, isPlainChar := false } : IntType) = tInt := rfl
private theorem qNone_eq : ({} : Qualifiers) = qNone := rfl

def rbTagEnv : C11.TagEnv := ringBufProg.tagEnv

theorem rb_sizeof : sizeof rbTagEnv tRB = 48 := by decide
theorem rb_alignof : alignof rbTagEnv tRB = 8 := by decide
theorem rb_data_resolve :
    C11.resolvePath rbTagEnv tRB [.field 0] = some (0, tData) := by decide
theorem rb_head_resolve :
    C11.resolvePath rbTagEnv tRB [.field 1] = some (32, tSize) := by decide
theorem rb_count_resolve :
    C11.resolvePath rbTagEnv tRB [.field 2] = some (40, tSize) := by decide
theorem uint_sizeof : sizeof rbTagEnv tUInt32 = 4 := by decide
theorem ulong_sizeof : sizeof rbTagEnv tSize = 8 := by decide

-- Pure FIFO state machine corresponding to `ringbuf_spec.md`
inductive RBOp where
  | push (v : Int)
  | pop
  | size
  deriving DecidableEq, Repr

structure RBTraceResult where
  state  : List Int := []
  pushed : List Int := []
  popped : List Int := []
  deriving DecidableEq, Repr

def rbModelStep (st : RBTraceResult) : RBOp → RBTraceResult
  | .push v =>
    if st.state.length < RB_CAPACITY then
      { st with state := st.state ++ [v], pushed := st.pushed ++ [v] }
    else st
  | .pop =>
    match st.state with
    | [] => st
    | x :: rest => { st with state := rest, popped := st.popped ++ [x] }
  | .size => st

def rbRunTrace (ops : List RBOp) (init : RBTraceResult := {}) : RBTraceResult :=
  ops.foldl rbModelStep init

private theorem rbModelStep_preserves (st : RBTraceResult) (op : RBOp)
    (hlen : st.state.length ≤ RB_CAPACITY)
    (hfifo : st.popped ++ st.state = st.pushed) :
    let st' := rbModelStep st op
    st'.state.length ≤ RB_CAPACITY ∧ st'.popped ++ st'.state = st'.pushed := by
  cases op with
  | size => exact ⟨hlen, hfifo⟩
  | push v =>
    simp only [rbModelStep]
    split
    · next hlt =>
      refine ⟨by simp; omega, ?_⟩
      simp [← List.append_assoc, hfifo]
    · exact ⟨hlen, hfifo⟩
  | pop =>
    dsimp only [rbModelStep]
    cases hs : st.state with
    | nil => exact ⟨hlen, hfifo⟩
    | cons x rest =>
      dsimp only
      have hlen' : rest.length ≤ RB_CAPACITY := by
        rw [hs] at hlen; simp at hlen; omega
      refine ⟨hlen', ?_⟩
      have : st.popped ++ [x] ++ rest = st.popped ++ (x :: rest) := by
        simp [List.append_assoc]
      rw [this, ← hs, hfifo]

/-- For any sequence of `rb_push`, `rb_pop`, and `rb_size` calls starting from
    an initialized buffer, the buffer never exceeds `RB_CAPACITY` and every
    popped value appears in exact FIFO order of successful pushes. -/
theorem rb_fifo_order (ops : List RBOp) :
    (rbRunTrace ops).state.length ≤ RB_CAPACITY ∧
    (rbRunTrace ops).popped ++ (rbRunTrace ops).state = (rbRunTrace ops).pushed ∧
    (rbRunTrace ops).popped <+: (rbRunTrace ops).pushed := by
  have hgen : ∀ (ops : List RBOp) (st : RBTraceResult),
      st.state.length ≤ RB_CAPACITY →
      st.popped ++ st.state = st.pushed →
      (rbRunTrace ops st).state.length ≤ RB_CAPACITY ∧
      (rbRunTrace ops st).popped ++ (rbRunTrace ops st).state = (rbRunTrace ops st).pushed := by
    intro ops
    induction ops with
    | nil => intro st h1 h2; exact ⟨h1, h2⟩
    | cons op rest ih =>
      intro st h1 h2
      obtain ⟨h1', h2'⟩ := rbModelStep_preserves st op h1 h2
      exact ih (rbModelStep st op) h1' h2'
  have ⟨hlen, hfifo⟩ := hgen ops {} (by simp [RB_CAPACITY]) rfl
  exact ⟨hlen, hfifo, ⟨(rbRunTrace ops).state, hfifo⟩⟩

-- Pointer builders parameterized by allocation & base subobject path
def rbDataFieldPtr (aid : AllocId) (root : CType) (basePath : ObjPath) : PtrVal :=
  .obj aid (.single root (basePath ++ [.field 0])) 0

def rbDataElemPtr (aid : AllocId) (root : CType) (basePath : ObjPath) (k : Nat) : PtrVal :=
  .obj aid (.array root (basePath ++ [.field 0])) k

def rbHeadPtr (aid : AllocId) (root : CType) (basePath : ObjPath) : PtrVal :=
  .obj aid (.single root (basePath ++ [.field 1])) 0

def rbCountPtr (aid : AllocId) (root : CType) (basePath : ObjPath) : PtrVal :=
  .obj aid (.single root (basePath ++ [.field 2])) 0

/-- Valid `struct ring_buffer` origin: covers both stack-declared and heap-allocated buffers. -/
def RBOriginValid (writable : Bool) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) : Prop :=
  ((am.origin = .declared tRB ∧ Eeff = .declared tRB) ∨
   (am.origin = .heap (some tRB) ∧ Eeff = .planned tRB)) ∧
  root = tRB ∧
  basePath = [] ∧
  baseOff = 0 ∧
  am.size = 48 ∧
  am.align = 8 ∧
  (writable = true → am.readOnly = false)

section RepPreds

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- Ownership of all 8 `uint32_t` slots in `rb->data[0..7]` with logical contents `arr`. -/
def RBDataSlicesFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) : Nat → Nat → IProp GF
  | _, 0 => iprop(emp)
  | start, n + 1 =>
    iprop(Slice (GF := GF) aid (baseOff + start * 4) q am Eeff (encodeInt tUInt (arr start)) ∗
          RBDataSlicesFrom aid am Eeff baseOff q arr (start + 1) n)

def RBDataSlices (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) : IProp GF :=
  RBDataSlicesFrom aid am Eeff baseOff q arr 0 8

/-- Ownership of 8 writable `uint32_t` slots (may be `.unspecified` or previously written). -/
def RBDataRawFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) : Nat → Nat → IProp GF
  | _, 0 => iprop(emp)
  | start, n + 1 =>
    iprop((∃ lv : LoadedVal, WritablePointsTo (GF := GF) am Eeff (rbDataElemPtr aid root basePath start) tUInt32 1 lv) ∗
          RBDataRawFrom aid am Eeff root basePath (start + 1) n)

def RBDataRaw (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) : IProp GF :=
  RBDataRawFrom aid am Eeff root basePath 0 8

/-- Prefix-initialized array during `rb_init`: slots `[0, k)` hold `0`, slots `[k, 8)` are raw. -/
def RBDataInitLoop (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) (k : Nat) : IProp GF :=
  iprop(RBDataSlicesFrom aid am Eeff baseOff 1 (fun _ => 0) 0 k ∗
        RBDataRawFrom aid am Eeff root basePath k (8 - k))

/-- Uninitialized (or dirty) writable `struct ring_buffer` precondition for `rb_init`. -/
def RBRaw (p : PtrVal) : IProp GF := iprop(
  ∃ (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (lvHead lvCount : LoadedVal),
    ⌜p = .obj aid (.single root basePath) 0 ∧
     RBOriginValid true am Eeff root basePath baseOff⌝ ∗
    RBDataRaw aid am Eeff root basePath ∗
    WritablePointsTo am Eeff (rbHeadPtr aid root basePath) tSize 1 lvHead ∗
    WritablePointsTo am Eeff (rbCountPtr aid root basePath) tSize 1 lvCount)

/-- Concrete initialized ring buffer representation predicate. -/
def RingBufRep (writable : Bool) (p : PtrVal) (q : Qp) (elems : List Int) : IProp GF := iprop(
  ∃ (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (arr : Nat → Int) (head : Nat),
    ⌜p = .obj aid (.single root basePath) 0 ∧
     RBOriginValid writable am Eeff root basePath baseOff ∧
     head < RB_CAPACITY ∧
     elems.length ≤ RB_CAPACITY ∧
     (∀ k, k < RB_CAPACITY → inRange tUInt (arr k) = true) ∧
     (∀ (k : Nat) (hk : k < elems.length), arr ((head + k) % RB_CAPACITY) = elems[k])⌝ ∗
    RBDataSlices aid am Eeff baseOff q arr ∗
    Slice aid (baseOff + 32) q am Eeff (encodeInt tULong (Int.ofNat head)) ∗
    Slice aid (baseOff + 40) q am Eeff (encodeInt tULong (Int.ofNat elems.length)))

abbrev IsRingBuf (p : PtrVal) (q : Qp) (elems : List Int) : IProp GF :=
  RingBufRep false p q elems

abbrev WritableRingBuf (p : PtrVal) (elems : List Int) : IProp GF :=
  RingBufRep true p 1 elems

theorem writableRingBuf_to_isRingBuf (p : PtrVal) (elems : List Int) :
    WritableRingBuf (GF := GF) p elems ⊢ IsRingBuf p 1 elems := by
  unfold WritableRingBuf IsRingBuf RingBufRep
  iintro ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head, %⟨hp, hov, hh, hl, ha, hf⟩, Hd, Hh, Hc⟩
  iexists aid, am, Eeff, root, basePath, baseOff, arr, head
  isplitr [Hd Hh Hc]
  · ipureintro
    refine ⟨hp, ?_, hh, hl, ha, hf⟩
    exact ⟨hov.1, hov.2.1, hov.2.2.1, hov.2.2.2.1, hov.2.2.2.2.1, hov.2.2.2.2.2.1, fun h => by cases h⟩
  · iframe Hd Hh Hc

-- Extract and restore slot `k` of `RBDataSlicesFrom`.
theorem RBDataSlicesFrom_acc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) :
    ∀ (start n k : Nat), start ≤ k → k < start + n →
      RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr start n ⊢
        Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt (arr k)) ∗
        (∀ v' : Int,
          Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt v') -∗
          RBDataSlicesFrom aid am Eeff baseOff q (fun j => if j = k then v' else arr j) start n) := by
  intro start n
  induction n generalizing start with
  | zero => intro k h1 h2; omega
  | succ n ih =>
    intro k h1 h2
    simp only [RBDataSlicesFrom]
    by_cases heq : k = start
    · subst heq
      iintro ⟨Hs, Hrest⟩
      isplitl [Hs]
      · iexact Hs
      · iintro %v' Hs'
        have heqRest :
            RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q
              (fun j => if j = k then v' else arr j) (k + 1) n =
            RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr (k + 1) n := by
          have haux : ∀ (m s : Nat), k < s →
              RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q
                (fun j => if j = k then v' else arr j) s m =
              RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr s m := by
            intro m
            induction m with
            | zero => intro s _; rfl
            | succ m ihm =>
              intro s hlt
              simp only [RBDataSlicesFrom, show s ≠ k by omega, ↓reduceIte]
              rw [ihm (s + 1) (by omega)]
          exact haux n (k + 1) (by omega)
        isplitl [Hs']
        · simp only [↓reduceIte]; iexact Hs'
        · rw [heqRest]; iexact Hrest
    · iintro ⟨Hs, Hrest⟩
      have hgt : start + 1 ≤ k := by omega
      have hlt : k < (start + 1) + n := by omega
      icases ih (start + 1) k hgt hlt $$ Hrest with ⟨Hk, Hback⟩
      isplitl [Hk]
      · iexact Hk
      · iintro %v' Hk'
        isplitl [Hs]
        · simp only [show start ≠ k by omega, ↓reduceIte]; iexact Hs
        · iapply Hback $$ %v' Hk'

theorem RBDataSlices_acc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) (k : Nat) (hk : k < 8) :
    RBDataSlices (GF := GF) aid am Eeff baseOff q arr ⊢
      Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt (arr k)) ∗
      (∀ v' : Int,
        Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt v') -∗
        RBDataSlices aid am Eeff baseOff q (fun j => if j = k then v' else arr j)) :=
  RBDataSlicesFrom_acc aid am Eeff baseOff q arr 0 8 k (by omega) (by omega)

theorem RBDataSlicesFrom_append_one (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) :
    ∀ (start n : Nat),
      RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr start n -∗
      Slice aid (baseOff + (start + n) * 4) q am Eeff (encodeInt tUInt (arr (start + n))) -∗
      RBDataSlicesFrom aid am Eeff baseOff q arr start (n + 1) := by
  intro start n
  induction n generalizing start with
  | zero =>
    iintro _ Hs
    simp only [RBDataSlicesFrom, Nat.add_zero]
    isplitl [Hs]
    · iexact Hs
    · itrivial
  | succ n ih =>
    simp only [RBDataSlicesFrom]
    iintro ⟨H0, Hrest⟩ Hlast
    isplitl [H0]
    · iexact H0
    · have hih := ih (start + 1)
      have heq : start + 1 + n = start + (n + 1) := by omega
      rw [heq] at hih
      simp only [RBDataSlicesFrom] at hih
      iapply hih $$ Hrest Hlast

-- =========================================================================
-- Section 3: Unsigned Integer & `WPΔ` Helpers
-- =========================================================================

theorem encodeObj_uint_ok (te : C11.TagEnv) (n : Int) (hr : inRange tUInt n = true) :
    C11.encodeObj te tUInt32 (.specified (.int tUInt n)) = some (encodeInt tUInt n) :=
  C11.encodeObj_int te tUInt n hr

theorem represents_uint_ok (te : C11.TagEnv) (n : Int) (hr : inRange tUInt n = true) :
    C11.Represents te tUInt32 (encodeInt tUInt n) (.specified (.int tUInt n)) := by
  simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
    encodeInt_length, sizeof, C11.sizeofInt, hr]

theorem encodeObj_ulong_ok (te : C11.TagEnv) (n : Int) (hr : inRange tULong n = true) :
    C11.encodeObj te tSize (.specified (.int tULong n)) = some (encodeInt tULong n) :=
  C11.encodeObj_int te tULong n hr

theorem represents_ulong_ok (te : C11.TagEnv) (n : Int) (hr : inRange tULong n = true) :
    C11.Represents te tSize (encodeInt tULong n) (.specified (.int tULong n)) := by
  simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
    encodeInt_length, sizeof, C11.sizeofInt, hr]

theorem slice_uint_to_wpt (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal) (q : Qp) (n : Int)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p tUInt32 aid off)
    (hr : inRange tUInt n = true) :
    Slice (GF := GF) aid off q am Eeff (encodeInt tUInt n) ⊢
      PointsTo am Eeff p tUInt32 q (.specified (.int tUInt n)) := by
  iintro Hs
  unfold PointsTo
  iexists aid, off, encodeInt tUInt n
  isplitr [Hs]
  · ipureintro
    exact ⟨hvta, by rw [encodeInt_length]; rfl, represents_uint_ok G.prog.tagEnv n hr⟩
  · iexact Hs

theorem slice_ulong_to_wpt (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal) (q : Qp) (n : Int)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p tSize aid off)
    (hr : inRange tULong n = true) :
    Slice (GF := GF) aid off q am Eeff (encodeInt tULong n) ⊢
      PointsTo am Eeff p tSize q (.specified (.int tULong n)) := by
  iintro Hs
  unfold PointsTo
  iexists aid, off, encodeInt tULong n
  isplitr [Hs]
  · ipureintro
    exact ⟨hvta, by rw [encodeInt_length]; rfl, represents_ulong_ok G.prog.tagEnv n hr⟩
  · iexact Hs

theorem slice_unspec4_to_wpt_uint (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p tUInt32 aid off)
    (hro : am.readOnly = false) :
    Slice (GF := GF) aid off 1 am Eeff (List.replicate 4 .unspec) ⊢
      WritablePointsTo am Eeff p tUInt32 1 (.unspecified (.int tUInt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, off, List.replicate 4 .unspec
    isplitr
    · ipureintro
      refine ⟨hvta, ?_, ?_⟩
      · have hsz4 : sizeof G.prog.tagEnv tUInt32 = 4 := by simp [sizeof, C11.sizeofInt, tUInt]
        simp [hsz4]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
          tUInt32, tUInt, C11.sizeofInt, sizeof]
    · iexact Hs

theorem slice_unspec8_to_wpt_ulong (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p tSize aid off)
    (hro : am.readOnly = false) :
    Slice (GF := GF) aid off 1 am Eeff (List.replicate 8 .unspec) ⊢
      WritablePointsTo am Eeff p tSize 1 (.unspecified (.int tULong)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, off, List.replicate 8 .unspec
    isplitr
    · ipureintro
      refine ⟨hvta, ?_, ?_⟩
      · have hsz8 : sizeof G.prog.tagEnv tSize = 8 := by simp [sizeof, C11.sizeofInt, tULong]
        simp [hsz8]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
          tSize, tULong, C11.sizeofInt, sizeof]
    · iexact Hs

-- `WPΔ` read-only load & arrayDecay helpers
theorem wpΔ_load_uint_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (ep : Term)
    {E : CoPset} {Φ : Val → IProp GF}
    (hep : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p tUInt32 q (.specified (.int tUInt n)) -∗
    (PointsTo am Eeff p tUInt32 q (.specified (.int tUInt n)) -∗ Φ (.loaded (.specified (.int tUInt n)))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load tUInt32 ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load tUInt32)) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p tUInt32 q (.specified (.int tUInt n))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p tUInt q n [] $$ Hpt'
    iintro !> Hpt''
    dsimp only [finish]
    iapply wpΔ_val
    iapply Hcont $$ Hpt''

theorem wpΔ_load_ulong_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (ep : Term)
    {E : CoPset} {Φ : Val → IProp GF}
    (hep : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p tSize q (.specified (.int tULong n)) -∗
    (PointsTo am Eeff p tSize q (.specified (.int tULong n)) -∗ Φ (.loaded (.specified (.int tULong n)))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load tSize ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load tSize)) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p tSize q (.specified (.int tULong n))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p tULong q n [] $$ Hpt'
    iintro !> Hpt''
    dsimp only [finish]
    iapply wpΔ_val
    iapply Hcont $$ Hpt''

theorem wpΔ_arrayDecay_ro_sep (a : Activation) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R : IProp GF)
    {E : CoPset} {Φ : Val → IProp GF}
    (hne : bs.length > 0)
    (had : ∀ m, C11.requireLive m aid = .ok am → C11.arrayDecay G.prog.tagEnv m p = .ok p') :
    R -∗ Slice (GF := GF) aid off q am Eeff bs -∗
    (R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R))) -∗
    (R -∗ Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.arrayDecay ep) []) Φ := by
  iintro HR Hs hep HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a .arrayDecay) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR hep] [Hs HΦ]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have had' := had σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, had', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR' Hs'

theorem wpΔ_convInt_ro (a : Activation) (dst src : IntType) (n : Int) (e1 : Term) (R : IProp GF)
    {E : CoPset} {Φ : Val → IProp GF}
    (hnb : dst.rank ≠ .bool) :
    R -∗
    (R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a e1 [])
      (fun v => iprop(⌜v = .ofInt src n⌝ ∗ R))) -∗
    (R -∗ Φ (.ofInt dst (C11.convInt dst n))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.convInt dst e1) []) Φ := by
  iintro HR h1 HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.convInt dst)) (.expr a e1 [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR h1] [HΦ]
  · iapply h1 $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      have hbf : (dst.rank == .bool) = false := by cases h : dst.rank <;> simp_all
      simp [C11.stepsTagged, C11.stepResumeExpr, hbf, C11.valAsInt?, Val.ofInt, finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    have : Val.loaded (.specified (.int dst (C11.convInt dst n))) = .ofInt dst (C11.convInt dst n) := rfl
    rw [this]
    iapply HΦ $$ HR'

private theorem wp_convInt_val (a : Activation) (dst src : IntType) (n : Int) (ks : List Frame)
    {E : CoPset} {Φ : Val → IProp GF} (hnb : dst.rank ≠ .bool) :
    WP (finish (.ofInt dst (C11.convInt dst n)) ks) @ Stuckness.NotStuck; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.convInt dst (.val (.loaded (.specified (.int src n))))) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hcont
  iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
  iintro !>
  iapply wp_term_val
  iintro !>
  rw [show finish (.loaded (.specified (.int src n))) (.expr a (.convInt dst) :: ks) =
    .resume (.expr a (.convInt dst)) (.ofInt src n) ks from rfl]
  iapply wp_resume_convInt a dst src n ks hnb
  iintro !>
  iexact Hcont

private theorem wpΔ_convInt_val_ro (a : Activation) (dst src : IntType) (n : Int) (R : IProp GF)
    {E : CoPset} (hnb : dst.rank ≠ .bool) :
    R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.convInt dst (.val (.loaded (.specified (.int src n))))) [])
      (fun v => iprop(⌜v = .ofInt dst (C11.convInt dst n)⌝ ∗ R)) := by
  iintro HR
  iapply wpΔ_convInt_ro a dst src n (.val (.loaded (.specified (.int src n)))) R hnb $$ HR
  · iintro HR; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); iexact HR
  · iintro HR; isplitr; (ipureintro; rfl); iexact HR

-- Evaluation lemmas for `ulong` and `uint` binary ops
theorem evalTermBinOp_add_ulong (a b : Int)
    (ha : inRange tULong a = true) (hb : inRange tULong b = true) :
    C11.evalTermBinOp .add tULong (.ofInt tULong a) (.ofInt tULong b) =
      .ok (.ofInt tULong (wrapUnsigned 64 (a + b))) := by
  have hpr : C11.promoteInt tULong = tULong := rfl
  have hts : tULong.signedness = .unsigned := rfl
  have hw : C11.intWidthBits tULong = 64 := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hpr, hts, hw]

theorem evalTermBinOp_sub_ulong (a b : Int)
    (ha : inRange tULong a = true) (hb : inRange tULong b = true) :
    C11.evalTermBinOp .sub tULong (.ofInt tULong a) (.ofInt tULong b) =
      .ok (.ofInt tULong (wrapUnsigned 64 (a - b))) := by
  have hpr : C11.promoteInt tULong = tULong := rfl
  have hts : tULong.signedness = .unsigned := rfl
  have hw : C11.intWidthBits tULong = 64 := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hpr, hts, hw]

theorem evalTermBinOp_rem_ulong (a b : Int)
    (ha : inRange tULong a = true) (hb : inRange tULong b = true) (hne : b ≠ 0) :
    C11.evalTermBinOp .rem tULong (.ofInt tULong a) (.ofInt tULong b) =
      .ok (.ofInt tULong (Int.tmod a b)) := by
  have hpr : C11.promoteInt tULong = tULong := rfl
  have hts : tULong.signedness = .unsigned := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hne, hpr, hts]

theorem evalTermBinOp_eq_ulong (a b : Int)
    (ha : inRange tULong a = true) (hb : inRange tULong b = true) :
    C11.evalTermBinOp .eq tULong (.ofInt tULong a) (.ofInt tULong b) =
      .ok (.ofInt tInt (if a = b then 1 else 0)) := by
  by_cases h : a = b <;> simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_lt_ulong (a b : Int)
    (ha : inRange tULong a = true) (hb : inRange tULong b = true) :
    C11.evalTermBinOp .lt tULong (.ofInt tULong a) (.ofInt tULong b) =
      .ok (.ofInt tInt (if a < b then 1 else 0)) := by
  by_cases h : a < b <;> simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_mul_uint (a b : Int)
    (ha : inRange tUInt a = true) (hb : inRange tUInt b = true) :
    C11.evalTermBinOp .mul tUInt (.ofInt tUInt a) (.ofInt tUInt b) =
      .ok (.ofInt tUInt (wrapUnsigned 32 (a * b))) := by
  have hpr : C11.promoteInt tUInt = tUInt := rfl
  have hts : tUInt.signedness = .unsigned := rfl
  have hw : C11.intWidthBits tUInt = 32 := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hpr, hts, hw]

theorem evalTermBinOp_add_uint (a b : Int)
    (ha : inRange tUInt a = true) (hb : inRange tUInt b = true) :
    C11.evalTermBinOp .add tUInt (.ofInt tUInt a) (.ofInt tUInt b) =
      .ok (.ofInt tUInt (wrapUnsigned 32 (a + b))) := by
  have hpr : C11.promoteInt tUInt = tUInt := rfl
  have hts : tUInt.signedness = .unsigned := rfl
  have hw : C11.intWidthBits tUInt = 32 := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hpr, hts, hw]

-- =========================================================================
-- Section 4: Field Helpers, Call Helper & All 4 Modular Function Specs
-- =========================================================================

theorem inRange_ulong_of_lt (n : Nat) (h : n < 2 ^ 64) :
    inRange tULong (Int.ofNat n) = true := by
  have hlt : n < 18446744073709551616 := h
  unfold inRange C11.intMin C11.intMax C11.intWidthBits
  change (decide ((0 : Int) ≤ (n : Int)) && decide ((n : Int) ≤ 18446744073709551615)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem inRange_uint_of_lt (n : Nat) (h : n < 2 ^ 32) :
    inRange tUInt (Int.ofNat n) = true := by
  have hlt : n < 4294967296 := h
  unfold inRange C11.intMin C11.intMax C11.intWidthBits
  change (decide ((0 : Int) ≤ (n : Int)) && decide ((n : Int) ≤ 4294967295)) = true
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]
  omega

theorem wrapUnsigned_64_of_nat (n : Nat) (h : n < 2 ^ 64) :
    wrapUnsigned 64 (Int.ofNat n) = Int.ofNat n := by
  have hlt : n < 18446744073709551616 := h
  unfold wrapUnsigned
  have hpow : (2 : Int) ^ 64 = (18446744073709551616 : Int) := by decide
  have hm : (n : Int) % (18446744073709551616 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  change (if (n : Int) % (2 : Int) ^ 64 < 0 then _ else (n : Int) % (2 : Int) ^ 64) = (n : Int)
  rw [hpow, hm]
  split <;> omega

theorem wrapUnsigned_32_of_nat (n : Nat) (h : n < 2 ^ 32) :
    wrapUnsigned 32 (Int.ofNat n) = Int.ofNat n := by
  have hlt : n < 4294967296 := h
  unfold wrapUnsigned
  have hpow : (2 : Int) ^ 32 = (4294967296 : Int) := by decide
  have hm : (n : Int) % (4294967296 : Int) = (n : Int) :=
    Int.emod_eq_of_lt (by omega) (by omega)
  change (if (n : Int) % (2 : Int) ^ 32 < 0 then _ else (n : Int) % (2 : Int) ^ 32) = (n : Int)
  rw [hpow, hm]
  split <;> omega

private theorem rb_resolve_eff_self (w : Bool) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hov : RBOriginValid w am Eeff root basePath baseOff) :
    (Eeff = .declared tRB ∨ Eeff = .planned tRB) := by
  rcases hov.1 with ⟨_, h⟩ | ⟨_, h⟩
  · exact Or.inl h
  · exact Or.inr h

private theorem rb_res_data_slot (k : Nat) (hk : k < 8) :
    C11.resolveEffSubobj rbTagEnv tRB [.field 0, .index k] (k * 4) tUInt32 = true := by
  match k with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide
  | 4 => decide | 5 => decide | 6 => decide | 7 => decide
  | n + 8 => omega

theorem rb_checkEffWrite_ok (te : C11.TagEnv) (strict : Bool) (m : C11.MemState)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (path : ObjPath) (off : Nat) (ty : CType)
    (heff : m.effective.get? aid = some Eeff)
    (heq : Eeff = .declared tRB ∨ Eeff = .planned tRB)
    (htag : te = rbTagEnv)
    (hres : C11.resolveEffSubobj rbTagEnv tRB path off ty = true)
    (hnc : C11.isCharacterType ty = false)
    (hne : path.isEmpty = false) :
    C11.checkEffectiveWrite te strict m aid am path off ty = .ok Eeff := by
  rw [Std.ExtTreeMap.get?_eq_getElem?] at heff
  rcases heq with rfl | rfl <;> cases strict <;>
    simp [C11.checkEffectiveWrite, heff, htag, hnc, hres, hne]

theorem rb_vta_head (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hte : G.prog.tagEnv = rbTagEnv)
    (hov : RBOriginValid w am Eeff root basePath baseOff) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbHeadPtr aid root basePath) tSize aid 32 := by
  obtain ⟨hor, hroot, hbp, hbo, hsz, _, _⟩ := hov
  subst hroot hbp hbo
  refine ⟨rfl, ⟨32, tSize, 8, 1⟩, ?_, by decide, ?_, by decide, ?_, ?_, Or.inr ?_⟩
  · rw [hte]; decide
  · rw [hte]; decide
  · rw [hte]; change 32 + 8 ≤ am.size; omega
  · rw [hte]; decide
  · rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2, hte] <;> exact ⟨32, tSize, by decide, rfl, by decide, by decide⟩

theorem rb_vta_count (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hte : G.prog.tagEnv = rbTagEnv)
    (hov : RBOriginValid w am Eeff root basePath baseOff) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbCountPtr aid root basePath) tSize aid 40 := by
  obtain ⟨hor, hroot, hbp, hbo, hsz, _, _⟩ := hov
  subst hroot hbp hbo
  refine ⟨rfl, ⟨40, tSize, 8, 1⟩, ?_, by decide, ?_, by decide, ?_, ?_, Or.inr ?_⟩
  · rw [hte]; decide
  · rw [hte]; decide
  · rw [hte]; change 40 + 8 ≤ am.size; omega
  · rw [hte]; decide
  · rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2, hte] <;> exact ⟨40, tSize, by decide, rfl, by decide, by decide⟩

theorem rb_vta_data (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) (k : Nat) (hk : k < 8)
    (hte : G.prog.tagEnv = rbTagEnv)
    (hov : RBOriginValid w am Eeff root basePath baseOff) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbDataElemPtr aid root basePath k) tUInt32 aid (k * 4) := by
  obtain ⟨hor, hroot, hbp, hbo, hsz, _, _⟩ := hov
  subst hroot hbp hbo
  refine ⟨rfl, ⟨0, tUInt32, 4, 8⟩, ?_, hk, ?_, by dsimp; omega, ?_, ?_, Or.inr ?_⟩
  · rw [hte]; decide
  · rw [hte]; change 4 > 0; omega
  · rw [hte]; change k * 4 + 4 ≤ am.size; omega
  · rw [hte]; change (k * 4) % 4 = 0; omega
  · rcases hor with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2, hte] <;>
      exact ⟨k * 4, tUInt32, by
        match k with
        | 0 => decide | 1 => decide | 2 => decide | 3 => decide
        | 4 => decide | 5 => decide | 6 => decide | 7 => decide
        | n + 8 => omega, rfl, by decide, by decide⟩

theorem rb_notConst_field (w : Bool) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hov : RBOriginValid w am Eeff root basePath baseOff) (hte : G.prog.tagEnv = rbTagEnv) :
    (∀ aid dom idx, rbHeadPtr aid root basePath = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false) ∧
    (∀ aid dom idx, rbCountPtr aid root basePath = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false) ∧
    (∀ k aid dom idx, rbDataElemPtr aid root basePath k = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false) := by
  obtain ⟨hor, hroot, hbp, hbo, _, _, _⟩ := hov
  subst hroot hbp hbo
  refine ⟨?_, ?_, ?_⟩
  · intro aid dom idx heq; dsimp only [rbHeadPtr] at heq; cases heq
    rw [hte]; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> decide
  · intro aid dom idx heq; dsimp only [rbCountPtr] at heq; cases heq
    rw [hte]; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> decide
  · intro _k aid dom idx heq; dsimp only [rbDataElemPtr] at heq; cases heq
    rw [hte]; rcases hor with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;>
      simp [C11.pathIsConst, C11.accessPathOf, C11.pathIsConst.go, rbTagEnv, tRB,
        ringBufProg, C11.lookupTag]

theorem rb_shifts_ok (aid : AllocId) (am : AllocMeta) (hte : G.prog.tagEnv = rbTagEnv) :
    (∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift G.prog.tagEnv m (.obj aid (.single tRB []) 0) "ring_buffer" "head" =
        .ok (rbHeadPtr aid tRB [])) ∧
    (∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift G.prog.tagEnv m (.obj aid (.single tRB []) 0) "ring_buffer" "count" =
        .ok (rbCountPtr aid tRB [])) ∧
    (∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift G.prog.tagEnv m (.obj aid (.single tRB []) 0) "ring_buffer" "data" =
        .ok (rbDataFieldPtr aid tRB [])) ∧
    (∀ m, C11.requireLive m aid = .ok am →
      C11.arrayDecay G.prog.tagEnv m (rbDataFieldPtr aid tRB []) =
        .ok (rbDataElemPtr aid tRB [] 0)) ∧
    (∀ k (_hk : k < 8) m, C11.requireLive m aid = .ok am →
      C11.arrayShift G.prog.tagEnv m (rbDataElemPtr aid tRB [] 0) (Int.ofNat k) =
        .ok (rbDataElemPtr aid tRB [] k)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m hreq; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hreq, hdom, hlu, rbHeadPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  · intro m hreq; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hreq, hdom, hlu, rbCountPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  · intro m hreq; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hreq, hdom, hlu, rbDataFieldPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  · intro m hreq; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB [.field 0]) = some ⟨0, tData, 32, 1⟩ := by decide
    simp [C11.arrayDecay, hreq, hdom, rbDataFieldPtr, rbDataElemPtr,
      C11.SubobjDomain.elemPath, bind, Except.bind]
  · intro k hk m hreq; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.array tRB [.field 0]) = some ⟨0, tUInt32, 4, 8⟩ := by decide
    simp [C11.arrayShift, hreq, rbDataElemPtr, hdom, bind, Except.bind]
    omega

theorem rb_effWrite_head (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff root basePath baseOff) :
    ∀ (σ₁ : State) aid' dom idx off,
      rbHeadPtr aid root basePath = .obj aid' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid' = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid' am
        (C11.accessPathOf dom idx) off tSize = .ok Eeff := by
  intro σ₁ aid' dom idx off heq ⟨di, hdom, hoff⟩ he
  have hroot := hov.2.1; have hbp := hov.2.2.1; subst hroot hbp
  dsimp only [rbHeadPtr] at heq; cases heq
  rw [hte] at hdom; simp only [List.nil_append] at hdom ⊢
  have hdi : di = ⟨32, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tRB [.field 1]) = some ⟨32, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; subst hoff
  exact rb_checkEffWrite_ok _ _ _ _ _ _ _ _ _ he (rb_resolve_eff_self _ _ _ _ _ _ hov) hte
    (by decide) (by decide) rfl

theorem rb_effWrite_count (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff root basePath baseOff) :
    ∀ (σ₁ : State) aid' dom idx off,
      rbCountPtr aid root basePath = .obj aid' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid' = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid' am
        (C11.accessPathOf dom idx) off tSize = .ok Eeff := by
  intro σ₁ aid' dom idx off heq ⟨di, hdom, hoff⟩ he
  have hroot := hov.2.1; have hbp := hov.2.2.1; subst hroot hbp
  dsimp only [rbCountPtr] at heq; cases heq
  rw [hte] at hdom; simp only [List.nil_append] at hdom ⊢
  have hdi : di = ⟨40, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tRB [.field 2]) = some ⟨40, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; subst hoff
  exact rb_checkEffWrite_ok _ _ _ _ _ _ _ _ _ he (rb_resolve_eff_self _ _ _ _ _ _ hov) hte
    (by decide) (by decide) rfl

theorem rb_effWrite_data (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) (k : Nat) (hk : k < 8)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff root basePath baseOff) :
    ∀ (σ₁ : State) aid' dom idx off,
      rbDataElemPtr aid root basePath k = .obj aid' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid' = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid' am
        (C11.accessPathOf dom idx) off tUInt32 = .ok Eeff := by
  intro σ₁ aid' dom idx off heq ⟨di, hdom, hoff⟩ he
  have hroot := hov.2.1; have hbp := hov.2.2.1; subst hroot hbp
  dsimp only [rbDataElemPtr] at heq; cases heq
  rw [hte] at hdom; simp only [List.nil_append] at hdom ⊢
  have hdi : di = ⟨0, tUInt32, 4, 8⟩ := by
    have : C11.resolveDomain rbTagEnv (.array tRB [.field 0]) = some ⟨0, tUInt32, 4, 8⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; subst hoff
  exact rb_checkEffWrite_ok _ _ _ _ _ _ _ _ _ he (rb_resolve_eff_self _ _ _ _ _ _ hov) hte
    (rb_res_data_slot k hk) (by decide) rfl

theorem rb_loc_unique_head (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hte : G.prog.tagEnv = rbTagEnv) :
    ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbHeadPtr aid tRB []) tSize a' o' →
      a' = aid ∧ o' = 32 := by
  intro a' o' hv
  refine ⟨hv.1.symm, ?_⟩
  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
  rw [hte] at hdom; simp only [List.nil_append] at hdom
  have hdi : di = ⟨32, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tRB [.field 1]) = some ⟨32, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; exact hoff

theorem rb_loc_unique_count (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hte : G.prog.tagEnv = rbTagEnv) :
    ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbCountPtr aid tRB []) tSize a' o' →
      a' = aid ∧ o' = 40 := by
  intro a' o' hv
  refine ⟨hv.1.symm, ?_⟩
  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
  rw [hte] at hdom; simp only [List.nil_append] at hdom
  have hdi : di = ⟨40, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tRB [.field 2]) = some ⟨40, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; exact hoff

theorem rb_loc_unique_data (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (k : Nat)
    (hte : G.prog.tagEnv = rbTagEnv) :
    ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff (rbDataElemPtr aid tRB [] k) tUInt32 a' o' →
      a' = aid ∧ o' = k * 4 := by
  intro a' o' hv
  refine ⟨hv.1.symm, ?_⟩
  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
  rw [hte] at hdom; simp only [List.nil_append] at hdom
  have hdi : di = ⟨0, tUInt32, 4, 8⟩ := by
    have : C11.resolveDomain rbTagEnv (.array tRB [.field 0]) = some ⟨0, tUInt32, 4, 8⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; exact hoff

theorem rb_unpack_int (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τi : IntType) (off : Nat) (n : Int) {Q : IProp GF}
    (hloc : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p (.int τi) a' o' →
      a' = aid ∧ o' = off) :
    ⊢ WritablePointsTo (GF := GF) am Eeff p (.int τi) 1 (.specified (.int τi n)) -∗
      (Slice aid off 1 am Eeff (encodeInt τi n) -∗ Q) -∗ Q := by
  unfold WritablePointsTo PointsTo
  iintro ⟨_, %a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩ Hcont
  obtain ⟨rfl, rfl⟩ := hloc a' o' hv
  have hbs' : bs' = encodeInt τi n := rep_int_bytes hr
  subst bs'
  iapply Hcont $$ Hs

theorem rb_unpack_int_ro (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τi : IntType) (q : Qp) (off : Nat) (n : Int) {Q : IProp GF}
    (hloc : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p (.int τi) a' o' →
      a' = aid ∧ o' = off) :
    ⊢ PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
      (Slice aid off q am Eeff (encodeInt τi n) -∗ Q) -∗ Q := by
  unfold PointsTo
  iintro ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩ Hcont
  obtain ⟨rfl, rfl⟩ := hloc a' o' hv
  have hbs' : bs' = encodeInt τi n := rep_int_bytes hr
  subst bs'
  iapply Hcont $$ Hs

theorem rb_slice_to_fullBlock_field (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (bs : List MemByte) (hlen : bs.length = am.size) (hoff : off = 0) :
    Slice (GF := GF) aid off 1 am Eeff bs ⊢ FullBlock aid am Eeff := by
  subst hoff
  iintro Hs
  unfold FullBlock
  iexists bs
  isplitr
  · ipureintro; exact hlen
  · iexact Hs

/-- Call a 1-argument function via read-only argument evaluation, leaving `bindParams` in `ks`. -/
theorem wp_call1_ro (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 : Term) (v1 : Val) (R1 : IProp GF) (ks : List Frame)
    {E : CoPset} {Φ : Val → IProp GF}
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (h1 : R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a e1 [])
      (fun v => iprop(⌜v = v1⌝ ∗ R1)))
    (hlen : fdef.params.length = 1) :
    R1 -∗
    (R1 -∗
      WP (ExecExpr.bindParams fid
          ((fdef.params.zip [v1]).map fun ((did, ty), v) => (did, ty, v))
          [] fdef.entry (.call a :: ks) fdef.constParams) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 1)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
      (.expr a (C11.mkUnseqArgs [e1]) []) [])
  dsimp only [ExecExpr.unseqInit] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply C11.IrisLogic.wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a (C11.mkUnseqArgs [e1]) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = v1⌝ ∗ R1))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1] [Hcont]
  · iapply wpΔ_val_ro; ipureintro; rfl
  · dsimp only [C11.mkUnseqArgs]
    iapply h1 $$ HR1
  · iintro %vf %va %hvf ⟨%hva, HR1'⟩
    rw [hvf, hva]
    dsimp only [finish, kCall]
    iapply wp_call_tuple a name fid fdef none 1 _ _ ks rfl hlk rfl (by simp [hlen])
    iintro !>
    iapply Hcont $$ HR1'

-- Small helper to get `RBDataRaw` slot `k` (and convert `RBDataRawFrom` head/tail).
theorem RBDataInitLoop_zero (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) :
    RBDataRaw (GF := GF) aid am Eeff root basePath ⊢
      RBDataInitLoop aid am Eeff root basePath baseOff 0 := by
  unfold RBDataInitLoop RBDataRaw
  iintro Hr
  isplitr
  · unfold RBDataSlicesFrom; itrivial
  · iexact Hr

theorem RBDataInitLoop_done (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) :
    RBDataInitLoop (GF := GF) aid am Eeff root basePath baseOff 8 ⊢
      RBDataSlices aid am Eeff baseOff 1 (fun _ => 0) := by
  unfold RBDataInitLoop RBDataSlices
  iintro ⟨Hd, _⟩
  iexact Hd

theorem rb_effWrite_local_ulong (aid : AllocId) (am : AllocMeta)
    (hte : G.prog.tagEnv = rbTagEnv) :
    ∀ (σ₁ : State) aid' dom idx off,
      C11.initialDeclaredPtr aid tSize = .obj aid' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid' = some (.declared tSize) →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid' am
        (C11.accessPathOf dom idx) off tSize = .ok (.declared tSize) := by
  intro σ₁ aid' dom idx off heq ⟨di, hdom, hoff⟩ he
  simp only [C11.initialDeclaredPtr] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  rw [hte] at hdom
  have hdi : di = ⟨0, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; subst hoff
  simp only [C11.checkEffectiveWrite, he, hte,
    show C11.isCharacterType tSize = false by decide,
    show C11.resolveEffSubobj rbTagEnv tSize (C11.accessPathOf (.single tSize []) 0) 0 tSize = true by decide]
  cases G.cfg.strictAliasing <;> rfl

theorem rb_notConst_local_ulong (aid : AllocId) (am : AllocMeta)
    (horig : am.origin = .declared tSize) (hte : G.prog.tagEnv = rbTagEnv) :
    ∀ aid' dom idx, C11.initialDeclaredPtr aid tSize = .obj aid' dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false := by
  intro aid' dom idx heq
  simp only [C11.initialDeclaredPtr] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  rw [hte, horig]
  simp [C11.pathIsConst, C11.accessPathOf, C11.pathIsConst.go]

theorem RBDataRawFrom_pop (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (k : Nat) (hk : k < 8) :
    RBDataRawFrom (GF := GF) aid am Eeff root basePath k (8 - k) ⊢
      (∃ lv : LoadedVal, WritablePointsTo am Eeff (rbDataElemPtr aid root basePath k) tUInt32 1 lv) ∗
      RBDataRawFrom aid am Eeff root basePath (k + 1) (8 - (k + 1)) := by
  have heq : 8 - k = (8 - (k + 1)) + 1 := by omega
  have hdef : ∀ m, RBDataRawFrom (GF := GF) aid am Eeff root basePath k (m + 1) =
      iprop((∃ lv : LoadedVal, WritablePointsTo am Eeff (rbDataElemPtr aid root basePath k) tUInt32 1 lv) ∗
            RBDataRawFrom aid am Eeff root basePath (k + 1) m) := fun _ => rfl
  rw [heq, hdef]

-- Clean separating `WPΔ` load helper: `ep` owns its own resource `R` (e.g., parameter slot `rb`).
private theorem wpΔ_load_int_ro_sep (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (n : Int) (q : Qp) (ep : Term) (R : IProp GF)
    {E : CoPset} {Φ : Val → IProp GF} :
    R -∗ PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    (R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R))) -∗
    (R -∗ PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗ Φ (.ofInt τi n)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load (.int τi) ep) []) Φ := by
  iintro HR Hpt hep Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load (.int τi))) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR hep] [Hpt Hcont]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p τi q n [] $$ Hpt
    iintro !> Hpt'
    dsimp only [finish]
    iapply wpΔ_val
    have : Val.loaded (.specified (.int τi n)) = .ofInt τi n := rfl
    rw [this]
    iapply Hcont $$ HR' Hpt'

-- Clean separating `WPΔ` helper for loading a local/parameter pointer slot
private theorem wpΔ_load_local_ptr_ro_sep (a : Activation) (fdef : FunDef) (did : DeclId)
    (aidP : AllocId) (amP : AllocMeta) (pt : CType) (p : PtrVal) (q : Qp)
    {E : CoPset}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some (.ptr qNone pt)) :
    PointsTo (GF := GF) amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
      (.ptr qNone pt) q (.specified (.ptr p)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load (.ptr qNone pt) (.localAddr did)) [])
      (fun v => iprop(⌜v = .ofPtr p⌝ ∗
        PointsTo amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
          (.ptr qNone pt) q (.specified (.ptr p)))) := by
  iintro Hpt
  iapply wpΔ_load_ptr_ro a amP (.declared (.ptr qNone pt))
    (C11.initialDeclaredPtr aidP (.ptr qNone pt)) p pt q (.localAddr did)
    (fun Q' => by
      iintro HQ'
      iapply wpΔ_localAddr_ro a did fdef aidP (.ptr qNone pt) hfn hslot hty
      isplitr
      · ipureintro; rfl
      · iexact HQ')
    $$ Hpt
  iintro Hpt'
  isplitr
  · ipureintro; rfl
  · iexact Hpt'

-- Clean separating `WPΔ` helper for loading a local/parameter `ulong` slot
private theorem wpΔ_load_local_ulong_ro_sep (a : Activation) (fdef : FunDef) (did : DeclId)
    (aidL : AllocId) (amL : AllocMeta) (n : Int) (q : Qp)
    {E : CoPset}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidL)
    (hty : C11.lookupDeclType fdef did = some tSize) :
    PointsTo (GF := GF) amL (.declared tSize) (C11.initialDeclaredPtr aidL tSize)
      tSize q (.specified (.int tULong n)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load tSize (.localAddr did)) [])
      (fun v => iprop(⌜v = .ofInt tULong n⌝ ∗
        PointsTo amL (.declared tSize) (C11.initialDeclaredPtr aidL tSize)
          tSize q (.specified (.int tULong n)))) := by
  iintro Hpt
  iapply wpΔ_load_ulong_ro a amL (.declared tSize)
    (C11.initialDeclaredPtr aidL tSize) n q (.localAddr did)
    (fun Q' => by
      iintro HQ'
      iapply wpΔ_localAddr_ro a did fdef aidL tSize hfn hslot hty
      isplitr
      · ipureintro; rfl
      · iexact HQ')
    $$ Hpt
  iintro Hpt'
  isplitr
  · ipureintro; rfl
  · iexact Hpt'

-- Clean separating `WPΔ` helper for loading a local/parameter `uint` slot
private theorem wpΔ_load_local_uint_ro_sep (a : Activation) (fdef : FunDef) (did : DeclId)
    (aidL : AllocId) (amL : AllocMeta) (n : Int) (q : Qp)
    {E : CoPset}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidL)
    (hty : C11.lookupDeclType fdef did = some tUInt32) :
    PointsTo (GF := GF) amL (.declared tUInt32) (C11.initialDeclaredPtr aidL tUInt32)
      tUInt32 q (.specified (.int tUInt n)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a (.load tUInt32 (.localAddr did)) [])
      (fun v => iprop(⌜v = .ofInt tUInt n⌝ ∗
        PointsTo amL (.declared tUInt32) (C11.initialDeclaredPtr aidL tUInt32)
          tUInt32 q (.specified (.int tUInt n)))) := by
  iintro Hpt
  iapply wpΔ_load_uint_ro a amL (.declared tUInt32)
    (C11.initialDeclaredPtr aidL tUInt32) n q (.localAddr did)
    (fun Q' => by
      iintro HQ'
      iapply wpΔ_localAddr_ro a did fdef aidL tUInt32 hfn hslot hty
      isplitr
      · ipureintro; rfl
      · iexact HQ')
    $$ Hpt
  iintro Hpt'
  isplitr
  · ipureintro; rfl
  · iexact Hpt'

-- Helper: `validTypedAccess` for a local/parameter pointer slot
private theorem rb_vta_local_ptr (aid : AllocId) (am : AllocMeta) (pt : CType)
    (htag : G.prog.tagEnv = rbTagEnv) (hsz : am.size = 8) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am (.declared (.ptr qNone pt))
      (C11.initialDeclaredPtr aid (.ptr qNone pt)) (.ptr qNone pt) aid 0 := by
  have htd : sizeof rbTagEnv (.ptr qNone pt) = 8 := rfl
  have hal : max 1 (alignof rbTagEnv (.ptr qNone pt)) = 8 := rfl
  refine ⟨rfl, ⟨0, .ptr qNone pt, 8, 1⟩, ?_, by change 0 < 1; omega, ?_, by simp, ?_, ?_, Or.inr ?_⟩
  · rw [htag]; simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, htd]
  · rw [htag, htd]; omega
  · rw [htag, htd, hsz]; omega
  · rw [htag, hal]
  · rw [htag]
    exact ⟨0, .ptr qNone pt, by simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go],
      rfl, by rw [htd], by simp [C11.effCompatible]⟩

private theorem rb_vta_local_int (aid : AllocId) (am : AllocMeta) (τi : IntType) (sz : Nat)
    (hszT : sizeof rbTagEnv (.int τi) = sz) (halT : max 1 (alignof rbTagEnv (.int τi)) = sz)
    (htag : G.prog.tagEnv = rbTagEnv) (hsz : am.size = sz) (hpos : sz > 0) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am (.declared (.int τi))
      (C11.initialDeclaredPtr aid (.int τi)) (.int τi) aid 0 := by
  refine ⟨rfl, ⟨0, .int τi, sz, 1⟩, ?_, by change 0 < 1; omega, ?_, by simp, ?_, ?_, Or.inr ?_⟩
  · rw [htag]; simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hszT, hpos]
  · rw [htag, hszT]; exact hpos
  · rw [htag, hszT, hsz]; simp
  · rw [htag, halT]; simp
  · rw [htag]
    exact ⟨0, .int τi, by simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go],
      rfl, by rw [hszT], by simp [C11.effCompatible]⟩

-- Helper: convert a `PointsTo` parameter pointer back to `FullBlock` for scope/param exit
private theorem rb_ptr_pt_to_fullBlock (aid : AllocId) (am : AllocMeta) (pt : CType) (p : PtrVal)
    (hsz : am.size = 8) (hszPt : sizeof G.prog.tagEnv (.ptr qNone pt) = 8) :
    PointsTo (GF := GF) am (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aid (.ptr qNone pt))
      (.ptr qNone pt) 1 (.specified (.ptr p)) ⊢ FullBlock aid am (.declared (.ptr qNone pt)) := by
  unfold PointsTo FullBlock
  iintro ⟨%a', %o', %bs', %⟨hv, hlen, _⟩, Hs⟩
  have ha' : a' = aid := hv.1.symm
  have ho' : o' = 0 := by
    rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
    cases h : C11.resolveDomain G.prog.tagEnv (.single (.ptr qNone pt) []) with
    | none => rw [h] at hdom; cases hdom
    | some d =>
      rw [h] at hdom; cases hdom
      simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go] at h
      obtain ⟨_, rfl⟩ := h; simp at hoff; exact hoff
  subst ha' ho'
  iexists bs'
  isplitr
  · ipureintro; rw [hlen, hszPt, hsz]
  · iexact Hs

private theorem rb_int_pt_to_fullBlock (aid : AllocId) (am : AllocMeta) (τi : IntType) (sz : Nat) (n : Int)
    (hsz : am.size = sz) (hszT : sizeof G.prog.tagEnv (.int τi) = sz) :
    PointsTo (GF := GF) am (.declared (.int τi)) (C11.initialDeclaredPtr aid (.int τi))
      (.int τi) 1 (.specified (.int τi n)) ⊢ FullBlock aid am (.declared (.int τi)) := by
  unfold PointsTo FullBlock
  iintro ⟨%a', %o', %bs', %⟨hv, hlen, _⟩, Hs⟩
  have ha' : a' = aid := hv.1.symm
  have ho' : o' = 0 := by
    rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
    cases h : C11.resolveDomain G.prog.tagEnv (.single (.int τi) []) with
    | none => rw [h] at hdom; cases hdom
    | some d =>
      rw [h] at hdom; cases hdom
      simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go] at h
      obtain ⟨_, rfl⟩ := h; simp at hoff; exact hoff
  subst ha' ho'
  iexists bs'
  isplitr
  · ipureintro; rw [hlen, hszT, hsz]
  · iexact Hs

-- -------------------------------------------------------------------------
-- Modular Spec 1: `rb_size`
-- -------------------------------------------------------------------------

/-- `rb_size` is memory safe for any readable share `q` of an initialized ring
    buffer and returns `elems.length` (guaranteed `≤ RB_CAPACITY`). -/
theorem rb_size_spec (hprog : G.prog = ringBufProg)
    (p : PtrVal) (q : Qp) (elems : List Int) (ks : List Frame)
    {Φ : Val → IProp GF} :
    IsRingBuf (GF := GF) p q elems -∗
    (⌜elems.length ≤ RB_CAPACITY⌝ -∗
      IsRingBuf p q elems -∗
      WP (finish (.ofInt tULong (Int.ofNat elems.length)) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 3 [(8, pRB, .ofPtr p)] [] ringBufProg_fn_rb_size.entry ks
        ringBufProg_fn_rb_size.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  have hszP : sizeof G.prog.tagEnv pRB = 8 := by rw [htag]; decide
  have hencP : C11.encodeObj G.prog.tagEnv pRB (.specified (.ptr p)) = some (C11.encodePtr p) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tRB p
  have hlenP : (C11.encodePtr p).length = 8 := C11.encodePtr_length p
  iintro Hrb Hcont
  unfold IsRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, Hhead, Hcount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  subst hroot hbp hbo
  iapply wp_bindParams_cons 3 8 pRB (.ofPtr p) (.specified (.ptr p)) [] []
    ringBufProg_fn_rb_size.entry ks ringBufProg_fn_rb_size.constParams (C11.encodePtr p)
    rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP', hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 3 [(8, aidP)] ringBufProg_fn_rb_size.entry ks
    ringBufProg_fn_rb_size.constParams
  iintro !>
  let a0 : Activation := ⟨some 3, [], [(8, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_size := by
    rw [hprog]; rfl
  have hentry : ringBufProg_fn_rb_size.entry = 1 := rfl
  rw [hentry]
  iapply wp_transfer_enter a0 1 7 ringBufProg_fn_rb_size { scopes := [7], instr := .ret (some (.load tSize (.memberShift (.load pRB (.localAddr 8)) "ring_buffer" "count"))) }
    { id := 7, decls := [] } ks hfn0 rfl rfl rfl rfl
  iintro !>
  iapply (wp_enterScope_nil a0 7 [] (.block 1) ks)
  iintro !>
  let a1 : Activation := ⟨some 3, [⟨7, []⟩], [(8, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_size := by
    rw [hprog]; rfl
  iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_size ringBufProg_fn_rb_size.blocks[1]
    hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_size ringBufProg_fn_rb_size.blocks[1]
    hfn1 rfl rfl
  iintro !>
  have hslotP : C11.lookupSlot a1 8 = some aidP := rfl
  have htyP : C11.lookupDeclType ringBufProg_fn_rb_size 8 = some pRB := rfl
  have hvtaP := rb_vta_local_ptr aidP amP tRB htag hszP'
  ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr p)) $$ [HsP]
  · unfold PointsTo; iexists aidP, 0, C11.encodePtr p
    isplitr [HsP]
    · ipureintro; exact ⟨hvtaP, by rw [hlenP, hszP], Examples.Basic.represents_ptr_ok G.prog.tagEnv tRB p hszP⟩
    · iexact HsP
  have hclRange : inRange tULong (Int.ofNat elems.length) = true :=
    inRange_ulong_of_lt elems.length (by
      have hcap : RB_CAPACITY = 8 := rfl
      have hbig : 8 < 2 ^ 64 := by decide
      omega)
  have hvtaC := rb_vta_count false aid am Eeff tRB [] 0 htag hov
  ihave HptC : PointsTo am Eeff (rbCountPtr aid tRB []) tSize q (.specified (.int tULong (Int.ofNat elems.length))) $$ [Hcount]
  · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) q (Int.ofNat elems.length) hvtaC hclRange
    iexact Hcount
  have hshifts := rb_shifts_ok aid am htag
  have hheadLen : (encodeInt tULong (Int.ofNat head)).length = 8 := encodeInt_length tULong _
  iapply wp_expr_ro a1 _ (Frame.stmt a1 .ret :: ks)
  simp only [tULong_eq, qNone_eq]
  ihave HR_sz : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr p)) ∗
      Slice aid 32 q am Eeff (encodeInt tULong (Int.ofNat head))) $$ [HptP Hhead]
  · iframe HptP Hhead
  iapply wpΔ_load_int_ro_sep a1 am Eeff (rbCountPtr aid tRB []) tULong (Int.ofNat elems.length) q
    (.memberShift (.load pRB (.localAddr 8)) "ring_buffer" "count") _
    $$ HR_sz HptC
  · iintro ⟨Hp, Hh⟩
    iapply wpΔ_memberShift_ro_sep a1 (.load pRB (.localAddr 8)) "ring_buffer" "count"
      p (rbCountPtr aid tRB []) aid 32 q am Eeff (encodeInt tULong (Int.ofNat head)) _
      (by omega) (by rw [hp]; simpa using hshifts.2.1)
      $$ Hp Hh
    · iapply wpΔ_load_local_ptr_ro_sep a1 ringBufProg_fn_rb_size 8 aidP amP tRB p 1 hfn1 hslotP htyP
    · iintro HptP' Hhead'
      isplitr
      · ipureintro; rfl
      · iframe HptP' Hhead'
  · iintro ⟨HptP', Hhead'⟩ HptC'
    dsimp only [finish]
    iapply wp_resume_stmt_ret
    iintro !>
    iapply wp_transfer_pop_empty a1 7 [] (.ret (.ofInt tULong (Int.ofNat elems.length))) ks
      ringBufProg_fn_rb_size [] hfn1 rfl rfl (by simp [a1, C11.Activation.scopePath, C11.commonPrefixLen])
    iintro !>
    ihave HsaP : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pRB) pRB $$ [HlP]
    · unfold stackAlloc; iexists aidP, amP
      isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroP⟩
      · iframe HiP HlP
    ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptP']
    · iapply rb_ptr_pt_to_fullBlock aidP amP tRB p hszP' hszP $$ HptP'
    iapply wp_transfer_ret_param a0 8 aidP [] (.ofInt tULong (Int.ofNat elems.length)) ks
      ringBufProg_fn_rb_size pRB amP (.declared pRB) (by omega) hfn0 rfl rfl
      $$ HsaP HfbP
    iintro !>
    iapply wp_transfer_ret_done _ _ ks rfl rfl
    iintro !>
    dsimp only [finish]
    iapply Hcont
    · ipureintro; exact hlen
    · iexists aid, am, Eeff, tRB, [], 0, arr, head
      isplitr [Hdata Hhead' HptC']
      · ipureintro; exact ⟨hp, hov, hhead, hlen, harr, hfifo⟩
      · iapply rb_unpack_int_ro aid am Eeff (rbCountPtr aid tRB []) tULong q 40 (Int.ofNat elems.length)
          (rb_loc_unique_count aid am Eeff htag) $$ HptC'
        iintro Hcount'
        iframe Hdata Hhead' Hcount'

-- -------------------------------------------------------------------------
-- Reusable `WPΔ` Address & Ownership Helpers
-- -------------------------------------------------------------------------

/-- Evaluate `rb->head` or `rb->count` address using one live witness `Slice`. -/
private theorem wpΔ_rb_field_addr (a : Activation) (fdef : FunDef) (didP : DeclId)
    (aidP : AllocId) (amP : AllocMeta) (qP : Qp)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (offW : Nat) (qW : Qp)
    (bsW : List MemByte) (fld : String) (pField : PtrVal)
    {E : CoPset} {Φ : Val → IProp GF}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslotP : C11.lookupSlot a didP = some aidP)
    (htyP : C11.lookupDeclType fdef didP = some pRB)
    (hneW : bsW.length > 0)
    (hms : ∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift G.prog.tagEnv m (.obj aid (.single tRB []) 0) "ring_buffer" fld = .ok pField) :
    PointsTo (GF := GF) amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
      (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
    Slice aid offW qW am Eeff bsW -∗
    (PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
      Slice aid offW qW am Eeff bsW -∗ Φ (.ofPtr pField)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" fld) []) Φ := by
  iintro HptP HsW HΦ
  iapply wpΔ_memberShift_ro_sep a (.load pRB (.localAddr didP)) "ring_buffer" fld
    (.obj aid (.single tRB []) 0) pField aid offW qW am Eeff bsW _ hneW hms
    $$ HptP HsW
  · iapply wpΔ_load_local_ptr_ro_sep a fdef didP aidP amP tRB (.obj aid (.single tRB []) 0) qP
      hfn hslotP htyP
  · iexact HΦ

/-- Evaluate `rb->data[ei]` into `rbDataElemPtr aid tRB [] k` using one live witness `Slice`
    (internally splits the witness into halves for `arrayShift` and `arrayDecay`/`memberShift`). -/
private theorem wpΔ_rb_data_elem_addr (a : Activation) (fdef : FunDef) (didP : DeclId)
    (aidP : AllocId) (amP : AllocMeta) (qP : Qp)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (offW : Nat) (qW : Qp)
    (bsW : List MemByte) (ei : Term) (k : Nat) (R2 : IProp GF)
    {E : CoPset} {Φ : Val → IProp GF}
    (htag : G.prog.tagEnv = rbTagEnv)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslotP : C11.lookupSlot a didP = some aidP)
    (htyP : C11.lookupDeclType fdef didP = some pRB)
    (hk : k < 8) (hneW : bsW.length > 0)
    (hei : ⊢ R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ei [])
      (fun v => iprop(⌜v = .ofInt tULong (Int.ofNat k)⌝ ∗ R2))) :
    PointsTo (GF := GF) amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
      (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
    Slice aid offW qW am Eeff bsW -∗
    R2 -∗
    (PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
      Slice aid offW qW am Eeff bsW -∗ R2 -∗ Φ (.ofPtr (rbDataElemPtr aid tRB [] k))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.arrayShift (.arrayDecay (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "data")) ei) []) Φ := by
  have hsh := rb_shifts_ok aid am htag
  have hsm := Slice_split_merge (GF := GF) aid offW am Eeff bsW (Qp.half qW) (Qp.half qW)
  have hmp := hsm.mp; rw [Qp.half_add_half qW] at hmp
  have hmpr := hsm.mpr; rw [Qp.half_add_half qW] at hmpr
  iintro HptP HsW HR2 HΦ
  icases hmp $$ HsW with ⟨Hs1, Hs2⟩
  ihave HR1 : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
      Slice aid offW (Qp.half qW) am Eeff bsW) $$ [HptP Hs1]
  · iframe HptP Hs1
  iapply wpΔ_arrayShift_ro_sep a
    (.arrayDecay (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "data")) ei
    (rbDataElemPtr aid tRB [] 0) (rbDataElemPtr aid tRB [] k) tULong (Int.ofNat k)
    aid offW (Qp.half qW) am Eeff bsW
    iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
     Slice aid offW (Qp.half qW) am Eeff bsW)
    R2 hneW (hsh.2.2.2.2 k hk)
    $$ HR1 HR2 Hs2
  · iintro ⟨Hp, Hs1'⟩
    have hsm1 := Slice_split_merge (GF := GF) aid offW am Eeff bsW
      (Qp.half (Qp.half qW)) (Qp.half (Qp.half qW))
    have hmp1 := hsm1.mp; rw [Qp.half_add_half (Qp.half qW)] at hmp1
    have hmpr1 := hsm1.mpr; rw [Qp.half_add_half (Qp.half qW)] at hmpr1
    icases hmp1 $$ Hs1' with ⟨Hs1a, Hs1b⟩
    ihave HR1a : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
          (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
        Slice aid offW (Qp.half (Qp.half qW)) am Eeff bsW) $$ [Hp Hs1a]
    · iframe Hp Hs1a
    iapply wpΔ_arrayDecay_ro_sep a
      (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "data")
      (rbDataFieldPtr aid tRB []) (rbDataElemPtr aid tRB [] 0)
      aid offW (Qp.half (Qp.half qW)) am Eeff bsW
      iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
          (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
       Slice aid offW (Qp.half (Qp.half qW)) am Eeff bsW)
      hneW hsh.2.2.2.1
      $$ HR1a Hs1b
    · iintro ⟨Hp', Hs1a'⟩
      iapply wpΔ_rb_field_addr a fdef didP aidP amP qP aid am Eeff offW (Qp.half (Qp.half qW)) bsW
        "data" (rbDataFieldPtr aid tRB []) hfn hslotP htyP hneW hsh.2.2.1
        $$ Hp' Hs1a'
      iintro Hp'' Hs1a''
      isplitr
      · ipureintro; rfl
      · iframe Hp'' Hs1a''
    · iintro ⟨Hp', Hs1a'⟩ Hs1b'
      isplitr
      · ipureintro; rfl
      · ihave Hs1'' : Slice aid offW (Qp.half qW) am Eeff bsW $$ [Hs1a' Hs1b']
        · iapply hmpr1; iframe Hs1a' Hs1b'
        · iframe Hp' Hs1''
  · iintro HR2_in
    iapply hei $$ HR2_in
  · iintro ⟨Hp', Hs1'⟩ HR2' Hs2'
    ihave HsW' : Slice aid offW qW am Eeff bsW $$ [Hs1' Hs2']
    · iapply hmpr; iframe Hs1' Hs2'
    · iapply HΦ $$ Hp' HsW' HR2'

/-- Split a `PointsTo` into two half-shares and merge them back (fixed `am`, `Eeff`, `aid`, `off`). -/
private theorem rb_PointsTo_split_half (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τ : CType) (v : LoadedVal) :
    PointsTo (GF := GF) am Eeff p τ 1 v ⊢
      PointsTo am Eeff p τ (Qp.half 1) v ∗ PointsTo am Eeff p τ (Qp.half 1) v := by
  unfold PointsTo
  iintro ⟨%aid, %off, %bs, %hv, Hsl⟩
  have hsm := (Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half 1) (Qp.half 1)).mp
  rw [Qp.half_add_half 1] at hsm
  icases hsm $$ Hsl with ⟨H1, H2⟩
  isplitl [H1]
  · iexists aid, off, bs; isplitr; · ipureintro; exact hv
    · iexact H1
  · iexists aid, off, bs; isplitr; · ipureintro; exact hv
    · iexact H2

private theorem rb_PointsTo_merge_half (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τ : CType) (v : LoadedVal) (aid : AllocId) (off : Nat) (bs : List MemByte)
    (hloc : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p τ a' o' → a' = aid ∧ o' = off)
    (hrep : ∀ bs', C11.Represents G.prog.tagEnv τ bs' v → bs' = bs) :
    PointsTo (GF := GF) am Eeff p τ (Qp.half 1) v ∗ PointsTo am Eeff p τ (Qp.half 1) v ⊢
      PointsTo am Eeff p τ 1 v := by
  unfold PointsTo
  iintro ⟨⟨%a1, %o1, %bs1, %⟨hv1, hlen1, hr1⟩, Hs1⟩, ⟨%a2, %o2, %bs2, %⟨hv2, _, hr2⟩, Hs2⟩⟩
  obtain ⟨ha1, ho1⟩ := hloc a1 o1 hv1; subst a1; subst o1
  obtain ⟨ha2, ho2⟩ := hloc a2 o2 hv2; subst a2; subst o2
  have hb1 := hrep bs1 hr1; subst bs1
  have hb2 := hrep bs2 hr2; subst bs2
  have hmpr := (Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half 1) (Qp.half 1)).mpr
  rw [Qp.half_add_half 1] at hmpr
  iexists aid, off, bs
  isplitr
  · ipureintro; exact ⟨hv1, hlen1, hr1⟩
  · iapply hmpr; iframe Hs1 Hs2

private theorem rb_wpt_to_pt (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τ : CType) (q : Qp) (v : LoadedVal) :
    WritablePointsTo (GF := GF) am Eeff p τ q v ⊢
      ⌜am.readOnly = false⌝ ∗ PointsTo am Eeff p τ q v := by
  unfold WritablePointsTo; iintro H; iexact H

private theorem rb_pt_unpack (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
    (τ : CType) (q : Qp) (v : LoadedVal) :
    PointsTo (GF := GF) am Eeff p τ q v ⊢
      ∃ (aid : AllocId) (off : Nat) (bs : List MemByte),
        ⌜C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p τ aid off ∧
         bs.length = sizeof G.prog.tagEnv τ ∧
         C11.Represents G.prog.tagEnv τ bs v⌝ ∗
        Slice aid off q am Eeff bs := by
  unfold PointsTo; iintro H; iexact H

/-- Store helper when the RHS (and optionally the LHS address check) reads the same
    location being overwritten: splits `PointsTo ... 1` into two `Qp.half 1` shares
    across `unseq`, merges them back, and executes `wp_store_compat`. -/
private theorem wp_store_compat_read_self (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame) (R1 R2 : IProp GF)
    (aid : AllocId) (off : Nat) (oldBs : List MemByte)
    {E : CoPset} {Φ : Val → IProp GF}
    (hro : am.readOnly = false)
    (hloc : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p τ a' o' → a' = aid ∧ o' = off)
    (hrep_old : ∀ bs', C11.Represents G.prog.tagEnv τ bs' oldV → bs' = oldBs)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff) :
    R1 -∗ R2 -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    (R1 -∗ PointsTo am Eeff p τ (Qp.half 1) oldV -∗
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
        (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1 ∗ PointsTo am Eeff p τ (Qp.half 1) oldV))) -∗
    (R2 -∗ PointsTo am Eeff p τ (Qp.half 1) oldV -∗
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ev [])
        (fun v => iprop(⌜v = .loaded newV⌝ ∗ R2 ∗ PointsTo am Eeff p τ (Qp.half 1) oldV))) -∗
    (R1 -∗ R2 -∗ WritablePointsTo am Eeff p τ 1 newV -∗
      WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hwpt hep hev Hcont
  icases rb_wpt_to_pt am Eeff p τ 1 oldV $$ Hwpt with ⟨_, Hpt⟩
  icases rb_PointsTo_split_half am Eeff p τ oldV $$ Hpt with ⟨Hpt1, Hpt2⟩
  iapply C11.IrisLogic.wp_term_store
  iintro !>
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks
    (.unseq (.expr a ep []) (.expr a ev []) .empty .empty [] .empty .empty (some (a, τ)))
  rw [plugList_unseq] at hb
  iapply hb
  have hsp := C11.IrisLogic.wp_unseq_store (GF := GF) (E := E)
    (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ev [])
    (a := a) (τ := τ)
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1 ∗ PointsTo am Eeff p τ (Qp.half 1) oldV))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R2 ∗ PointsTo am Eeff p τ (Qp.half 1) oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [HR1 Hpt1 hep] [HR2 Hpt2 hev] [Hcont]
  · iapply hep $$ HR1 Hpt1
  · iapply hev $$ HR2 Hpt2
  · iintro %x1 %x2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hx1, HR1', Hpt1'⟩ ⟨%hx2, HR2', Hpt2'⟩
    subst hx1 hx2
    have hpw1 := C11.IrisLogic.fpWithin_readOnly_writes_nil hpl
    have hpw2 := C11.IrisLogic.fpWithin_readOnly_writes_nil hpr
    have hnoConf : C11.Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
      simp [C11.Footprint.union, hpw1, hpw2, C11.Footprint.conflicts]
    ihave HptFull : PointsTo am Eeff p τ 1 oldV $$ [Hpt1' Hpt2']
    · iapply rb_PointsTo_merge_half am Eeff p τ oldV aid off oldBs hloc hrep_old
      iframe Hpt1' Hpt2'
    ihave Hwpt : WritablePointsTo am Eeff p τ 1 oldV $$ [HptFull]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
      · iexact HptFull
    iapply C11.IrisLogic.wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
      hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt
    iintro !> HwptNew
    dsimp only [finish]
    iapply wp_val
    iapply Hcont $$ HR1' HR2' HwptNew

/-- Continuation-stack version of `wp_cfg_invariants` (works inside any callee frame `ks`). -/
private theorem wp_cfg_invariants_ks (ks : List Frame) (I : C11.BlockId → Activation → IProp GF)
    {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
    (hstep : ∀ pc a,
      (∀ pc' a', ▷ (I pc' a' -∗ WP (ExecExpr.stmt a' pc' ks) @ s; E {{ Φ }})) -∗
      I pc a -∗ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }}) :
    ∀ pc a, I pc a ⊢ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} := by
  intro pc a
  iintro HI
  iloeb as IH generalizing %pc %a
  iapply hstep pc a $$ [] HI
  iintro %pc' %a' !> HI'
  iapply IH $$ HI'

-- -------------------------------------------------------------------------
-- Modular Spec 2: `rb_init`
-- -------------------------------------------------------------------------

/-- `rb_init` initializes any writable (possibly uninitialized or dirty) 48-byte
    `struct ring_buffer` to the empty FIFO state `WritableRingBuf p []`. -/
theorem rb_init_spec (hprog : G.prog = ringBufProg)
    (p : PtrVal) (ks : List Frame) {Φ : Val → IProp GF} :
    RBRaw (GF := GF) p -∗
    (WritableRingBuf p [] -∗ WP (finish .unit ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 0 [(1, pRB, .ofPtr p)] [] ringBufProg_fn_rb_init.entry ks
        ringBufProg_fn_rb_init.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  have hszP : sizeof G.prog.tagEnv pRB = 8 := by rw [htag]; decide
  have hszL : sizeof G.prog.tagEnv tSize = 8 := by rw [htag]; decide
  have hszU : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have halignL : max 1 (alignof G.prog.tagEnv tSize) = 8 := by rw [htag]; decide
  have hencP : C11.encodeObj G.prog.tagEnv pRB (.specified (.ptr p)) = some (C11.encodePtr p) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tRB p
  have hlenP : (C11.encodePtr p).length = 8 := C11.encodePtr_length p
  have h0L : inRange tULong 0 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h0U : inRange tUInt 0 = true := by decide
  have henc0L : C11.encodeObj G.prog.tagEnv tSize (.specified (.int tULong 0)) = some (encodeInt tULong 0) :=
    encodeObj_ulong_ok G.prog.tagEnv 0 h0L
  have hrep0L : C11.Represents G.prog.tagEnv tSize (encodeInt tULong 0) (.specified (.int tULong 0)) :=
    represents_ulong_ok G.prog.tagEnv 0 h0L
  have hlen0L : (encodeInt tULong 0).length = 8 := encodeInt_length tULong 0
  have henc0U : C11.encodeObj G.prog.tagEnv tUInt32 (.specified (.int tUInt 0)) = some (encodeInt tUInt 0) :=
    encodeObj_uint_ok G.prog.tagEnv 0 h0U
  have hrep0U : C11.Represents G.prog.tagEnv tUInt32 (encodeInt tUInt 0) (.specified (.int tUInt 0)) :=
    represents_uint_ok G.prog.tagEnv 0 h0U
  have hlen0U : (encodeInt tUInt 0).length = 4 := encodeInt_length tUInt 0
  iintro Hraw Hcont
  unfold RBRaw
  icases Hraw with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %lvHead, %lvCount,
    %⟨hp, hov⟩, HdataRaw, HheadRaw, HcountRaw⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have hnc := rb_notConst_field true am Eeff tRB [] 0 hov htag
  -- Bind parameter `rb` (did 1)
  iapply wp_bindParams_cons 0 1 pRB (.ofPtr (PtrVal.obj aid (.single tRB []) 0)) (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) [] []
    ringBufProg_fn_rb_init.entry ks ringBufProg_fn_rb_init.constParams (C11.encodePtr (PtrVal.obj aid (.single tRB []) 0))
    rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP', hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 0 [(1, aidP)] ringBufProg_fn_rb_init.entry ks
    ringBufProg_fn_rb_init.constParams
  iintro !>
  let a0 : Activation := ⟨some 0, [], [(1, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by
    rw [hprog]; rfl
  have hentry : ringBufProg_fn_rb_init.entry = 6 := rfl
  rw [hentry]
  iapply wp_transfer_enter a0 6 1 ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[6]
    { id := 1, decls := [] } ks hfn0 rfl rfl rfl rfl
  iintro !>
  iapply wp_enterScope_nil
  iintro !>
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(1, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
  have hslotP1 : C11.lookupSlot a1 1 = some aidP := rfl
  have htyP : C11.lookupDeclType ringBufProg_fn_rb_init 1 = some pRB := rfl
  have htyI : C11.lookupDeclType ringBufProg_fn_rb_init 2 = some tSize := rfl
  have hvtaP := rb_vta_local_ptr aidP amP tRB htag hszP'
  ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [HsP]
  · unfold PointsTo; iexists aidP, 0, C11.encodePtr (PtrVal.obj aid (.single tRB []) 0)
    isplitr [HsP]
    · ipureintro; exact ⟨hvtaP, by rw [hlenP, hszP], Examples.Basic.represents_ptr_ok G.prog.tagEnv tRB (PtrVal.obj aid (.single tRB []) 0) hszP⟩
    · iexact HsP
  -- Block 6: rb->head = (ulong)(0)
  iapply wp_transfer_block a1 6 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[6] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_eval a1 6 5 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[6] hfn1 rfl rfl
  iintro !>
  simp only [tULong_eq, tInt_eq, qNone_eq]
  icases rb_wpt_to_pt am Eeff (rbCountPtr aid tRB []) tSize 1 lvCount $$ HcountRaw with ⟨_, HptC_raw⟩
  icases rb_pt_unpack am Eeff (rbCountPtr aid tRB []) tSize 1 lvCount $$ HptC_raw with ⟨%aC, %oC, %bsC, %⟨hvC, hlenC, hrC⟩, HsC⟩
  have ⟨haC, hoC⟩ := rb_loc_unique_count aid am Eeff htag aC oC hvC
  subst aC oC
  ihave HR_bb6 : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
      Slice aid 40 1 am Eeff bsC) $$ [HptP HsC]
  · iframe HptP HsC
  iapply wp_store_ro_sep a1 am Eeff (rbHeadPtr aid tRB []) tSize lvHead (.specified (.int tULong 0))
    (encodeInt tULong 0) _ _ (Frame.stmt a1 (.next 5) :: ks)
    iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
     Slice aid 40 1 am Eeff bsC) iprop(emp)
    (fun aid' dom idx heq => by
      have ha : aid' = aid := by simp [rbHeadPtr] at heq; exact heq.1.symm
      subst ha; exact hnc.1 aid' dom idx heq)
    henc0L (by rw [hlen0L, hszL]) hrep0L (rb_effWrite_head true aid am Eeff tRB [] 0 htag hov)
    $$ HR_bb6 [] HheadRaw
  · itrivial
  · iintro ⟨Hp, Hc⟩
    iapply wpΔ_rb_field_addr a1 ringBufProg_fn_rb_init 1 aidP amP 1 aid am Eeff 40 1 bsC
      "head" (rbHeadPtr aid tRB []) hfn1 hslotP1 htyP (by rw [hlenC, hszL]; omega)
      (by simpa using hsh.1)
      $$ Hp Hc
    iintro Hp' Hc'
    isplitr; · ipureintro; rfl
    · iframe Hp' Hc'
  · iintro _
    rw [show Val.loaded (.specified (.int tULong 0)) = .ofInt tULong (C11.convInt tULong 0) from rfl]
    iapply wpΔ_convInt_val_ro a1 tULong tInt 0 iprop(emp) (by decide)
    itrivial
  · iintro ⟨HptP, HsC⟩ _ HheadWpt
    dsimp only [finish]
    iapply wp_resume_stmt_next
    iintro !>
    -- Block 5: rb->count = (ulong)(0)
    iapply wp_transfer_block a1 5 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[5] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval a1 5 2 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[5] hfn1 rfl rfl
    iintro !>
    simp only [tULong_eq, tInt_eq, qNone_eq]
    iapply rb_unpack_int aid am Eeff (rbHeadPtr aid tRB []) tULong 32 0
      (rb_loc_unique_head aid am Eeff htag) $$ HheadWpt
    iintro HsHead
    ihave HcountWpt : WritablePointsTo am Eeff (rbCountPtr aid tRB []) tSize 1 lvCount $$ [HsC]
    · unfold WritablePointsTo PointsTo
      isplitr; · ipureintro; exact hro
      · iexists aid, 40, bsC; isplitr; · ipureintro; exact ⟨hvC, hlenC, hrC⟩
        · iexact HsC
    ihave HR_bb5 : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
        Slice aid 32 1 am Eeff (encodeInt tULong 0)) $$ [HptP HsHead]
    · iframe HptP HsHead
    iapply wp_store_ro_sep a1 am Eeff (rbCountPtr aid tRB []) tSize lvCount (.specified (.int tULong 0))
      (encodeInt tULong 0) _ _ (Frame.stmt a1 (.next 2) :: ks)
      iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
       Slice aid 32 1 am Eeff (encodeInt tULong 0)) iprop(emp)
      (fun aid' dom idx heq => by
        have ha : aid' = aid := by simp [rbCountPtr] at heq; exact heq.1.symm
        subst ha; exact hnc.2.1 aid' dom idx heq)
      henc0L (by rw [hlen0L, hszL]) hrep0L (rb_effWrite_count true aid am Eeff tRB [] 0 htag hov)
      $$ HR_bb5 [] HcountWpt
    · itrivial
    · iintro ⟨Hp, Hh⟩
      iapply wpΔ_rb_field_addr a1 ringBufProg_fn_rb_init 1 aidP amP 1 aid am Eeff 32 1 (encodeInt tULong 0)
        "count" (rbCountPtr aid tRB []) hfn1 hslotP1 htyP (by rw [hlen0L]; omega)
        (by simpa using hsh.2.1)
        $$ Hp Hh
      iintro Hp' Hh'
      isplitr; · ipureintro; rfl
      · iframe Hp' Hh'
    · iintro _
      rw [show Val.loaded (.specified (.int tULong 0)) = .ofInt tULong (C11.convInt tULong 0) from rfl]
      iapply wpΔ_convInt_val_ro a1 tULong tInt 0 iprop(emp) (by decide)
      itrivial
    · iintro ⟨HptP, HsHead⟩ _ HcountWpt
      dsimp only [finish]
      iapply wp_resume_stmt_next
      iintro !>
      -- Enter for-loop scope 3 (decl 2 : size_t) -> Block 2: init i = (ulong)(0)
      iapply wp_transfer_enter a1 2 3 ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[2]
        { id := 3, decls := [(2, tSize)] } ks hfn1 rfl rfl rfl rfl
      iintro !>
      iapply wp_enterScope_cons a1 3 2 tSize [] [] (.block 2) ks (by omega)
      iintro !> %aidI %amI %⟨hdurI, horigI, hszI, halI, hroI⟩ HsaI HsI
      iapply wp_enterScope_nil
      iintro !>
      let a3 : Activation := ⟨some 0, [⟨3, [(2, aidI)]⟩, ⟨1, []⟩], [(1, aidP)]⟩
      let a2 : Activation := ⟨some 0, [⟨2, []⟩, ⟨3, [(2, aidI)]⟩, ⟨1, []⟩], [(1, aidP)]⟩
      have hfn3 : a3.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
      have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
      have hslotP2 : C11.lookupSlot a2 1 = some aidP := rfl
      have hslotI3 : C11.lookupSlot a3 2 = some aidI := rfl
      have hslotI2 : C11.lookupSlot a2 2 = some aidI := rfl
      have hvtaI := rb_vta_local_int aidI amI tULong 8 hszL halignL htag hszI (by omega)
      iapply wp_transfer_block a3 2 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[2] hfn3 rfl rfl
      iintro !>
      iapply wp_stmt_init a3 2 1 2 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[2] hfn3 rfl rfl
      iintro !>
      simp only [tULong_eq, tInt_eq]
      iapply wp_convInt_val a3 tULong tInt 0 (Frame.stmt a3 (.initDecl 2 1) :: ks) (by decide)
      dsimp only [finish]
      rw [show Val.ofInt tULong (C11.convInt tULong 0) = Val.loaded (.specified (.int tULong 0)) from rfl]
      iapply wp_resume_initDecl a3 2 1 ringBufProg_fn_rb_init aidI amI tSize
        (List.replicate (sizeof G.prog.tagEnv tSize) .unspec) (encodeInt tULong 0) (.specified (.int tULong 0)) ks
        hfn3 hslotI3 htyI (by rw [hszI]) (by omega) (by rw [halignL, halI]; omega)
        (by simp [hszI]) henc0L (by rw [hlen0L, hszI, hszL])
        $$ HsI
      iintro !> HsI0
      iapply rb_unpack_int aid am Eeff (rbCountPtr aid tRB []) tULong 40 0
        (rb_loc_unique_count aid am Eeff htag) $$ HcountWpt
      iintro HsCount
      ihave Hinit0 : RBDataInitLoop aid am Eeff tRB [] 0 0 $$ [HdataRaw]
      · iapply RBDataInitLoop_zero; iexact HdataRaw
      ihave HsaP : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pRB) pRB $$ [HlP]
      · unfold stackAlloc; iexists aidP, amP
        isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroP⟩
        · iframe HiP HlP
      let Qpost : IProp GF := iprop(WritableRingBuf (PtrVal.obj aid (.single tRB []) 0) [] -∗
        WP (finish .unit ks) @ Stuckness.NotStuck; ⊤ {{ Φ }})
      -- Loop invariant over bb1: `for (size_t i = 0; i < 8; i++) { rb->data[i] = 0; }`
      let I : C11.BlockId → Activation → IProp GF := fun pc act => iprop(
        ∃ k : Nat, ⌜pc = 1 ∧ act = a3 ∧ k ≤ 8⌝ ∗
          RBDataInitLoop aid am Eeff tRB [] 0 k ∗
          Slice aid 32 1 am Eeff (encodeInt tULong 0) ∗
          Slice aid 40 1 am Eeff (encodeInt tULong 0) ∗
          Slice aidI 0 1 amI (.declared tSize) (encodeInt tULong (Int.ofNat k)) ∗
          stackAlloc (C11.initialDeclaredPtr aidI tSize) tSize ∗
          PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
          stackAlloc (C11.initialDeclaredPtr aidP pRB) pRB ∗ Qpost)
      iapply wp_transfer_block a3 1 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
      iintro !>
      iapply (wp_cfg_invariants_ks ks I ?_ 1 a3)
      · intro pc act
        iintro IH ⟨%k, %⟨hpc, hact, hk8⟩, Hloop, HsH, HsC, HsIk, HsaI, HptP, HsaP, Hcont⟩
        subst hpc hact
        have hkL : inRange tULong (Int.ofNat k) = true := inRange_ulong_of_lt k (by
          have hbig : 8 < 2 ^ 64 := by decide
          omega)
        ihave HptIk : PointsTo amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tSize 1 (.specified (.int tULong (Int.ofNat k))) $$ [HsIk]
        · iapply slice_ulong_to_wpt aidI amI (.declared tSize) 0 (C11.initialDeclaredPtr aidI tSize) 1 (Int.ofNat k) hvtaI hkL
          iexact HsIk
        iapply wp_stmt_branch a3 1 4 0 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
        iintro !>
        iapply wp_expr_ro a3 _ (Frame.stmt a3 (.branch 4 0) :: ks)
        simp only [tULong_eq, tInt_eq]
        iapply wpΔ_binOp_ro a3 .lt tULong _ _ (.ofInt tULong (Int.ofNat k)) (.ofInt tULong 8)
          (.ofInt tInt (if Int.ofNat k < 8 then 1 else 0)) _ iprop(emp)
          (evalTermBinOp_lt_ulong (Int.ofNat k) 8 hkL h8L)
          $$ HptIk []
        · itrivial
        · iapply wpΔ_load_local_ulong_ro_sep a3 ringBufProg_fn_rb_init 2 aidI amI (Int.ofNat k) 1 hfn3 hslotI3 htyI
        · iintro _
          rw [show Val.ofInt tULong 8 = .ofInt tULong (C11.convInt tULong 8) from rfl]
          iapply wpΔ_convInt_val_ro a3 tULong tInt 8 iprop(emp) (by decide)
          itrivial
        · iintro HptIk _
          dsimp only [finish]
          by_cases hlt : k < 8
          · have hltI : Int.ofNat k < (8 : Int) := Int.ofNat_lt.mpr hlt
            have hcond : (if Int.ofNat k < 8 then (1 : Int) else 0) = 1 := ite_eq_left hltI
            rw [hcond]
            iapply wp_resume_branch_true a3 4 0 _ ks (fun _ => by
              simp [C11.valAsTruthy, Val.ofInt])
            iintro !>
            -- Enter scope 2 -> block 4
            iapply wp_transfer_enter a3 4 2 ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[4]
              { id := 2, decls := [] } ks hfn3 rfl rfl rfl rfl
            iintro !>
            iapply wp_enterScope_nil
            iintro !>
            iapply wp_transfer_block a2 4 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[4] hfn2 rfl rfl
            iintro !>
            -- Block 4: rb->data[i] = (uint)(0)
            iapply wp_stmt_eval a2 4 3 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[4] hfn2 rfl rfl
            iintro !>
            simp only [tULong_eq, tUInt_eq, tInt_eq, qNone_eq]
            unfold RBDataInitLoop
            icases Hloop with ⟨Hdone, Hrem⟩
            icases RBDataRawFrom_pop aid am Eeff tRB [] k hlt $$ Hrem with ⟨⟨%lvk, HwptK⟩, Hrem'⟩
            ihave HR_bb4 : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 32 1 am Eeff (encodeInt tULong 0) ∗
                PointsTo amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tSize 1 (.specified (.int tULong (Int.ofNat k)))) $$ [HptP HsH HptIk]
            · iframe HptP HsH HptIk
            iapply wp_store_ro_sep a2 am Eeff (rbDataElemPtr aid tRB [] k) tUInt32 lvk
              (.specified (.int tUInt 0)) (encodeInt tUInt 0) _ _ (Frame.stmt a2 (.next 3) :: ks)
              iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1 (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
               Slice aid 32 1 am Eeff (encodeInt tULong 0) ∗
               PointsTo amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tSize 1 (.specified (.int tULong (Int.ofNat k))))
              iprop(emp)
              (fun aid' dom idx heq => by
                have ha : aid' = aid := by simp [rbDataElemPtr] at heq; exact heq.1.symm
                subst ha; exact hnc.2.2 k aid' dom idx heq)
              henc0U (by rw [hlen0U, hszU]) hrep0U (rb_effWrite_data true aid am Eeff tRB [] 0 k hlt htag hov)
              $$ HR_bb4 [] HwptK
            · itrivial
            · iintro ⟨Hp, Hh, Hi⟩
              iapply wpΔ_rb_data_elem_addr a2 ringBufProg_fn_rb_init 1 aidP amP 1 aid am Eeff 32 1
                (encodeInt tULong 0) (.load tSize (.localAddr 2)) k _ htag hfn2 hslotP2 htyP hlt (by rw [hlen0L]; omega)
                (wpΔ_load_local_ulong_ro_sep a2 ringBufProg_fn_rb_init 2 aidI amI (Int.ofNat k) 1 hfn2 hslotI2 htyI)
                $$ Hp Hh Hi
              iintro Hp' Hh' Hi'
              isplitr; · ipureintro; rfl
              · iframe Hp' Hh' Hi'
            · iintro _
              rw [show Val.loaded (.specified (.int tUInt 0)) = .ofInt tUInt (C11.convInt tUInt 0) from rfl]
              iapply wpΔ_convInt_val_ro a2 tUInt tInt 0 iprop(emp) (by decide)
              itrivial
            · iintro ⟨HptP, HsH, HptIk⟩ _ HwptK0
              dsimp only [finish]
              iapply wp_resume_stmt_next
              iintro !>
              -- Exit scope 2 -> Block 3 (in scope 3): i = i + (ulong) 1
              iapply wp_transfer_pop_empty a2 2 [⟨3, [(2, aidI)]⟩, ⟨1, []⟩] (.block 3) ks
                ringBufProg_fn_rb_init [1, 3] hfn2 rfl rfl (by simp [a2, C11.Activation.scopePath, C11.commonPrefixLen])
              iintro !>
              iapply wp_transfer_block a3 3 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[3] hfn3 rfl rfl
              iintro !>
              iapply wp_stmt_eval a3 3 1 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[3] hfn3 rfl rfl
              iintro !>
              simp only [tULong_eq]
              have hbig : 8 < 2 ^ 64 := by decide
              have hk1L : inRange tULong (Int.ofNat (k + 1)) = true := inRange_ulong_of_lt (k + 1) (by omega)
              have hwrap : wrapUnsigned 64 (Int.ofNat k + 1) = Int.ofNat (k + 1) := by
                have : Int.ofNat k + (1 : Int) = Int.ofNat (k + 1) := rfl
                rw [this]; exact wrapUnsigned_64_of_nat (k + 1) (by omega)
              have hevalInc : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat k)) (.ofInt tULong 1) =
                  .ok (.ofInt tULong (Int.ofNat (k + 1))) := by
                rw [evalTermBinOp_add_ulong _ _ hkL h1L, hwrap]
              have hwfI := rb_effWrite_local_ulong aidI amI htag
              ihave HwptIk : WritablePointsTo amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize)
                  tSize 1 (.specified (.int tULong (Int.ofNat k))) $$ [HptIk]
              · unfold WritablePointsTo; isplitr; · ipureintro; exact hroI
                · iexact HptIk
              iapply wp_store_compat_read_self a3 amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize)
                tSize (.specified (.int tULong (Int.ofNat k))) (.specified (.int tULong (Int.ofNat (k + 1))))
                (encodeInt tULong (Int.ofNat (k + 1))) _ _ (Frame.stmt a3 (.next 1) :: ks) iprop(emp) iprop(emp)
                aidI 0 (encodeInt tULong (Int.ofNat k)) hroI
                (by
                  intro a' o' hv
                  refine ⟨hv.1.symm, ?_⟩
                  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
                  rw [htag] at hdom
                  have hdi : di = ⟨0, tSize, 8, 1⟩ := by
                    have : C11.resolveDomain rbTagEnv (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by decide
                    rw [this] at hdom; exact (Option.some.inj hdom).symm
                  subst hdi; simp at hoff; exact hoff)
                (fun bs' hr => rep_int_bytes hr)
                (rb_notConst_local_ulong aidI amI horigI htag)
                (encodeObj_ulong_ok G.prog.tagEnv _ hk1L) (by rw [encodeInt_length]; exact hszL.symm)
                (represents_ulong_ok G.prog.tagEnv _ hk1L) hwfI
                $$ [] [] HwptIk
              · itrivial
              · itrivial
              · iintro _ Ha
                iapply wpΔ_localAddr_ro a3 2 ringBufProg_fn_rb_init aidI tSize hfn3 hslotI3 htyI
                isplitr; · ipureintro; rfl
                · isplitr; · itrivial
                  · iexact Ha
              · iintro _ Ha
                iapply wpΔ_binOp_ro a3 .add tULong _ _ (.ofInt tULong (Int.ofNat k)) (.ofInt tULong 1)
                  (.ofInt tULong (Int.ofNat (k + 1))) _ iprop(emp) hevalInc $$ Ha []
                · itrivial
                · iapply wpΔ_load_local_ulong_ro_sep a3 ringBufProg_fn_rb_init 2 aidI amI (Int.ofNat k) (Qp.half 1) hfn3 hslotI3 htyI
                · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
                · iintro Ha' _; isplitr; · ipureintro; rfl
                  · isplitr; · itrivial
                    · iexact Ha'
              · iintro _ _ HwptInew
                dsimp only [finish]
                iapply wp_resume_stmt_next
                iintro !>
                -- Jump back to bb1 (loop invariant at k + 1)
                iapply wp_transfer_block a3 1 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
                iapply rb_unpack_int aidI amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tULong 0
                  (Int.ofNat (k + 1)) (by
                    intro a' o' hv
                    refine ⟨hv.1.symm, ?_⟩
                    rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
                    rw [htag] at hdom
                    have hdi : di = ⟨0, tSize, 8, 1⟩ := by
                      have : C11.resolveDomain rbTagEnv (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by decide
                      rw [this] at hdom; exact (Option.some.inj hdom).symm
                    subst hdi; simp at hoff; exact hoff) $$ HwptInew
                iintro HsInew
                iapply rb_unpack_int aid am Eeff (rbDataElemPtr aid tRB [] k) tUInt (k * 4) 0
                  (rb_loc_unique_data aid am Eeff k htag) $$ HwptK0
                iintro HsK0
                ihave Hdone' : RBDataSlicesFrom aid am Eeff 0 1 (fun _ => 0) 0 (k + 1) $$ [Hdone HsK0]
                · iapply RBDataSlicesFrom_append_one aid am Eeff 0 1 (fun _ => 0) 0 k $$ Hdone
                  rw [show 0 + (0 + k) * 4 = k * 4 by omega]
                  iexact HsK0
                iapply IH $$ %1 %a3
                iintro !>
                iexists (k + 1)
                isplitr
                · ipureintro; exact ⟨rfl, rfl, by omega⟩
                · unfold RBDataInitLoop
                  iframe Hdone' Hrem' HsH HsC HsInew HsaI HptP HsaP Hcont
          · have hge : k = 8 := by omega
            subst hge
            have hcond : (if Int.ofNat 8 < 8 then (1 : Int) else 0) = 0 := by decide
            rw [hcond]
            iapply wp_resume_branch_false a3 4 0 _ ks (fun _ => by
              simp [C11.valAsTruthy, Val.ofInt])
            iintro !>
            -- Exit scope 3 (kill `i`), exit scope 1 -> bb0 -> return unit
            ihave HfbI : FullBlock aidI amI (.declared tSize) $$ [HptIk]
            · iapply rb_int_pt_to_fullBlock aidI amI tULong 8 8 hszI hszL $$ HptIk
            iapply wp_transfer_pop_slot a3 3 2 aidI [] [⟨1, []⟩] (.block 0) ks ringBufProg_fn_rb_init [] tSize amI (.declared tSize)
              (by omega) hfn3 rfl rfl (by simp [a3, C11.Activation.scopePath, C11.commonPrefixLen])
              $$ HsaI HfbI
            iintro !>
            iapply wp_transfer_pop_empty ⟨some 0, [⟨3, []⟩, ⟨1, []⟩], [(1, aidP)]⟩ 3 [⟨1, []⟩] (.block 0) ks
              ringBufProg_fn_rb_init [] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
            iintro !>
            iapply wp_transfer_pop_empty a1 1 [] (.block 0) ks
              ringBufProg_fn_rb_init [] hfn0 rfl rfl (by simp [a1, C11.Activation.scopePath, C11.commonPrefixLen])
            iintro !>
            iapply wp_transfer_block a0 0 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[0] hfn0 rfl rfl
            iintro !>
            iapply wp_stmt_ret_none a0 0 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[0] hfn0 rfl rfl
            iintro !>
            ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptP]
            · iapply rb_ptr_pt_to_fullBlock aidP amP tRB (PtrVal.obj aid (.single tRB []) 0) hszP' hszP $$ HptP
            iapply wp_transfer_ret_param a0 1 aidP [] .unit ks ringBufProg_fn_rb_init pRB amP (.declared pRB)
              (by omega) hfn0 rfl rfl $$ HsaP HfbP
            iintro !>
            iapply wp_transfer_ret_done _ _ ks rfl rfl
            iintro !>
            have hfin : (match ks with | [] => ExecExpr.val .unit | k :: ks => ExecExpr.resume k .unit ks) = finish .unit ks := rfl
            iapply Hcont
            unfold WritableRingBuf RingBufRep
            iexists aid, am, Eeff, tRB, [], 0, (fun _ => 0), 0
            isplitr [Hloop HsH HsC]
            · ipureintro
              refine ⟨rfl, hov, by decide, by decide, fun _ _ => rfl, ?_⟩
              intro k hk; cases hk
            · icases RBDataInitLoop_done aid am Eeff tRB [] 0 $$ Hloop with Hdata0
              iframe Hdata0 HsH HsC
      · iexists 0; isplitr; · ipureintro; exact ⟨rfl, rfl, by omega⟩
        · dsimp only [Qpost]; iframe Hinit0 HsHead HsCount HsI0 HsaI HptP HsaP
          iintro Hrb; dsimp only [finish]; iapply Hcont $$ Hrb

-- -------------------------------------------------------------------------
-- Helpers for `rb_push` and `rb_pop`
-- -------------------------------------------------------------------------

private theorem rb_tmod_8 (n : Nat) : Int.tmod (Int.ofNat n) 8 = Int.ofNat (n % 8) := by
  change (n : Int).tmod (8 : Nat) = ((n % 8 : Nat) : Int)
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg n)]
  exact (Int.natCast_emod n 8).symm

private theorem rb_rep_ptr_bytes {pt : CType} {tgt : PtrVal} {bs : List MemByte}
    (hne : tgt ≠ .null)
    (hr : C11.Represents G.prog.tagEnv (.ptr qNone pt) bs (.specified (.ptr tgt))) :
    bs = C11.encodePtr tgt := by
  unfold C11.Represents at hr
  rw [show C11.typeDepth G.prog.tagEnv (.ptr qNone pt) = 1 by simp [C11.typeDepth, C11.typeDepthAux]] at hr
  rcases hr.2 with rfl | ⟨hnull, _⟩
  · rfl
  · exact absurd hnull hne

private theorem rb_ptr_slice_to_pt (aidP : AllocId) (amP : AllocMeta) (pt : CType)
    (tgt : PtrVal) (q : Qp) (htag : G.prog.tagEnv = rbTagEnv)
    (hszP' : amP.size = sizeof G.prog.tagEnv (.ptr qNone pt))
    (hszP : sizeof G.prog.tagEnv (.ptr qNone pt) = 8) :
    Slice (GF := GF) aidP 0 q amP (.declared (.ptr qNone pt)) (C11.encodePtr tgt) ⊢
      PointsTo amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
        (.ptr qNone pt) q (.specified (.ptr tgt)) := by
  have hvta := rb_vta_local_ptr aidP amP pt htag hszP'
  have hlen : (C11.encodePtr tgt).length = sizeof G.prog.tagEnv (.ptr qNone pt) := by
    rw [C11.encodePtr_length, hszP]
  have hrep := Examples.Basic.represents_ptr_ok G.prog.tagEnv pt tgt hszP
  unfold PointsTo
  iintro Hs
  iexists aidP, 0, C11.encodePtr tgt
  isplitr [Hs]
  · ipureintro; exact ⟨hvta, hlen, hrep⟩
  · iexact Hs

private theorem rb_slice_split_half (aid : AllocId) (off : Nat) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (q : Qp) :
    Slice (GF := GF) aid off q am Eeff bs ⊢
      Slice aid off (Qp.half q) am Eeff bs ∗ Slice aid off (Qp.half q) am Eeff bs := by
  have h := (Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half q) (Qp.half q)).mp
  rw [Qp.half_add_half q] at h; exact h

private theorem rb_slice_merge_half (aid : AllocId) (off : Nat) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (q : Qp) :
    Slice (GF := GF) aid off (Qp.half q) am Eeff bs ∗ Slice aid off (Qp.half q) am Eeff bs ⊢
      Slice aid off q am Eeff bs := by
  have h := (Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half q) (Qp.half q)).mpr
  rw [Qp.half_add_half q] at h; exact h

private theorem rb_local_ptr_merge_half (aidP : AllocId) (amP : AllocMeta) (pt : CType)
    (tgt : PtrVal) (hne : tgt ≠ .null) (htag : G.prog.tagEnv = rbTagEnv)
    (hszP' : amP.size = sizeof G.prog.tagEnv (.ptr qNone pt))
    (hszP : sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hdomP : C11.resolveDomain rbTagEnv (.single (.ptr qNone pt) []) = some ⟨0, .ptr qNone pt, 8, 1⟩) :
    PointsTo (GF := GF) amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
        (.ptr qNone pt) (Qp.half 1) (.specified (.ptr tgt)) ∗
      PointsTo amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
        (.ptr qNone pt) (Qp.half 1) (.specified (.ptr tgt)) ⊢
      PointsTo amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
        (.ptr qNone pt) 1 (.specified (.ptr tgt)) := by
  have hloc : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv amP (.declared (.ptr qNone pt))
      (C11.initialDeclaredPtr aidP (.ptr qNone pt)) (.ptr qNone pt) a' o' → a' = aidP ∧ o' = 0 := by
    intro a' o' hv; refine ⟨hv.1.symm, ?_⟩
    rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
    rw [htag, hdomP] at hdom
    have hdi := (Option.some.inj hdom).symm
    subst hdi; simp at hoff; exact hoff
  iintro ⟨Hp1, Hp2⟩
  icases rb_pt_unpack amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
      (.ptr qNone pt) (Qp.half 1) (.specified (.ptr tgt)) $$ Hp1 with ⟨%a1, %o1, %bs1, %⟨hv1, _, hr1⟩, Hs1⟩
  obtain ⟨ha1, ho1⟩ := hloc a1 o1 hv1; subst a1 o1
  icases rb_pt_unpack amP (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aidP (.ptr qNone pt))
      (.ptr qNone pt) (Qp.half 1) (.specified (.ptr tgt)) $$ Hp2 with ⟨%a2, %o2, %bs2, %⟨hv2, _, hr2⟩, Hs2⟩
  obtain ⟨ha2, ho2⟩ := hloc a2 o2 hv2; subst a2 o2
  have hb1 := rb_rep_ptr_bytes hne hr1; have hb2 := rb_rep_ptr_bytes hne hr2
  subst bs1 bs2
  iapply rb_ptr_slice_to_pt aidP amP pt tgt 1 htag hszP' hszP
  iapply rb_slice_merge_half; iframe Hs1 Hs2

private theorem rb_local_ulong_pt_to_slice (aidI : AllocId) (amI : AllocMeta) (q : Qp) (n : Int)
    (htag : G.prog.tagEnv = rbTagEnv) {Q : IProp GF} :
    ⊢ PointsTo (GF := GF) amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tSize q (.specified (.int tULong n)) -∗
      (Slice aidI 0 q amI (.declared tSize) (encodeInt tULong n) -∗ Q) -∗ Q := by
  apply rb_unpack_int_ro aidI amI (.declared tSize) (C11.initialDeclaredPtr aidI tSize) tULong q 0 n
  intro a' o' hv
  refine ⟨hv.1.symm, ?_⟩
  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
  rw [htag] at hdom
  have hdi : di = ⟨0, tSize, 8, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; exact hoff

private theorem wpΔ_load_rb_head_ro_sep (a : Activation) (fdef : FunDef) (didP : DeclId)
    (aidP : AllocId) (amP : AllocMeta) (qP : Qp)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (qH : Qp) (headVal : Int)
    (offW : Nat) (qW : Qp) (bsW : List MemByte)
    {E : CoPset} {Φ : Val → IProp GF}
    (htag : G.prog.tagEnv = rbTagEnv)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslotP : C11.lookupSlot a didP = some aidP)
    (htyP : C11.lookupDeclType fdef didP = some pRB)
    (hov : RBOriginValid true am Eeff tRB [] 0)
    (hhr : inRange tULong headVal = true)
    (hneW : bsW.length > 0) :
    PointsTo (GF := GF) amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
      (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
    Slice aid offW qW am Eeff bsW -∗
    Slice aid 32 qH am Eeff (encodeInt tULong headVal) -∗
    (PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
      Slice aid offW qW am Eeff bsW -∗
      Slice aid 32 qH am Eeff (encodeInt tULong headVal) -∗
      Φ (.ofInt tULong headVal)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.load tSize (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "head")) []) Φ := by
  have hsh := rb_shifts_ok aid am htag
  have hvtaH := rb_vta_head true aid am Eeff tRB [] 0 htag hov
  iintro HptP HsW HsH HΦ
  ihave HptH : PointsTo am Eeff (rbHeadPtr aid tRB []) tSize qH (.specified (.int tULong headVal)) $$ [HsH]
  · iapply slice_ulong_to_wpt aid am Eeff 32 (rbHeadPtr aid tRB []) qH headVal hvtaH hhr
    iexact HsH
  ihave HR : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
      Slice aid offW qW am Eeff bsW) $$ [HptP HsW]
  · iframe HptP HsW
  iapply wpΔ_load_int_ro_sep a am Eeff (rbHeadPtr aid tRB []) tULong headVal qH
    (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "head") _
    $$ HR HptH
  · iintro ⟨Hp, Hw⟩
    iapply wpΔ_rb_field_addr a fdef didP aidP amP qP aid am Eeff offW qW bsW
      "head" (rbHeadPtr aid tRB []) hfn hslotP htyP hneW hsh.1 $$ Hp Hw
    iintro Hp' Hw'; isplitr; · ipureintro; rfl
    · iframe Hp' Hw'
  · iintro ⟨Hp', Hw'⟩ HptH'
    iapply rb_unpack_int_ro aid am Eeff (rbHeadPtr aid tRB []) tULong qH 32 headVal
      (rb_loc_unique_head aid am Eeff htag) $$ HptH'
    iintro HsH'
    iapply HΦ $$ Hp' Hw' HsH'

private theorem wpΔ_load_rb_count_ro_sep (a : Activation) (fdef : FunDef) (didP : DeclId)
    (aidP : AllocId) (amP : AllocMeta) (qP : Qp)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (qC : Qp) (cntVal : Int)
    (offW : Nat) (qW : Qp) (bsW : List MemByte)
    {E : CoPset} {Φ : Val → IProp GF}
    (htag : G.prog.tagEnv = rbTagEnv)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslotP : C11.lookupSlot a didP = some aidP)
    (htyP : C11.lookupDeclType fdef didP = some pRB)
    (hov : RBOriginValid true am Eeff tRB [] 0)
    (hcr : inRange tULong cntVal = true)
    (hneW : bsW.length > 0) :
    PointsTo (GF := GF) amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
      (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
    Slice aid offW qW am Eeff bsW -∗
    Slice aid 40 qC am Eeff (encodeInt tULong cntVal) -∗
    (PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) -∗
      Slice aid offW qW am Eeff bsW -∗
      Slice aid 40 qC am Eeff (encodeInt tULong cntVal) -∗
      Φ (.ofInt tULong cntVal)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.load tSize (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "count")) []) Φ := by
  have hsh := rb_shifts_ok aid am htag
  have hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
  iintro HptP HsW HsC HΦ
  ihave HptC : PointsTo am Eeff (rbCountPtr aid tRB []) tSize qC (.specified (.int tULong cntVal)) $$ [HsC]
  · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) qC cntVal hvtaC hcr
    iexact HsC
  ihave HR : iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB qP
        (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
      Slice aid offW qW am Eeff bsW) $$ [HptP HsW]
  · iframe HptP HsW
  iapply wpΔ_load_int_ro_sep a am Eeff (rbCountPtr aid tRB []) tULong cntVal qC
    (.memberShift (.load pRB (.localAddr didP)) "ring_buffer" "count") _
    $$ HR HptC
  · iintro ⟨Hp, Hw⟩
    iapply wpΔ_rb_field_addr a fdef didP aidP amP qP aid am Eeff offW qW bsW
      "count" (rbCountPtr aid tRB []) hfn hslotP htyP hneW hsh.2.1 $$ Hp Hw
    iintro Hp' Hw'; isplitr; · ipureintro; rfl
    · iframe Hp' Hw'
  · iintro ⟨Hp', Hw'⟩ HptC'
    iapply rb_unpack_int_ro aid am Eeff (rbCountPtr aid tRB []) tULong qC 40 cntVal
      (rb_loc_unique_count aid am Eeff htag) $$ HptC'
    iintro HsC'
    iapply HΦ $$ Hp' Hw' HsC'

private theorem rb_notConst_uint (am : AllocMeta) (hte : G.prog.tagEnv = rbTagEnv)
    (hor : am.origin = .declared tUInt32 ∨ am.origin = .heap (some tUInt32)) :
    ∀ aid' dom idx, C11.initialDeclaredPtr aid' tUInt32 = .obj aid' dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false := by
  intro aid' dom idx heq
  simp only [C11.initialDeclaredPtr] at heq
  rcases heq with ⟨_, rfl, rfl⟩
  rw [hte]; rcases hor with h | h <;> rw [h] <;>
    simp [C11.pathIsConst, C11.accessPathOf, C11.pathIsConst.go]

private theorem rb_effWrite_uint (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hte : G.prog.tagEnv = rbTagEnv)
    (heff : Eeff = .declared tUInt32 ∨ Eeff = .established tUInt32) :
    ∀ (σ₁ : State) aid' dom idx off,
      C11.initialDeclaredPtr aid tUInt32 = .obj aid' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid' = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid' am
        (C11.accessPathOf dom idx) off tUInt32 = .ok Eeff := by
  intro σ₁ aid' dom idx off heq ⟨di, hdom, hoff⟩ he
  simp only [C11.initialDeclaredPtr] at heq
  rcases heq with ⟨rfl, rfl, rfl⟩
  rw [hte] at hdom
  have hdi : di = ⟨0, tUInt32, 4, 1⟩ := by
    have : C11.resolveDomain rbTagEnv (.single tUInt32 []) = some ⟨0, tUInt32, 4, 1⟩ := by decide
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi; simp at hoff; subst hoff
  rcases heff with rfl | rfl
  · simp only [C11.checkEffectiveWrite, he, hte,
      show C11.isCharacterType tUInt32 = false by decide,
      show C11.resolveEffSubobj rbTagEnv tUInt32 (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = true by decide]
    cases G.cfg.strictAliasing <;> rfl
  · simp only [C11.checkEffectiveWrite, he, hte,
      show C11.isCharacterType tUInt32 = false by decide,
      show C11.resolveEffSubobj rbTagEnv tUInt32 (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = true by decide]
    cases G.cfg.strictAliasing <;> rfl

/-- Exclusive writable ownership of a single `uint32_t` cell (stack-declared or heap-allocated). -/
def WritableUInt (pOut : PtrVal) (v : LoadedVal) (EOut : EffTypeState := .declared tUInt32) : IProp GF :=
  iprop(∃ (aidOut : AllocId) (amOut : AllocMeta),
    ⌜pOut = C11.initialDeclaredPtr aidOut tUInt32 ∧
     (amOut.origin = .declared tUInt32 ∨ amOut.origin = .heap (some tUInt32)) ∧
     (EOut = .declared tUInt32 ∨ EOut = .established tUInt32) ∧
     amOut.readOnly = false ∧ amOut.size = 4⌝ ∗
    WritablePointsTo amOut EOut pOut tUInt32 1 v)

-- -------------------------------------------------------------------------
-- Modular Spec 3: `rb_push`
-- -------------------------------------------------------------------------

/-- `rb_push` preserves the FIFO invariant and capacity bound (`≤ 8`):
    returns `0` leaving the buffer unchanged when full, otherwise appends `val`
    and returns `1`. -/
theorem rb_push_spec (hprog : G.prog = ringBufProg)
    (p : PtrVal) (elems : List Int) (val : Int) (ks : List Frame)
    (hval : inRange tUInt val = true) {Φ : Val → IProp GF} :
    WritableRingBuf (GF := GF) p elems -∗
    (if elems.length = RB_CAPACITY then
      WritableRingBuf p elems -∗ WP (finish (.ofInt tInt 0) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}
     else
      WritableRingBuf p (elems ++ [val]) -∗ WP (finish (.ofInt tInt 1) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 1 [(3, pRB, .ofPtr p), (4, tUInt32, .ofInt tUInt val)] []
        ringBufProg_fn_rb_push.entry ks ringBufProg_fn_rb_push.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  have hszP : sizeof G.prog.tagEnv pRB = 8 := by rw [htag]; decide
  have hszL : sizeof G.prog.tagEnv tSize = 8 := by rw [htag]; decide
  have hszU : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have halignL : max 1 (alignof G.prog.tagEnv tSize) = 8 := by rw [htag]; decide
  have hcap : RB_CAPACITY = 8 := rfl
  have hbig : 8 < 2 ^ 64 := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  have hencP : C11.encodeObj G.prog.tagEnv pRB (.specified (.ptr p)) = some (C11.encodePtr p) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tRB p
  have hlenP : (C11.encodePtr p).length = 8 := C11.encodePtr_length p
  have hencV : C11.encodeObj G.prog.tagEnv tUInt32 (.specified (.int tUInt val)) = some (encodeInt tUInt val) :=
    encodeObj_uint_ok G.prog.tagEnv val hval
  have hlenV : (encodeInt tUInt val).length = 4 := encodeInt_length tUInt val
  have hrepV : C11.Represents G.prog.tagEnv tUInt32 (encodeInt tUInt val) (.specified (.int tUInt val)) :=
    represents_uint_ok G.prog.tagEnv val hval
  iintro Hrb Hcont
  unfold WritableRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsHead, HsCount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have hnc := rb_notConst_field true am Eeff tRB [] 0 hov htag
  have hhr : inRange tULong (Int.ofNat head) = true := inRange_ulong_of_lt head (by omega)
  have hcr : inRange tULong (Int.ofNat elems.length) = true := inRange_ulong_of_lt elems.length (by omega)
  -- Bind params `rb` (3) and `value` (4)
  iapply wp_bindParams_cons 1 3 pRB (.ofPtr (PtrVal.obj aid (.single tRB []) 0))
    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) [(4, tUInt32, .ofInt tUInt val)] []
    ringBufProg_fn_rb_push.entry ks ringBufProg_fn_rb_push.constParams
    (C11.encodePtr (PtrVal.obj aid (.single tRB []) 0)) rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP', hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_cons 1 4 tUInt32 (.ofInt tUInt val) (.specified (.int tUInt val)) [] [(3, aidP)]
    ringBufProg_fn_rb_push.entry ks ringBufProg_fn_rb_push.constParams
    (encodeInt tUInt val) rfl (by omega) hencV (by omega)
  iintro !> %aidV %amV %⟨hdurV, horigV, hszV', hroV⟩ #HiV HlV HsV
  iapply wp_bindParams_nil_any 1 [(4, aidV), (3, aidP)] ringBufProg_fn_rb_push.entry ks
    ringBufProg_fn_rb_push.constParams
  iintro !>
  let a0 : Activation := ⟨some 1, [], [(4, aidV), (3, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_push := by rw [hprog]; rfl
  have hentry : ringBufProg_fn_rb_push.entry = 6 := rfl
  rw [hentry]
  iapply wp_transfer_enter a0 6 3 ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[6]
    { id := 3, decls := [(5, tSize)] } ks hfn0 rfl rfl rfl rfl
  iintro !>
  iapply wp_enterScope_cons a0 3 5 tSize [] [] (.block 6) ks (by omega)
  iintro !> %aidT %amT %⟨hdurT, horigT, hszT, halT, hroT⟩ HsaT HsT
  iapply wp_enterScope_nil
  iintro !>
  let a1 : Activation := ⟨some 1, [⟨3, [(5, aidT)]⟩], [(4, aidV), (3, aidP)]⟩
  let a2 : Activation := ⟨some 1, [⟨4, []⟩, ⟨3, [(5, aidT)]⟩], [(4, aidV), (3, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_push := by rw [hprog]; rfl
  have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_push := by rw [hprog]; rfl
  have hslotP1 : C11.lookupSlot a1 3 = some aidP := rfl
  have hslotV1 : C11.lookupSlot a1 4 = some aidV := rfl
  have hslotT1 : C11.lookupSlot a1 5 = some aidT := rfl
  have htyP : C11.lookupDeclType ringBufProg_fn_rb_push 3 = some pRB := rfl
  have htyV : C11.lookupDeclType ringBufProg_fn_rb_push 4 = some tUInt32 := rfl
  have htyT : C11.lookupDeclType ringBufProg_fn_rb_push 5 = some tSize := rfl
  have hvtaT := rb_vta_local_int aidT amT tULong 8 hszL halignL htag hszT (by omega)
  have halignU : max 1 (alignof G.prog.tagEnv tUInt32) = 4 := by rw [htag]; decide
  have hvtaV := rb_vta_local_int aidV amV tUInt 4 hszU halignU htag hszV' (by omega)
  ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [HsP]
  · iapply rb_ptr_slice_to_pt aidP amP tRB _ 1 htag hszP' hszP $$ HsP
  ihave HptV : PointsTo amV (.declared tUInt32) (C11.initialDeclaredPtr aidV tUInt32) tUInt32 1
      (.specified (.int tUInt val)) $$ [HsV]
  · iapply slice_uint_to_wpt aidV amV (.declared tUInt32) 0 (C11.initialDeclaredPtr aidV tUInt32) 1 val hvtaV hval
    iexact HsV
  ihave HsaP : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pRB) pRB $$ [HlP]
  · unfold stackAlloc; iexists aidP, amP; isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroP⟩
    · iframe HiP HlP
  ihave HsaV : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidV tUInt32) tUInt32 $$ [HlV]
  · unfold stackAlloc; iexists aidV, amV; isplitr; · ipureintro; exact ⟨rfl, hdurV, horigV, hroV⟩
    · iframe HiV HlV
  -- Block 6: branch (rb->count == (ulong) 8) 5 4
  iapply wp_transfer_block a1 6 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[6] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_branch a1 6 5 4 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[6] hfn1 rfl rfl
  iintro !>
  iapply wp_expr_ro a1 _ (Frame.stmt a1 (.branch 5 4) :: ks)
  simp only [tULong_eq, tInt_eq, qNone_eq]
  iapply wpΔ_binOp_ro a1 .eq tULong _ _ (.ofInt tULong (Int.ofNat elems.length)) (.ofInt tULong 8)
    (.ofInt tInt (if Int.ofNat elems.length = 8 then 1 else 0))
    iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
            (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
          Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) ∗
          Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat elems.length)))
    iprop(emp)
    (evalTermBinOp_eq_ulong (Int.ofNat elems.length) 8 hcr h8L)
    $$ [HptP HsHead HsCount] []
  · iframe HptP HsHead HsCount
  · itrivial
  · iintro ⟨Hp, Hh, Hc⟩
    iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_push 3 aidP amP 1 aid am Eeff 1
      (Int.ofNat elems.length) 32 1 (encodeInt tULong (Int.ofNat head))
      htag hfn1 hslotP1 htyP hov hcr (by rw [encodeInt_length]; decide) $$ Hp Hh Hc
    iintro Hp' Hh' Hc'; isplitr; · ipureintro; rfl
    · iframe Hp' Hh' Hc'
  · iintro _
    rw [show Val.ofInt tULong 8 = .ofInt tULong (C11.convInt tULong 8) from rfl]
    iapply wpΔ_convInt_val_ro a1 tULong tInt 8 iprop(emp) (by decide)
    itrivial
  · iintro ⟨HptP, HsHead, HsCount⟩ _
    dsimp only [finish]
    by_cases hfull : elems.length = RB_CAPACITY
    · -- Full branch: return 0
      have hcond : (if Int.ofNat elems.length = 8 then (1 : Int) else 0) = 1 := by
        have heq8 : Int.ofNat elems.length = 8 := by rw [hfull, hcap]; rfl
        rw [heq8]; decide
      rw [hcond]
      iapply wp_resume_branch_true a1 5 4 _ ks (fun _ => by simp [C11.valAsTruthy, Val.ofInt])
      iintro !>
      iapply wp_transfer_enter a1 5 4 ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[5]
        { id := 4, decls := [] } ks hfn1 rfl rfl rfl rfl
      iintro !>
      iapply wp_enterScope_nil
      iintro !>
      iapply wp_transfer_block a2 5 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[5] hfn2 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a2 5 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[5] hfn2 rfl rfl
      iintro !>
      simp only [tInt_eq]
      iapply wp_term_val
      iintro !>
      dsimp only [finish]
      rw [show Val.loaded (.specified (.int tInt 0)) = Val.ofInt tInt 0 from rfl]
      iapply wp_resume_stmt_ret
      iintro !>
      iapply wp_transfer_pop_empty a2 4 [⟨3, [(5, aidT)]⟩] (.ret (.ofInt tInt 0)) ks
        ringBufProg_fn_rb_push [] hfn2 rfl rfl (by simp [a2, C11.Activation.scopePath, C11.commonPrefixLen])
      iintro !>
      ihave HfbT : FullBlock aidT amT (.declared tSize) $$ [HsT]
      · unfold FullBlock; iexists (List.replicate (sizeof G.prog.tagEnv tSize) .unspec)
        isplitr [HsT]; · ipureintro; simp [hszT]
        · iexact HsT
      iapply wp_transfer_pop_slot a1 3 5 aidT [] [] (.ret (.ofInt tInt 0)) ks
        ringBufProg_fn_rb_push [] tSize amT (.declared tSize) (by omega) hfn1 rfl rfl
        (by simp [a1, C11.Activation.scopePath, C11.commonPrefixLen]) $$ HsaT HfbT
      iintro !>
      iapply wp_transfer_pop_empty ⟨some 1, [⟨3, []⟩], [(4, aidV), (3, aidP)]⟩ 3 [] (.ret (.ofInt tInt 0)) ks
        ringBufProg_fn_rb_push [] hfn0 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
      iintro !>
      ihave HfbV : FullBlock aidV amV (.declared tUInt32) $$ [HptV]
      · iapply rb_int_pt_to_fullBlock aidV amV tUInt 4 val hszV' hszU $$ HptV
      iapply wp_transfer_ret_param a0 4 aidV [(3, aidP)] (.ofInt tInt 0) ks
        ringBufProg_fn_rb_push tUInt32 amV (.declared tUInt32) (by omega) hfn0 rfl rfl $$ HsaV HfbV
      iintro !>
      ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptP]
      · iapply rb_ptr_pt_to_fullBlock aidP amP tRB _ hszP' hszP $$ HptP
      iapply wp_transfer_ret_param ⟨some 1, [], [(3, aidP)]⟩ 3 aidP [] (.ofInt tInt 0) ks
        ringBufProg_fn_rb_push pRB amP (.declared pRB) (by omega) hfn0 rfl rfl $$ HsaP HfbP
      iintro !>
      iapply wp_transfer_ret_done _ _ ks rfl rfl
      iintro !>
      rw [ite_eq_left hfull]
      dsimp only [finish]
      iapply Hcont
      iexists aid, am, Eeff, tRB, [], 0, arr, head
      isplitr [Hdata HsHead HsCount]
      · ipureintro; exact ⟨rfl, hov, hhead, hlen, harr, hfifo⟩
      · iframe Hdata HsHead HsCount
    · -- Non-full branch: elems.length < 8
      have hlt8 : elems.length < 8 := by omega
      have hcond : (if Int.ofNat elems.length = 8 then (1 : Int) else 0) = 0 := by
        have hne8 : Int.ofNat elems.length ≠ 8 := fun h => by
          have : elems.length = 8 := Int.ofNat.inj h; omega
        exact ite_eq_right hne8
      rw [hcond]
      iapply wp_resume_branch_false a1 5 4 _ ks (fun _ => by simp [C11.valAsTruthy, Val.ofInt])
      iintro !>
      -- Block 4: init tail = (rb->head + rb->count) % (ulong) 8
      let tail : Nat := (head + elems.length) % 8
      have htail_lt : tail < 8 := Nat.mod_lt _ (by omega)
      have hsum_range : inRange tULong (Int.ofNat (head + elems.length)) = true :=
        inRange_ulong_of_lt (head + elems.length) (by omega)
      have htail_range : inRange tULong (Int.ofNat tail) = true :=
        inRange_ulong_of_lt tail (by omega)
      have hadd_eval : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat head)) (.ofInt tULong (Int.ofNat elems.length)) =
          .ok (.ofInt tULong (Int.ofNat (head + elems.length))) := by
        rw [evalTermBinOp_add_ulong _ _ hhr hcr]
        have : Int.ofNat head + Int.ofNat elems.length = Int.ofNat (head + elems.length) := rfl
        rw [this, wrapUnsigned_64_of_nat _ (by omega)]
      have hrem_eval : C11.evalTermBinOp .rem tULong (.ofInt tULong (Int.ofNat (head + elems.length))) (.ofInt tULong 8) =
          .ok (.ofInt tULong (Int.ofNat tail)) := by
        rw [evalTermBinOp_rem_ulong _ _ hsum_range h8L (by decide), rb_tmod_8]
      iapply wp_transfer_block a1 4 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[4] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_init a1 4 3 5 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[4] hfn1 rfl rfl
      iintro !>
      iapply wp_expr_ro a1 _ (Frame.stmt a1 (.initDecl 5 3) :: ks)
      simp only [tULong_eq, tInt_eq, qNone_eq]
      -- Split HptP, HsHead, HsCount into halves for `rb->head + rb->count`
      icases rb_PointsTo_split_half amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB
          (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ HptP with ⟨HptP1, HptP2⟩
      icases rb_slice_split_half aid 32 am Eeff (encodeInt tULong (Int.ofNat head)) 1 $$ HsHead with ⟨HsH1, HsH2⟩
      icases rb_slice_split_half aid 40 am Eeff (encodeInt tULong (Int.ofNat elems.length)) 1 $$ HsCount with ⟨HsC1, HsC2⟩
      iapply wpΔ_binOp_ro a1 .rem tULong _ _
        (.ofInt tULong (Int.ofNat (head + elems.length))) (.ofInt tULong 8) (.ofInt tULong (Int.ofNat tail))
        iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
              PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
              Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)) ∗
              Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)) ∗
              Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat elems.length)) ∗
              Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat elems.length)))
        iprop(emp) hrem_eval $$ [HptP1 HptP2 HsH1 HsH2 HsC1 HsC2] []
      · iframe HptP1 HptP2 HsH1 HsH2 HsC1 HsC2
      · itrivial
      · iintro ⟨Hp1, Hp2, Hh1, Hh2, Hc1, Hc2⟩
        iapply wpΔ_binOp_ro a1 .add tULong _ _
          (.ofInt tULong (Int.ofNat head)) (.ofInt tULong (Int.ofNat elems.length))
          (.ofInt tULong (Int.ofNat (head + elems.length)))
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat elems.length)) ∗
                Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)))
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)) ∗
                Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat elems.length)))
          hadd_eval $$ [Hp1 Hc1 Hh1] [Hp2 Hh2 Hc2]
        · iframe Hp1 Hc1 Hh1
        · iframe Hp2 Hh2 Hc2
        · iintro ⟨Hp1, Hc1, Hh1⟩
          iapply wpΔ_load_rb_head_ro_sep a1 ringBufProg_fn_rb_push 3 aidP amP (Qp.half 1) aid am Eeff (Qp.half 1)
            (Int.ofNat head) 40 (Qp.half 1) (encodeInt tULong (Int.ofNat elems.length))
            htag hfn1 hslotP1 htyP hov hhr (by rw [encodeInt_length]; decide) $$ Hp1 Hc1 Hh1
          iintro Hp1' Hc1' Hh1'; isplitr; · ipureintro; rfl
          · iframe Hp1' Hc1' Hh1'
        · iintro ⟨Hp2, Hh2, Hc2⟩
          iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_push 3 aidP amP (Qp.half 1) aid am Eeff (Qp.half 1)
            (Int.ofNat elems.length) 32 (Qp.half 1) (encodeInt tULong (Int.ofNat head))
            htag hfn1 hslotP1 htyP hov hcr (by rw [encodeInt_length]; decide) $$ Hp2 Hh2 Hc2
          iintro Hp2' Hh2' Hc2'; isplitr; · ipureintro; rfl
          · iframe Hp2' Hh2' Hc2'
        · iintro ⟨Hp1, Hc1, Hh1⟩ ⟨Hp2, Hh2, Hc2⟩
          isplitr; · ipureintro; rfl
          · iframe Hp1 Hp2 Hh1 Hh2 Hc1 Hc2
      · iintro _
        rw [show Val.ofInt tULong 8 = .ofInt tULong (C11.convInt tULong 8) from rfl]
        iapply wpΔ_convInt_val_ro a1 tULong tInt 8 iprop(emp) (by decide)
        itrivial
      · iintro ⟨Hp1, Hp2, Hh1, Hh2, Hc1, Hc2⟩ _
        dsimp only [finish]
        rw [show Val.ofInt tULong (Int.ofNat tail) = Val.loaded (.specified (.int tULong (Int.ofNat tail))) from rfl]
        iapply wp_resume_initDecl a1 5 3 ringBufProg_fn_rb_push aidT amT tSize
          (List.replicate (sizeof G.prog.tagEnv tSize) .unspec) (encodeInt tULong (Int.ofNat tail))
          (.specified (.int tULong (Int.ofNat tail))) ks hfn1 hslotT1 htyT (by rw [hszT]) (by omega)
          (by rw [halignL, halT]; omega) (by simp [hszT]) (encodeObj_ulong_ok G.prog.tagEnv _ htail_range)
          (by rw [encodeInt_length]; exact hszT.symm ▸ hszL.symm) $$ HsT
        iintro !> HsTval
        -- Re-merge HptP, HsHead, HsCount
        ihave HsHead : Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) $$ [Hh1 Hh2]
        · iapply rb_slice_merge_half; iframe Hh1 Hh2
        ihave HsCount : Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat elems.length)) $$ [Hc1 Hc2]
        · iapply rb_slice_merge_half; iframe Hc1 Hc2
        ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
            (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [Hp1 Hp2]
        · iapply rb_local_ptr_merge_half aidP amP tRB _ (by simp) htag hszP' hszP (by decide)
          iframe Hp1 Hp2
        -- Block 3: rb->data[tail] = value
        iapply wp_transfer_block a1 3 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[3] hfn1 rfl rfl
        iintro !>
        iapply wp_stmt_eval a1 3 2 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[3] hfn1 rfl rfl
        iintro !>
        simp only [tULong_eq, tUInt_eq, qNone_eq]
        icases RBDataSlices_acc aid am Eeff 0 1 arr tail htail_lt $$ Hdata with ⟨HslotTail, HdataRest⟩
        have hvtaTail := rb_vta_data true aid am Eeff tRB [] 0 tail htail_lt htag hov
        ihave HwptTail : WritablePointsTo am Eeff (rbDataElemPtr aid tRB [] tail) tUInt32 1
            (.specified (.int tUInt (arr tail))) $$ [HslotTail]
        · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
          · iapply slice_uint_to_wpt aid am Eeff (tail * 4) (rbDataElemPtr aid tRB [] tail) 1 (arr tail) hvtaTail (harr tail htail_lt)
            rw [show 0 + tail * 4 = tail * 4 by omega]; iexact HslotTail
        ihave HptTval : PointsTo amT (.declared tSize) (C11.initialDeclaredPtr aidT tSize) tSize 1
            (.specified (.int tULong (Int.ofNat tail))) $$ [HsTval]
        · iapply slice_ulong_to_wpt aidT amT (.declared tSize) 0 (C11.initialDeclaredPtr aidT tSize) 1 (Int.ofNat tail) hvtaT htail_range
          iexact HsTval
        iapply wp_store_ro_sep a1 am Eeff (rbDataElemPtr aid tRB [] tail) tUInt32
          (.specified (.int tUInt (arr tail))) (.specified (.int tUInt val)) (encodeInt tUInt val)
          _ _ (Frame.stmt a1 (.next 2) :: ks)
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) ∗
                PointsTo amT (.declared tSize) (C11.initialDeclaredPtr aidT tSize) tSize 1
                  (.specified (.int tULong (Int.ofNat tail))))
          iprop(PointsTo amV (.declared tUInt32) (C11.initialDeclaredPtr aidV tUInt32) tUInt32 1
                  (.specified (.int tUInt val)))
          (fun aid' dom idx heq => by
            have ha : aid' = aid := by simp [rbDataElemPtr] at heq; exact heq.1.symm
            subst ha; exact hnc.2.2 tail aid' dom idx heq)
          hencV (by rw [hlenV, hszU]) hrepV (rb_effWrite_data true aid am Eeff tRB [] 0 tail htail_lt htag hov)
          $$ [HptP HsHead HptTval] HptV HwptTail
        · iframe HptP HsHead HptTval
        · iintro ⟨Hp, Hh, Ht⟩
          iapply wpΔ_rb_data_elem_addr a1 ringBufProg_fn_rb_push 3 aidP amP 1 aid am Eeff 32 1
            (encodeInt tULong (Int.ofNat head)) (.load tSize (.localAddr 5)) tail _
            htag hfn1 hslotP1 htyP htail_lt (by rw [encodeInt_length]; decide)
            (wpΔ_load_local_ulong_ro_sep a1 ringBufProg_fn_rb_push 5 aidT amT (Int.ofNat tail) 1 hfn1 hslotT1 htyT)
            $$ Hp Hh Ht
          iintro Hp' Hh' Ht'; isplitr; · ipureintro; rfl
          · iframe Hp' Hh' Ht'
        · iintro Hv
          iapply wpΔ_wand $$ [Hv] []
          · iapply wpΔ_load_local_uint_ro_sep a1 ringBufProg_fn_rb_push 4 aidV amV val 1 hfn1 hslotV1 htyV $$ Hv
          · iintro %v ⟨%hv, Hv'⟩; subst hv
            isplitr; · ipureintro; rfl
            · iexact Hv'
        · iintro ⟨HptP, HsHead, HptTval⟩ HptV HwptTailNew
          dsimp only [finish]
          iapply wp_resume_stmt_next
          iintro !>
          iapply rb_unpack_int aid am Eeff (rbDataElemPtr aid tRB [] tail) tUInt (tail * 4) val
            (rb_loc_unique_data aid am Eeff tail htag) $$ HwptTailNew
          iintro HsTailNew
          let arr' : Nat → Int := fun j => if j = tail then val else arr j
          ihave HdataNew : RBDataSlices aid am Eeff 0 1 arr' $$ [HdataRest HsTailNew]
          · iapply HdataRest
            rw [show 0 + tail * 4 = tail * 4 by omega]; iexact HsTailNew
          -- Block 2: rb->count = rb->count + (ulong) 1
          iapply wp_transfer_block a1 2 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[2] hfn1 rfl rfl
          iintro !>
          iapply wp_stmt_eval a1 2 1 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[2] hfn1 rfl rfl
          iintro !>
          simp only [tULong_eq, qNone_eq]
          have hc1r : inRange tULong (Int.ofNat (elems.length + 1)) = true :=
            inRange_ulong_of_lt (elems.length + 1) (by omega)
          have hinc_eval : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat elems.length)) (.ofInt tULong 1) =
              .ok (.ofInt tULong (Int.ofNat (elems.length + 1))) := by
            rw [evalTermBinOp_add_ulong _ _ hcr h1L]
            have : Int.ofNat elems.length + (1 : Int) = Int.ofNat (elems.length + 1) := rfl
            rw [this, wrapUnsigned_64_of_nat _ (by omega)]
          have hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
          ihave HwptC : WritablePointsTo am Eeff (rbCountPtr aid tRB []) tSize 1
              (.specified (.int tULong (Int.ofNat elems.length))) $$ [HsCount]
          · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
            · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) 1 (Int.ofNat elems.length) hvtaC hcr
              iexact HsCount
          icases rb_PointsTo_split_half amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB
              (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ HptP with ⟨Hp1, Hp2⟩
          icases rb_slice_split_half aid 32 am Eeff (encodeInt tULong (Int.ofNat head)) 1 $$ HsHead with ⟨Hh1, Hh2⟩
          iapply wp_store_compat_read_self a1 am Eeff (rbCountPtr aid tRB []) tSize
            (.specified (.int tULong (Int.ofNat elems.length))) (.specified (.int tULong (Int.ofNat (elems.length + 1))))
            (encodeInt tULong (Int.ofNat (elems.length + 1))) _ _ (Frame.stmt a1 (.next 1) :: ks)
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)))
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)))
            aid 40 (encodeInt tULong (Int.ofNat elems.length)) hro
            (rb_loc_unique_count aid am Eeff htag) (fun _ hr => rep_int_bytes hr)
            (fun aid' dom idx heq => by
              have ha : aid' = aid := by simp [rbCountPtr] at heq; exact heq.1.symm
              subst ha; exact hnc.2.1 aid' dom idx heq)
            (encodeObj_ulong_ok G.prog.tagEnv _ hc1r) (by rw [encodeInt_length]; exact hszL.symm)
            (represents_ulong_ok G.prog.tagEnv _ hc1r) (rb_effWrite_count true aid am Eeff tRB [] 0 htag hov)
            $$ [Hp1 Hh1] [Hp2 Hh2] HwptC
          · iframe Hp1 Hh1
          · iframe Hp2 Hh2
          · iintro ⟨Hp1, Hh1⟩ HptCh
            iapply wpΔ_rb_field_addr a1 ringBufProg_fn_rb_push 3 aidP amP (Qp.half 1) aid am Eeff
              32 (Qp.half 1) (encodeInt tULong (Int.ofNat head)) "count" (rbCountPtr aid tRB [])
              hfn1 hslotP1 htyP (by rw [encodeInt_length]; decide) (by simpa using hsh.2.1) $$ Hp1 Hh1
            iintro Hp1' Hh1'; isplitr; · ipureintro; rfl
            · iframe Hp1' Hh1' HptCh
          · iintro ⟨Hp2, Hh2⟩ HptCh
            iapply wpΔ_binOp_ro a1 .add tULong _ _ (.ofInt tULong (Int.ofNat elems.length)) (.ofInt tULong 1)
              (.ofInt tULong (Int.ofNat (elems.length + 1)))
              iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                    Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)) ∗
                    PointsTo am Eeff (rbCountPtr aid tRB []) tSize (Qp.half 1)
                      (.specified (.int tULong (Int.ofNat elems.length))))
              iprop(emp) hinc_eval $$ [Hp2 Hh2 HptCh] []
            · iframe Hp2 Hh2 HptCh
            · itrivial
            · iintro ⟨Hp2, Hh2, HptCh⟩
              iapply rb_unpack_int_ro aid am Eeff (rbCountPtr aid tRB []) tULong (Qp.half 1) 40
                (Int.ofNat elems.length) (rb_loc_unique_count aid am Eeff htag) $$ HptCh
              iintro HsCh
              iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_push 3 aidP amP (Qp.half 1) aid am Eeff (Qp.half 1)
                (Int.ofNat elems.length) 32 (Qp.half 1) (encodeInt tULong (Int.ofNat head))
                htag hfn1 hslotP1 htyP hov hcr (by rw [encodeInt_length]; decide) $$ Hp2 Hh2 HsCh
              iintro Hp2' Hh2' HsCh'; isplitr; · ipureintro; rfl
              · ihave HptCh' : PointsTo am Eeff (rbCountPtr aid tRB []) tSize (Qp.half 1)
                    (.specified (.int tULong (Int.ofNat elems.length))) $$ [HsCh']
                · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) (Qp.half 1)
                    (Int.ofNat elems.length) hvtaC hcr; iexact HsCh'
                iframe Hp2' Hh2' HptCh'
            · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
            · iintro ⟨Hp2', Hh2', HptCh'⟩ _; isplitr; · ipureintro; rfl
              · iframe Hp2' Hh2' HptCh'
          · iintro ⟨Hp1, Hh1⟩ ⟨Hp2, Hh2⟩ HwptCnew
            dsimp only [finish]
            iapply wp_resume_stmt_next
            iintro !>
            -- Merge Hp1/Hp2 and Hh1/Hh2
            ihave HsHeadNew : Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) $$ [Hh1 Hh2]
            · iapply rb_slice_merge_half; iframe Hh1 Hh2
            ihave HptPfull : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [Hp1 Hp2]
            · iapply rb_local_ptr_merge_half aidP amP tRB _ (by simp) htag hszP' hszP (by decide)
              iframe Hp1 Hp2
            iapply rb_unpack_int aid am Eeff (rbCountPtr aid tRB []) tULong 40
              (Int.ofNat (elems.length + 1)) (rb_loc_unique_count aid am Eeff htag) $$ HwptCnew
            iintro HsCountNew
            -- Block 1: return 1
            iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[1] hfn1 rfl rfl
            iintro !>
            iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[1] hfn1 rfl rfl
            iintro !>
            simp only [tInt_eq]
            iapply wp_term_val
            iintro !>
            dsimp only [finish]
            rw [show Val.loaded (.specified (.int tInt 1)) = Val.ofInt tInt 1 from rfl]
            iapply wp_resume_stmt_ret
            iintro !>
            ihave HfbT : FullBlock aidT amT (.declared tSize) $$ [HptTval]
            · iapply rb_int_pt_to_fullBlock aidT amT tULong 8 (Int.ofNat tail) hszT hszL $$ HptTval
            iapply wp_transfer_pop_slot a1 3 5 aidT [] [] (.ret (.ofInt tInt 1)) ks
              ringBufProg_fn_rb_push [] tSize amT (.declared tSize) (by omega) hfn1 rfl rfl
              (by simp [a1, C11.Activation.scopePath, C11.commonPrefixLen]) $$ HsaT HfbT
            iintro !>
            iapply wp_transfer_pop_empty ⟨some 1, [⟨3, []⟩], [(4, aidV), (3, aidP)]⟩ 3 [] (.ret (.ofInt tInt 1)) ks
              ringBufProg_fn_rb_push [] hfn0 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
            iintro !>
            ihave HfbV : FullBlock aidV amV (.declared tUInt32) $$ [HptV]
            · iapply rb_int_pt_to_fullBlock aidV amV tUInt 4 val hszV' hszU $$ HptV
            iapply wp_transfer_ret_param a0 4 aidV [(3, aidP)] (.ofInt tInt 1) ks
              ringBufProg_fn_rb_push tUInt32 amV (.declared tUInt32) (by omega) hfn0 rfl rfl $$ HsaV HfbV
            iintro !>
            ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptPfull]
            · iapply rb_ptr_pt_to_fullBlock aidP amP tRB _ hszP' hszP $$ HptPfull
            iapply wp_transfer_ret_param ⟨some 1, [], [(3, aidP)]⟩ 3 aidP [] (.ofInt tInt 1) ks
              ringBufProg_fn_rb_push pRB amP (.declared pRB) (by omega) hfn0 rfl rfl $$ HsaP HfbP
            iintro !>
            iapply wp_transfer_ret_done _ _ ks rfl rfl
            iintro !>
            rw [ite_eq_right hfull]
            dsimp only [finish]
            iapply Hcont
            iexists aid, am, Eeff, tRB, [], 0, arr', head
            isplitr [HdataNew HsHeadNew HsCountNew]
            · ipureintro
              refine ⟨rfl, hov, hhead, by simp; omega, ?_, ?_⟩
              · intro j hj; dsimp only [arr']; split
                · exact hval
                · exact harr j hj
              · intro k hk
                simp only [List.length_append, List.length_singleton] at hk
                by_cases hke : k < elems.length
                · have hne : (head + k) % 8 ≠ tail := by
                    dsimp only [tail]; omega
                  dsimp only [arr']; rw [hcap, ite_eq_right hne, ← hcap, hfifo k hke, List.getElem_append_left hke]
                · have hkeq : k = elems.length := by omega
                  subst hkeq
                  dsimp only [arr', tail]; simp [hcap]
            · rw [List.length_append, List.length_singleton]
              iframe HdataNew HsHeadNew HsCountNew

-- -------------------------------------------------------------------------
-- Modular Spec 4: `rb_pop`
-- -------------------------------------------------------------------------

/-- `rb_pop` preserves the FIFO invariant and capacity bound (`≤ 8`):
    returns `0` leaving both buffer and `*out` unchanged when empty, otherwise
    writes the front element `x` to `*out`, advances `head`, and returns `1`. -/
theorem rb_pop_spec (hprog : G.prog = ringBufProg)
    (p pOut : PtrVal) (elems : List Int) (lvOut : LoadedVal) (ks : List Frame)
    {EOut : EffTypeState} {Φ : Val → IProp GF} :
    WritableRingBuf (GF := GF) p elems -∗
    WritableUInt pOut lvOut EOut -∗
    (match elems with
     | [] =>
       WritableRingBuf p [] -∗ WritableUInt pOut lvOut EOut -∗
         WP (finish (.ofInt tInt 0) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}
     | x :: rest =>
       WritableRingBuf p rest -∗ WritableUInt pOut (.specified (.int tUInt x)) EOut -∗
         WP (finish (.ofInt tInt 1) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 2 [(6, pRB, .ofPtr p), (7, pUInt, .ofPtr pOut)] []
        ringBufProg_fn_rb_pop.entry ks ringBufProg_fn_rb_pop.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  have hszP : sizeof G.prog.tagEnv pRB = 8 := by rw [htag]; decide
  have hszPU : sizeof G.prog.tagEnv pUInt = 8 := by rw [htag]; decide
  have hszL : sizeof G.prog.tagEnv tSize = 8 := by rw [htag]; decide
  have hszU : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have hcap : RB_CAPACITY = 8 := rfl
  have hbig : 8 < 2 ^ 64 := by decide
  have h0L : inRange tULong 0 = true := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  have hencP : C11.encodeObj G.prog.tagEnv pRB (.specified (.ptr p)) = some (C11.encodePtr p) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tRB p
  have hlenP : (C11.encodePtr p).length = 8 := C11.encodePtr_length p
  have hencPO : C11.encodeObj G.prog.tagEnv pUInt (.specified (.ptr pOut)) = some (C11.encodePtr pOut) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tUInt32 pOut
  have hlenPO : (C11.encodePtr pOut).length = 8 := C11.encodePtr_length pOut
  iintro Hrb Hout Hcont
  unfold WritableRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsHead, HsCount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have hnc := rb_notConst_field true am Eeff tRB [] 0 hov htag
  have hhr : inRange tULong (Int.ofNat head) = true := inRange_ulong_of_lt head (by omega)
  have hcr : inRange tULong (Int.ofNat elems.length) = true := inRange_ulong_of_lt elems.length (by omega)
  -- Bind params `rb` (6) and `out` (7)
  iapply wp_bindParams_cons 2 6 pRB (.ofPtr (PtrVal.obj aid (.single tRB []) 0))
    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) [(7, pUInt, .ofPtr pOut)] []
    ringBufProg_fn_rb_pop.entry ks ringBufProg_fn_rb_pop.constParams
    (C11.encodePtr (PtrVal.obj aid (.single tRB []) 0)) rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP', hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_cons 2 7 pUInt (.ofPtr pOut) (.specified (.ptr pOut)) [] [(6, aidP)]
    ringBufProg_fn_rb_pop.entry ks ringBufProg_fn_rb_pop.constParams
    (C11.encodePtr pOut) rfl (by omega) hencPO (by omega)
  iintro !> %aidO %amO %⟨hdurO, horigO, hszO', hroO⟩ #HiO HlO HsO
  iapply wp_bindParams_nil_any 2 [(7, aidO), (6, aidP)] ringBufProg_fn_rb_pop.entry ks
    ringBufProg_fn_rb_pop.constParams
  iintro !>
  let a0 : Activation := ⟨some 2, [], [(7, aidO), (6, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_pop := by rw [hprog]; rfl
  have hentry : ringBufProg_fn_rb_pop.entry = 6 := rfl
  rw [hentry]
  iapply wp_transfer_enter a0 6 5 ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[6]
    { id := 5, decls := [] } ks hfn0 rfl rfl rfl rfl
  iintro !>
  iapply wp_enterScope_nil
  iintro !>
  let a1 : Activation := ⟨some 2, [⟨5, []⟩], [(7, aidO), (6, aidP)]⟩
  let a2 : Activation := ⟨some 2, [⟨6, []⟩, ⟨5, []⟩], [(7, aidO), (6, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_pop := by rw [hprog]; rfl
  have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_pop := by rw [hprog]; rfl
  have hslotP1 : C11.lookupSlot a1 6 = some aidP := rfl
  have hslotO1 : C11.lookupSlot a1 7 = some aidO := rfl
  have htyP : C11.lookupDeclType ringBufProg_fn_rb_pop 6 = some pRB := rfl
  have htyO : C11.lookupDeclType ringBufProg_fn_rb_pop 7 = some pUInt := rfl
  ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [HsP]
  · iapply rb_ptr_slice_to_pt aidP amP tRB _ 1 htag hszP' hszP $$ HsP
  ihave HptO : PointsTo amO (.declared pUInt) (C11.initialDeclaredPtr aidO pUInt) pUInt 1
      (.specified (.ptr pOut)) $$ [HsO]
  · iapply rb_ptr_slice_to_pt aidO amO tUInt32 pOut 1 htag hszO' hszPU $$ HsO
  ihave HsaP : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pRB) pRB $$ [HlP]
  · unfold stackAlloc; iexists aidP, amP; isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroP⟩
    · iframe HiP HlP
  ihave HsaO : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidO pUInt) pUInt $$ [HlO]
  · unfold stackAlloc; iexists aidO, amO; isplitr; · ipureintro; exact ⟨rfl, hdurO, horigO, hroO⟩
    · iframe HiO HlO
  -- Block 6: branch (rb->count == (ulong) 0) 5 4
  iapply wp_transfer_block a1 6 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[6] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_branch a1 6 5 4 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[6] hfn1 rfl rfl
  iintro !>
  iapply wp_expr_ro a1 _ (Frame.stmt a1 (.branch 5 4) :: ks)
  simp only [tULong_eq, tInt_eq, qNone_eq]
  iapply wpΔ_binOp_ro a1 .eq tULong _ _ (.ofInt tULong (Int.ofNat elems.length)) (.ofInt tULong 0)
    (.ofInt tInt (if Int.ofNat elems.length = 0 then 1 else 0))
    iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
            (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
          Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) ∗
          Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat elems.length)))
    iprop(emp)
    (evalTermBinOp_eq_ulong (Int.ofNat elems.length) 0 hcr h0L)
    $$ [HptP HsHead HsCount] []
  · iframe HptP HsHead HsCount
  · itrivial
  · iintro ⟨Hp, Hh, Hc⟩
    iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_pop 6 aidP amP 1 aid am Eeff 1
      (Int.ofNat elems.length) 32 1 (encodeInt tULong (Int.ofNat head))
      htag hfn1 hslotP1 htyP hov hcr (by rw [encodeInt_length]; decide) $$ Hp Hh Hc
    iintro Hp' Hh' Hc'; isplitr; · ipureintro; rfl
    · iframe Hp' Hh' Hc'
  · iintro _
    rw [show Val.ofInt tULong 0 = .ofInt tULong (C11.convInt tULong 0) from rfl]
    iapply wpΔ_convInt_val_ro a1 tULong tInt 0 iprop(emp) (by decide)
    itrivial
  · iintro ⟨HptP, HsHead, HsCount⟩ _
    dsimp only [finish]
    cases elems with
    | nil =>
      -- Empty branch: return 0
      iapply wp_resume_branch_true a1 5 4 _ ks (fun _ => by simp [C11.valAsTruthy, Val.ofInt])
      iintro !>
      iapply wp_transfer_enter a1 5 6 ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[5]
        { id := 6, decls := [] } ks hfn1 rfl rfl rfl rfl
      iintro !>
      iapply wp_enterScope_nil
      iintro !>
      iapply wp_transfer_block a2 5 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[5] hfn2 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a2 5 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[5] hfn2 rfl rfl
      iintro !>
      simp only [tInt_eq]
      iapply wp_term_val
      iintro !>
      dsimp only [finish]
      rw [show Val.loaded (.specified (.int tInt 0)) = Val.ofInt tInt 0 from rfl]
      iapply wp_resume_stmt_ret
      iintro !>
      iapply wp_transfer_pop_empty a2 6 [⟨5, []⟩] (.ret (.ofInt tInt 0)) ks
        ringBufProg_fn_rb_pop [] hfn2 rfl rfl (by simp [a2, C11.Activation.scopePath, C11.commonPrefixLen])
      iintro !>
      iapply wp_transfer_pop_empty ⟨some 2, [⟨5, []⟩], [(7, aidO), (6, aidP)]⟩ 5 [] (.ret (.ofInt tInt 0)) ks
        ringBufProg_fn_rb_pop [] hfn0 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
      iintro !>
      ihave HfbO : FullBlock aidO amO (.declared pUInt) $$ [HptO]
      · iapply rb_ptr_pt_to_fullBlock aidO amO tUInt32 pOut hszO' hszPU $$ HptO
      iapply wp_transfer_ret_param a0 7 aidO [(6, aidP)] (.ofInt tInt 0) ks
        ringBufProg_fn_rb_pop pUInt amO (.declared pUInt) (by omega) hfn0 rfl rfl $$ HsaO HfbO
      iintro !>
      ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptP]
      · iapply rb_ptr_pt_to_fullBlock aidP amP tRB _ hszP' hszP $$ HptP
      iapply wp_transfer_ret_param ⟨some 2, [], [(6, aidP)]⟩ 6 aidP [] (.ofInt tInt 0) ks
        ringBufProg_fn_rb_pop pRB amP (.declared pRB) (by omega) hfn0 rfl rfl $$ HsaP HfbP
      iintro !>
      iapply wp_transfer_ret_done _ _ ks rfl rfl
      iintro !>
      dsimp only [finish]
      iapply Hcont $$ [Hdata HsHead HsCount] Hout
      iexists aid, am, Eeff, tRB, [], 0, arr, head
      isplitr [Hdata HsHead HsCount]
      · ipureintro; exact ⟨rfl, hov, hhead, hlen, harr, hfifo⟩
      · iframe Hdata HsHead HsCount
    | cons x rest =>
      -- Non-empty branch: pop x into *out, advance head, decrement count, return 1
      have hlen_pos : 0 < (x :: rest).length := by simp
      have hcond : (if Int.ofNat (x :: rest).length = 0 then (1 : Int) else 0) = 0 := by
        have hne0 : Int.ofNat (x :: rest).length ≠ 0 := by
          intro h; have := Int.ofNat.inj h; simp at this
        exact ite_eq_right hne0
      rw [hcond]
      iapply wp_resume_branch_false a1 5 4 _ ks (fun _ => by simp [C11.valAsTruthy, Val.ofInt])
      iintro !>
      have hax : arr head = x := by
        have h0 := hfifo 0 hlen_pos
        rw [hcap, show (head + 0) % 8 = head by omega] at h0
        simpa using h0
      have hx_range : inRange tUInt x = true := by rw [← hax]; exact harr head hhead
      have hencX : C11.encodeObj G.prog.tagEnv tUInt32 (.specified (.int tUInt x)) = some (encodeInt tUInt x) :=
        encodeObj_uint_ok G.prog.tagEnv x hx_range
      have hlenX : (encodeInt tUInt x).length = 4 := encodeInt_length tUInt x
      have hrepX : C11.Represents G.prog.tagEnv tUInt32 (encodeInt tUInt x) (.specified (.int tUInt x)) :=
        represents_uint_ok G.prog.tagEnv x hx_range
      -- Helper to merge two half-shares of HptP
      have hlocP : ∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv amP (.declared pRB)
          (C11.initialDeclaredPtr aidP pRB) pRB a' o' → a' = aidP ∧ o' = 0 := by
        intro a' o' hv; refine ⟨hv.1.symm, ?_⟩
        rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
        rw [htag] at hdom
        have hdi : di = ⟨0, pRB, 8, 1⟩ := by
          have : C11.resolveDomain rbTagEnv (.single pRB []) = some ⟨0, pRB, 8, 1⟩ := by decide
          rw [this] at hdom; exact (Option.some.inj hdom).symm
        subst hdi; simp at hoff; exact hoff
      -- Block 4: *out = rb->data[rb->head]
      iapply wp_transfer_block a1 4 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[4] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_eval a1 4 3 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[4] hfn1 rfl rfl
      iintro !>
      simp only [tULong_eq, tUInt_eq, qNone_eq]
      unfold WritableUInt
      icases Hout with ⟨%aidOut, %amOut, %⟨hpOut_eq, horigOut, heffOut, hroOut, hszOut⟩, HwptOut⟩
      subst hpOut_eq
      icases RBDataSlices_acc aid am Eeff 0 1 arr head hhead $$ Hdata with ⟨HslotH, HdataRest⟩
      have hvtaSlotH := rb_vta_data true aid am Eeff tRB [] 0 head hhead htag hov
      ihave HptSlotH : PointsTo am Eeff (rbDataElemPtr aid tRB [] head) tUInt32 1
          (.specified (.int tUInt x)) $$ [HslotH]
      · iapply slice_uint_to_wpt aid am Eeff (head * 4) (rbDataElemPtr aid tRB [] head) 1 x hvtaSlotH hx_range
        rw [← hax]
        have heq_sl : Slice (GF := GF) aid (0 + head * 4) 1 am Eeff (encodeInt tUInt (arr head)) ⊢
            Slice aid (head * 4) 1 am Eeff (encodeInt tUInt (arr head)) := by
          rw [Nat.zero_add]
        iapply heq_sl; iexact HslotH
      iapply wp_store_ro_sep a1 amOut EOut (C11.initialDeclaredPtr aidOut tUInt32) tUInt32
        lvOut (.specified (.int tUInt x)) (encodeInt tUInt x) _ _ (Frame.stmt a1 (.next 3) :: ks)
        iprop(PointsTo amO (.declared pUInt) (C11.initialDeclaredPtr aidO pUInt) pUInt 1
                (.specified (.ptr (C11.initialDeclaredPtr aidOut tUInt32))))
        iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
              Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) ∗
              Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
              PointsTo am Eeff (rbDataElemPtr aid tRB [] head) tUInt32 1 (.specified (.int tUInt x)))
        (fun a' dom idx heq => by
          have ha : a' = aidOut := by simp [C11.initialDeclaredPtr] at heq; exact heq.1.symm
          subst ha; exact rb_notConst_uint amOut htag horigOut a' dom idx heq)
        hencX (by rw [hlenX, hszU]) hrepX (rb_effWrite_uint aidOut amOut EOut htag heffOut)
        $$ HptO [HptP HsHead HsCount HptSlotH] HwptOut
      · iframe HptP HsHead HsCount HptSlotH
      · iapply wpΔ_load_local_ptr_ro_sep a1 ringBufProg_fn_rb_pop 7 aidO amO tUInt32
          (C11.initialDeclaredPtr aidOut tUInt32) 1 hfn1 hslotO1 htyO
      · iintro ⟨Hp, Hh, Hc, Hsl⟩
        icases rb_PointsTo_split_half amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB
            (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ Hp with ⟨Hp1, Hp2⟩
        icases rb_slice_split_half aid 40 am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) 1 $$ Hc with ⟨Hc1, Hc2⟩
        iapply wpΔ_load_int_ro_sep a1 am Eeff (rbDataElemPtr aid tRB [] head) tUInt x 1
          (.arrayShift (.arrayDecay (.memberShift (.load pRB (.localAddr 6)) "ring_buffer" "data"))
            (.load tSize (.memberShift (.load pRB (.localAddr 6)) "ring_buffer" "head")))
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
                (PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                   (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                 Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
                 Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head))))
          $$ [Hp1 Hc1 Hp2 Hc2 Hh] Hsl
        · iframe Hp1 Hc1 Hp2 Hc2 Hh
        · iintro ⟨Hp1, Hc1, Hp2, Hc2, Hh⟩
          iapply wpΔ_rb_data_elem_addr a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff
            40 (Qp.half 1) (encodeInt tULong (Int.ofNat (x :: rest).length))
            (.load tSize (.memberShift (.load pRB (.localAddr 6)) "ring_buffer" "head")) head
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
                  Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)))
            htag hfn1 hslotP1 htyP hhead (by rw [encodeInt_length]; decide)
            (by
              iintro ⟨Hp2, Hc2, Hh⟩
              iapply wpΔ_load_rb_head_ro_sep a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff 1
                (Int.ofNat head) 40 (Qp.half 1) (encodeInt tULong (Int.ofNat (x :: rest).length))
                htag hfn1 hslotP1 htyP hov hhr (by rw [encodeInt_length]; decide) $$ Hp2 Hc2 Hh
              iintro Hp2' Hc2' Hh'; isplitr; · ipureintro; rfl
              · iframe Hp2' Hc2' Hh')
            $$ Hp1 Hc1 [Hp2 Hc2 Hh]
          · iframe Hp2 Hc2 Hh
          · iintro Hp1' Hc1' ⟨Hp2', Hc2', Hh'⟩
            isplitr; · ipureintro; rfl
            · iframe Hp1' Hc1' Hp2' Hc2' Hh'
        · iintro ⟨Hp1, Hc1, Hp2, Hc2, Hh⟩ Hsl'
          isplitr; · ipureintro; rfl
          · ihave HptPfull : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [Hp1 Hp2]
            · iapply rb_local_ptr_merge_half aidP amP tRB _ (by simp) htag hszP' hszP (by decide)
              iframe Hp1 Hp2
            ihave HcFull : Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) $$ [Hc1 Hc2]
            · iapply rb_slice_merge_half; iframe Hc1 Hc2
            iframe HptPfull Hh HcFull Hsl'
      · iintro HptO ⟨HptP, HsHead, HsCount, HptSlotH⟩ HwptOutNew
        dsimp only [finish]
        iapply wp_resume_stmt_next
        iintro !>
        iapply rb_unpack_int_ro aid am Eeff (rbDataElemPtr aid tRB [] head) tUInt 1 (head * 4) x
          (rb_loc_unique_data aid am Eeff head htag) $$ HptSlotH
        iintro HsSlotH
        ihave Hdata' : RBDataSlices aid am Eeff 0 1 arr $$ [HdataRest HsSlotH]
        · have hfn_eq : (fun j => if j = head then arr head else arr j) = arr :=
            funext fun j => by by_cases h : j = head <;> simp [h]
          have : RBDataSlices (GF := GF) aid am Eeff 0 1 (fun j => if j = head then arr head else arr j) =
              RBDataSlices aid am Eeff 0 1 arr := congrArg (RBDataSlices aid am Eeff 0 1) hfn_eq
          rw [← this]
          iapply HdataRest
          rw [show 0 + head * 4 = head * 4 by omega, hax]; iexact HsSlotH
        -- Block 3: rb->head = (rb->head + (ulong) 1) % (ulong) 8
        let newHead : Nat := (head + 1) % 8
        have hnh_lt : newHead < 8 := Nat.mod_lt _ (by omega)
        have hnh_r : inRange tULong (Int.ofNat newHead) = true := inRange_ulong_of_lt newHead (by omega)
        have hh1_r : inRange tULong (Int.ofNat (head + 1)) = true := inRange_ulong_of_lt (head + 1) (by omega)
        have hadd_h : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat head)) (.ofInt tULong 1) =
            .ok (.ofInt tULong (Int.ofNat (head + 1))) := by
          rw [evalTermBinOp_add_ulong _ _ hhr h1L]
          have : Int.ofNat head + (1 : Int) = Int.ofNat (head + 1) := rfl
          rw [this, wrapUnsigned_64_of_nat _ (by omega)]
        have hrem_h : C11.evalTermBinOp .rem tULong (.ofInt tULong (Int.ofNat (head + 1))) (.ofInt tULong 8) =
            .ok (.ofInt tULong (Int.ofNat newHead)) := by
          rw [evalTermBinOp_rem_ulong _ _ hh1_r h8L (by decide), rb_tmod_8]
        iapply wp_transfer_block a1 3 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[3] hfn1 rfl rfl
        iintro !>
        iapply wp_stmt_eval a1 3 2 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[3] hfn1 rfl rfl
        iintro !>
        simp only [tULong_eq, tInt_eq, qNone_eq]
        have hvtaH := rb_vta_head true aid am Eeff tRB [] 0 htag hov
        ihave HwptH : WritablePointsTo am Eeff (rbHeadPtr aid tRB []) tSize 1
            (.specified (.int tULong (Int.ofNat head))) $$ [HsHead]
        · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
          · iapply slice_ulong_to_wpt aid am Eeff 32 (rbHeadPtr aid tRB []) 1 (Int.ofNat head) hvtaH hhr
            iexact HsHead
        icases rb_PointsTo_split_half amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB
            (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ HptP with ⟨Hp1, Hp2⟩
        icases rb_slice_split_half aid 40 am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) 1 $$ HsCount with ⟨Hc1, Hc2⟩
        iapply wp_store_compat_read_self a1 am Eeff (rbHeadPtr aid tRB []) tSize
          (.specified (.int tULong (Int.ofNat head))) (.specified (.int tULong (Int.ofNat newHead)))
          (encodeInt tULong (Int.ofNat newHead)) _ _ (Frame.stmt a1 (.next 2) :: ks)
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)))
          iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                  (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)))
          aid 32 (encodeInt tULong (Int.ofNat head)) hro
          (rb_loc_unique_head aid am Eeff htag) (fun _ hr => rep_int_bytes hr)
          (fun aid' dom idx heq => by
            have ha : aid' = aid := by simp [rbHeadPtr] at heq; exact heq.1.symm
            subst ha; exact hnc.1 aid' dom idx heq)
          (encodeObj_ulong_ok G.prog.tagEnv _ hnh_r) (by rw [encodeInt_length]; exact hszL.symm)
          (represents_ulong_ok G.prog.tagEnv _ hnh_r) (rb_effWrite_head true aid am Eeff tRB [] 0 htag hov)
          $$ [Hp1 Hc1] [Hp2 Hc2] HwptH
        · iframe Hp1 Hc1
        · iframe Hp2 Hc2
        · iintro ⟨Hp1, Hc1⟩ HptHh
          iapply wpΔ_rb_field_addr a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff
            40 (Qp.half 1) (encodeInt tULong (Int.ofNat (x :: rest).length)) "head" (rbHeadPtr aid tRB [])
            hfn1 hslotP1 htyP (by rw [encodeInt_length]; decide) (by simpa using hsh.1) $$ Hp1 Hc1
          iintro Hp1' Hc1'; isplitr; · ipureintro; rfl
          · iframe Hp1' Hc1' HptHh
        · iintro ⟨Hp2, Hc2⟩ HptHh
          iapply wpΔ_binOp_ro a1 .rem tULong _ _
            (.ofInt tULong (Int.ofNat (head + 1))) (.ofInt tULong 8) (.ofInt tULong (Int.ofNat newHead))
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
                  PointsTo am Eeff (rbHeadPtr aid tRB []) tSize (Qp.half 1)
                    (.specified (.int tULong (Int.ofNat head))))
            iprop(emp) hrem_h $$ [Hp2 Hc2 HptHh] []
          · iframe Hp2 Hc2 HptHh
          · itrivial
          · iintro ⟨Hp2, Hc2, HptHh⟩
            iapply wpΔ_binOp_ro a1 .add tULong _ _
              (.ofInt tULong (Int.ofNat head)) (.ofInt tULong 1) (.ofInt tULong (Int.ofNat (head + 1)))
              iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                    Slice aid 40 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) ∗
                    PointsTo am Eeff (rbHeadPtr aid tRB []) tSize (Qp.half 1)
                      (.specified (.int tULong (Int.ofNat head))))
              iprop(emp) hadd_h $$ [Hp2 Hc2 HptHh] []
            · iframe Hp2 Hc2 HptHh
            · itrivial
            · iintro ⟨Hp2, Hc2, HptHh⟩
              iapply rb_unpack_int_ro aid am Eeff (rbHeadPtr aid tRB []) tULong (Qp.half 1) 32
                (Int.ofNat head) (rb_loc_unique_head aid am Eeff htag) $$ HptHh
              iintro HsHh
              iapply wpΔ_load_rb_head_ro_sep a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff (Qp.half 1)
                (Int.ofNat head) 40 (Qp.half 1) (encodeInt tULong (Int.ofNat (x :: rest).length))
                htag hfn1 hslotP1 htyP hov hhr (by rw [encodeInt_length]; decide) $$ Hp2 Hc2 HsHh
              iintro Hp2' Hc2' HsHh'; isplitr; · ipureintro; rfl
              · ihave HptHh' : PointsTo am Eeff (rbHeadPtr aid tRB []) tSize (Qp.half 1)
                    (.specified (.int tULong (Int.ofNat head))) $$ [HsHh']
                · iapply slice_ulong_to_wpt aid am Eeff 32 (rbHeadPtr aid tRB []) (Qp.half 1)
                    (Int.ofNat head) hvtaH hhr; iexact HsHh'
                iframe Hp2' Hc2' HptHh'
            · iintro _
              rw [show Val.ofInt tULong 1 = .ofInt tULong (C11.convInt tULong 1) from rfl]
              iapply wpΔ_convInt_val_ro a1 tULong tInt 1 iprop(emp) (by decide)
              itrivial
            · iintro ⟨Hp2', Hc2', HptHh'⟩ _; isplitr; · ipureintro; rfl
              · iframe Hp2' Hc2' HptHh'
          · iintro _
            rw [show Val.ofInt tULong 8 = .ofInt tULong (C11.convInt tULong 8) from rfl]
            iapply wpΔ_convInt_val_ro a1 tULong tInt 8 iprop(emp) (by decide)
            itrivial
          · iintro ⟨Hp2', Hc2', HptHh'⟩ _; isplitr; · ipureintro; rfl
            · iframe Hp2' Hc2' HptHh'
        · iintro ⟨Hp1, Hc1⟩ ⟨Hp2, Hc2⟩ HwptHnew
          dsimp only [finish]
          iapply wp_resume_stmt_next
          iintro !>
          iapply rb_unpack_int aid am Eeff (rbHeadPtr aid tRB []) tULong 32 (Int.ofNat newHead)
            (rb_loc_unique_head aid am Eeff htag) $$ HwptHnew
          iintro HsHeadNew
          ihave HsCountFull : Slice aid 40 1 am Eeff (encodeInt tULong (Int.ofNat (x :: rest).length)) $$ [Hc1 Hc2]
          · iapply rb_slice_merge_half; iframe Hc1 Hc2
          -- Block 2: rb->count = rb->count - (ulong) 1
          have hrc_r : inRange tULong (Int.ofNat rest.length) = true := inRange_ulong_of_lt rest.length (by simp at hlen; omega)
          have hsub_eval : C11.evalTermBinOp .sub tULong (.ofInt tULong (Int.ofNat (x :: rest).length)) (.ofInt tULong 1) =
              .ok (.ofInt tULong (Int.ofNat rest.length)) := by
            rw [evalTermBinOp_sub_ulong _ _ hcr h1L]
            have : Int.ofNat (x :: rest).length - (1 : Int) = Int.ofNat rest.length := by
              simp [List.length_cons]
            rw [this, wrapUnsigned_64_of_nat _ (by simp at hlen; omega)]
          iapply wp_transfer_block a1 2 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[2] hfn1 rfl rfl
          iintro !>
          iapply wp_stmt_eval a1 2 1 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[2] hfn1 rfl rfl
          iintro !>
          simp only [tULong_eq, qNone_eq]
          have hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
          ihave HwptC : WritablePointsTo am Eeff (rbCountPtr aid tRB []) tSize 1
              (.specified (.int tULong (Int.ofNat (x :: rest).length))) $$ [HsCountFull]
          · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
            · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) 1
                (Int.ofNat (x :: rest).length) hvtaC hcr; iexact HsCountFull
          icases rb_slice_split_half aid 32 am Eeff (encodeInt tULong (Int.ofNat newHead)) 1 $$ HsHeadNew with ⟨Hh1, Hh2⟩
          iapply wp_store_compat_read_self a1 am Eeff (rbCountPtr aid tRB []) tSize
            (.specified (.int tULong (Int.ofNat (x :: rest).length))) (.specified (.int tULong (Int.ofNat rest.length)))
            (encodeInt tULong (Int.ofNat rest.length)) _ _ (Frame.stmt a1 (.next 1) :: ks)
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat newHead)))
            iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                  Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat newHead)))
            aid 40 (encodeInt tULong (Int.ofNat (x :: rest).length)) hro
            (rb_loc_unique_count aid am Eeff htag) (fun _ hr => rep_int_bytes hr)
            (fun aid' dom idx heq => by
              have ha : aid' = aid := by simp [rbCountPtr] at heq; exact heq.1.symm
              subst ha; exact hnc.2.1 aid' dom idx heq)
            (encodeObj_ulong_ok G.prog.tagEnv _ hrc_r) (by rw [encodeInt_length]; exact hszL.symm)
            (represents_ulong_ok G.prog.tagEnv _ hrc_r) (rb_effWrite_count true aid am Eeff tRB [] 0 htag hov)
            $$ [Hp1 Hh1] [Hp2 Hh2] HwptC
          · iframe Hp1 Hh1
          · iframe Hp2 Hh2
          · iintro ⟨Hp1, Hh1⟩ HptCh
            iapply wpΔ_rb_field_addr a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff
              32 (Qp.half 1) (encodeInt tULong (Int.ofNat newHead)) "count" (rbCountPtr aid tRB [])
              hfn1 hslotP1 htyP (by rw [encodeInt_length]; decide) (by simpa using hsh.2.1) $$ Hp1 Hh1
            iintro Hp1' Hh1'; isplitr; · ipureintro; rfl
            · iframe Hp1' Hh1' HptCh
          · iintro ⟨Hp2, Hh2⟩ HptCh
            iapply wpΔ_binOp_ro a1 .sub tULong _ _
              (.ofInt tULong (Int.ofNat (x :: rest).length)) (.ofInt tULong 1) (.ofInt tULong (Int.ofNat rest.length))
              iprop(PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB (Qp.half 1)
                      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) ∗
                    Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat newHead)) ∗
                    PointsTo am Eeff (rbCountPtr aid tRB []) tSize (Qp.half 1)
                      (.specified (.int tULong (Int.ofNat (x :: rest).length))))
              iprop(emp) hsub_eval $$ [Hp2 Hh2 HptCh] []
            · iframe Hp2 Hh2 HptCh
            · itrivial
            · iintro ⟨Hp2, Hh2, HptCh⟩
              iapply rb_unpack_int_ro aid am Eeff (rbCountPtr aid tRB []) tULong (Qp.half 1) 40
                (Int.ofNat (x :: rest).length) (rb_loc_unique_count aid am Eeff htag) $$ HptCh
              iintro HsCh
              iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_pop 6 aidP amP (Qp.half 1) aid am Eeff (Qp.half 1)
                (Int.ofNat (x :: rest).length) 32 (Qp.half 1) (encodeInt tULong (Int.ofNat newHead))
                htag hfn1 hslotP1 htyP hov hcr (by rw [encodeInt_length]; decide) $$ Hp2 Hh2 HsCh
              iintro Hp2' Hh2' HsCh'; isplitr; · ipureintro; rfl
              · ihave HptCh' : PointsTo am Eeff (rbCountPtr aid tRB []) tSize (Qp.half 1)
                    (.specified (.int tULong (Int.ofNat (x :: rest).length))) $$ [HsCh']
                · iapply slice_ulong_to_wpt aid am Eeff 40 (rbCountPtr aid tRB []) (Qp.half 1)
                    (Int.ofNat (x :: rest).length) hvtaC hcr; iexact HsCh'
                iframe Hp2' Hh2' HptCh'
            · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
            · iintro ⟨Hp2', Hh2', HptCh'⟩ _; isplitr; · ipureintro; rfl
              · iframe Hp2' Hh2' HptCh'
          · iintro ⟨Hp1, Hh1⟩ ⟨Hp2, Hh2⟩ HwptCnew
            dsimp only [finish]
            iapply wp_resume_stmt_next
            iintro !>
            ihave HsHeadNew' : Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat newHead)) $$ [Hh1 Hh2]
            · iapply rb_slice_merge_half; iframe Hh1 Hh2
            iapply rb_unpack_int aid am Eeff (rbCountPtr aid tRB []) tULong 40
              (Int.ofNat rest.length) (rb_loc_unique_count aid am Eeff htag) $$ HwptCnew
            iintro HsCountNew
            ihave HptPfull : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
                (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [Hp1 Hp2]
            · iapply rb_local_ptr_merge_half aidP amP tRB _ (by simp) htag hszP' hszP (by decide)
              iframe Hp1 Hp2
            -- Block 1: return 1
            iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[1] hfn1 rfl rfl
            iintro !>
            iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[1] hfn1 rfl rfl
            iintro !>
            simp only [tInt_eq]
            iapply wp_term_val
            iintro !>
            dsimp only [finish]
            rw [show Val.loaded (.specified (.int tInt 1)) = Val.ofInt tInt 1 from rfl]
            iapply wp_resume_stmt_ret
            iintro !>
            iapply wp_transfer_pop_empty ⟨some 2, [⟨5, []⟩], [(7, aidO), (6, aidP)]⟩ 5 [] (.ret (.ofInt tInt 1)) ks
              ringBufProg_fn_rb_pop [] hfn0 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
            iintro !>
            ihave HfbO : FullBlock aidO amO (.declared pUInt) $$ [HptO]
            · iapply rb_ptr_pt_to_fullBlock aidO amO tUInt32 (C11.initialDeclaredPtr aidOut tUInt32) hszO' hszPU $$ HptO
            iapply wp_transfer_ret_param a0 7 aidO [(6, aidP)] (.ofInt tInt 1) ks
              ringBufProg_fn_rb_pop pUInt amO (.declared pUInt) (by omega) hfn0 rfl rfl $$ HsaO HfbO
            iintro !>
            ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptPfull]
            · iapply rb_ptr_pt_to_fullBlock aidP amP tRB _ hszP' hszP $$ HptPfull
            iapply wp_transfer_ret_param ⟨some 2, [], [(6, aidP)]⟩ 6 aidP [] (.ofInt tInt 1) ks
              ringBufProg_fn_rb_pop pRB amP (.declared pRB) (by omega) hfn0 rfl rfl $$ HsaP HfbP
            iintro !>
            iapply wp_transfer_ret_done _ _ ks rfl rfl
            iintro !>
            dsimp only [finish]
            iapply Hcont $$ [Hdata' HsHeadNew' HsCountNew] [HwptOutNew]
            · iexists aid, am, Eeff, tRB, [], 0, arr, newHead
              isplitr [Hdata' HsHeadNew' HsCountNew]
              · ipureintro
                refine ⟨rfl, hov, hnh_lt, by simp [List.length_cons] at hlen; omega, harr, ?_⟩
                intro k hk
                have hk' : k + 1 < (x :: rest).length := by simp [List.length_cons]; omega
                have hmod : (newHead + k) % 8 = (head + (k + 1)) % 8 := by
                  dsimp only [newHead]; omega
                rw [hcap] at hfifo ⊢
                rw [hmod, hfifo (k + 1) hk']; rfl
              · iframe Hdata' HsHeadNew' HsCountNew
            · iexists aidOut, amOut
              isplitr [HwptOutNew]; · ipureintro; exact ⟨rfl, horigOut, heffOut, hroOut, hszOut⟩
              · iexact HwptOutNew

-- =========================================================================
-- Section 5: End-to-End `main()` Verification & Closed Adequacy
-- =========================================================================

/-- `rb_size` preserves exclusive `WritableRingBuf` ownership (convenient wrapper
    for callers that mutate the buffer before and after querying its size). -/
theorem rb_size_writable_spec (hprog : G.prog = ringBufProg)
    (p : PtrVal) (elems : List Int) (ks : List Frame) {Φ : Val → IProp GF} :
    WritableRingBuf (GF := GF) p elems -∗
    (⌜elems.length ≤ RB_CAPACITY⌝ -∗
      WritableRingBuf p elems -∗
      WP (finish (.ofInt tULong (Int.ofNat elems.length)) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 3 [(8, pRB, .ofPtr p)] [] ringBufProg_fn_rb_size.entry ks
        ringBufProg_fn_rb_size.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  have hszP : sizeof G.prog.tagEnv pRB = 8 := by rw [htag]; decide
  have hbig : 8 < 2 ^ 64 := by decide
  have hcap : RB_CAPACITY = 8 := rfl
  have hencP : C11.encodeObj G.prog.tagEnv pRB (.specified (.ptr p)) = some (C11.encodePtr p) :=
    Examples.Basic.encodeObj_ptr_ok G.prog.tagEnv tRB p
  have hlenP : (C11.encodePtr p).length = 8 := C11.encodePtr_length p
  iintro Hrb Hcont
  unfold WritableRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsHead, HsCount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  subst hroot hbp hbo hp
  have hcr : inRange tULong (Int.ofNat elems.length) = true := inRange_ulong_of_lt elems.length (by omega)
  iapply wp_bindParams_cons 3 8 pRB (.ofPtr (PtrVal.obj aid (.single tRB []) 0))
    (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) [] []
    ringBufProg_fn_rb_size.entry ks ringBufProg_fn_rb_size.constParams
    (C11.encodePtr (PtrVal.obj aid (.single tRB []) 0)) rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP', hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 3 [(8, aidP)] ringBufProg_fn_rb_size.entry ks
    ringBufProg_fn_rb_size.constParams
  iintro !>
  let a0 : Activation := ⟨some 3, [], [(8, aidP)]⟩
  let a1 : Activation := ⟨some 3, [⟨7, []⟩], [(8, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_size := by rw [hprog]; rfl
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_size := by rw [hprog]; rfl
  have hentry : ringBufProg_fn_rb_size.entry = 1 := rfl
  rw [hentry]
  iapply wp_transfer_enter a0 1 7 ringBufProg_fn_rb_size ringBufProg_fn_rb_size.blocks[1]
    { id := 7, decls := [] } ks hfn0 rfl rfl rfl rfl
  iintro !>
  iapply wp_enterScope_nil
  iintro !>
  iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_size ringBufProg_fn_rb_size.blocks[1] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_size ringBufProg_fn_rb_size.blocks[1] hfn1 rfl rfl
  iintro !>
  simp only [tULong_eq, qNone_eq]
  ihave HptP : PointsTo amP (.declared pRB) (C11.initialDeclaredPtr aidP pRB) pRB 1
      (.specified (.ptr (PtrVal.obj aid (.single tRB []) 0))) $$ [HsP]
  · iapply rb_ptr_slice_to_pt aidP amP tRB _ 1 htag hszP' hszP $$ HsP
  iapply wp_expr_ro a1 _ (Frame.stmt a1 .ret :: ks)
  iapply wpΔ_load_rb_count_ro_sep a1 ringBufProg_fn_rb_size 8 aidP amP 1 aid am Eeff 1
    (Int.ofNat elems.length) 32 1 (encodeInt tULong (Int.ofNat head))
    htag hfn1 rfl rfl hov hcr (by rw [encodeInt_length]; decide) $$ HptP HsHead HsCount
  iintro HptP' HsHead' HsCount'
  dsimp only [finish]
  iapply wp_resume_stmt_ret
  iintro !>
  iapply wp_transfer_pop_empty a1 7 [] (.ret (.ofInt tULong (Int.ofNat elems.length))) ks
    ringBufProg_fn_rb_size [] hfn1 rfl rfl (by simp [a1, C11.Activation.scopePath, C11.commonPrefixLen])
  iintro !>
  ihave HsaP : stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pRB) pRB $$ [HlP]
  · unfold stackAlloc; iexists aidP, amP; isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroP⟩
    · iframe HiP HlP
  ihave HfbP : FullBlock aidP amP (.declared pRB) $$ [HptP']
  · iapply rb_ptr_pt_to_fullBlock aidP amP tRB _ hszP' hszP $$ HptP'
  iapply wp_transfer_ret_param a0 8 aidP [] (.ofInt tULong (Int.ofNat elems.length)) ks
    ringBufProg_fn_rb_size pRB amP (.declared pRB) (by omega) hfn0 rfl rfl $$ HsaP HfbP
  iintro !>
  iapply wp_transfer_ret_done _ _ ks rfl rfl
  iintro !>
  dsimp only [finish]
  iapply Hcont
  · ipureintro; exact hlen
  · iexists aid, am, Eeff, tRB, [], 0, arr, head
    isplitr [Hdata HsHead' HsCount']
    · ipureintro; exact ⟨rfl, hov, hhead, hlen, harr, hfifo⟩
    · iframe Hdata HsHead' HsCount'

-- =========================================================================
-- Section 5: Direct Iris-Free Adequacy Theorems for All 4 Functions
-- =========================================================================

/-- Iris-free state predicate asserting that `m` contains a valid live
    initialized `struct ring_buffer` at `p` encoding the FIFO queue `elems`. -/
def RingBufStateRep (writable : Bool) (m : C11.MemState) (p : PtrVal) (elems : List Int) : Prop :=
  ∃ (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (arr : Nat → Int) (head : Nat),
    p = .obj aid (.single tRB []) 0 ∧
    RBOriginValid writable am Eeff tRB [] 0 ∧
    head < RB_CAPACITY ∧
    elems.length ≤ RB_CAPACITY ∧
    (∀ k, k < RB_CAPACITY → inRange tUInt (arr k) = true) ∧
    (∀ (k : Nat) (hk : k < elems.length), arr ((head + k) % RB_CAPACITY) = elems[k]) ∧
    m.info.get? aid = some am ∧
    m.life.get? aid = some .live ∧
    m.effective.get? aid = some Eeff ∧
    (∀ k, k < 8 →
      C11.readBytesFromHeap m.heap aid (k * 4) 4 = some (encodeInt tUInt (arr k))) ∧
    C11.readBytesFromHeap m.heap aid 32 8 = some (encodeInt tULong (Int.ofNat head)) ∧
    C11.readBytesFromHeap m.heap aid 40 8 = some (encodeInt tULong (Int.ofNat elems.length))

abbrev ReadRingBufState (m : C11.MemState) (p : PtrVal) (elems : List Int) : Prop :=
  RingBufStateRep false m p elems

abbrev RingBufState (m : C11.MemState) (p : PtrVal) (elems : List Int) : Prop :=
  RingBufStateRep true m p elems

/-- Iris-free state predicate asserting that `m` contains a live writable
    (uninitialized or previously written) 48-byte `struct ring_buffer` at `p`. -/
def RawRingBufState (m : C11.MemState) (p : PtrVal) : Prop :=
  ∃ (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (dataBs : Nat → List MemByte) (bsHead bsCount : List MemByte)
    (lvsData : Nat → LoadedVal) (lvHead lvCount : LoadedVal),
    p = .obj aid (.single tRB []) 0 ∧
    RBOriginValid true am Eeff tRB [] 0 ∧
    m.info.get? aid = some am ∧
    m.life.get? aid = some .live ∧
    m.effective.get? aid = some Eeff ∧
    (∀ k, k < 8 →
      (dataBs k).length = 4 ∧
      C11.Represents rbTagEnv tUInt32 (dataBs k) (lvsData k) ∧
      C11.readBytesFromHeap m.heap aid (k * 4) 4 = some (dataBs k)) ∧
    bsHead.length = 8 ∧
    C11.Represents rbTagEnv tSize bsHead lvHead ∧
    C11.readBytesFromHeap m.heap aid 32 8 = some bsHead ∧
    bsCount.length = 8 ∧
    C11.Represents rbTagEnv tSize bsCount lvCount ∧
    C11.readBytesFromHeap m.heap aid 40 8 = some bsCount

/-- Iris-free state predicate asserting that `m` contains a live writable
    4-byte `uint32_t` cell at `pOut` representing `v`. -/
def UIntSlotState (m : C11.MemState) (pOut : PtrVal) (v : LoadedVal)
    (EOut : EffTypeState := .declared tUInt32) : Prop :=
  ∃ (aidOut : AllocId) (amOut : AllocMeta) (bs : List MemByte),
    pOut = C11.initialDeclaredPtr aidOut tUInt32 ∧
    (amOut.origin = .declared tUInt32 ∨ amOut.origin = .heap (some tUInt32)) ∧
    (EOut = .declared tUInt32 ∨ EOut = .established tUInt32) ∧
    amOut.readOnly = false ∧ amOut.size = 4 ∧
    m.info.get? aidOut = some amOut ∧
    m.life.get? aidOut = some .live ∧
    m.effective.get? aidOut = some EOut ∧
    bs.length = 4 ∧
    C11.Represents rbTagEnv tUInt32 bs v ∧
    C11.readBytesFromHeap m.heap aidOut 0 4 = some bs

private theorem eraseRange_get?_of_disj {V : Type _} (m : C11.ByteHeapF V)
    (aid : AllocId) (start len : Nat) (loc : C11.ByteLoc)
    (hdisj : loc.aid ≠ aid ∨ loc.off < start ∨ start + len ≤ loc.off) :
    (C11.IrisLogic.eraseRange m aid start len).get? loc = m.get? loc := by
  rw [C11.IrisLogic.get?_eraseRange]
  rw [ite_eq_right]
  rintro ⟨ha, h1, h2⟩
  rcases hdisj with hne | hlt | hle
  · exact hne ha
  · omega
  · omega

private theorem rb_extract_slice_from_maps
    (h : C11.ByteHeapF (Option MemByte)) (info : C11.AllocMapF AllocMeta)
    (life : C11.AllocMapF C11.Life)
    (acc : C11.ByteHeapF C11.IrisLogic.AccessPerm) (eff : C11.ByteHeapF EffTypeState)
    (aid : AllocId) (start : Nat) (am : AllocMeta) (E : EffTypeState) (bs : List MemByte)
    (hinfo : info.get? aid = some am)
    (hread : C11.readBytesFromHeap h aid start bs.length = some bs)
    (hacc : ∀ i, i < bs.length → acc.get? ⟨aid, start + i⟩ = some (C11.IrisLogic.accessPermOf am))
    (heff : ∀ i, i < bs.length → eff.get? ⟨aid, start + i⟩ = some E) :
    initialMemMaps (GF := GF) h info life acc eff ⊢
      Slice aid start 1 am E bs ∗
      initialMemMaps (C11.IrisLogic.eraseRange h aid start bs.length) info life
        (C11.IrisLogic.eraseRange acc aid start bs.length)
        (C11.IrisLogic.eraseRange eff aid start bs.length) :=
  initialMemMaps_extract_slice h info life acc eff aid start am E bs hinfo
    (C11.readBytesFromHeap_some_get? hread) hacc heff

private theorem rb_extract_data_slices
    (h0 : C11.ByteHeapF (Option MemByte)) (info : C11.AllocMapF AllocMeta)
    (life : C11.AllocMapF C11.Life)
    (acc0 : C11.ByteHeapF C11.IrisLogic.AccessPerm) (eff0 : C11.ByteHeapF EffTypeState)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (arr : Nat → Int)
    (hinfo : info.get? aid = some am) :
    ∀ (start n : Nat),
      (∀ k, start ≤ k → k < start + n →
        C11.readBytesFromHeap h0 aid (k * 4) 4 = some (encodeInt tUInt (arr k))) →
      (∀ k, start ≤ k → k < start + n → ∀ i, i < 4 →
        acc0.get? ⟨aid, k * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am)) →
      (∀ k, start ≤ k → k < start + n → ∀ i, i < 4 →
        eff0.get? ⟨aid, k * 4 + i⟩ = some Eeff) →
      ∃ h' acc' eff',
        (∀ loc, (loc.aid ≠ aid ∨ loc.off < start * 4 ∨ (start + n) * 4 ≤ loc.off) →
          h'.get? loc = h0.get? loc ∧ acc'.get? loc = acc0.get? loc ∧ eff'.get? loc = eff0.get? loc) ∧
        (initialMemMaps (GF := GF) h0 info life acc0 eff0 ⊢
          RBDataSlicesFrom aid am Eeff 0 1 arr start n ∗
          initialMemMaps h' info life acc' eff') := by
  intro start n
  induction n generalizing start h0 acc0 eff0 with
  | zero =>
    intro _ _ _
    exact ⟨h0, acc0, eff0, fun _ _ => ⟨rfl, rfl, rfl⟩, by
      simp only [RBDataSlicesFrom]; iintro H; isplitr [H]; · itrivial
      · iexact H⟩
  | succ k ih =>
    intro hreads haccs heffs
    have hlen : (encodeInt tUInt (arr start)).length = 4 := encodeInt_length tUInt (arr start)
    have hr0 : C11.readBytesFromHeap h0 aid (start * 4) (encodeInt tUInt (arr start)).length =
        some (encodeInt tUInt (arr start)) := by
      rw [hlen]; exact hreads start (by omega) (by omega)
    have ha0 : ∀ i, i < (encodeInt tUInt (arr start)).length →
        acc0.get? ⟨aid, start * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
      rw [hlen]; exact haccs start (by omega) (by omega)
    have he0 : ∀ i, i < (encodeInt tUInt (arr start)).length →
        eff0.get? ⟨aid, start * 4 + i⟩ = some Eeff := by
      rw [hlen]; exact heffs start (by omega) (by omega)
    let h1 := C11.IrisLogic.eraseRange h0 aid (start * 4) 4
    let acc1 := C11.IrisLogic.eraseRange acc0 aid (start * 4) 4
    let eff1 := C11.IrisLogic.eraseRange eff0 aid (start * 4) 4
    have hdisjNext : ∀ j, start + 1 ≤ j → j < start + (k + 1) → ∀ i, i < 4 →
        (⟨aid, j * 4 + i⟩ : C11.ByteLoc).aid ≠ aid ∨
        (⟨aid, j * 4 + i⟩ : C11.ByteLoc).off < start * 4 ∨
        start * 4 + 4 ≤ (⟨aid, j * 4 + i⟩ : C11.ByteLoc).off := by
      intro j hj _ i _; right; right; dsimp only; omega
    have hreads' : ∀ j, start + 1 ≤ j → j < start + 1 + k →
        C11.readBytesFromHeap h1 aid (j * 4) 4 = some (encodeInt tUInt (arr j)) := by
      intro j hj1 hj2
      have hlenJ : (encodeInt tUInt (arr j)).length = 4 := encodeInt_length tUInt _
      have haux : C11.readBytesFromHeap h1 aid (j * 4) (encodeInt tUInt (arr j)).length =
          some (encodeInt tUInt (arr j)) := by
        apply C11.readBytesFromHeap_eq
        intro i hi
        have hi4 : i < 4 := by rwa [hlenJ] at hi
        dsimp only [h1]
        rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi4)]
        exact C11.readBytesFromHeap_some_get? (by rw [hlenJ]; exact hreads j (by omega) (by omega)) i hi
      rwa [hlenJ] at haux
    have haccs' : ∀ j, start + 1 ≤ j → j < start + 1 + k → ∀ i, i < 4 →
        acc1.get? ⟨aid, j * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
      intro j hj1 hj2 i hi
      dsimp only [acc1]
      rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi)]
      exact haccs j (by omega) (by omega) i hi
    have heffs' : ∀ j, start + 1 ≤ j → j < start + 1 + k → ∀ i, i < 4 →
        eff1.get? ⟨aid, j * 4 + i⟩ = some Eeff := by
      intro j hj1 hj2 i hi
      dsimp only [eff1]
      rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi)]
      exact heffs j (by omega) (by omega) i hi
    obtain ⟨h', acc', eff', hpres, hstep⟩ := ih h1 acc1 eff1 (start + 1) hreads' haccs' heffs'
    refine ⟨h', acc', eff', ?_, ?_⟩
    · intro loc hdisjLoc
      have hdisj1 : loc.aid ≠ aid ∨ loc.off < start * 4 ∨ start * 4 + 4 ≤ loc.off := by
        rcases hdisjLoc with hne | hlt | hle
        · exact Or.inl hne
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (by omega))
      have hdisj2 : loc.aid ≠ aid ∨ loc.off < (start + 1) * 4 ∨ (start + 1 + k) * 4 ≤ loc.off := by
        rcases hdisjLoc with hne | hlt | hle
        · exact Or.inl hne
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have ⟨eh, ea, ee⟩ := hpres loc hdisj2
      refine ⟨?_, ?_, ?_⟩
      · rw [eh]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
      · rw [ea]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
      · rw [ee]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
    · have hex := rb_extract_slice_from_maps (GF := GF) h0 info life acc0 eff0 aid (start * 4) am Eeff
        (encodeInt tUInt (arr start)) hinfo hr0 ha0 he0
      simp only [hlen] at hex
      simp only [RBDataSlicesFrom, Nat.zero_add]
      iintro H
      icases hex $$ H with ⟨Hs0, Hrem1⟩
      icases hstep $$ Hrem1 with ⟨Hrest, Hrem2⟩
      iframe Hs0 Hrest Hrem2

private theorem rb_extract_data_raw
    (htag : G.prog.tagEnv = rbTagEnv)
    (h0 : C11.ByteHeapF (Option MemByte)) (info : C11.AllocMapF AllocMeta)
    (life : C11.AllocMapF C11.Life)
    (acc0 : C11.ByteHeapF C11.IrisLogic.AccessPerm) (eff0 : C11.ByteHeapF EffTypeState)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hov : RBOriginValid true am Eeff tRB [] 0)
    (dataBs : Nat → List MemByte) (lvsData : Nat → LoadedVal)
    (hinfo : info.get? aid = some am) :
    ∀ (start n : Nat), start + n ≤ 8 →
      (∀ k, start ≤ k → k < start + n →
        (dataBs k).length = 4 ∧
        C11.Represents rbTagEnv tUInt32 (dataBs k) (lvsData k) ∧
        C11.readBytesFromHeap h0 aid (k * 4) 4 = some (dataBs k)) →
      (∀ k, start ≤ k → k < start + n → ∀ i, i < 4 →
        acc0.get? ⟨aid, k * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am)) →
      (∀ k, start ≤ k → k < start + n → ∀ i, i < 4 →
        eff0.get? ⟨aid, k * 4 + i⟩ = some Eeff) →
      ∃ h' acc' eff',
        (∀ loc, (loc.aid ≠ aid ∨ loc.off < start * 4 ∨ (start + n) * 4 ≤ loc.off) →
          h'.get? loc = h0.get? loc ∧ acc'.get? loc = acc0.get? loc ∧ eff'.get? loc = eff0.get? loc) ∧
        (initialMemMaps (GF := GF) h0 info life acc0 eff0 ⊢
          RBDataRawFrom aid am Eeff tRB [] start n ∗
          initialMemMaps h' info life acc' eff') := by
  intro start n
  induction n generalizing start h0 acc0 eff0 with
  | zero =>
    intro _ _ _ _
    exact ⟨h0, acc0, eff0, fun _ _ => ⟨rfl, rfl, rfl⟩, by
      simp only [RBDataRawFrom]; iintro H; isplitr [H]; · itrivial
      · iexact H⟩
  | succ k ih =>
    intro hle hdatas haccs heffs
    have ⟨hlen, hrep, hread0⟩ := hdatas start (by omega) (by omega)
    have hr0 : C11.readBytesFromHeap h0 aid (start * 4) (dataBs start).length = some (dataBs start) := by
      rw [hlen]; exact hread0
    have ha0 : ∀ i, i < (dataBs start).length →
        acc0.get? ⟨aid, start * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
      rw [hlen]; exact haccs start (by omega) (by omega)
    have he0 : ∀ i, i < (dataBs start).length →
        eff0.get? ⟨aid, start * 4 + i⟩ = some Eeff := by
      rw [hlen]; exact heffs start (by omega) (by omega)
    let h1 := C11.IrisLogic.eraseRange h0 aid (start * 4) 4
    let acc1 := C11.IrisLogic.eraseRange acc0 aid (start * 4) 4
    let eff1 := C11.IrisLogic.eraseRange eff0 aid (start * 4) 4
    have hdisjNext : ∀ j, start + 1 ≤ j → j < start + (k + 1) → ∀ i, i < 4 →
        (⟨aid, j * 4 + i⟩ : C11.ByteLoc).aid ≠ aid ∨
        (⟨aid, j * 4 + i⟩ : C11.ByteLoc).off < start * 4 ∨
        start * 4 + 4 ≤ (⟨aid, j * 4 + i⟩ : C11.ByteLoc).off := by
      intro j hj _ i _; right; right; dsimp only; omega
    have hdatas' : ∀ j, start + 1 ≤ j → j < start + 1 + k →
        (dataBs j).length = 4 ∧
        C11.Represents rbTagEnv tUInt32 (dataBs j) (lvsData j) ∧
        C11.readBytesFromHeap h1 aid (j * 4) 4 = some (dataBs j) := by
      intro j hj1 hj2
      have ⟨hlj, hrj, hreadj⟩ := hdatas j (by omega) (by omega)
      refine ⟨hlj, hrj, ?_⟩
      have haux : C11.readBytesFromHeap h1 aid (j * 4) (dataBs j).length = some (dataBs j) := by
        apply C11.readBytesFromHeap_eq
        intro i hi
        have hi4 : i < 4 := by rwa [hlj] at hi
        dsimp only [h1]
        rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi4)]
        exact C11.readBytesFromHeap_some_get? (by rw [hlj]; exact hreadj) i hi
      rwa [hlj] at haux
    have haccs' : ∀ j, start + 1 ≤ j → j < start + 1 + k → ∀ i, i < 4 →
        acc1.get? ⟨aid, j * 4 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
      intro j hj1 hj2 i hi
      dsimp only [acc1]
      rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi)]
      exact haccs j (by omega) (by omega) i hi
    have heffs' : ∀ j, start + 1 ≤ j → j < start + 1 + k → ∀ i, i < 4 →
        eff1.get? ⟨aid, j * 4 + i⟩ = some Eeff := by
      intro j hj1 hj2 i hi
      dsimp only [eff1]
      rw [eraseRange_get?_of_disj _ _ _ _ _ (hdisjNext j hj1 (by omega) i hi)]
      exact heffs j (by omega) (by omega) i hi
    obtain ⟨h', acc', eff', hpres, hstep⟩ := ih h1 acc1 eff1 (start + 1) (by omega) hdatas' haccs' heffs'
    refine ⟨h', acc', eff', ?_, ?_⟩
    · intro loc hdisjLoc
      have hdisj1 : loc.aid ≠ aid ∨ loc.off < start * 4 ∨ start * 4 + 4 ≤ loc.off := by
        rcases hdisjLoc with hne | hlt | hle
        · exact Or.inl hne
        · exact Or.inr (Or.inl hlt)
        · exact Or.inr (Or.inr (by omega))
      have hdisj2 : loc.aid ≠ aid ∨ loc.off < (start + 1) * 4 ∨ (start + 1 + k) * 4 ≤ loc.off := by
        rcases hdisjLoc with hne | hlt | hle
        · exact Or.inl hne
        · exact Or.inr (Or.inl (by omega))
        · exact Or.inr (Or.inr (by omega))
      have ⟨eh, ea, ee⟩ := hpres loc hdisj2
      refine ⟨?_, ?_, ?_⟩
      · rw [eh]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
      · rw [ea]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
      · rw [ee]; exact eraseRange_get?_of_disj _ _ _ _ _ hdisj1
    · have hex := rb_extract_slice_from_maps (GF := GF) h0 info life acc0 eff0 aid (start * 4) am Eeff
        (dataBs start) hinfo hr0 ha0 he0
      simp only [hlen] at hex
      have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
      have hro := hov.2.2.2.2.2.2 rfl
      have hvta := rb_vta_data true aid am Eeff tRB [] 0 start (by omega) htag hov
      simp only [RBDataRawFrom]
      iintro H
      icases hex $$ H with ⟨Hs0, Hrem1⟩
      icases hstep $$ Hrem1 with ⟨Hrest, Hrem2⟩
      isplitr [Hrem2]
      · isplitl [Hs0]
        · iexists lvsData start
          unfold WritablePointsTo PointsTo
          isplitr
          · ipureintro; exact hro
          · iexists aid, start * 4, dataBs start
            isplitr
            · ipureintro
              exact ⟨hvta, by rw [hlen, htag]; decide, by rw [htag]; exact hrep⟩
            · iexact Hs0
        · iexact Hrest
      · iexact Hrem2

private theorem rb_vta_uint_slot (aidOut : AllocId) (amOut : AllocMeta) (EOut : EffTypeState)
    (htag : G.prog.tagEnv = rbTagEnv)
    (heff : EOut = .declared tUInt32 ∨ EOut = .established tUInt32)
    (hsz : amOut.size = 4) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv amOut EOut
      (C11.initialDeclaredPtr aidOut tUInt32) tUInt32 aidOut 0 := by
  have hsz4 : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have hal4 : max 1 (alignof G.prog.tagEnv tUInt32) = 4 := by rw [htag]; decide
  refine ⟨rfl, ⟨0, tUInt32, 4, 1⟩, ?_, by decide, ?_, by simp, by omega, by simp [Nat.zero_mod], ?_⟩
  · rw [htag]; decide
  · omega
  · right
    rcases heff with he | he <;> rw [he] <;>
      exact ⟨0, tUInt32, by rw [htag]; decide, rfl, hsz4, by decide⟩

private theorem rb_extract_WritableRingBuf {writable : Bool}
    (hprog : G.prog = ringBufProg) (m : C11.MemState) (p : PtrVal) (elems : List Int)
    (hrb : RingBufStateRep writable m p elems) :
    ∃ h' acc' eff' aid,
      p = .obj aid (.single tRB []) 0 ∧
      (∀ loc, loc.aid ≠ aid →
        h'.get? loc = m.heap.get? loc ∧
        acc'.get? loc = (C11.IrisLogic.expandAccess m).get? loc ∧
        eff'.get? loc = (C11.IrisLogic.expandEffective m).get? loc) ∧
      (initialMemMaps (GF := GF) m.heap m.info m.life
          (C11.IrisLogic.expandAccess m) (C11.IrisLogic.expandEffective m) ⊢
        RingBufRep writable p 1 elems ∗ initialMemMaps h' m.info m.life acc' eff') := by
  obtain ⟨aid, am, Eeff, arr, head, hp, hov, hhead, hlen, harr, hfifo,
    hinfo, hlife, heff, hdata, hhd, hct⟩ := hrb
  have hsz48 : am.size = 48 := hov.2.2.2.2.1
  have haccAll : ∀ off, off < 48 →
      (C11.IrisLogic.expandAccess m).get? ⟨aid, off⟩ = some (C11.IrisLogic.accessPermOf am) := by
    intro off hoff
    rw [C11.IrisLogic.get?_expandAccess]
    dsimp only; rw [hinfo, hlife]; simp [hsz48, hoff]
  have heffAll : ∀ off, off < 48 →
      (C11.IrisLogic.expandEffective m).get? ⟨aid, off⟩ = some Eeff := by
    intro off hoff
    rw [C11.IrisLogic.get?_expandEffective]
    dsimp only; rw [hinfo, hlife, heff]; simp [hsz48, hoff]
  obtain ⟨h1, acc1, eff1, hpres1, hstep1⟩ := rb_extract_data_slices (GF := GF)
    m.heap m.info m.life (C11.IrisLogic.expandAccess m) (C11.IrisLogic.expandEffective m)
    aid am Eeff arr hinfo 0 8
    (fun k _ hk => hdata k hk)
    (fun k _ hk i hi => haccAll (k * 4 + i) (by omega))
    (fun k _ hk i hi => heffAll (k * 4 + i) (by omega))
  have hlenH : (encodeInt tULong (Int.ofNat head)).length = 8 := encodeInt_length tULong _
  have hlenC : (encodeInt tULong (Int.ofNat elems.length)).length = 8 := encodeInt_length tULong _
  have hrH : C11.readBytesFromHeap h1 aid 32 (encodeInt tULong (Int.ofNat head)).length =
      some (encodeInt tULong (Int.ofNat head)) := by
    apply C11.readBytesFromHeap_eq
    intro i hi
    have ⟨eh, _, _⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [eh]; exact C11.readBytesFromHeap_some_get? (by rw [hlenH]; exact hhd) i hi
  have haH : ∀ i, i < (encodeInt tULong (Int.ofNat head)).length →
      acc1.get? ⟨aid, 32 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
    rw [hlenH]; intro i hi
    have ⟨_, ea, _⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ea]; exact haccAll (32 + i) (by omega)
  have heH : ∀ i, i < (encodeInt tULong (Int.ofNat head)).length →
      eff1.get? ⟨aid, 32 + i⟩ = some Eeff := by
    rw [hlenH]; intro i hi
    have ⟨_, _, ee⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ee]; exact heffAll (32 + i) (by omega)
  let h2 := C11.IrisLogic.eraseRange h1 aid 32 8
  let acc2 := C11.IrisLogic.eraseRange acc1 aid 32 8
  let eff2 := C11.IrisLogic.eraseRange eff1 aid 32 8
  have hrC : C11.readBytesFromHeap h2 aid 40 (encodeInt tULong (Int.ofNat elems.length)).length =
      some (encodeInt tULong (Int.ofNat elems.length)) := by
    apply C11.readBytesFromHeap_eq
    intro i hi
    dsimp only [h2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨eh, _, _⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [eh]; exact C11.readBytesFromHeap_some_get? (by rw [hlenC]; exact hct) i hi
  have haC : ∀ i, i < (encodeInt tULong (Int.ofNat elems.length)).length →
      acc2.get? ⟨aid, 40 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
    rw [hlenC]; intro i hi
    dsimp only [acc2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨_, ea, _⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ea]; exact haccAll (40 + i) (by omega)
  have heC : ∀ i, i < (encodeInt tULong (Int.ofNat elems.length)).length →
      eff2.get? ⟨aid, 40 + i⟩ = some Eeff := by
    rw [hlenC]; intro i hi
    dsimp only [eff2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨_, _, ee⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ee]; exact heffAll (40 + i) (by omega)
  refine ⟨C11.IrisLogic.eraseRange h2 aid 40 8, C11.IrisLogic.eraseRange acc2 aid 40 8,
    C11.IrisLogic.eraseRange eff2 aid 40 8, aid, hp, ?_, ?_⟩
  · intro loc hne
    have ⟨eh, ea, ee⟩ := hpres1 loc (Or.inl hne)
    refine ⟨?_, ?_, ?_⟩
    · rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), eh]
    · rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), ea]
    · rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), eraseRange_get?_of_disj _ _ _ _ _ (Or.inl hne), ee]
  · have hexH := rb_extract_slice_from_maps (GF := GF) h1 m.info m.life acc1 eff1 aid 32 am Eeff
      (encodeInt tULong (Int.ofNat head)) hinfo hrH haH heH
    have hexC := rb_extract_slice_from_maps (GF := GF) h2 m.info m.life acc2 eff2 aid 40 am Eeff
      (encodeInt tULong (Int.ofNat elems.length)) hinfo hrC haC heC
    simp only [hlenH] at hexH
    simp only [hlenC] at hexC
    iintro H
    icases hstep1 $$ H with ⟨Hdata, Hrem1⟩
    icases hexH $$ Hrem1 with ⟨HsH, Hrem2⟩
    icases hexC $$ Hrem2 with ⟨HsC, Hrem3⟩
    isplitr [Hrem3]
    · unfold RingBufRep
      iexists aid, am, Eeff, tRB, [], 0, arr, head
      isplitr [Hdata HsH HsC]
      · ipureintro; exact ⟨hp, hov, hhead, hlen, harr, hfifo⟩
      · unfold RBDataSlices
        isplitl [Hdata]; · iexact Hdata
        isplitl [HsH]; · iexact HsH
        iexact HsC
    · iexact Hrem3

private theorem rb_extract_RBRaw
    (hprog : G.prog = ringBufProg) (m : C11.MemState) (p : PtrVal)
    (hraw : RawRingBufState m p) :
    initialMemMaps (GF := GF) m.heap m.info m.life
        (C11.IrisLogic.expandAccess m) (C11.IrisLogic.expandEffective m) ⊢
      RBRaw p := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  obtain ⟨aid, am, Eeff, dataBs, bsHead, bsCount, lvsData, lvHead, lvCount,
    hp, hov, hinfo, hlife, heff, hdatas,
    hlenH, hrepH, hreadH, hlenC, hrepC, hreadC⟩ := hraw
  have hsz48 : am.size = 48 := hov.2.2.2.2.1
  have hro : am.readOnly = false := hov.2.2.2.2.2.2 rfl
  have haccAll : ∀ off, off < 48 →
      (C11.IrisLogic.expandAccess m).get? ⟨aid, off⟩ = some (C11.IrisLogic.accessPermOf am) := by
    intro off hoff
    rw [C11.IrisLogic.get?_expandAccess]
    dsimp only; rw [hinfo, hlife]; simp [hsz48, hoff]
  have heffAll : ∀ off, off < 48 →
      (C11.IrisLogic.expandEffective m).get? ⟨aid, off⟩ = some Eeff := by
    intro off hoff
    rw [C11.IrisLogic.get?_expandEffective]
    dsimp only; rw [hinfo, hlife, heff]; simp [hsz48, hoff]
  obtain ⟨h1, acc1, eff1, hpres1, hstep1⟩ := rb_extract_data_raw (GF := GF) htag
    m.heap m.info m.life (C11.IrisLogic.expandAccess m) (C11.IrisLogic.expandEffective m)
    aid am Eeff hov dataBs lvsData hinfo 0 8 (by omega)
    (fun k _ hk => hdatas k hk)
    (fun k _ hk i hi => haccAll (k * 4 + i) (by omega))
    (fun k _ hk i hi => heffAll (k * 4 + i) (by omega))
  have hrH : C11.readBytesFromHeap h1 aid 32 bsHead.length = some bsHead := by
    apply C11.readBytesFromHeap_eq
    intro i hi
    have ⟨eh, _, _⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [eh]; exact C11.readBytesFromHeap_some_get? (by rw [hlenH]; exact hreadH) i hi
  have haH : ∀ i, i < bsHead.length → acc1.get? ⟨aid, 32 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
    rw [hlenH]; intro i hi
    have ⟨_, ea, _⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ea]; exact haccAll (32 + i) (by omega)
  have heH : ∀ i, i < bsHead.length → eff1.get? ⟨aid, 32 + i⟩ = some Eeff := by
    rw [hlenH]; intro i hi
    have ⟨_, _, ee⟩ := hpres1 ⟨aid, 32 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ee]; exact heffAll (32 + i) (by omega)
  let h2 := C11.IrisLogic.eraseRange h1 aid 32 8
  let acc2 := C11.IrisLogic.eraseRange acc1 aid 32 8
  let eff2 := C11.IrisLogic.eraseRange eff1 aid 32 8
  have hrC : C11.readBytesFromHeap h2 aid 40 bsCount.length = some bsCount := by
    apply C11.readBytesFromHeap_eq
    intro i hi
    dsimp only [h2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨eh, _, _⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [eh]; exact C11.readBytesFromHeap_some_get? (by rw [hlenC]; exact hreadC) i hi
  have haC : ∀ i, i < bsCount.length → acc2.get? ⟨aid, 40 + i⟩ = some (C11.IrisLogic.accessPermOf am) := by
    rw [hlenC]; intro i hi
    dsimp only [acc2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨_, ea, _⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ea]; exact haccAll (40 + i) (by omega)
  have heC : ∀ i, i < bsCount.length → eff2.get? ⟨aid, 40 + i⟩ = some Eeff := by
    rw [hlenC]; intro i hi
    dsimp only [eff2]
    rw [eraseRange_get?_of_disj _ _ _ _ _ (Or.inr (Or.inr (by dsimp only; omega)))]
    have ⟨_, _, ee⟩ := hpres1 ⟨aid, 40 + i⟩ (Or.inr (Or.inr (by dsimp only; omega)))
    rw [ee]; exact heffAll (40 + i) (by omega)
  have hexH := rb_extract_slice_from_maps (GF := GF) h1 m.info m.life acc1 eff1 aid 32 am Eeff
    bsHead hinfo hrH haH heH
  have hexC := rb_extract_slice_from_maps (GF := GF) h2 m.info m.life acc2 eff2 aid 40 am Eeff
    bsCount hinfo hrC haC heC
  simp only [hlenH] at hexH
  simp only [hlenC] at hexC
  have hvtaH := rb_vta_head true aid am Eeff tRB [] 0 htag hov
  have hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
  iintro H
  icases hstep1 $$ H with ⟨Hdata, Hrem1⟩
  icases hexH $$ Hrem1 with ⟨HsH, Hrem2⟩
  icases hexC $$ Hrem2 with ⟨HsC, _⟩
  unfold RBRaw
  iexists aid, am, Eeff, tRB, [], 0, lvHead, lvCount
  isplitr [Hdata HsH HsC]
  · ipureintro; exact ⟨hp, hov⟩
  · isplitl [Hdata]
    · unfold RBDataRaw; iexact Hdata
    · isplitl [HsH]
      · unfold WritablePointsTo PointsTo
        isplitr
        · ipureintro; exact hro
        · iexists aid, 32, bsHead
          isplitr
          · ipureintro; exact ⟨hvtaH, by rw [hlenH, htag]; decide, by rw [htag]; exact hrepH⟩
          · iexact HsH
      · unfold WritablePointsTo PointsTo
        isplitr
        · ipureintro; exact hro
        · iexists aid, 40, bsCount
          isplitr
          · ipureintro; exact ⟨hvtaC, by rw [hlenC, htag]; decide, by rw [htag]; exact hrepC⟩
          · iexact HsC

private theorem rb_extract_WritableUInt'
    (hprog : G.prog = ringBufProg)
    (h : C11.ByteHeapF (Option MemByte))
    (acc : C11.ByteHeapF C11.IrisLogic.AccessPerm) (eff : C11.ByteHeapF EffTypeState)
    (m : C11.MemState) (pOut : PtrVal) (vOut : LoadedVal) (EOut : EffTypeState)
    (hout : UIntSlotState m pOut vOut EOut)
    (hpres : ∀ aidOut, pOut = C11.initialDeclaredPtr aidOut tUInt32 →
      ∀ loc, loc.aid = aidOut →
        h.get? loc = m.heap.get? loc ∧
        acc.get? loc = (C11.IrisLogic.expandAccess m).get? loc ∧
        eff.get? loc = (C11.IrisLogic.expandEffective m).get? loc) :
    initialMemMaps (GF := GF) h m.info m.life acc eff ⊢
      WritableUInt pOut vOut EOut := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  obtain ⟨aidOut, amOut, bs, hpOut, horig, heffOk, hro, hsz, hinfo, hlife, heff, hlen, hrep, hread⟩ := hout
  have hr' : C11.readBytesFromHeap h aidOut 0 bs.length = some bs := by
    apply C11.readBytesFromHeap_eq
    intro i hi
    have ⟨eh, _, _⟩ := hpres aidOut hpOut ⟨aidOut, 0 + i⟩ rfl
    rw [eh]; exact C11.readBytesFromHeap_some_get? (by rw [hlen]; exact hread) i hi
  have ha' : ∀ i, i < bs.length → acc.get? ⟨aidOut, 0 + i⟩ = some (C11.IrisLogic.accessPermOf amOut) := by
    rw [hlen]; intro i hi
    have ⟨_, ea, _⟩ := hpres aidOut hpOut ⟨aidOut, 0 + i⟩ rfl
    rw [ea, C11.IrisLogic.get?_expandAccess]
    dsimp only; rw [hinfo, hlife]; simp [hsz, hi]
  have he' : ∀ i, i < bs.length → eff.get? ⟨aidOut, 0 + i⟩ = some EOut := by
    rw [hlen]; intro i hi
    have ⟨_, _, ee⟩ := hpres aidOut hpOut ⟨aidOut, 0 + i⟩ rfl
    rw [ee, C11.IrisLogic.get?_expandEffective]
    dsimp only; rw [hinfo, hlife, heff]; simp [hsz, hi]
  have hex := rb_extract_slice_from_maps (GF := GF) h m.info m.life acc eff aidOut 0 amOut EOut bs
    hinfo hr' ha' he'
  have hvta := rb_vta_uint_slot aidOut amOut EOut htag heffOk hsz
  iintro H
  icases hex $$ H with ⟨Hs, _⟩
  unfold WritableUInt WritablePointsTo PointsTo
  iexists aidOut, amOut
  isplitr
  · ipureintro; exact ⟨hpOut, horig, heffOk, hro, hsz⟩
  · isplitr
    · ipureintro; exact hro
    · iexists aidOut, 0, bs
      isplitr
      · ipureintro; exact ⟨hpOut ▸ hvta, by rw [hlen, htag]; decide, by rw [htag]; exact hrep⟩
      · iexact Hs

private theorem rb_lookup_slice_keep {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    {aid : AllocId} {start : Nat} {q : Qp} {am : AllocMeta} {E : EffTypeState}
    {bs : List MemByte} (hne : bs.length > 0) :
    stateInterp (GF := GF) σ ns obs nt -∗
    Slice aid start q am E bs -∗
    stateInterp (GF := GF) σ ns obs nt ∗
      ⌜σ.mem.info.get? aid = some am ∧
       σ.mem.life.get? aid = some .live ∧
       σ.mem.effective.get? aid = some E ∧
       start + bs.length ≤ am.size ∧
       C11.readBytesFromHeap σ.mem.heap aid start bs.length = some bs⌝ := by
  simp only [stateInterp, Slice]
  iintro ⟨Hh, Hi, Hl, Ha, He, %hwf⟩ ⟨#Hinfo, Hb, Hacc, Heff⟩
  icases C11.IrisLogic.rawBytes_lookup_read $$ Hh Hb with %hread
  icases C11.IrisLogic.accessPts_lookup_live hne $$ Hi Ha Hinfo Hacc with %⟨hinf, hlive, hbd, _⟩
  icases C11.IrisLogic.effTypePts_lookup_eff hne $$ He Heff with %heff
  iframe Hh Hi Hl Ha He
  ipureintro
  exact ⟨hwf, hinf, hlive, heff, hbd, hread⟩

private theorem rb_stateInterp_data_to_state
    {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (q : Qp) (arr : Nat → Int) :
    ∀ (start n : Nat),
      stateInterp (GF := GF) σ ns obs nt -∗
      RBDataSlicesFrom aid am Eeff 0 q arr start n -∗
      stateInterp (GF := GF) σ ns obs nt ∗
        ⌜∀ k, start ≤ k → k < start + n →
          C11.readBytesFromHeap σ.mem.heap aid (k * 4) 4 = some (encodeInt tUInt (arr k))⌝ := by
  intro start n
  induction n generalizing start with
  | zero =>
    simp only [RBDataSlicesFrom]
    iintro Hσ _; isplitl [Hσ]; · iexact Hσ
    · ipureintro; intro k h1 h2; omega
  | succ k ih =>
    simp only [RBDataSlicesFrom, Nat.zero_add]
    iintro Hσ ⟨Hs0, Hrest⟩
    have hlen : (encodeInt tUInt (arr start)).length = 4 := encodeInt_length tUInt _
    icases rb_lookup_slice_keep (by rw [hlen]; omega) $$ Hσ Hs0 with ⟨Hσ', %⟨_, _, _, _, hr0⟩⟩
    rw [hlen] at hr0
    icases ih (start + 1) $$ Hσ' Hrest with ⟨Hσ'', %hrest⟩
    isplitl [Hσ'']
    · iexact Hσ''
    · ipureintro
      intro j hj1 hj2
      by_cases heq : j = start
      · subst heq; exact hr0
      · exact hrest j (by omega) (by omega)

private theorem rb_stateInterp_RingBufRep_to_State {writable : Bool}
    {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    (p : PtrVal) (q : Qp) (elems : List Int) :
    stateInterp (GF := GF) σ ns obs nt -∗
    RingBufRep writable p q elems -∗
    stateInterp (GF := GF) σ ns obs nt ∗ ⌜RingBufStateRep writable σ.mem p elems⌝ := by
  unfold RingBufRep RBDataSlices
  iintro Hσ ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsH, HsC⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  subst hroot hbp hbo
  icases rb_stateInterp_data_to_state aid am Eeff q arr 0 8 $$ Hσ Hdata with ⟨Hσ1, %hdatas⟩
  have hlenH : (encodeInt tULong (Int.ofNat head)).length = 8 := encodeInt_length tULong _
  have hlenC : (encodeInt tULong (Int.ofNat elems.length)).length = 8 := encodeInt_length tULong _
  icases rb_lookup_slice_keep (by rw [hlenH]; omega) $$ Hσ1 HsH with ⟨Hσ2, %⟨hinfo, hlife, heff, _, hrH⟩⟩
  icases rb_lookup_slice_keep (by rw [hlenC]; omega) $$ Hσ2 HsC with ⟨Hσ3, %⟨_, _, _, _, hrC⟩⟩
  rw [hlenH] at hrH
  rw [hlenC] at hrC
  isplitl [Hσ3]
  · iexact Hσ3
  · ipureintro
    exact ⟨aid, am, Eeff, arr, head, hp, hov, hhead, hlen, harr, hfifo,
      hinfo, hlife, heff, fun k hk => hdatas k (by omega) (by omega), hrH, hrC⟩

private theorem rb_stateInterp_WritableUInt_to_State
    (hprog : G.prog = ringBufProg)
    {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    (pOut : PtrVal) (vOut : LoadedVal) (EOut : EffTypeState) :
    stateInterp (GF := GF) σ ns obs nt -∗
    WritableUInt pOut vOut EOut -∗
    stateInterp (GF := GF) σ ns obs nt ∗ ⌜UIntSlotState σ.mem pOut vOut EOut⌝ := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  unfold WritableUInt WritablePointsTo PointsTo
  iintro Hσ ⟨%aidOut, %amOut, %⟨hpOut, horig, heffOk, hro, hsz⟩, _, %a', %o', %bs, %⟨hvta, hlen, hrep⟩, Hs⟩
  subst hpOut
  have ha' : a' = aidOut := hvta.1.symm
  have ho' : o' = 0 := by
    rcases hvta with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
    cases h : C11.resolveDomain G.prog.tagEnv (.single tUInt32 []) with
    | none => rw [h] at hdom; cases hdom
    | some d =>
      rw [h] at hdom; cases hdom
      simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go] at h
      obtain ⟨_, rfl⟩ := h; simp at hoff; exact hoff
  subst a' o'
  have hlen4 : bs.length = 4 := by rw [hlen, htag]; decide
  icases rb_lookup_slice_keep (by rw [hlen4]; omega) $$ Hσ Hs with ⟨Hσ', %⟨hinfo, hlife, heff, _, hread⟩⟩
  rw [hlen4] at hread
  isplitl [Hσ']
  · iexact Hσ'
  · ipureintro
    exact ⟨aidOut, amOut, bs, rfl, horig, heffOk, hro, hsz, hinfo, hlife, heff, hlen4,
      by rw [← htag]; exact hrep, hread⟩

private theorem wp_call_ringBuf_finish (name : String) (fid : FunId) (fdef : FunDef)
    (args : List Val) {Φ : Val → IProp GF}
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hsig : C11.sigMatches fdef none = true)
    (hlen : args.length = fdef.params.length)
    (hflat : C11.flattenTupleN args.length (C11.Frontend.Macros.packArgsTuple args) = some args)
    (hne : args ≠ []) :
    ▷ WP (ExecExpr.bindParams fid
        ((fdef.params.zip args).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [Frame.call Activation.empty] fdef.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} ⊢
      WP (callFn name args) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  cases args with
  | nil => exact absurd rfl hne
  | cons a rest =>
    unfold callFn
    exact wp_call_tuple Activation.empty name fid fdef none (a :: rest).length
      (C11.Frontend.Macros.packArgsTuple (a :: rest)) (a :: rest) [] hflat hlk hsig hlen

/-- Direct Iris-free adequacy for `rb_init`: from any well-formed state containing
    a writable (uninitialized or dirty) `struct ring_buffer` at `p`, `rb_init(p)`
    never gets stuck, returns `()`, and establishes the empty FIFO state `[]`. -/
theorem rb_init_adequate (cfg : Config) (σ0 : State) (p : PtrVal)
    (hprog : σ0.prog = ringBufProg) (hcfg : σ0.cfg = cfg)
    (hwf : C11.MemWF ringBufProg.tagEnv σ0.mem)
    (hraw : RawRingBufState σ0.mem p) :
    adequate Stuckness.NotStuck (callFn "rb_init" [.ofPtr p]) σ0
      (fun v σf => v = .unit ∧ RingBufState σf.mem p []) := by
  apply c11_strong_adequacy_state_C11S σ0 (by rw [hprog]; exact hwf)
  intro G hp _
  have hp' : G.prog = ringBufProg := by rw [hp, hprog]
  refine ⟨fun v => iprop(⌜v = .unit⌝ ∗ WritableRingBuf (GF := C11S) p []), ?_, ?_⟩
  · iintro Hmaps
    ihave Hrb : RBRaw p $$ [Hmaps]
    · iapply rb_extract_RBRaw hp' σ0.mem p hraw $$ Hmaps
    have hlk : C11.lookupFunByName G.prog "rb_init" = some (0, ringBufProg_fn_rb_init) := by
      rw [hp']; rfl
    iapply wp_call_ringBuf_finish "rb_init" 0 ringBufProg_fn_rb_init [.ofPtr p]
      hlk rfl rfl rfl (by simp)
    iintro !>
    have hps : ((ringBufProg_fn_rb_init.params.zip [Val.ofPtr p]).map
        fun ((did, ty), v) => (did, ty, v)) = [(1, pRB, Val.ofPtr p)] := by
      simp [ringBufProg_fn_rb_init, pRB, tRB, qNone, Examples.Basic.qNone]
    rw [hps]
    iapply rb_init_spec hp' p [Frame.call Activation.empty] $$ Hrb
    iintro Hrb'
    dsimp only [finish]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish]
    iapply wp_val
    isplitr
    · ipureintro; rfl
    · iexact Hrb'
  · iintro %v %σf %ns %nt Hσ ⟨%hv, Hrb⟩
    subst hv
    icases rb_stateInterp_RingBufRep_to_State p 1 [] $$ Hσ Hrb with ⟨_, %hst⟩
    iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
    ipureintro; exact ⟨rfl, hst⟩

/-- Direct Iris-free adequacy for `rb_size`: from any well-formed state containing
    an initialized `struct ring_buffer` at `p` holding `elems`, `rb_size(p)` never
    gets stuck, returns `elems.length` (`≤ 8`), and preserves `elems`. -/
theorem rb_size_adequate (cfg : Config) (σ0 : State) (p : PtrVal) (elems : List Int)
    (hprog : σ0.prog = ringBufProg) (hcfg : σ0.cfg = cfg)
    (hwf : C11.MemWF ringBufProg.tagEnv σ0.mem)
    (hrb : ReadRingBufState σ0.mem p elems) :
    adequate Stuckness.NotStuck (callFn "rb_size" [.ofPtr p]) σ0
      (fun v σf =>
        v = .ofInt tULong (Int.ofNat elems.length) ∧
        elems.length ≤ RB_CAPACITY ∧
        ReadRingBufState σf.mem p elems) := by
  apply c11_strong_adequacy_state_C11S σ0 (by rw [hprog]; exact hwf)
  intro G hp _
  have hp' : G.prog = ringBufProg := by rw [hp, hprog]
  obtain ⟨_, _, _, _, _, _, hex⟩ := rb_extract_WritableRingBuf (GF := C11S) hp' σ0.mem p elems hrb
  refine ⟨fun v => iprop(⌜v = .ofInt tULong (Int.ofNat elems.length) ∧ elems.length ≤ RB_CAPACITY⌝ ∗
      IsRingBuf (GF := C11S) p 1 elems), ?_, ?_⟩
  · iintro Hmaps
    icases hex $$ Hmaps with ⟨Hrb, _⟩
    have hlk : C11.lookupFunByName G.prog "rb_size" = some (3, ringBufProg_fn_rb_size) := by
      rw [hp']; rfl
    iapply wp_call_ringBuf_finish "rb_size" 3 ringBufProg_fn_rb_size [.ofPtr p]
      hlk rfl rfl rfl (by simp)
    iintro !>
    have hps : ((ringBufProg_fn_rb_size.params.zip [Val.ofPtr p]).map
        fun ((did, ty), v) => (did, ty, v)) = [(8, pRB, Val.ofPtr p)] := by
      simp [ringBufProg_fn_rb_size, pRB, tRB, qNone, Examples.Basic.qNone]
    rw [hps]
    iapply rb_size_spec hp' p 1 elems [Frame.call Activation.empty] $$ Hrb
    iintro %hlen Hrb'
    dsimp only [finish]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish]
    iapply wp_val
    isplitr
    · ipureintro; exact ⟨rfl, hlen⟩
    · iexact Hrb'
  · iintro %v %σf %ns %nt Hσ ⟨%⟨hv, hlen⟩, Hrb⟩
    subst hv
    icases rb_stateInterp_RingBufRep_to_State p 1 elems $$ Hσ Hrb with ⟨_, %hst⟩
    iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
    ipureintro; exact ⟨rfl, hlen, hst⟩

/-- Direct Iris-free adequacy for `rb_push`: from any well-formed state containing
    a writable `struct ring_buffer` at `p` holding `elems` and any in-range `uint32_t`
    `val`, `rb_push(p, val)` never gets stuck, returns `0` leaving `elems` unchanged
    when full, and otherwise returns `1` establishing `elems ++ [val]`. -/
theorem rb_push_adequate (cfg : Config) (σ0 : State) (p : PtrVal) (elems : List Int) (val : Int)
    (hprog : σ0.prog = ringBufProg) (hcfg : σ0.cfg = cfg)
    (hwf : C11.MemWF ringBufProg.tagEnv σ0.mem)
    (hval : inRange tUInt val = true)
    (hrb : RingBufState σ0.mem p elems) :
    adequate Stuckness.NotStuck (callFn "rb_push" [.ofPtr p, .ofInt tUInt val]) σ0
      (fun v σf =>
        if elems.length = RB_CAPACITY then
          v = .ofInt tInt 0 ∧ RingBufState σf.mem p elems
        else
          v = .ofInt tInt 1 ∧ RingBufState σf.mem p (elems ++ [val])) := by
  apply c11_strong_adequacy_state_C11S σ0 (by rw [hprog]; exact hwf)
  intro G hp _
  have hp' : G.prog = ringBufProg := by rw [hp, hprog]
  obtain ⟨_, _, _, _, _, _, hex⟩ := rb_extract_WritableRingBuf (GF := C11S) hp' σ0.mem p elems hrb
  refine ⟨fun v =>
    if elems.length = RB_CAPACITY then
      iprop(⌜v = .ofInt tInt 0⌝ ∗ WritableRingBuf (GF := C11S) p elems)
    else
      iprop(⌜v = .ofInt tInt 1⌝ ∗ WritableRingBuf (GF := C11S) p (elems ++ [val])), ?_, ?_⟩
  · iintro Hmaps
    icases hex $$ Hmaps with ⟨Hrb, _⟩
    have hlk : C11.lookupFunByName G.prog "rb_push" = some (1, ringBufProg_fn_rb_push) := by
      rw [hp']; rfl
    iapply wp_call_ringBuf_finish "rb_push" 1 ringBufProg_fn_rb_push [.ofPtr p, .ofInt tUInt val]
      hlk rfl rfl rfl (by simp)
    iintro !>
    have hps : ((ringBufProg_fn_rb_push.params.zip [Val.ofPtr p, Val.ofInt tUInt val]).map
        fun ((did, ty), v) => (did, ty, v)) = [(3, pRB, Val.ofPtr p), (4, tUInt32, Val.ofInt tUInt val)] := by
      simp [ringBufProg_fn_rb_push, pRB, tRB, tUInt32, tUInt, qNone, Examples.Basic.qNone]
    rw [hps]
    iapply rb_push_spec hp' p elems val [Frame.call Activation.empty] hval $$ Hrb
    by_cases hfull : elems.length = RB_CAPACITY <;> simp only [hfull, ↓reduceIte]
    · iintro Hrb'
      dsimp only [finish]
      iapply wp_resume_call
      iintro !>
      dsimp only [finish]
      iapply wp_val
      isplitr
      · ipureintro; rfl
      · iexact Hrb'
    · iintro Hrb'
      dsimp only [finish]
      iapply wp_resume_call
      iintro !>
      dsimp only [finish]
      iapply wp_val
      isplitr
      · ipureintro; rfl
      · iexact Hrb'
  · iintro %v %σf %ns %nt Hσ
    by_cases hfull : elems.length = RB_CAPACITY
    · simp only [hfull, ↓reduceIte]
      iintro ⟨%hv, Hrb⟩
      subst hv
      icases rb_stateInterp_RingBufRep_to_State p 1 elems $$ Hσ Hrb with ⟨_, %hst⟩
      iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
      ipureintro; exact ⟨rfl, hst⟩
    · simp only [hfull, ↓reduceIte]
      iintro ⟨%hv, Hrb⟩
      subst hv
      icases rb_stateInterp_RingBufRep_to_State p 1 (elems ++ [val]) $$ Hσ Hrb with ⟨_, %hst⟩
      iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
      ipureintro; exact ⟨rfl, hst⟩

/-- Direct Iris-free adequacy for `rb_pop`: from any well-formed state containing
    disjoint writable `struct ring_buffer` at `p` (encoding `elems`) and `uint32_t`
    slot at `pOut`, `rb_pop(p, pOut)` never gets stuck, returns `0` leaving both
    unchanged when empty, and otherwise returns `1` popping the oldest element `x`
    into `*pOut` and establishing `rest`. -/
theorem rb_pop_adequate (cfg : Config) (σ0 : State) (p pOut : PtrVal)
    (elems : List Int) (vOut : LoadedVal) (EOut : EffTypeState)
    (hprog : σ0.prog = ringBufProg) (hcfg : σ0.cfg = cfg)
    (hwf : C11.MemWF ringBufProg.tagEnv σ0.mem)
    (hdisj : ∀ a1 p1 o1 a2 p2 o2, p = .obj a1 p1 o1 → pOut = .obj a2 p2 o2 → a1 ≠ a2)
    (hrb : RingBufState σ0.mem p elems)
    (hout : UIntSlotState σ0.mem pOut vOut EOut) :
    adequate Stuckness.NotStuck (callFn "rb_pop" [.ofPtr p, .ofPtr pOut]) σ0
      (fun v σf =>
        match elems with
        | [] =>
          v = .ofInt tInt 0 ∧ RingBufState σf.mem p [] ∧ UIntSlotState σf.mem pOut vOut EOut
        | x :: rest =>
          v = .ofInt tInt 1 ∧ RingBufState σf.mem p rest ∧
            UIntSlotState σf.mem pOut (.specified (.int tUInt x)) EOut) := by
  apply c11_strong_adequacy_state_C11S σ0 (by rw [hprog]; exact hwf)
  intro G hp _
  have hp' : G.prog = ringBufProg := by rw [hp, hprog]
  obtain ⟨h1, acc1, eff1, aid, hpEq, hpres1, hexRB⟩ :=
    rb_extract_WritableRingBuf (GF := C11S) hp' σ0.mem p elems hrb
  have hexOut := rb_extract_WritableUInt' (GF := C11S) hp' h1 acc1 eff1 σ0.mem pOut vOut EOut hout
    (fun aidOut hpOut loc hloc =>
      hpres1 loc (by rw [hloc]; exact (hdisj aid _ _ aidOut _ _ hpEq hpOut).symm))
  refine ⟨fun v =>
    match elems with
    | [] =>
      iprop(⌜v = .ofInt tInt 0⌝ ∗ WritableRingBuf (GF := C11S) p [] ∗ WritableUInt pOut vOut EOut)
    | x :: rest =>
      iprop(⌜v = .ofInt tInt 1⌝ ∗ WritableRingBuf (GF := C11S) p rest ∗
        WritableUInt pOut (.specified (.int tUInt x)) EOut), ?_, ?_⟩
  · iintro Hmaps
    icases hexRB $$ Hmaps with ⟨Hrb, Hrem⟩
    ihave Hout : WritableUInt pOut vOut EOut $$ [Hrem]
    · iapply hexOut $$ Hrem
    have hlk : C11.lookupFunByName G.prog "rb_pop" = some (2, ringBufProg_fn_rb_pop) := by
      rw [hp']; rfl
    iapply wp_call_ringBuf_finish "rb_pop" 2 ringBufProg_fn_rb_pop [.ofPtr p, .ofPtr pOut]
      hlk rfl rfl rfl (by simp)
    iintro !>
    have hps : ((ringBufProg_fn_rb_pop.params.zip [Val.ofPtr p, Val.ofPtr pOut]).map
        fun ((did, ty), v) => (did, ty, v)) = [(6, pRB, Val.ofPtr p), (7, pUInt, Val.ofPtr pOut)] := by
      simp [ringBufProg_fn_rb_pop, pRB, pUInt, tRB, tUInt32, tUInt, qNone, Examples.Basic.qNone]
    rw [hps]
    iapply rb_pop_spec hp' p pOut elems vOut [Frame.call Activation.empty] $$ Hrb Hout
    cases elems with
    | nil =>
      iintro Hrb' Hout'
      dsimp only [finish]
      iapply wp_resume_call
      iintro !>
      dsimp only [finish]
      iapply wp_val
      isplitr
      · ipureintro; rfl
      · iframe Hrb' Hout'
    | cons x rest =>
      iintro Hrb' Hout'
      dsimp only [finish]
      iapply wp_resume_call
      iintro !>
      dsimp only [finish]
      iapply wp_val
      isplitr
      · ipureintro; rfl
      · iframe Hrb' Hout'
  · iintro %v %σf %ns %nt Hσ Hpost
    cases elems with
    | nil =>
      icases Hpost with ⟨%hv, Hrb, Hout⟩
      subst hv
      icases rb_stateInterp_RingBufRep_to_State p 1 [] $$ Hσ Hrb with ⟨Hσ', %hstRB⟩
      icases rb_stateInterp_WritableUInt_to_State hp' pOut vOut EOut $$ Hσ' Hout with ⟨_, %hstOut⟩
      iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
      ipureintro; exact ⟨rfl, hstRB, hstOut⟩
    | cons x rest =>
      icases Hpost with ⟨%hv, Hrb, Hout⟩
      subst hv
      icases rb_stateInterp_RingBufRep_to_State p 1 rest $$ Hσ Hrb with ⟨Hσ', %hstRB⟩
      icases rb_stateInterp_WritableUInt_to_State hp' pOut (.specified (.int tUInt x)) EOut $$ Hσ' Hout
        with ⟨_, %hstOut⟩
      iapply Iris.fupd_mask_intro_discard Std.LawfulSet.empty_subset
      ipureintro; exact ⟨rfl, hstRB, hstOut⟩

end RepPreds

-- =========================================================================
-- Section 6: Counterexample Refutation (Missing `% RB_CAPACITY` in `rb_push`)
-- =========================================================================

#c11_c ringBufBuggyProg "
#include \"examples/ring_buffer.h\"

int rb_push_buggy(ring_buffer *rb, uint32_t value) {
    if (rb->count == RB_CAPACITY) {
        return 0;
    }
    size_t tail = rb->head + rb->count;
    rb->data[tail] = value;
    rb->count++;
    return 1;
}
"

private theorem readBytesFromHeap_writeBytesToHeap_disjoint
    {h : C11.ByteHeapF (Option MemByte)} {aid1 aid2 : AllocId} {off1 off2 n : Nat}
    {bs : List MemByte}
    (hdisj : aid1 ≠ aid2 ∨ off1 + n ≤ off2 ∨ off2 + bs.length ≤ off1) :
    C11.readBytesFromHeap (C11.writeBytesToHeap h aid2 off2 bs) aid1 off1 n =
      C11.readBytesFromHeap h aid1 off1 n := by
  induction n generalizing off1 with
  | zero => rfl
  | succ n ih =>
    have hcell : (C11.writeBytesToHeap h aid2 off2 bs).get? ⟨aid1, off1⟩ = h.get? ⟨aid1, off1⟩ := by
      rw [C11.get?_writeBytesToHeap]
      have hneg : ¬ (aid1 = aid2 ∧ off2 ≤ off1 ∧ off1 < off2 + bs.length) := by
        rintro ⟨rfl, h1, h2⟩
        rcases hdisj with hne | hle | hge
        · exact hne rfl
        · omega
        · omega
      exact ite_eq_right hneg
    have hdisj' : aid1 ≠ aid2 ∨ (off1 + 1) + n ≤ off2 ∨ off2 + bs.length ≤ off1 + 1 := by
      rcases hdisj with hne | hle | hge
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (by omega))
    simp only [C11.readBytesFromHeap, hcell, ih hdisj']

private theorem nsteps_of_stepList {e e' : ExecExpr} {σ σ' : State}
    (h : (e', σ') ∈ C11.stepList e σ) :
    Language.NSteps 1 ([e], σ) ([] : List Unit) ([e'], σ') := by
  simpa using Language.NSteps.cons (prim_of_mem h) (Language.NSteps.refl ([e'], σ'))

private theorem nsteps_cons_step {n : Nat} {e e' ef : ExecExpr} {σ σ' σf : State}
    (h : (e', σ') ∈ C11.stepList e σ)
    (hrest : Language.NSteps n ([e'], σ') ([] : List Unit) ([ef], σf)) :
    Language.NSteps (n + 1) ([e], σ) ([] : List Unit) ([ef], σf) := by
  simpa using Language.NSteps.cons (prim_of_mem h) hrest

private theorem nsteps_append_gen {m n : Nat} {ρ0 ρ1 ρ2 : List ExecExpr × State}
    {obs1 obs2 : List Unit}
    (h1 : Language.NSteps m ρ0 obs1 ρ1)
    (h2 : Language.NSteps n ρ1 obs2 ρ2) :
    Language.NSteps (m + n) ρ0 (obs1 ++ obs2) ρ2 := by
  induction h1 with
  | refl _ => simpa using h2
  | cons hs _ ih =>
    simpa [Nat.succ_add, List.append_assoc] using Language.NSteps.cons hs (ih h2)

private theorem nsteps_append {m n : Nat} {ρ0 ρ1 ρ2 : List ExecExpr × State}
    (h1 : Language.NSteps m ρ0 ([] : List Unit) ρ1)
    (h2 : Language.NSteps n ρ1 ([] : List Unit) ρ2) :
    Language.NSteps (m + n) ρ0 ([] : List Unit) ρ2 :=
  nsteps_append_gen h1 h2

private theorem nsteps_ex_refl {e : ExecExpr} {σ : State} :
    ∃ n, Language.NSteps n ([e], σ) ([] : List Unit) ([e], σ) :=
  ⟨0, Language.NSteps.refl _⟩

private theorem nsteps_ex_cons {e e' ef : ExecExpr} {σ σ' σf : State}
    (h : (e', σ') ∈ C11.stepList e σ)
    (hrest : ∃ n, Language.NSteps n ([e'], σ') ([] : List Unit) ([ef], σf)) :
    ∃ n, Language.NSteps n ([e], σ) ([] : List Unit) ([ef], σf) :=
  let ⟨n, hn⟩ := hrest
  ⟨n + 1, nsteps_cons_step h hn⟩

private theorem nsteps_ex_trans {ρ0 ρ1 ρ2 : List ExecExpr × State}
    (h1 : ∃ n1, Language.NSteps n1 ρ0 ([] : List Unit) ρ1)
    (h2 : ∃ n2, Language.NSteps n2 ρ1 ([] : List Unit) ρ2) :
    ∃ n, Language.NSteps n ρ0 ([] : List Unit) ρ2 :=
  let ⟨n1, hn1⟩ := h1
  let ⟨n2, hn2⟩ := h2
  ⟨n1 + n2, nsteps_append hn1 hn2⟩

/-- Lift a single tagged step on the left arm of an `unseq` node whose right arm is
    a read-only/empty footprint (`writes = []`). -/
private theorem rb_stepsTagged_unseq_l {l l' r : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σ' : State} {d : C11.Effect}
    (hmem : (d, l', σ') ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hlw : d.exposed.writes = []) (hplw : hl.writes = []) (hrw : hr.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason) :
    (d, ExecExpr.unseq l' r
      (hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else d.exposed))
      hr ks (if d.seqTop then C11.Footprint.empty else pl.union d.pending) pr st?, σ') ∈
      C11.stepsTagged (ExecExpr.unseq l r hl hr ks pl pr st?) σ := by
  have hnc : C11.Footprint.conflicts
      (hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else d.exposed)) hr = false := by
    have h1 : (hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else d.exposed)).writes = [] := by
      cases C11.hasActiveCall l || C11.hasActiveCall l' <;> simp [C11.Footprint.union, hplw, hlw, C11.Footprint.empty]
    unfold C11.Footprint.conflicts
    rw [h1, hrw]; rfl
  have hnotboth : ¬ ((∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)) := by
    rintro ⟨⟨_, rfl⟩, _⟩; simp [C11.stepsTagged] at hmem
  have hdef : C11.stepsTagged (ExecExpr.unseq l r hl hr ks pl pr st?) σ =
      (if C11.hasActiveCall r then [] else
        (C11.stepsTagged l σ).map fun (d', l'', σ'') =>
          match l'' with
          | .fault reason => (d', .fault reason, σ'')
          | _ =>
            let exp := if C11.hasActiveCall l || C11.hasActiveCall l'' then C11.Footprint.empty else d'.exposed
            let hl' := hl.union exp
            let pl' := if d'.seqTop then C11.Footprint.empty else pl.union d'.pending
            if C11.Footprint.conflicts hl' hr then (d', .fault .unsequenced, σ'')
            else (d', .unseq l'' r hl' hr ks pl' pr st?, σ'')) ++
      (if C11.hasActiveCall l then [] else
        (C11.stepsTagged r σ).map fun (d', r'', σ'') =>
          match r'' with
          | .fault reason => (d', .fault reason, σ'')
          | _ =>
            let exp := if C11.hasActiveCall r || C11.hasActiveCall r'' then C11.Footprint.empty else d'.exposed
            let hr' := hr.union exp
            let pr' := if d'.seqTop then C11.Footprint.empty else pr.union d'.pending
            if C11.Footprint.conflicts hl hr' then (d', .fault .unsequenced, σ'')
            else (d', .unseq l r'' hl hr' ks pl pr' st?, σ'')) := by
    cases l <;> cases r <;> try rfl
    exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hnotboth
  rw [hdef, hra, ite_eq_right Bool.false_ne_true]
  apply List.mem_append_left
  refine List.mem_map.mpr ⟨(d, l', σ'), hmem, ?_⟩
  cases l' with
  | fault reason => exact (hnf reason rfl).elim
  | _ => dsimp only; rw [hnc]; rfl

/-- Lift a single tagged step on the right arm of an `unseq` node whose left arm is
    a read-only/empty footprint (`writes = []`). -/
private theorem rb_stepsTagged_unseq_r {l r r' : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σ' : State} {d : C11.Effect}
    (hmem : (d, r', σ') ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hrw : d.exposed.writes = []) (hlw : hl.writes = []) (hhrw : hr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason) :
    (d, ExecExpr.unseq l r' hl
      (hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else d.exposed))
      ks pl (if d.seqTop then C11.Footprint.empty else pr.union d.pending) st?, σ') ∈
      C11.stepsTagged (ExecExpr.unseq l r hl hr ks pl pr st?) σ := by
  have hnc : C11.Footprint.conflicts hl
      (hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else d.exposed)) = false := by
    have h1 : (hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else d.exposed)).writes = [] := by
      cases C11.hasActiveCall r || C11.hasActiveCall r' <;> simp [C11.Footprint.union, hhrw, hrw, C11.Footprint.empty]
    unfold C11.Footprint.conflicts
    rw [h1, hlw]; rfl
  have hnotboth : ¬ ((∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)) := by
    rintro ⟨_, ⟨_, rfl⟩⟩; simp [C11.stepsTagged] at hmem
  have hdef : C11.stepsTagged (ExecExpr.unseq l r hl hr ks pl pr st?) σ =
      (if C11.hasActiveCall r then [] else
        (C11.stepsTagged l σ).map fun (d', l'', σ'') =>
          match l'' with
          | .fault reason => (d', .fault reason, σ'')
          | _ =>
            let exp := if C11.hasActiveCall l || C11.hasActiveCall l'' then C11.Footprint.empty else d'.exposed
            let hl' := hl.union exp
            let pl' := if d'.seqTop then C11.Footprint.empty else pl.union d'.pending
            if C11.Footprint.conflicts hl' hr then (d', .fault .unsequenced, σ'')
            else (d', .unseq l'' r hl' hr ks pl' pr st?, σ'')) ++
      (if C11.hasActiveCall l then [] else
        (C11.stepsTagged r σ).map fun (d', r'', σ'') =>
          match r'' with
          | .fault reason => (d', .fault reason, σ'')
          | _ =>
            let exp := if C11.hasActiveCall r || C11.hasActiveCall r'' then C11.Footprint.empty else d'.exposed
            let hr' := hr.union exp
            let pr' := if d'.seqTop then C11.Footprint.empty else pr.union d'.pending
            if C11.Footprint.conflicts hl hr' then (d', .fault .unsequenced, σ'')
            else (d', .unseq l r'' hl hr' ks pl pr' st?, σ'')) := by
    cases l <;> cases r <;> try rfl
    exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hnotboth
  rw [hdef, hla, ite_eq_right Bool.false_ne_true]
  apply List.mem_append_right
  refine List.mem_map.mpr ⟨(d, r', σ'), hmem, ?_⟩
  cases r' with
  | fault reason => exact (hnf reason rfl).elim
  | _ => dsimp only; rw [hnc]; rfl

private theorem rb_step_unseq_l {l l' r : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σ' : State} {d : C11.Effect}
    (hmem : (d, l', σ') ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hlw : d.exposed.writes = []) (hplw : hl.writes = []) (hrw : hr.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason) :
    (ExecExpr.unseq l' r
      (hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else d.exposed))
      hr ks (if d.seqTop then C11.Footprint.empty else pl.union d.pending) pr st?, σ') ∈
      C11.stepList (ExecExpr.unseq l r hl hr ks pl pr st?) σ :=
  List.mem_map_of_mem (f := Prod.snd) (rb_stepsTagged_unseq_l hmem hra hlw hplw hrw hnf)

private theorem rb_step_unseq_r {l r r' : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σ' : State} {d : C11.Effect}
    (hmem : (d, r', σ') ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hrw : d.exposed.writes = []) (hlw : hl.writes = []) (hhrw : hr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason) :
    (ExecExpr.unseq l r' hl
      (hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else d.exposed))
      ks pl (if d.seqTop then C11.Footprint.empty else pr.union d.pending) st?, σ') ∈
      C11.stepList (ExecExpr.unseq l r hl hr ks pl pr st?) σ :=
  List.mem_map_of_mem (f := Prod.snd) (rb_stepsTagged_unseq_r hmem hla hrw hlw hhrw hnf)

private theorem rb_step_det_unseq_l_pure {l l' r : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ : State}
    (hdet : (C11.Effect.empty, l', σ) ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hplw : hl.writes = []) (hrw : hr.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason) :
    Language.NSteps 1 ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit)
      ([ExecExpr.unseq l' r hl hr ks pl pr st?], σ) := by
  have hm := rb_step_unseq_l (d := .empty) (hl := hl) (hr := hr) (pl := pl) (pr := pr)
    (ks := ks) (st? := st?) hdet hra rfl hplw hrw hnf
  have h1 : hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else C11.Effect.empty.exposed) = hl := by
    cases C11.hasActiveCall l || C11.hasActiveCall l' <;> simp [C11.Effect.empty, C11.Footprint.union, C11.Footprint.empty]
  have h2 : (if C11.Effect.empty.seqTop then C11.Footprint.empty else pl.union C11.Effect.empty.pending) = pl := by
    simp [C11.Effect.empty, C11.Footprint.union]
  rw [h1, h2] at hm
  exact nsteps_of_stepList hm

private theorem rb_step_det_unseq_r_pure {l r r' : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ : State}
    (hdet : (C11.Effect.empty, r', σ) ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hlw : hl.writes = []) (hhrw : hr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason) :
    Language.NSteps 1 ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit)
      ([ExecExpr.unseq l r' hl hr ks pl pr st?], σ) := by
  have hm := rb_step_unseq_r (d := .empty) (hl := hl) (hr := hr) (pl := pl) (pr := pr)
    (ks := ks) (st? := st?) hdet hla rfl hlw hhrw hnf
  have h1 : hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else C11.Effect.empty.exposed) = hr := by
    cases C11.hasActiveCall r || C11.hasActiveCall r' <;> simp [C11.Effect.empty, C11.Footprint.union, C11.Footprint.empty]
  have h2 : (if C11.Effect.empty.seqTop then C11.Footprint.empty else pr.union C11.Effect.empty.pending) = pr := by
    simp [C11.Effect.empty, C11.Footprint.union]
  rw [h1, h2] at hm
  exact nsteps_of_stepList hm

private theorem rb_step_det_unseq_l_ro {l l' r : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ : State} {d : C11.Effect}
    (hmem : (d, l', σ) ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hdw : d.exposed.writes = []) (hdpw : d.pending.writes = [])
    (hplw : hl.writes = []) (hrw : hr.writes = []) (hpw : pl.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason) :
    ∃ hl' pl', hl'.writes = [] ∧ pl'.writes = [] ∧
      Language.NSteps 1 ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit)
        ([ExecExpr.unseq l' r hl' hr ks pl' pr st?], σ) := by
  refine ⟨hl.union (if C11.hasActiveCall l || C11.hasActiveCall l' then C11.Footprint.empty else d.exposed),
          if d.seqTop then C11.Footprint.empty else pl.union d.pending, ?_, ?_,
          nsteps_of_stepList (rb_step_unseq_l hmem hra hdw hplw hrw hnf)⟩
  · cases C11.hasActiveCall l || C11.hasActiveCall l' <;> simp [C11.Footprint.union, hplw, hdw, C11.Footprint.empty]
  · cases d.seqTop <;> simp [C11.Footprint.union, hpw, hdpw, C11.Footprint.empty]

private theorem rb_step_det_unseq_r_ro {l r r' : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ : State} {d : C11.Effect}
    (hmem : (d, r', σ) ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hdw : d.exposed.writes = []) (hdpw : d.pending.writes = [])
    (hlw : hl.writes = []) (hhrw : hr.writes = []) (hpw : pr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason) :
    ∃ hr' pr', hr'.writes = [] ∧ pr'.writes = [] ∧
      Language.NSteps 1 ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit)
        ([ExecExpr.unseq l r' hl hr' ks pl pr' st?], σ) := by
  refine ⟨hr.union (if C11.hasActiveCall r || C11.hasActiveCall r' then C11.Footprint.empty else d.exposed),
          if d.seqTop then C11.Footprint.empty else pr.union d.pending, ?_, ?_,
          nsteps_of_stepList (rb_step_unseq_r hmem hla hdw hlw hhrw hnf)⟩
  · cases C11.hasActiveCall r || C11.hasActiveCall r' <;> simp [C11.Footprint.union, hhrw, hdw, C11.Footprint.empty]
  · cases d.seqTop <;> simp [C11.Footprint.union, hpw, hdpw, C11.Footprint.empty]

private theorem nsteps_ex_unseq_l_pure {l l' r ef : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σf : State}
    (hdet : (C11.Effect.empty, l', σ) ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hplw : hl.writes = []) (hrw : hr.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason)
    (hrest : ∃ n, Language.NSteps n ([ExecExpr.unseq l' r hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf)) :
    ∃ n, Language.NSteps n ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf) :=
  nsteps_ex_trans ⟨1, rb_step_det_unseq_l_pure hdet hra hplw hrw hnf⟩ hrest

private theorem nsteps_ex_unseq_r_pure {l r r' ef : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σf : State}
    (hdet : (C11.Effect.empty, r', σ) ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hlw : hl.writes = []) (hhrw : hr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason)
    (hrest : ∃ n, Language.NSteps n ([ExecExpr.unseq l r' hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf)) :
    ∃ n, Language.NSteps n ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf) :=
  nsteps_ex_trans ⟨1, rb_step_det_unseq_r_pure hdet hla hlw hhrw hnf⟩ hrest

private theorem accessReadEffect_exposed_writes (te : C11.TagEnv) (p : PtrVal) (τ : CType) :
    (C11.accessReadEffect te p τ).exposed.writes = [] := by
  unfold C11.accessReadEffect
  cases p <;> try rfl
  dsimp only; cases C11.ptrPhysOffset te _ <;> rfl

private theorem accessReadEffect_pending_writes (te : C11.TagEnv) (p : PtrVal) (τ : CType) :
    (C11.accessReadEffect te p τ).pending.writes = [] := by
  unfold C11.accessReadEffect
  cases p <;> try rfl
  dsimp only; cases C11.ptrPhysOffset te _ <;> rfl

private theorem nsteps_ex_unseq_l_ro {l l' r ef : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σf : State} {d : C11.Effect}
    (hmem : (d, l', σ) ∈ C11.stepsTagged l σ)
    (hra : C11.hasActiveCall r = false)
    (hdw : d.exposed.writes = []) (hdpw : d.pending.writes = [])
    (hplw : hl.writes = []) (hrw : hr.writes = []) (hpw : pl.writes = [])
    (hnf : ∀ reason, l' ≠ .fault reason)
    (hrest : ∀ hl' pl', hl'.writes = [] → pl'.writes = [] →
      ∃ n, Language.NSteps n ([ExecExpr.unseq l' r hl' hr ks pl' pr st?], σ) ([] : List Unit) ([ef], σf)) :
    ∃ n, Language.NSteps n ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf) := by
  obtain ⟨hl', pl', hlw', hpw', hs⟩ := rb_step_det_unseq_l_ro hmem hra hdw hdpw hplw hrw hpw hnf
  exact nsteps_ex_trans ⟨1, hs⟩ (hrest hl' pl' hlw' hpw')

private theorem nsteps_ex_unseq_r_ro {l r r' ef : ExecExpr} {hl hr pl pr : C11.Footprint}
    {ks : List Frame} {st? : Option (Activation × CType)} {σ σf : State} {d : C11.Effect}
    (hmem : (d, r', σ) ∈ C11.stepsTagged r σ)
    (hla : C11.hasActiveCall l = false)
    (hdw : d.exposed.writes = []) (hdpw : d.pending.writes = [])
    (hlw : hl.writes = []) (hhrw : hr.writes = []) (hpw : pr.writes = [])
    (hnf : ∀ reason, r' ≠ .fault reason)
    (hrest : ∀ hr' pr', hr'.writes = [] → pr'.writes = [] →
      ∃ n, Language.NSteps n ([ExecExpr.unseq l r' hl hr' ks pl pr' st?], σ) ([] : List Unit) ([ef], σf)) :
    ∃ n, Language.NSteps n ([ExecExpr.unseq l r hl hr ks pl pr st?], σ) ([] : List Unit) ([ef], σf) := by
  obtain ⟨hr', pr', hrw', hpw', hs⟩ := rb_step_det_unseq_r_ro hmem hla hdw hdpw hlw hhrw hpw hnf
  exact nsteps_ex_trans ⟨1, hs⟩ (hrest hr' pr' hrw' hpw')

/-- Formal refutation of Harmonic's buggy `rb_push` (missing `% RB_CAPACITY`):
    under every `Config`, there exists a well-formed concrete state containing a
    live `ring_buffer` with `head = 1, count = 7` (7 valid zeros) such that calling
    `rb_push_buggy(p, 9)` directly forms the one-past-the-end pointer `&rb->data[8]`
    and faults with `ExecExpr.fault .outOfBounds` on `rb->data[8] = 9`. -/
theorem rb_push_buggy_not_adequate (cfg : Config) :
    ∃ (σ0 : State) (p : PtrVal),
      C11.MemWF ringBufBuggyProg.tagEnv σ0.mem ∧
      σ0.prog = ringBufBuggyProg ∧
      σ0.cfg = cfg ∧
      RingBufState σ0.mem p [0, 0, 0, 0, 0, 0, 0] ∧
      ∀ (φ : Val → State → Prop),
        ¬ adequate Iris.Stuckness.NotStuck (callFn "rb_push_buggy" [.ofPtr p, .ofInt tUInt 9]) σ0 φ := by
  let P0 := ringBufBuggyProg
  let te := P0.tagEnv
  have hte : te = rbTagEnv := rfl
  let amRB : C11.AllocMeta := ⟨.automatic, .declared tRB, 48, 8, false⟩
  let amP  : C11.AllocMeta := ⟨.automatic, .declared pRB, 8, 8, false⟩
  let amV  : C11.AllocMeta := ⟨.automatic, .declared tUInt32, 4, 4, false⟩
  let amT  : C11.AllocMeta := ⟨.automatic, .declared tSize, 8, 8, false⟩
  let bs1L := encodeInt tULong 1
  let bs7L := encodeInt tULong 7
  let bs8L := encodeInt tULong 8
  let bs9U := encodeInt tUInt 9
  let pRB0 : PtrVal := .obj (.stack 1) (.single tRB []) 0
  let pH   : PtrVal := rbHeadPtr (.stack 1) tRB []
  let pC   : PtrVal := rbCountPtr (.stack 1) tRB []
  let pD0  : PtrVal := rbDataElemPtr (.stack 1) tRB [] 0
  let pD8  : PtrVal := rbDataElemPtr (.stack 1) tRB [] 8
  let pP   : PtrVal := .obj (.stack 2) (.single pRB []) 0
  let pV   : PtrVal := .obj (.stack 3) (.single tUInt32 []) 0
  let pT   : PtrVal := .obj (.stack 4) (.single tSize []) 0
  let bsP  := C11.encodePtr pRB0
  obtain ⟨m0, hm0⟩ : ∃ m : C11.MemState, m = {
    heap := C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 48 (.byte 0))
    info := ({} : C11.AllocMapF C11.AllocMeta).insert (.stack 1) amRB
    life := ({} : C11.AllocMapF C11.Life).insert (.stack 1) .live
    effective := ({} : C11.AllocMapF EffTypeState).insert (.stack 1) (.declared tRB)
    nextStack := 2, nextHeap := 1 } := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : C11.MemState, m = { m0 with
    heap := C11.writeBytesToHeap m0.heap (.stack 1) 32 bs1L
    effective := m0.effective.insert (.stack 1) (.declared tRB) } := ⟨_, rfl⟩
  obtain ⟨m3, hm3⟩ : ∃ m : C11.MemState, m = { m2 with
    heap := C11.writeBytesToHeap m2.heap (.stack 1) 40 bs7L
    effective := m2.effective.insert (.stack 1) (.declared tRB) } := ⟨_, rfl⟩
  obtain ⟨m4u, hm4u⟩ : ∃ m : C11.MemState, m = {
    heap := C11.writeBytesToHeap m3.heap (.stack 2) 0 (List.replicate 8 .unspec)
    info := m3.info.insert (.stack 2) amP
    life := m3.life.insert (.stack 2) .live
    effective := m3.effective.insert (.stack 2) (.declared pRB)
    nextStack := 3, nextHeap := 1 } := ⟨_, rfl⟩
  obtain ⟨m4, hm4⟩ : ∃ m : C11.MemState, m = { m4u with
    heap := C11.writeBytesToHeap m4u.heap (.stack 2) 0 bsP
    effective := m4u.effective.insert (.stack 2) (.declared pRB) } := ⟨_, rfl⟩
  obtain ⟨m5u, hm5u⟩ : ∃ m : C11.MemState, m = {
    heap := C11.writeBytesToHeap m4.heap (.stack 3) 0 (List.replicate 4 .unspec)
    info := m4.info.insert (.stack 3) amV
    life := m4.life.insert (.stack 3) .live
    effective := m4.effective.insert (.stack 3) (.declared tUInt32)
    nextStack := 4, nextHeap := 1 } := ⟨_, rfl⟩
  obtain ⟨m5, hm5⟩ : ∃ m : C11.MemState, m = { m5u with
    heap := C11.writeBytesToHeap m5u.heap (.stack 3) 0 bs9U
    effective := m5u.effective.insert (.stack 3) (.declared tUInt32) } := ⟨_, rfl⟩
  obtain ⟨m6, hm6⟩ : ∃ m : C11.MemState, m = {
    heap := C11.writeBytesToHeap m5.heap (.stack 4) 0 (List.replicate 8 .unspec)
    info := m5.info.insert (.stack 4) amT
    life := m5.life.insert (.stack 4) .live
    effective := m5.effective.insert (.stack 4) (.declared tSize)
    nextStack := 5, nextHeap := 1 } := ⟨_, rfl⟩
  obtain ⟨m7, hm7⟩ : ∃ m : C11.MemState, m = { m6 with
    heap := C11.writeBytesToHeap m6.heap (.stack 4) 0 bs8L
    effective := m6.effective.insert (.stack 4) (.declared tSize) } := ⟨_, rfl⟩
  let σ3 : State := { prog := P0, cfg := cfg, mem := m3 }
  let σ4 : State := { prog := P0, cfg := cfg, mem := m4 }
  let σ5 : State := { prog := P0, cfg := cfg, mem := m5 }
  let σ6 : State := { prog := P0, cfg := cfg, mem := m6 }
  let σ7 : State := { prog := P0, cfg := cfg, mem := m7 }
  -- Distinctness & layout facts
  have h12 : (AllocId.stack 1 : AllocId) ≠ .stack 2 := by decide
  have h13 : (AllocId.stack 1 : AllocId) ≠ .stack 3 := by decide
  have h14 : (AllocId.stack 1 : AllocId) ≠ .stack 4 := by decide
  have h23 : (AllocId.stack 2 : AllocId) ≠ .stack 3 := by decide
  have h24 : (AllocId.stack 2 : AllocId) ≠ .stack 4 := by decide
  have h34 : (AllocId.stack 3 : AllocId) ≠ .stack 4 := by decide
  have hSzP  : sizeof te pRB = 8 := by rw [hte]; decide
  have hAlP  : alignof te pRB = 8 := by rw [hte]; decide
  have hSzL  : sizeof te tSize = 8 := by rw [hte]; decide
  have hAlL  : alignof te tSize = 8 := by rw [hte]; decide
  have hSzU  : sizeof te tUInt32 = 4 := by rw [hte]; decide
  have hAlU  : alignof te tUInt32 = 4 := by rw [hte]; decide
  have hLen1L : bs1L.length = 8 := encodeInt_length tULong 1
  have hLen7L : bs7L.length = 8 := encodeInt_length tULong 7
  have hLen8L : bs8L.length = 8 := encodeInt_length tULong 8
  have hLen9U : bs9U.length = 4 := encodeInt_length tUInt 9
  have hLenP  : bsP.length = 8 := C11.encodePtr_length pRB0
  -- Well-formedness of `m3`
  have hwf0 : C11.MemWF te m0 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro aid; simp [hm0]
    · intro aid am h; rw [hm0] at h; dsimp only at h
      by_cases ha : aid = .stack 1
      · subst ha; rw [C11.ext_get?_insert_self] at h; cases h; simp [C11.allocMatchesDuration, amRB]
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
    · intro aid am h hdur; rw [hm0] at h; dsimp only at h
      by_cases ha : aid = .stack 1
      · subst ha; rw [C11.ext_get?_insert_self] at h; cases h; simp [amRB] at hdur
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
    · intro aid am off h _ hoff; rw [hm0] at h; dsimp only at h
      by_cases ha : aid = .stack 1
      · subst ha; rw [C11.ext_get?_insert_self] at h; cases h
        simp only [amRB] at hoff
        have hget : m0.heap.get? ⟨.stack 1, off⟩ = some (some (.byte 0)) := by
          rw [hm0]; dsimp only
          rw [C11.get?_writeBytesToHeap]
          have hcond : (⟨.stack 1, off⟩ : C11.ByteLoc).aid = .stack 1 ∧
              0 ≤ (⟨.stack 1, off⟩ : C11.ByteLoc).off ∧
              (⟨.stack 1, off⟩ : C11.ByteLoc).off < 0 + (List.replicate 48 (MemByte.byte 0)).length := by
            simp [hoff]
          rw [ite_eq_left hcond]
          have hrep48 : (List.replicate 48 (MemByte.byte 0))[off]! = MemByte.byte 0 := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
            simp [hoff]
          simpa using congrArg (some ∘ some) hrep48
        exact ⟨.byte 0, hget⟩
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
    · intro aid am off h hl _; rw [hm0] at h hl; dsimp only at h hl
      by_cases ha : aid = .stack 1
      · subst ha; rw [C11.ext_get?_insert_self] at hl; cases hl
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
    · intro loc v h
      rw [hm0] at h; dsimp only at h
      rw [C11.get?_writeBytesToHeap] at h
      simp only [List.length_replicate, Nat.zero_le, _root_.true_and, Nat.zero_add] at h
      by_cases hloc : loc.aid = .stack 1 ∧ loc.off < 48
      · exact ⟨amRB, by simp [hm0, hloc.1], hloc.2⟩
      · rw [ite_eq_right hloc] at h; simp at h
    · intro aid
      by_cases ha : aid = .stack 1
      · subst ha; simp [hm0]
      · simp [hm0, Ne.symm ha]
    · intro aid am e hi he; rw [hm0] at hi he; dsimp only at hi he
      by_cases ha : aid = .stack 1
      · subst ha; rw [C11.ext_get?_insert_self] at hi he; cases hi; cases he
        simp [C11.effMatchesOrigin, amRB, hte]; decide
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at hi; simp at hi
    · intro aid h; rw [hm0] at h; dsimp only at h
      by_cases ha : aid = .stack 1
      · subst ha; simp [C11.allocLtCounters, hm0]
      · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
  have hwf3 : C11.MemWF te m3 := by
    have hreq0 : C11.requireLive m0 (.stack 1) = .ok amRB := by simp [C11.requireLive, hm0]
    have hEff0 : m0.effective.get? (.stack 1) = some (.declared tRB) := by simp [hm0]
    have hstH : C11.storeObj te cfg.strictAliasing m0 pH tSize (.specified (.int tULong 1)) false = .ok m2 := by
      have hEnc := encodeObj_ulong_ok te 1 (by decide)
      have hRes : C11.resolveDomain te (.single tRB [.field 1]) = some ⟨32, tSize, 8, 1⟩ := by rw [hte]; decide
      have hCW : C11.checkEffectiveWrite te cfg.strictAliasing m0 (.stack 1) amRB
          (C11.accessPathOf (.single tRB [.field 1]) 0) 32 tSize = .ok (.declared tRB) := by
        simp only [C11.checkEffectiveWrite, hEff0, hte,
          show C11.isCharacterType tSize = false by decide,
          show C11.resolveEffSubobj rbTagEnv tRB (C11.accessPathOf (.single tRB [.field 1]) 0) 32 tSize = true by decide]
        cases cfg.strictAliasing <;> rfl
      simp only [C11.storeObj, hreq0, hSzL, hAlL, hEnc, pH, rbHeadPtr, bind, Except.bind]
      rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 1])) = some ⟨32, tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
      dsimp only
      rw [show C11.accessPathOf (.single tRB ([] ++ [.field 1])) 0 = C11.accessPathOf (.single tRB [.field 1]) 0 by rfl,
          show (0 : Nat) * 8 = 0 by omega, show 32 + 0 = 32 by omega, hLen1L]
      have hnc : C11.pathIsConst te amRB.origin (C11.accessPathOf (.single tRB [.field 1]) 0) = false := by
        rw [hte]; decide
      simp [amRB, hnc, hCW, hm2, bs1L]
    have hwf2 := C11.MemWF_storeObj hwf0 hstH
    have hreq2 : C11.requireLive m2 (.stack 1) = .ok amRB := by rw [hm2]; exact hreq0
    have hEff2 : m2.effective.get? (.stack 1) = some (.declared tRB) := by simp [hm2]
    have hstC : C11.storeObj te cfg.strictAliasing m2 pC tSize (.specified (.int tULong 7)) false = .ok m3 := by
      have hEnc := encodeObj_ulong_ok te 7 (by decide)
      have hRes : C11.resolveDomain te (.single tRB [.field 2]) = some ⟨40, tSize, 8, 1⟩ := by rw [hte]; decide
      have hCW : C11.checkEffectiveWrite te cfg.strictAliasing m2 (.stack 1) amRB
          (C11.accessPathOf (.single tRB [.field 2]) 0) 40 tSize = .ok (.declared tRB) := by
        simp only [C11.checkEffectiveWrite, hEff2, hte,
          show C11.isCharacterType tSize = false by decide,
          show C11.resolveEffSubobj rbTagEnv tRB (C11.accessPathOf (.single tRB [.field 2]) 0) 40 tSize = true by decide]
        cases cfg.strictAliasing <;> rfl
      simp only [C11.storeObj, hreq2, hSzL, hAlL, hEnc, pC, rbCountPtr, bind, Except.bind]
      rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 2])) = some ⟨40, tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
      dsimp only
      rw [show C11.accessPathOf (.single tRB ([] ++ [.field 2])) 0 = C11.accessPathOf (.single tRB [.field 2]) 0 by rfl,
          show (0 : Nat) * 8 = 0 by omega, show 40 + 0 = 40 by omega, hLen7L]
      have hnc : C11.pathIsConst te amRB.origin (C11.accessPathOf (.single tRB [.field 2]) 0) = false := by
        rw [hte]; decide
      simp [amRB, hnc, hCW, hm3, bs7L]
    exact C11.MemWF_storeObj hwf2 hstC
  -- `RingBufState m3 pRB0 [0,0,0,0,0,0,0]`
  have hrb3 : RingBufState m3 pRB0 [0, 0, 0, 0, 0, 0, 0] := by
    refine ⟨.stack 1, amRB, .declared tRB, fun _ => 0, 1, rfl,
      ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      by decide, by decide, fun _ _ => by dsimp only; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hlt : k < 7 := hk
      match k, hlt with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    · simp [hm3, hm2, hm0]
    · simp [hm3, hm2, hm0]
    · simp [hm3, hm2, hm0]
    · intro k hk
      rw [hm3, hm2, hm0]; dsimp only
      rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega))),
          readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega)))]
      have henc0 : encodeInt tUInt 0 = [.byte 0, .byte 0, .byte 0, .byte 0] := rfl
      have hlen0 : (encodeInt tUInt 0).length = 4 := rfl
      have haux : C11.readBytesFromHeap
          (C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 48 (.byte 0)))
          (.stack 1) (k * 4) (encodeInt tUInt 0).length = some (encodeInt tUInt 0) := by
        apply C11.readBytesFromHeap_eq
        intro i hi
        have hi4 : i < 4 := by rwa [hlen0] at hi
        rw [C11.get?_writeBytesToHeap]
        have hcond : (⟨.stack 1, k * 4 + i⟩ : C11.ByteLoc).aid = .stack 1 ∧
            0 ≤ (⟨.stack 1, k * 4 + i⟩ : C11.ByteLoc).off ∧
            (⟨.stack 1, k * 4 + i⟩ : C11.ByteLoc).off < 0 + (List.replicate 48 (MemByte.byte 0)).length := by
          simp; omega
        rw [ite_eq_left hcond]
        have hbi : (encodeInt tUInt 0)[i] = .byte 0 := by
          match i, hi4 with | 0, _ | 1, _ | 2, _ | 3, _ => rfl
        have hrep48 : (List.replicate 48 (MemByte.byte 0))[k * 4 + i]! = MemByte.byte 0 := by
          rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]
          simp [show k * 4 + i < 48 by omega]
        dsimp only
        rw [Nat.sub_zero, hrep48]
        exact congrArg (some ∘ some) hbi.symm
      rwa [hlen0] at haux
    · rw [hm3, hm2]; dsimp only
      rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega)))]
      simpa [hLen1L] using C11.readBytesFromHeap_writeBytesToHeap (h := m0.heap) (aid := .stack 1) (start := 32) (bs := bs1L)
    · rw [hm3]; dsimp only
      change C11.readBytesFromHeap (C11.writeBytesToHeap m2.heap (.stack 1) 40 bs7L) (.stack 1) 40 8 = some bs7L
      simpa [hLen7L] using C11.readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .stack 1) (start := 40) (bs := bs7L)
  refine ⟨σ3, pRB0, hwf3, rfl, rfl, hrb3, ?_⟩
  intro φ
  -- `createStack` facts
  have hcs2 : C11.createStack te m3 pRB false = .ok (.stack 2, pP, m4u) := by
    simp [C11.createStack, C11.initialDeclaredPtr, hSzP, hAlP, hm3, hm2, hm0, pP, hm4u, amP]
  have hcs3 : C11.createStack te m4 tUInt32 false = .ok (.stack 3, pV, m5u) := by
    simp [C11.createStack, C11.initialDeclaredPtr, hSzU, hAlU, hm4, hm4u, hm3, hm2, hm0, pV, hm5u, amV]
  have hcs4 : C11.createStack te m5 tSize false = .ok (.stack 4, pT, m6) := by
    simp [C11.createStack, C11.initialDeclaredPtr, hSzL, hAlL, hm5, hm5u, hm4, hm4u, hm3, hm2, hm0, pT, hm6, amT]
  -- `requireLive` lookups
  have hreq6_1 : C11.requireLive m6 (.stack 1) = .ok amRB := by
    have hL : m6.life.get? (.stack 1) = some .live := by
      rw [hm6, hm5, hm5u, hm4, hm4u, hm3, hm2, hm0]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h14.symm, C11.ext_get?_insert_ne _ _ h13.symm, C11.ext_get?_insert_ne _ _ h12.symm, C11.ext_get?_insert_self]
    have hI : m6.info.get? (.stack 1) = some amRB := by
      rw [hm6, hm5, hm5u, hm4, hm4u, hm3, hm2, hm0]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h14.symm, C11.ext_get?_insert_ne _ _ h13.symm, C11.ext_get?_insert_ne _ _ h12.symm, C11.ext_get?_insert_self]
    simp only [C11.requireLive, hL, hI]
  have hreq7_1 : C11.requireLive m7 (.stack 1) = .ok amRB := by rw [hm7]; exact hreq6_1
  have hreq6_2 : C11.requireLive m6 (.stack 2) = .ok amP := by
    have hL : m6.life.get? (.stack 2) = some .live := by
      rw [hm6, hm5, hm5u, hm4, hm4u]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h24.symm, C11.ext_get?_insert_ne _ _ h23.symm, C11.ext_get?_insert_self]
    have hI : m6.info.get? (.stack 2) = some amP := by
      rw [hm6, hm5, hm5u, hm4, hm4u]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h24.symm, C11.ext_get?_insert_ne _ _ h23.symm, C11.ext_get?_insert_self]
    simp only [C11.requireLive, hL, hI]
  have hreq7_2 : C11.requireLive m7 (.stack 2) = .ok amP := by rw [hm7]; exact hreq6_2
  have hreq7_3 : C11.requireLive m7 (.stack 3) = .ok amV := by
    have hL : m7.life.get? (.stack 3) = some .live := by
      rw [hm7, hm6, hm5, hm5u]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h34.symm, C11.ext_get?_insert_self]
    have hI : m7.info.get? (.stack 3) = some amV := by
      rw [hm7, hm6, hm5, hm5u]; dsimp only
      rw [C11.ext_get?_insert_ne _ _ h34.symm, C11.ext_get?_insert_self]
    simp only [C11.requireLive, hL, hI]
  have hreq4u_2 : C11.requireLive m4u (.stack 2) = .ok amP := by simp [C11.requireLive, hm4u]
  have hreq5u_3 : C11.requireLive m5u (.stack 3) = .ok amV := by simp [C11.requireLive, hm5u]
  have hreq6_4 : C11.requireLive m6 (.stack 4) = .ok amT := by simp [C11.requireLive, hm6]
  have hreq7_4 : C11.requireLive m7 (.stack 4) = .ok amT := by rw [hm7]; exact hreq6_4
  -- Effective-type lookups
  have hEff4u_2 : m4u.effective.get? (.stack 2) = some (.declared pRB) := by simp [hm4u]
  have hEff5u_3 : m5u.effective.get? (.stack 3) = some (.declared tUInt32) := by simp [hm5u]
  have hEff6_1 : m6.effective.get? (.stack 1) = some (.declared tRB) := by
    rw [hm6, hm5, hm5u, hm4, hm4u, hm3]; dsimp only
    rw [C11.ext_get?_insert_ne _ _ h14.symm, C11.ext_get?_insert_ne _ _ h13.symm,
        C11.ext_get?_insert_ne _ _ h13.symm, C11.ext_get?_insert_ne _ _ h12.symm,
        C11.ext_get?_insert_ne _ _ h12.symm, C11.ext_get?_insert_self]
  have hEff6_2 : m6.effective.get? (.stack 2) = some (.declared pRB) := by
    rw [hm6, hm5, hm5u, hm4]; dsimp only
    rw [C11.ext_get?_insert_ne _ _ h24.symm, C11.ext_get?_insert_ne _ _ h23.symm,
        C11.ext_get?_insert_ne _ _ h23.symm, C11.ext_get?_insert_self]
  have hEff7_2 : m7.effective.get? (.stack 2) = some (.declared pRB) := by
    rw [hm7]; dsimp only; rw [C11.ext_get?_insert_ne _ _ h24.symm]; exact hEff6_2
  have hEff7_3 : m7.effective.get? (.stack 3) = some (.declared tUInt32) := by
    rw [hm7, hm6, hm5]; dsimp only
    rw [C11.ext_get?_insert_ne _ _ h34.symm, C11.ext_get?_insert_ne _ _ h34.symm, C11.ext_get?_insert_self]
  have hEff6_4 : m6.effective.get? (.stack 4) = some (.declared tSize) := by simp [hm6]
  have hEff7_4 : m7.effective.get? (.stack 4) = some (.declared tSize) := by simp [hm7]
  -- Field shifts, array decay, and out-of-bounds store
  have hmsH : ∀ m, C11.requireLive m (.stack 1) = .ok amRB →
      C11.memberShift te m pRB0 "ring_buffer" "head" = .ok pH := by
    intro m hr; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hr, hdom, hlu, pRB0, pH, rbHeadPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  have hmsC : ∀ m, C11.requireLive m (.stack 1) = .ok amRB →
      C11.memberShift te m pRB0 "ring_buffer" "count" = .ok pC := by
    intro m hr; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hr, hdom, hlu, pRB0, pC, rbCountPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  have hmsD : ∀ m, C11.requireLive m (.stack 1) = .ok amRB →
      C11.memberShift te m pRB0 "ring_buffer" "data" = .ok (rbDataFieldPtr (.stack 1) tRB []) := by
    intro m hr; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB []) = some ⟨0, tRB, 48, 1⟩ := by decide
    have hlu : C11.lookupTag rbTagEnv "ring_buffer" = some (.structDef [
      { name := "data", ty := tData, offset := 0, isConst := false },
      { name := "head", ty := tSize, offset := 32, isConst := false },
      { name := "count", ty := tSize, offset := 40, isConst := false }] none 48 8) := by decide
    simp [C11.memberShift, hr, hdom, hlu, pRB0, rbDataFieldPtr, C11.SubobjDomain.elemPath,
      C11.findFieldOrd, bind, Except.bind]
  have hadD : ∀ m, C11.requireLive m (.stack 1) = .ok amRB →
      C11.arrayDecay te m (rbDataFieldPtr (.stack 1) tRB []) = .ok pD0 := by
    intro m hr; rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.single tRB [.field 0]) = some ⟨0, tData, 32, 1⟩ := by decide
    simp [C11.arrayDecay, hr, hdom, rbDataFieldPtr, pD0, rbDataElemPtr,
      C11.SubobjDomain.elemPath, bind, Except.bind]
  have hasD8 : C11.arrayShift te m7 pD0 8 = .ok pD8 := by
    rw [hte]
    have hdom : C11.resolveDomain rbTagEnv (.array tRB [.field 0]) = some ⟨0, tUInt32, 4, 8⟩ := by decide
    simp [C11.arrayShift, hreq7_1, pD0, pD8, rbDataElemPtr, hdom, bind, Except.bind]
  have hstOOB : C11.storeObj te cfg.strictAliasing m7 pD8 tUInt32 (.specified (.int tUInt 9)) false = .error .outOfBounds := by
    have hdom : C11.resolveDomain te (.array tRB [.field 0]) = some ⟨0, tUInt32, 4, 8⟩ := by rw [hte]; decide
    have hnc : C11.pathIsConst te amRB.origin (C11.accessPathOf (.array tRB [.field 0]) 8) = false := by
      rw [hte]; decide
    simp [C11.storeObj, hreq7_1, amRB, hnc, pD8, rbDataElemPtr, hdom, bind, Except.bind]
  -- Parameter/local `storeObj` facts
  have hstP : C11.storeObj te cfg.strictAliasing m4u pP pRB (.specified (.ptr pRB0)) true = .ok m4 := by
    have hEnc := Examples.Basic.encodeObj_ptr_ok te tRB pRB0
    have hRes : C11.resolveDomain te (.single pRB []) = some ⟨0, pRB, 8, 1⟩ := by rw [hte]; decide
    have hCW : C11.checkEffectiveWrite te cfg.strictAliasing m4u (.stack 2) amP
        (C11.accessPathOf (.single pRB []) 0) 0 pRB = .ok (.declared pRB) := by
      simp only [C11.checkEffectiveWrite, hEff4u_2, hte,
        show C11.isCharacterType pRB = false by decide,
        show C11.resolveEffSubobj rbTagEnv pRB (C11.accessPathOf (.single pRB []) 0) 0 pRB = true by decide]
      cases cfg.strictAliasing <;> rfl
    simp only [C11.storeObj, hreq4u_2, hRes, hSzP, hAlP, hEnc, pP, bind, Except.bind]
    rw [show (0 : Nat) * 8 = 0 by omega, show 0 + 0 = 0 by omega, hLenP]
    simp [amP, hCW, hm4, bsP]
  have hstV : C11.storeObj te cfg.strictAliasing m5u pV tUInt32 (.specified (.int tUInt 9)) true = .ok m5 := by
    have hEnc := encodeObj_uint_ok te 9 (by decide)
    have hRes : C11.resolveDomain te (.single tUInt32 []) = some ⟨0, tUInt32, 4, 1⟩ := by rw [hte]; decide
    have hCW : C11.checkEffectiveWrite te cfg.strictAliasing m5u (.stack 3) amV
        (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = .ok (.declared tUInt32) := by
      simp only [C11.checkEffectiveWrite, hEff5u_3, hte,
        show C11.isCharacterType tUInt32 = false by decide,
        show C11.resolveEffSubobj rbTagEnv tUInt32 (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = true by decide]
      cases cfg.strictAliasing <;> rfl
    simp only [C11.storeObj, hreq5u_3, hRes, hSzU, hAlU, hEnc, pV, bind, Except.bind]
    rw [show (0 : Nat) * 4 = 0 by omega, show 0 + 0 = 0 by omega, hLen9U]
    simp [amV, hCW, hm5, bs9U]
  have hstT : C11.storeObj te cfg.strictAliasing m6 pT tSize (.specified (.int tULong 8)) true = .ok m7 := by
    have hEnc := encodeObj_ulong_ok te 8 (by decide)
    have hRes : C11.resolveDomain te (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by rw [hte]; decide
    have hCW : C11.checkEffectiveWrite te cfg.strictAliasing m6 (.stack 4) amT
        (C11.accessPathOf (.single tSize []) 0) 0 tSize = .ok (.declared tSize) := by
      simp only [C11.checkEffectiveWrite, hEff6_4, hte,
        show C11.isCharacterType tSize = false by decide,
        show C11.resolveEffSubobj rbTagEnv tSize (C11.accessPathOf (.single tSize []) 0) 0 tSize = true by decide]
      cases cfg.strictAliasing <;> rfl
    simp only [C11.storeObj, hreq6_4, hRes, hSzL, hAlL, hEnc, pT, bind, Except.bind]
    rw [show (0 : Nat) * 8 = 0 by omega, show 0 + 0 = 0 by omega, hLen8L]
    simp [amT, hCW, hm7, bs8L]
  -- `loadObj` facts
  have hReadP6 : C11.readBytesFromHeap m6.heap (.stack 2) 0 8 = some bsP := by
    rw [hm6, hm5, hm5u, hm4]; dsimp only
    rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h24),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h23),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h23)]
    simpa [hLenP] using C11.readBytesFromHeap_writeBytesToHeap (h := m4u.heap) (aid := .stack 2) (start := 0) (bs := bsP)
  have hReadP7 : C11.readBytesFromHeap m7.heap (.stack 2) 0 8 = some bsP := by
    rw [hm7]; dsimp only; rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h24)]; exact hReadP6
  have hReadH6 : C11.readBytesFromHeap m6.heap (.stack 1) 32 8 = some bs1L := by
    rw [hm6, hm5, hm5u, hm4, hm4u, hm3, hm2]; dsimp only
    rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h14),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h13),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h13),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h12),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h12),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega)))]
    simpa [hLen1L] using C11.readBytesFromHeap_writeBytesToHeap (h := m0.heap) (aid := .stack 1) (start := 32) (bs := bs1L)
  have hReadC6 : C11.readBytesFromHeap m6.heap (.stack 1) 40 8 = some bs7L := by
    rw [hm6, hm5, hm5u, hm4, hm4u, hm3]; dsimp only
    rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h14),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h13),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h13),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h12),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h12)]
    simpa [hLen7L] using C11.readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .stack 1) (start := 40) (bs := bs7L)
  have hReadT7 : C11.readBytesFromHeap m7.heap (.stack 4) 0 8 = some bs8L := by
    rw [hm7]; dsimp only
    simpa [hLen8L] using C11.readBytesFromHeap_writeBytesToHeap (h := m6.heap) (aid := .stack 4) (start := 0) (bs := bs8L)
  have hReadV7 : C11.readBytesFromHeap m7.heap (.stack 3) 0 4 = some bs9U := by
    rw [hm7, hm6, hm5]; dsimp only
    rw [readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h34),
        readBytesFromHeap_writeBytesToHeap_disjoint (Or.inl h34)]
    simpa [hLen9U] using C11.readBytesFromHeap_writeBytesToHeap (h := m5u.heap) (aid := .stack 3) (start := 0) (bs := bs9U)
  have hldP6 : C11.loadObj te cfg.strictAliasing m6 pP pRB = .ok (.specified (.ptr pRB0)) := by
    have hRes : C11.resolveDomain te (.single pRB []) = some ⟨0, pRB, 8, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m6 (.stack 2) (C11.accessPathOf (.single pRB []) 0) 0 pRB = .ok () := by
      simp only [C11.checkEffectiveRead, hEff6_2, hte,
        show C11.isCharacterType pRB = false by decide,
        show C11.resolveEffSubobj rbTagEnv pRB (C11.accessPathOf (.single pRB []) 0) 0 pRB = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te pRB bsP = some (.specified (.ptr pRB0)) := by
      rw [C11.decodeObj_ptr]
      simp [bsP, C11.encodePtr, C11.decodePtrTyped, List.range, List.range.loop]
    simp only [C11.loadObj, hreq6_2, hRes, hSzP, hAlP, pP, bind, Except.bind]
    rw [show (0 : Nat) * 8 = 0 by omega, show 0 + 0 = 0 by omega, hCR, hReadP6]
    dsimp only; rw [hDec]; simp [amP]
  have hldP7 : C11.loadObj te cfg.strictAliasing m7 pP pRB = .ok (.specified (.ptr pRB0)) := by
    have hRes : C11.resolveDomain te (.single pRB []) = some ⟨0, pRB, 8, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m7 (.stack 2) (C11.accessPathOf (.single pRB []) 0) 0 pRB = .ok () := by
      simp only [C11.checkEffectiveRead, hEff7_2, hte,
        show C11.isCharacterType pRB = false by decide,
        show C11.resolveEffSubobj rbTagEnv pRB (C11.accessPathOf (.single pRB []) 0) 0 pRB = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te pRB bsP = some (.specified (.ptr pRB0)) := by
      rw [C11.decodeObj_ptr]
      simp [bsP, C11.encodePtr, C11.decodePtrTyped, List.range, List.range.loop]
    simp only [C11.loadObj, hreq7_2, hRes, hSzP, hAlP, pP, bind, Except.bind]
    rw [show (0 : Nat) * 8 = 0 by omega, show 0 + 0 = 0 by omega, hCR, hReadP7]
    dsimp only; rw [hDec]; simp [amP]
  have hldH6 : C11.loadObj te cfg.strictAliasing m6 pH tSize = .ok (.specified (.int tULong 1)) := by
    have hRes : C11.resolveDomain te (.single tRB [.field 1]) = some ⟨32, tSize, 8, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m6 (.stack 1) (C11.accessPathOf (.single tRB [.field 1]) 0) 32 tSize = .ok () := by
      simp only [C11.checkEffectiveRead, hEff6_1, hte,
        show C11.isCharacterType tSize = false by decide,
        show C11.resolveEffSubobj rbTagEnv tRB (C11.accessPathOf (.single tRB [.field 1]) 0) 32 tSize = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te tSize bs1L = some (.specified (.int tULong 1)) := by
      rw [C11.decodeObj_int te tULong bs1L]
      simp [bs1L, decodeInt_encodeInt, show inRange tULong 1 = true by decide]
    simp only [C11.loadObj, hreq6_1, hSzL, hAlL, pH, rbHeadPtr, bind, Except.bind]
    rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 1])) = some ⟨32, tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
    dsimp only
    rw [show C11.accessPathOf (.single tRB ([] ++ [.field 1])) 0 = C11.accessPathOf (.single tRB [.field 1]) 0 by rfl,
        show (0 : Nat) * 8 = 0 by omega, show 32 + 0 = 32 by omega, hCR, hReadH6]
    dsimp only; rw [hDec]; simp [amRB]
  have hldC6 : C11.loadObj te cfg.strictAliasing m6 pC tSize = .ok (.specified (.int tULong 7)) := by
    have hRes : C11.resolveDomain te (.single tRB [.field 2]) = some ⟨40, tSize, 8, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m6 (.stack 1) (C11.accessPathOf (.single tRB [.field 2]) 0) 40 tSize = .ok () := by
      simp only [C11.checkEffectiveRead, hEff6_1, hte,
        show C11.isCharacterType tSize = false by decide,
        show C11.resolveEffSubobj rbTagEnv tRB (C11.accessPathOf (.single tRB [.field 2]) 0) 40 tSize = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te tSize bs7L = some (.specified (.int tULong 7)) := by
      rw [C11.decodeObj_int te tULong bs7L]
      simp [bs7L, decodeInt_encodeInt, show inRange tULong 7 = true by decide]
    simp only [C11.loadObj, hreq6_1, hSzL, hAlL, pC, rbCountPtr, bind, Except.bind]
    rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 2])) = some ⟨40, tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
    dsimp only
    rw [show C11.accessPathOf (.single tRB ([] ++ [.field 2])) 0 = C11.accessPathOf (.single tRB [.field 2]) 0 by rfl,
        show (0 : Nat) * 8 = 0 by omega, show 40 + 0 = 40 by omega, hCR, hReadC6]
    dsimp only; rw [hDec]; simp [amRB]
  have hldT7 : C11.loadObj te cfg.strictAliasing m7 pT tSize = .ok (.specified (.int tULong 8)) := by
    have hRes : C11.resolveDomain te (.single tSize []) = some ⟨0, tSize, 8, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m7 (.stack 4) (C11.accessPathOf (.single tSize []) 0) 0 tSize = .ok () := by
      simp only [C11.checkEffectiveRead, hEff7_4, hte,
        show C11.isCharacterType tSize = false by decide,
        show C11.resolveEffSubobj rbTagEnv tSize (C11.accessPathOf (.single tSize []) 0) 0 tSize = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te tSize bs8L = some (.specified (.int tULong 8)) := by
      rw [C11.decodeObj_int te tULong bs8L]
      simp [bs8L, decodeInt_encodeInt, show inRange tULong 8 = true by decide]
    simp only [C11.loadObj, hreq7_4, hRes, hSzL, hAlL, pT, bind, Except.bind]
    rw [show (0 : Nat) * 8 = 0 by omega, show 0 + 0 = 0 by omega, hCR, hReadT7]
    dsimp only; rw [hDec]; simp [amT]
  have hldV7 : C11.loadObj te cfg.strictAliasing m7 pV tUInt32 = .ok (.specified (.int tUInt 9)) := by
    have hRes : C11.resolveDomain te (.single tUInt32 []) = some ⟨0, tUInt32, 4, 1⟩ := by rw [hte]; decide
    have hCR : C11.checkEffectiveRead te cfg.strictAliasing m7 (.stack 3) (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = .ok () := by
      simp only [C11.checkEffectiveRead, hEff7_3, hte,
        show C11.isCharacterType tUInt32 = false by decide,
        show C11.resolveEffSubobj rbTagEnv tUInt32 (C11.accessPathOf (.single tUInt32 []) 0) 0 tUInt32 = true by decide]
      cases cfg.strictAliasing <;> rfl
    have hDec : C11.decodeObj te tUInt32 bs9U = some (.specified (.int tUInt 9)) := by
      rw [C11.decodeObj_int te tUInt bs9U]
      simp [bs9U, decodeInt_encodeInt, show inRange tUInt 9 = true by decide]
    simp only [C11.loadObj, hreq7_3, hRes, hSzU, hAlU, pV, bind, Except.bind]
    rw [show (0 : Nat) * 4 = 0 by omega, show 0 + 0 = 0 by omega, hCR, hReadV7]
    dsimp only; rw [hDec]; simp [amV]
  -- Activations and frames
  let kPush : Frame := .call Activation.empty
  let aB0 : Activation := ⟨some 0, [], [(2, .stack 3), (1, .stack 2)]⟩
  let aB1 : Activation := ⟨some 0, [{ id := 1, slots := [(3, .stack 4)] }], [(2, .stack 3), (1, .stack 2)]⟩
  -- Segment 4: enter `rb_push_buggy(pRB0, 9)` directly from `σ3`
  have h4 : ∃ n4, Language.NSteps n4 ([callFn "rb_push_buggy" [.ofPtr pRB0, .ofInt tUInt 9]], σ3)
      ([] : List Unit) ([ExecExpr.transfer aB1 (.block 6) [kPush]], σ6) := by
    apply nsteps_ex_cons
      (e' := .bindParams 0 [(1, pRB, .ofPtr pRB0), (2, tUInt32, .ofInt tUInt 9)] [] 6 [kPush] [])
      (σ' := σ3)
    · simp [callFn, C11.Frontend.Macros.packArgsTuple, C11.stepList, C11.stepsTagged,
        C11.stepResumeExpr, C11.flattenTupleN, C11.launchCall,
        C11.valAsPtr?, Val.ofPtr, C11.sigMatches,
        C11.lookupFunByName, C11.lookupFunByName.go, σ3, P0, ringBufBuggyProg,
        tULong_eq, tUInt_eq, tInt_eq, qNone_eq, kPush]
    apply nsteps_ex_cons
      (e' := .bindParams 0 [(2, tUInt32, .ofInt tUInt 9)] [(1, .stack 2)] 6 [kPush] [])
      (σ' := σ4)
    · simp [C11.stepList, C11.stepsTagged, C11.valAsLoaded?, Val.ofPtr, hcs2, hstP, σ3, σ4, P0, te]
    apply nsteps_ex_cons
      (e' := .bindParams 0 [] [(2, .stack 3), (1, .stack 2)] 6 [kPush] [])
      (σ' := σ5)
    · simp [C11.stepList, C11.stepsTagged, C11.valAsLoaded?, Val.ofInt, hcs3, hstV, σ4, σ5, P0, te]
    apply nsteps_ex_cons (e' := .transfer aB0 (.block 6) [kPush]) (σ' := σ5)
    · simp [C11.stepList, C11.stepsTagged, aB0]
    apply nsteps_ex_cons (e' := .enterScope aB0 1 [(3, tSize)] [] (.block 6) [kPush] []) (σ' := σ5)
    · simp [C11.stepList, C11.stepsTagged, aB0, σ5, P0, ringBufBuggyProg,
        Activation.scopePath, C11.commonPrefixLen, C11.lookupFunById, C11.lookupScopeDef,
        tULong_eq, tUInt_eq, tInt_eq, qNone_eq]
    apply nsteps_ex_cons (e' := .enterScope aB0 1 [] [(3, .stack 4)] (.block 6) [kPush] []) (σ' := σ6)
    · simp only [C11.stepList, C11.stepsTagged, σ5, σ6, show P0.tagEnv = te from rfl, hcs4,
        List.contains_nil, List.map_cons, List.map_nil, List.mem_singleton]
    apply nsteps_ex_cons (e' := .transfer aB1 (.block 6) [kPush]) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, aB0, aB1]
    exact nsteps_ex_refl
  -- Segment 5: `bb6` (`rb->count == 8`, false since `7 ≠ 8`) → `transfer aB1 (.block 4)` (in `σ6`)
  have h5 : ∃ n5, Language.NSteps n5 ([ExecExpr.transfer aB1 (.block 6) [kPush]], σ6)
      ([] : List Unit) ([ExecExpr.transfer aB1 (.block 4) [kPush]], σ6) := by
    apply nsteps_ex_cons (e' := .stmt aB1 6 [kPush]) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg,
        Activation.scopePath, C11.commonPrefixLen, C11.lookupFunById]
    apply nsteps_ex_cons
      (e' := .expr aB1 (.binOp .eq tULong (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "count")) (.convInt tULong (.val (.ofInt tInt 8)))) [.stmt aB1 (.branch 5 4), kPush])
      (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg, C11.lookupFunById,
        Val.ofInt, tULong_eq, tUInt_eq, tInt_eq, qNone_eq]
    let ks6 := [Frame.expr aB1 (.binOpJoin .eq tULong), Frame.stmt aB1 (.branch 5 4), kPush]
    apply nsteps_ex_cons
      (e' := .unseq (.expr aB1 (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "count")) [])
        (.expr aB1 (.convInt tULong (.val (.ofInt tInt 8))) []) .empty .empty ks6 .empty .empty none)
      (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, ks6, C11.ExecExpr.unseqInit]
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg, C11.lookupFunById,
        C11.lookupSlot, C11.lookupSlotInScopes, C11.lookupDeclType,
        C11.initialDeclaredPtr, finish]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        qNone_eq, show CType.ptr qNone (CType.struct "ring_buffer") = pRB from rfl,
        show ringBufBuggyProg.tagEnv = te from rfl,
        show PtrVal.obj (.stack 2) (.single pRB []) 0 = pP from rfl, hldP6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    intro hl1 pl1 hlw1 hpw1
    apply nsteps_ex_unseq_l_pure
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hmsC m6 hreq6_1, finish, List.mem_singleton]
      exact rfl
    · rfl
    · exact hlw1
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hldC6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · exact hlw1
    · rfl
    · exact hpw1
    · intro _ h; cases h
    intro hl2 pl2 hlw2 _
    apply nsteps_ex_unseq_r_pure (r' := .expr aB1 (.val (.ofInt tInt 8)) [.expr aB1 (.convInt tULong)])
    · simp [C11.stepsTagged]
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_pure (r' := finish (.ofInt tInt 8) [.expr aB1 (.convInt tULong)])
    · simp [C11.stepsTagged, finish]
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_pure (r' := .val (.ofInt tULong 8))
    · simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsInt?, Val.ofInt, finish,
        show (tULong.rank = .bool) = false by decide,
        show C11.convInt tULong 8 = 8 by decide]
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_cons (e' := finish (.tuple [.ofInt tULong 7, .ofInt tULong 8]) ks6) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, Val.ofInt, finish]
    apply nsteps_ex_cons (e' := finish (.ofInt tInt 0) [.stmt aB1 (.branch 5 4), kPush]) (σ' := σ6)
    · have hev := evalTermBinOp_eq_ulong 7 8 (by decide) (by decide)
      simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, hev, ks6, finish]
    apply nsteps_ex_cons (e' := .transfer aB1 (.block 4) [kPush]) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, C11.stepResumeStmt, C11.valAsTruthy, Val.ofInt, finish]
    exact nsteps_ex_refl
  -- Segment 6: `bb4` (`tail = rb->head + rb->count = 1 + 7 = 8`) → `transfer aB1 (.block 3)` (in `σ7`)
  have h6 : ∃ n6, Language.NSteps n6 ([ExecExpr.transfer aB1 (.block 4) [kPush]], σ6)
      ([] : List Unit) ([ExecExpr.transfer aB1 (.block 3) [kPush]], σ7) := by
    apply nsteps_ex_cons (e' := .stmt aB1 4 [kPush]) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg,
        Activation.scopePath, C11.commonPrefixLen, C11.lookupFunById]
    let eR := ExecExpr.expr aB1 (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "count")) []
    let ks4 := [Frame.expr aB1 (.binOpJoin .add tULong), Frame.stmt aB1 (.initDecl 3 3), kPush]
    apply nsteps_ex_cons
      (e' := .expr aB1 (.binOp .add tULong (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "head")) (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "count"))) [.stmt aB1 (.initDecl 3 3), kPush])
      (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg, C11.lookupFunById,
        tULong_eq, tUInt_eq, tInt_eq, qNone_eq]
    apply nsteps_ex_cons
      (e' := .unseq (.expr aB1 (.load tSize (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "head")) [])
        eR .empty .empty ks4 .empty .empty none)
      (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, eR, ks4, C11.ExecExpr.unseqInit]
    -- Left arm: `rb->head` → `1`
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_pure
    · simp [C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg, C11.lookupFunById,
        C11.lookupSlot, C11.lookupSlotInScopes, C11.lookupDeclType,
        C11.initialDeclaredPtr, finish]; rfl
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        qNone_eq, show CType.ptr qNone (CType.struct "ring_buffer") = pRB from rfl,
        show ringBufBuggyProg.tagEnv = te from rfl,
        show PtrVal.obj (.stack 2) (.single pRB []) 0 = pP from rfl, hldP6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · rfl
    · rfl
    · rfl
    · intro _ h; cases h
    intro hl1 pl1 hlw1 hpw1
    apply nsteps_ex_unseq_l_pure
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hmsH m6 hreq6_1, finish, List.mem_singleton]
      exact rfl
    · rfl
    · exact hlw1
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_l_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hldH6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · exact hlw1
    · rfl
    · exact hpw1
    · intro _ h; cases h
    intro hl2 pl2 hlw2 _
    -- Right arm: `rb->count` → `7`
    apply nsteps_ex_unseq_r_pure
    · simp [eR, C11.stepsTagged]; rfl
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_pure
    · simp [C11.stepsTagged]; rfl
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_pure
    · simp [C11.stepsTagged, aB1, σ6, P0, ringBufBuggyProg, C11.lookupFunById,
        C11.lookupSlot, C11.lookupSlotInScopes, C11.lookupDeclType,
        C11.initialDeclaredPtr, finish]; rfl
    · rfl
    · exact hlw2
    · rfl
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        qNone_eq, show CType.ptr qNone (CType.struct "ring_buffer") = pRB from rfl,
        show ringBufBuggyProg.tagEnv = te from rfl,
        show PtrVal.obj (.stack 2) (.single pRB []) 0 = pP from rfl, hldP6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · exact hlw2
    · rfl
    · rfl
    · intro _ h; cases h
    intro hr1 pr1 hrw1 hprw1
    apply nsteps_ex_unseq_r_pure
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hmsC m6 hreq6_1, finish, List.mem_singleton]
      exact rfl
    · rfl
    · exact hlw2
    · exact hrw1
    · intro _ h; cases h
    apply nsteps_ex_unseq_r_ro
    · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, σ6, P0,
        show ringBufBuggyProg.tagEnv = te from rfl, hldC6, finish, List.mem_singleton]
      exact rfl
    · rfl
    · simp [accessReadEffect_exposed_writes]
    · simp [accessReadEffect_pending_writes]
    · exact hlw2
    · exact hrw1
    · exact hprw1
    · intro _ h; cases h
    intro hr2 pr2 _ _
    apply nsteps_ex_cons (e' := finish (.tuple [.ofInt tULong 1, .ofInt tULong 7]) ks4) (σ' := σ6)
    · simp [C11.stepList, C11.stepsTagged, Val.ofInt, finish]
    apply nsteps_ex_cons (e' := finish (.ofInt tULong 8) [.stmt aB1 (.initDecl 3 3), kPush]) (σ' := σ6)
    · have hev : C11.evalTermBinOp .add tULong (.ofInt tULong 1) (.ofInt tULong 7) = .ok (.ofInt tULong 8) := by
        rw [evalTermBinOp_add_ulong 1 7 (by decide) (by decide)]; simp [C11.wrapUnsigned]
      simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, hev, ks4, finish]
    apply nsteps_ex_cons (e' := .transfer aB1 (.block 3) [kPush]) (σ' := σ7)
    · have hfn : C11.lookupFunById P0 0 = some P0.funs[0] := rfl
      have hty : C11.lookupDeclType P0.funs[0] 3 = some tSize := rfl
      have hsl : C11.lookupSlot aB1 3 = some (.stack 4) := rfl
      simp only [C11.stepList, C11.stepsTagged, C11.stepResumeStmt, σ6, σ7, finish,
        aB1, Option.bind, hfn, hsl, hty, C11.valAsLoaded?, Val.ofInt, C11.initialDeclaredPtr,
        show P0.tagEnv = te from rfl, show PtrVal.obj (.stack 4) (.single tSize []) 0 = pT from rfl,
        hstT, List.map_cons, List.map_nil, List.mem_singleton]
    exact nsteps_ex_refl
  -- Segment 7: `bb3` (`rb->data[8] = value`) → `ExecExpr.fault .outOfBounds` (in `σ7`)
  have h7 : ∃ n7, Language.NSteps n7 ([ExecExpr.transfer aB1 (.block 3) [kPush]], σ7)
      ([] : List Unit) ([ExecExpr.fault .outOfBounds], σ7) := by
    apply nsteps_ex_cons (e' := .stmt aB1 3 [kPush]) (σ' := σ7)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ7, P0, ringBufBuggyProg,
        Activation.scopePath, C11.commonPrefixLen, C11.lookupFunById]
    let eV := ExecExpr.expr aB1 (.load tUInt32 (.localAddr 2)) []
    let ks3 := [Frame.stmt aB1 (.next 2), kPush]
    apply nsteps_ex_cons
      (e' := .expr aB1 (.store tUInt32 (.arrayShift (.arrayDecay (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "data")) (.load tSize (.localAddr 3))) (.load tUInt32 (.localAddr 2))) ks3)
      (σ' := σ7)
    · simp [C11.stepList, C11.stepsTagged, aB1, σ7, P0, ringBufBuggyProg, C11.lookupFunById,
        tULong_eq, tUInt_eq, tInt_eq, qNone_eq, ks3]
    apply nsteps_ex_cons
      (e' := .unseq
        (.expr aB1 (.arrayShift (.arrayDecay (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "data")) (.load tSize (.localAddr 3))) [])
        eV .empty .empty ks3 .empty .empty (some (aB1, tUInt32)))
      (σ' := σ7)
    · simp [C11.stepList, C11.stepsTagged, eV, ks3]
    have hfault : ∃ nf,
        Language.NSteps nf
          ([ExecExpr.unseq
            (.expr aB1 (.arrayShift (.arrayDecay (.memberShift (.load pRB (.localAddr 1)) "ring_buffer" "data"))
              (.load tSize (.localAddr 3))) [])
            eV .empty .empty ks3 .empty .empty (some (aB1, tUInt32))], σ7)
          ([] : List Unit)
          ([ExecExpr.fault .outOfBounds], σ7) := by
      let eT : ExecExpr := .expr aB1 (.load tSize (.localAddr 3)) []
      let kAS := Frame.expr aB1 .arrayShiftJoin
      have inner_l : ∀ {a1 a2 : ExecExpr} {iha ihb ipa ipb : C11.Footprint} {d : C11.Effect},
          (d, a2, σ7) ∈ C11.stepsTagged a1 σ7 →
          d.exposed.writes = [] → d.pending.writes = [] →
          iha.writes = [] → ihb.writes = [] → ipa.writes = [] → ipb.writes = [] →
          (∀ reason, a2 ≠ .fault reason) →
          ∃ iha' ipa', iha'.writes = [] ∧ ipa'.writes = [] ∧
            (d, ExecExpr.unseq a2 eT iha' ihb [kAS] ipa' ipb none, σ7) ∈
              C11.stepsTagged (ExecExpr.unseq a1 eT iha ihb [kAS] ipa ipb none) σ7 := by
        intro a1 a2 iha ihb ipa ipb d hm hdw hdpw ha hb pa pb hnf
        refine ⟨iha.union (if C11.hasActiveCall a1 || C11.hasActiveCall a2 then C11.Footprint.empty else d.exposed),
                if d.seqTop then C11.Footprint.empty else ipa.union d.pending, ?_, ?_,
                rb_stepsTagged_unseq_l hm rfl hdw ha hb hnf⟩
        · cases C11.hasActiveCall a1 || C11.hasActiveCall a2 <;> simp [C11.Footprint.union, ha, hdw, C11.Footprint.empty]
        · cases d.seqTop <;> simp [C11.Footprint.union, pa, hdpw, C11.Footprint.empty]
      have inner_r : ∀ {b1 b2 : ExecExpr} {iha ihb ipa ipb : C11.Footprint} {d : C11.Effect},
          (d, b2, σ7) ∈ C11.stepsTagged b1 σ7 →
          d.exposed.writes = [] → d.pending.writes = [] →
          iha.writes = [] → ihb.writes = [] → ipa.writes = [] → ipb.writes = [] →
          (∀ reason, b2 ≠ .fault reason) →
          ∃ ihb' ipb', ihb'.writes = [] ∧ ipb'.writes = [] ∧
            (d, ExecExpr.unseq (.val (.ofPtr pD0)) b2 iha ihb' [kAS] ipa ipb' none, σ7) ∈
              C11.stepsTagged (ExecExpr.unseq (.val (.ofPtr pD0)) b1 iha ihb [kAS] ipa ipb none) σ7 := by
        intro b1 b2 iha ihb ipa ipb d hm hdw hdpw ha hb pa pb hnf
        refine ⟨ihb.union (if C11.hasActiveCall b1 || C11.hasActiveCall b2 then C11.Footprint.empty else d.exposed),
                if d.seqTop then C11.Footprint.empty else ipb.union d.pending, ?_, ?_,
                rb_stepsTagged_unseq_r hm rfl hdw ha hb hnf⟩
        · cases C11.hasActiveCall b1 || C11.hasActiveCall b2 <;> simp [C11.Footprint.union, hb, hdw, C11.Footprint.empty]
        · cases d.seqTop <;> simp [C11.Footprint.union, pb, hdpw, C11.Footprint.empty]
      -- Step `arrayShift` into inner `unseq`, evaluate left (`pD0`), evaluate right (`8`), join → `pD8`
      apply nsteps_ex_unseq_l_pure
      · simp [C11.stepsTagged, C11.ExecExpr.unseqInit]; rfl
      · rfl
      · rfl
      · rfl
      · intro _ h; cases h
      have il_step : ∀ {a1 a2 : ExecExpr} {iha ihb ipa ipb hl pl : C11.Footprint} {d : C11.Effect} {ef : ExecExpr},
          (d, a2, σ7) ∈ C11.stepsTagged a1 σ7 →
          d.exposed.writes = [] → d.pending.writes = [] →
          iha.writes = [] → ihb.writes = [] → ipa.writes = [] → ipb.writes = [] →
          hl.writes = [] → pl.writes = [] →
          (∀ reason, a2 ≠ .fault reason) →
          (∀ iha' ipa' hl' pl', iha'.writes = [] → ipa'.writes = [] → hl'.writes = [] → pl'.writes = [] →
            ∃ n, Language.NSteps n
              ([ExecExpr.unseq (.unseq a2 eT iha' ihb [kAS] ipa' ipb none) eV hl' .empty ks3 pl' .empty (some (aB1, tUInt32))], σ7)
              ([] : List Unit) ([ef], σ7)) →
          ∃ n, Language.NSteps n
            ([ExecExpr.unseq (.unseq a1 eT iha ihb [kAS] ipa ipb none) eV hl .empty ks3 pl .empty (some (aB1, tUInt32))], σ7)
            ([] : List Unit) ([ef], σ7) := by
        intro a1 a2 iha ihb ipa ipb hl pl d ef hm hdw hdpw ha hb pa pb hlw hpw hnf hrest
        obtain ⟨iha', ipa', ha', pa', hm'⟩ := inner_l hm hdw hdpw ha hb pa pb hnf
        exact nsteps_ex_unseq_l_ro hm' rfl hdw hdpw hlw rfl hpw (by intro _ h; cases h) (fun hl' pl' hlw' hpw' => hrest iha' ipa' hl' pl' ha' pa' hlw' hpw')
      have ir_step : ∀ {b1 b2 : ExecExpr} {iha ihb ipa ipb hl pl : C11.Footprint} {d : C11.Effect} {ef : ExecExpr},
          (d, b2, σ7) ∈ C11.stepsTagged b1 σ7 →
          d.exposed.writes = [] → d.pending.writes = [] →
          iha.writes = [] → ihb.writes = [] → ipa.writes = [] → ipb.writes = [] →
          hl.writes = [] → pl.writes = [] →
          (∀ reason, b2 ≠ .fault reason) →
          (∀ ihb' ipb' hl' pl', ihb'.writes = [] → ipb'.writes = [] → hl'.writes = [] → pl'.writes = [] →
            ∃ n, Language.NSteps n
              ([ExecExpr.unseq (.unseq (.val (.ofPtr pD0)) b2 iha ihb' [kAS] ipa ipb' none) eV hl' .empty ks3 pl' .empty (some (aB1, tUInt32))], σ7)
              ([] : List Unit) ([ef], σ7)) →
          ∃ n, Language.NSteps n
            ([ExecExpr.unseq (.unseq (.val (.ofPtr pD0)) b1 iha ihb [kAS] ipa ipb none) eV hl .empty ks3 pl .empty (some (aB1, tUInt32))], σ7)
            ([] : List Unit) ([ef], σ7) := by
        intro b1 b2 iha ihb ipa ipb hl pl d ef hm hdw hdpw ha hb pa pb hlw hpw hnf hrest
        obtain ⟨ihb', ipb', hb', pb', hm'⟩ := inner_r hm hdw hdpw ha hb pa pb hnf
        exact nsteps_ex_unseq_l_ro hm' rfl hdw hdpw hlw rfl hpw (by intro _ h; cases h) (fun hl' pl' hlw' hpw' => hrest ihb' ipb' hl' pl' hb' pb' hlw' hpw')
      -- Inner left arm: `rb->data` → `pD0`
      apply il_step
      · simp only [C11.stepsTagged, List.mem_singleton]; exact rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · intro _ h; cases h
      intro ia1 pa1 hl1 pl1 hia1 hpa1 hlw1 hpw1
      apply il_step
      · simp only [C11.stepsTagged, List.mem_singleton]; exact rfl
      · rfl
      · rfl
      · exact hia1
      · rfl
      · exact hpa1
      · rfl
      · exact hlw1
      · exact hpw1
      · intro _ h; cases h
      intro ia2 pa2 hl2 pl2 hia2 hpa2 hlw2 hpw2
      apply il_step
      · simp only [C11.stepsTagged, List.mem_singleton]; exact rfl
      · rfl
      · rfl
      · exact hia2
      · rfl
      · exact hpa2
      · rfl
      · exact hlw2
      · exact hpw2
      · intro _ h; cases h
      intro ia3 pa3 hl3 pl3 hia3 hpa3 hlw3 hpw3
      apply il_step
      · have hfn : C11.lookupFunById P0 0 = some P0.funs[0] := rfl
        have hsl : C11.lookupSlot aB1 1 = some (.stack 2) := rfl
        have hty : C11.lookupDeclType P0.funs[0] 1 = some pRB := rfl
        simp only [C11.stepsTagged, σ7, aB1, Option.bind, hfn, hsl, hty,
          C11.initialDeclaredPtr, show PtrVal.obj (.stack 2) (.single pRB []) 0 = pP from rfl,
          finish, List.mem_singleton]
        exact rfl
      · rfl
      · rfl
      · exact hia3
      · rfl
      · exact hpa3
      · rfl
      · exact hlw3
      · exact hpw3
      · intro _ h; cases h
      intro ia5 pa5 hl5 pl5 hia5 hpa5 hlw5 hpw5
      apply il_step
      · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ7, P0,
          show ringBufBuggyProg.tagEnv = te from rfl, hldP7, finish, List.mem_singleton]
        exact rfl
      · simp [accessReadEffect_exposed_writes]
      · simp [accessReadEffect_pending_writes]
      · exact hia5
      · rfl
      · exact hpa5
      · rfl
      · exact hlw5
      · exact hpw5
      · intro _ h; cases h
      intro ia6 pa6 hl6 pl6 hia6 hpa6 hlw6 hpw6
      apply il_step
      · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ7, P0,
          show ringBufBuggyProg.tagEnv = te from rfl, hmsD m7 hreq7_1, finish, List.mem_singleton]
        exact rfl
      · rfl
      · rfl
      · exact hia6
      · rfl
      · exact hpa6
      · rfl
      · exact hlw6
      · exact hpw6
      · intro _ h; cases h
      intro ia7 pa7 hl7 pl7 hia7 hpa7 hlw7 hpw7
      apply il_step
      · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ7, P0,
          show ringBufBuggyProg.tagEnv = te from rfl, hadD m7 hreq7_1, finish, List.mem_singleton]
        exact rfl
      · rfl
      · rfl
      · exact hia7
      · rfl
      · exact hpa7
      · rfl
      · exact hlw7
      · exact hpw7
      · intro _ h; cases h
      intro ia8 pa8 hl8 pl8 hia8 hpa8 hlw8 hpw8
      -- Inner right arm: `load tSize (localAddr 13)` → `8`
      apply ir_step
      · simp only [eT, C11.stepsTagged, List.mem_singleton]; exact rfl
      · rfl
      · rfl
      · exact hia8
      · rfl
      · exact hpa8
      · rfl
      · exact hlw8
      · exact hpw8
      · intro _ h; cases h
      intro ib1 pb1 hl9 pl9 hib1 hpb1 hlw9 hpw9
      apply ir_step
      · have hfn : C11.lookupFunById P0 0 = some P0.funs[0] := rfl
        have hsl : C11.lookupSlot aB1 3 = some (.stack 4) := rfl
        have hty : C11.lookupDeclType P0.funs[0] 3 = some tSize := rfl
        simp only [C11.stepsTagged, σ7, aB1, Option.bind, hfn, hsl, hty,
          C11.initialDeclaredPtr, show PtrVal.obj (.stack 4) (.single tSize []) 0 = pT from rfl,
          finish, List.mem_singleton]
        exact rfl
      · rfl
      · rfl
      · exact hia8
      · exact hib1
      · exact hpa8
      · exact hpb1
      · exact hlw9
      · exact hpw9
      · intro _ h; cases h
      intro ib2 pb2 hl10 pl10 hib2 hpb2 hlw10 hpw10
      apply ir_step
      · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ7, P0,
          show ringBufBuggyProg.tagEnv = te from rfl, hldT7, finish, List.mem_singleton]
        exact rfl
      · simp [accessReadEffect_exposed_writes]
      · simp [accessReadEffect_pending_writes]
      · exact hia8
      · exact hib2
      · exact hpa8
      · exact hpb2
      · exact hlw10
      · exact hpw10
      · intro _ h; cases h
      intro ib3 pb3 hl11 pl11 _ hpb3 hlw11 hpw11
      -- Inner tuple join → `arrayShiftJoin` → `.val (.ofPtr pD8)`
      apply nsteps_ex_unseq_l_ro (d := { pending := pa8.union pb3 })
      · simp [C11.stepsTagged, Val.ofPtr, finish]; rfl
      · rfl
      · rfl
      · simp [C11.Footprint.union, hpa8, hpb3]
      · exact hlw11
      · rfl
      · exact hpw11
      · intro _ h; cases h
      intro hl12 pl12 hlw12 hpw12
      apply nsteps_ex_unseq_l_pure
      · simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr,
          kAS, σ7, P0, show ringBufBuggyProg.tagEnv = te from rfl, hasD8, finish]; rfl
      · rfl
      · exact hlw12
      · rfl
      · intro _ h; cases h
      -- Outer right arm: `load tUInt32 (localAddr 2)` → `9`
      apply nsteps_ex_unseq_r_pure
      · simp [eV, C11.stepsTagged]; rfl
      · rfl
      · exact hlw12
      · rfl
      · intro _ h; cases h
      apply nsteps_ex_unseq_r_pure
      · have hfn : C11.lookupFunById P0 0 = some P0.funs[0] := rfl
        have hsl : C11.lookupSlot aB1 2 = some (.stack 3) := rfl
        have hty : C11.lookupDeclType P0.funs[0] 2 = some tUInt32 := rfl
        simp only [C11.stepsTagged, σ7, aB1, Option.bind, hfn, hsl, hty,
          C11.initialDeclaredPtr, show PtrVal.obj (.stack 3) (.single tUInt32 []) 0 = pV from rfl,
          finish, List.mem_singleton]
        exact rfl
      · rfl
      · exact hlw12
      · rfl
      · intro _ h; cases h
      apply nsteps_ex_unseq_r_ro
      · simp only [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, σ7, P0,
          show ringBufBuggyProg.tagEnv = te from rfl, hldV7, finish, List.mem_singleton]
        exact rfl
      · rfl
      · simp [accessReadEffect_exposed_writes]
      · simp [accessReadEffect_pending_writes]
      · exact hlw12
      · rfl
      · rfl
      · intro _ h; cases h
      intro hr3 pr3 _ hprw3
      -- Final step: `storeObj ... pD8 ... = .error .outOfBounds` → `ExecExpr.fault .outOfBounds`!
      apply nsteps_ex_cons (e' := .fault .outOfBounds) (σ' := σ7)
      · have hpw : (pl12.union pr3).writes = [] := by simp [C11.Footprint.union, hpw12, hprw3]
        simp [C11.stepList, C11.stepsTagged, C11.valAsPtr?, C11.valAsLoaded?,
          C11.Footprint.conflicts, hpw, σ7, P0, show ringBufBuggyProg.tagEnv = te from rfl, hstOOB]
      exact nsteps_ex_refl
    exact hfault
  have hall := nsteps_ex_trans (nsteps_ex_trans (nsteps_ex_trans h4 h5) h6) h7
  obtain ⟨n, hn⟩ := hall
  exact not_adequate_of_nsteps_fault hn

#print axioms Examples.RingBuffer.rb_fifo_order
#print axioms Examples.RingBuffer.rb_init_adequate
#print axioms Examples.RingBuffer.rb_size_adequate
#print axioms Examples.RingBuffer.rb_push_adequate
#print axioms Examples.RingBuffer.rb_pop_adequate
#print axioms Examples.RingBuffer.rb_push_buggy_not_adequate

end Examples.RingBuffer





