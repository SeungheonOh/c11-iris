module

public import Examples.Common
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
  Place StoreOK Writable
  Slot SlotLife Var VarRaw var_open_writable var_share_half
  wp_bindParams_cons_var wp_enterScope_cons_raw wp_resume_initDecl_var
  wp_transfer_pop_var wp_transfer_pop_raw wp_transfer_ret_var
  ArraySliceFrom ArraySliceFrom_acc ArraySliceFrom_snoc ArrayRawFrom ArrayRawFrom_head ArrayInitLoop
  ROEval roEval_load_var_ptr roEval_load_var_int roEval_load_local_pt_ptr roEval_load_local_pt_int
  roEval_load_int roEval_convInt wpΔ_ptrCmp_ro roEval_ptrCmp
  wp_store_ro_eval wp_store_writable writable_to_pt writable_to_wpt
  wp_header_ks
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
open Examples.Common (qNone encodeObj_int_ok represents_int_ok rep_int_bytes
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

/-- Ownership of `n` consecutive `uint32_t` slots in `rb->data[start..start+n)`. -/
abbrev RBDataSlicesFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) (start n : Nat) : IProp GF :=
  ArraySliceFrom (GF := GF) aid am Eeff baseOff 4 q (encodeInt tUInt) arr start n

def RBDataSlices (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) : IProp GF :=
  RBDataSlicesFrom aid am Eeff baseOff q arr 0 8

/-- Ownership of `n` writable `uint32_t` slots starting at `start`. -/
abbrev RBDataRawFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (start n : Nat) : IProp GF :=
  ArrayRawFrom (GF := GF) aid am Eeff root (basePath ++ [.field 0]) tUInt32 start n

def RBDataRaw (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) : IProp GF :=
  RBDataRawFrom aid am Eeff root basePath 0 8

/-- Prefix-initialized array during `rb_init`: slots `[0, k)` hold `0`, slots `[k, 8)` are raw. -/
abbrev RBDataInitLoop (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) (k : Nat) : IProp GF :=
  ArrayInitLoop (GF := GF) aid am Eeff root (basePath ++ [.field 0]) tUInt32 baseOff 4 8
    (encodeInt tUInt) (fun _ => 0) k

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

-- Extract and restore slot `k` of `RBDataSlicesFrom` (delegates to `ArraySliceFrom_acc`).
theorem RBDataSlicesFrom_acc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int)
    (start n k : Nat) (h1 : start ≤ k) (h2 : k < start + n) :
    RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr start n ⊢
      Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt (arr k)) ∗
      (∀ v' : Int,
        Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt v') -∗
        RBDataSlicesFrom aid am Eeff baseOff q (fun j => if j = k then v' else arr j) start n) :=
  ArraySliceFrom_acc aid am Eeff baseOff 4 q (encodeInt tUInt) arr start n k h1 h2

theorem RBDataSlices_acc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) (k : Nat) (hk : k < 8) :
    RBDataSlices (GF := GF) aid am Eeff baseOff q arr ⊢
      Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt (arr k)) ∗
      (∀ v' : Int,
        Slice aid (baseOff + k * 4) q am Eeff (encodeInt tUInt v') -∗
        RBDataSlices aid am Eeff baseOff q (fun j => if j = k then v' else arr j)) :=
  RBDataSlicesFrom_acc aid am Eeff baseOff q arr 0 8 k (by omega) (by omega)

theorem RBDataSlicesFrom_append_one (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff : Nat) (q : Qp) (arr : Nat → Int) (start n : Nat) :
    RBDataSlicesFrom (GF := GF) aid am Eeff baseOff q arr start n -∗
    Slice aid (baseOff + (start + n) * 4) q am Eeff (encodeInt tUInt (arr (start + n))) -∗
    RBDataSlicesFrom aid am Eeff baseOff q arr start (n + 1) :=
  ArraySliceFrom_snoc aid am Eeff baseOff 4 q (encodeInt tUInt) arr start n

-- =========================================================================
-- Section 3: Unsigned Integer & `WPΔ` Helpers
-- =========================================================================

theorem encodeObj_uint_ok (te : C11.TagEnv) (n : Int) (hr : inRange tUInt n = true) :
    C11.encodeObj te tUInt32 (.specified (.int tUInt n)) = some (encodeInt tUInt n) :=
  C11.IrisLogic.encodeObj_int_ok te tUInt n hr

theorem represents_uint_ok (te : C11.TagEnv) (n : Int) (hr : inRange tUInt n = true) :
    C11.Represents te tUInt32 (encodeInt tUInt n) (.specified (.int tUInt n)) :=
  C11.IrisLogic.represents_int_ok te tUInt n hr

theorem encodeObj_ulong_ok (te : C11.TagEnv) (n : Int) (hr : inRange tULong n = true) :
    C11.encodeObj te tSize (.specified (.int tULong n)) = some (encodeInt tULong n) :=
  C11.IrisLogic.encodeObj_int_ok te tULong n hr

theorem represents_ulong_ok (te : C11.TagEnv) (n : Int) (hr : inRange tULong n = true) :
    C11.Represents te tSize (encodeInt tULong n) (.specified (.int tULong n)) :=
  C11.IrisLogic.represents_int_ok te tULong n hr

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
    c11_val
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
    c11_val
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
    c11_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR' Hs'

private theorem wpΔ_convInt_val_ro (a : Activation) (dst src : IntType) (n : Int) (R : IProp GF)
    {E : CoPset} (hnb : dst.rank ≠ .bool) :
    R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.convInt dst (.val (.loaded (.specified (.int src n))))) [])
      (fun v => iprop(⌜v = .ofInt dst (C11.convInt dst n)⌝ ∗ R)) := by
  iintro HR
  iapply C11.IrisLogic.wpΔ_convInt_ro a dst src n (.val (.loaded (.specified (.int src n)))) R hnb $$ HR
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
      (simp only [C11.pathIsConst, C11.accessPathOf, rbTagEnv, tRB, ringBufProg, List.nil_append]; rfl)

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

-- Small helper to get `RBDataRaw` slot `k` (and convert `RBDataRawFrom` head/tail).
theorem RBDataInitLoop_zero (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) :
    RBDataRaw (GF := GF) aid am Eeff root basePath ⊢
      RBDataInitLoop aid am Eeff root basePath baseOff 0 := by
  unfold RBDataInitLoop ArrayInitLoop RBDataRaw
  iintro Hr
  isplitr
  · dsimp only [ArraySliceFrom]; itrivial
  · iexact Hr

theorem RBDataInitLoop_done (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (baseOff : Nat) :
    RBDataInitLoop (GF := GF) aid am Eeff root basePath baseOff 8 ⊢
      RBDataSlices aid am Eeff baseOff 1 (fun _ => 0) := by
  unfold RBDataInitLoop ArrayInitLoop RBDataSlices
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
  simpa only [RBDataRawFrom, rbDataElemPtr, Nat.sub_sub] using
    ArrayRawFrom_head (GF := GF) aid am Eeff root (basePath ++ [.field 0]) tUInt32 k (8 - k) (by omega)

-- -------------------------------------------------------------------------
-- `StoreOK` & `arrayDecay`/`arrayShift` helpers for `c11_store` / `c11_eval`
-- -------------------------------------------------------------------------

private theorem rb_storeOK_head (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff tRB [] 0) :
    StoreOK G.prog.tagEnv G.cfg.strictAliasing ⟨rbHeadPtr aid tRB [], am, Eeff⟩ tSize :=
  ⟨fun a' d i heq => by
      have ha : a' = aid := by simp [rbHeadPtr] at heq; exact heq.1.symm
      subst ha; exact (rb_notConst_field w am Eeff tRB [] 0 hov hte).1 a' d i heq,
   rb_effWrite_head w aid am Eeff tRB [] 0 hte hov⟩

private theorem rb_storeOK_count (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff tRB [] 0) :
    StoreOK G.prog.tagEnv G.cfg.strictAliasing ⟨rbCountPtr aid tRB [], am, Eeff⟩ tSize :=
  ⟨fun a' d i heq => by
      have ha : a' = aid := by simp [rbCountPtr] at heq; exact heq.1.symm
      subst ha; exact (rb_notConst_field w am Eeff tRB [] 0 hov hte).2.1 a' d i heq,
   rb_effWrite_count w aid am Eeff tRB [] 0 hte hov⟩

private theorem rb_storeOK_data (w : Bool) (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (k : Nat) (hk : k < 8)
    (hte : G.prog.tagEnv = rbTagEnv) (hov : RBOriginValid w am Eeff tRB [] 0) :
    StoreOK G.prog.tagEnv G.cfg.strictAliasing ⟨rbDataElemPtr aid tRB [] k, am, Eeff⟩ tUInt32 :=
  ⟨fun a' d i heq => by
      have ha : a' = aid := by simp [rbDataElemPtr] at heq; exact heq.1.symm
      subst ha; exact (rb_notConst_field w am Eeff tRB [] 0 hov hte).2.2 k a' d i heq,
   rb_effWrite_data w aid am Eeff tRB [] 0 k hk hte hov⟩

private theorem rb_tmod_8 (n : Nat) : Int.tmod (Int.ofNat n) 8 = Int.ofNat (n % 8) := by
  change (n : Int).tmod (8 : Nat) = ((n % 8 : Nat) : Int)
  rw [Int.tmod_eq_emod_of_nonneg (Int.natCast_nonneg n)]
  exact (Int.natCast_emod n 8).symm

-- -------------------------------------------------------------------------
-- Modular Spec 1: `rb_size`
-- -------------------------------------------------------------------------

/-- Unified `rb_size` spec for both read-only (`writable = false`) and exclusive
    writable (`writable = true`) ring-buffer ownership. -/
private theorem rb_size_rep_spec (hprog : G.prog = ringBufProg)
    (writable : Bool) (p : PtrVal) (q : Qp) (elems : List Int) (ks : List Frame)
    {Φ : Val → IProp GF} :
    RingBufRep (GF := GF) writable p q elems -∗
    (⌜elems.length ≤ RB_CAPACITY⌝ -∗
      RingBufRep writable p q elems -∗
      WP (finish (.ofInt tULong (Int.ofNat elems.length)) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.bindParams 3 [(8, pRB, .ofPtr p)] [] ringBufProg_fn_rb_size.entry ks
        ringBufProg_fn_rb_size.constParams)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  have htag : G.prog.tagEnv = rbTagEnv := by rw [hprog]; rfl
  iintro Hrb Hcont
  unfold RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, Hhead, Hcount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  subst hroot hbp hbo hp
  c11_enter_fn [HvarP]
  rename_i aid_8
  have hclRange : inRange tULong (Int.ofNat elems.length) = true :=
    inRange_ulong_of_lt elems.length (by
      have hcap : RB_CAPACITY = 8 := rfl
      have hbig : 8 < 2 ^ 64 := by decide
      omega)
  have _hvtaC := rb_vta_count writable aid am Eeff tRB [] 0 htag hov
  have _hmsC := (rb_shifts_ok aid am htag).2.1
  simp only [qNone_eq]
  c11_eval
  c11_return
  dsimp only [finish]
  iapply Hcont
  · ipureintro; exact hlen
  · iexists aid, am, Eeff, tRB, [], 0, arr, head
    isplitr [Hdata Hhead Hcount]
    · ipureintro; exact ⟨rfl, hov, hhead, hlen, harr, hfifo⟩
    · iframe Hdata Hhead Hcount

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
      @ Stuckness.NotStuck; ⊤ {{ Φ }} :=
  rb_size_rep_spec hprog false p q elems ks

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
  have hszL : sizeof G.prog.tagEnv tSize = 8 := by rw [htag]; decide
  have hszU : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have h0L : inRange tULong 0 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h0U : inRange tUInt 0 = true := by decide
  iintro Hraw Hcont
  unfold RBRaw
  icases Hraw with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %lvHead, %lvCount,
    %⟨hp, hov⟩, HdataRaw, HheadRaw, HcountRaw⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have _hmsH := hsh.1
  have _hmsC := hsh.2.1
  have _hmsD := hsh.2.2.1
  have _hokH := rb_storeOK_head true aid am Eeff htag hov
  have _hokC := rb_storeOK_count true aid am Eeff htag hov
  -- Bind parameter `rb` (did 1) as bundled `Var`
  c11_enter_fn [HvarP]
  rename_i aid_1
  let slP : Slot := ⟨1, aid_1, pRB, false⟩
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(1, aid_1)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
  have hloadP1 : ⊢ ROEval (GF := GF) ⊤ a1 (.load pRB (.localAddr 1))
      (.ofPtr (.obj aid (.single tRB []) 0))
      (Var slP (.specified (.ptr (.obj aid (.single tRB []) 0)))) :=
    roEval_load_var_ptr a1 slP qNone tRB (.obj aid (.single tRB []) 0)
      ringBufProg_fn_rb_init rfl hfn1 rfl rfl
  -- Block 6: rb->head = (ulong)(0)
  simp only [qNone_eq]
  c11_store HheadRaw
  c11_cfg
  -- Block 5: rb->count = (ulong)(0)
  simp only [qNone_eq]
  c11_store HcountRaw
  c11_cfg
  -- Enter for-loop scope 3 (decl 2 : size_t) as bundled `VarRaw` -> Block 2: init i = (ulong)(0)
  c11_alloc_locals [HrawI]
  rename_i aid_2
  let slI : Slot := ⟨2, aid_2, tSize, false⟩
  let a3 : Activation := ⟨some 0, [⟨3, [(2, aid_2)]⟩, ⟨1, []⟩], [(1, aid_1)]⟩
  let a2 : Activation := ⟨some 0, [⟨2, []⟩, ⟨3, [(2, aid_2)]⟩, ⟨1, []⟩], [(1, aid_1)]⟩
  have hfn3 : a3.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
  have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_init := by rw [hprog]; rfl
  have hloadP2 : ⊢ ROEval (GF := GF) ⊤ a2 (.load pRB (.localAddr 1))
      (.ofPtr (.obj aid (.single tRB []) 0))
      (Var slP (.specified (.ptr (.obj aid (.single tRB []) 0)))) :=
    roEval_load_var_ptr a2 slP qNone tRB (.obj aid (.single tRB []) 0)
      ringBufProg_fn_rb_init rfl hfn2 rfl rfl
  c11_cfg
  c11_eval
  c11_init as HvarI0
  iapply rb_unpack_int aid am Eeff (rbHeadPtr aid tRB []) tULong 32 0
    (rb_loc_unique_head aid am Eeff htag) $$ HheadRaw
  iintro HsHead
  iapply rb_unpack_int aid am Eeff (rbCountPtr aid tRB []) tULong 40 0
    (rb_loc_unique_count aid am Eeff htag) $$ HcountRaw
  iintro HsCount
  ihave Hinit0 : RBDataInitLoop aid am Eeff tRB [] 0 0 $$ [HdataRaw]
  · iapply RBDataInitLoop_zero; iexact HdataRaw
  let Qpost : IProp GF := iprop(WritableRingBuf (PtrVal.obj aid (.single tRB []) 0) [] -∗
    WP (finish .unit ks) @ Stuckness.NotStuck; ⊤ {{ Φ }})
  -- Loop invariant over bb1: `for (size_t i = 0; i < 8; i++) { rb->data[i] = 0; }`
  let I : IProp GF := iprop(
    ∃ k : Nat, ⌜k ≤ 8⌝ ∗
      RBDataInitLoop aid am Eeff tRB [] 0 k ∗
      Slice aid 32 1 am Eeff (encodeInt tULong 0) ∗
      Slice aid 40 1 am Eeff (encodeInt tULong 0) ∗
      Var slI (.specified (.int tULong (Int.ofNat k))) ∗
      Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
      Qpost)
  iapply wp_transfer_block a3 1 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
  iintro !>
  iapply (wp_header_ks ks 1 a3 I ?_)
  · iintro IH ⟨%k, %hk8, Hloop, HsH, HsC, HvarIk, HvarP, Hcont⟩
    have hkL : inRange tULong (Int.ofNat k) = true := inRange_ulong_of_lt k (by
      have hbig : 8 < 2 ^ 64 := by decide
      omega)
    have hloadI2 : ⊢ ROEval (GF := GF) ⊤ a2 (.load tSize (.localAddr 2))
        (.ofInt tULong (Int.ofNat k))
        (Var slI (.specified (.int tULong (Int.ofNat k)))) :=
      roEval_load_var_int a2 slI tULong (Int.ofNat k)
        ringBufProg_fn_rb_init rfl hfn2 rfl rfl
    iapply wp_stmt_branch a3 1 4 0 _ ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
    iintro !>
    simp only [tULong_eq, tInt_eq]
    c11_eval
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
      simp only [tULong_eq, tUInt_eq, qNone_eq]
      unfold RBDataInitLoop ArrayInitLoop
      icases Hloop with ⟨Hdone, Hrem⟩
      icases RBDataRawFrom_pop aid am Eeff tRB [] k hlt $$ Hrem with ⟨⟨%lvk, HwptK⟩, Hrem'⟩
      have _hokDk := rb_storeOK_data true aid am Eeff k hlt htag hov
      have hszU' : (encodeInt tUInt 0).length = sizeof G.prog.tagEnv tUInt32 := by rw [encodeInt_length, hszU]; rfl
      have hrep0U := represents_uint_ok G.prog.tagEnv 0 h0U
      have henc0U := encodeObj_uint_ok G.prog.tagEnv 0 h0U
      have _hdec_k := hsh.2.2.2.1
      have _hsh_k := hsh.2.2.2.2 k hlt
      iapply wp_store_ro_sep a2 am Eeff (rbDataElemPtr aid tRB [] k) tUInt32 lvk
        (.specified (.int tUInt 0)) (encodeInt tUInt 0) _ _ (Frame.stmt a2 (.next 3) :: ks)
        iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
         Slice aid 32 1 am Eeff (encodeInt tULong 0) ∗
         Var slI (.specified (.int tULong (Int.ofNat k))))
        iprop(emp)
        _hokDk.path henc0U hszU' hrep0U _hokDk.stable
        $$ [HvarP HsH HvarIk] [] HwptK
      · iframe HvarP HsH HvarIk
      · itrivial
      · iintro ⟨Hp, Hh, Hi⟩
        have hsm := Slice_split_merge (GF := GF) aid 32 am Eeff (encodeInt tULong 0) (Qp.half 1) (Qp.half 1)
        have hmp := hsm.mp; rw [Qp.half_add_half 1] at hmp
        have hmpr := hsm.mpr; rw [Qp.half_add_half 1] at hmpr
        icases hmp $$ Hh with ⟨Hh1, Hh2⟩
        iapply wpΔ_arrayShift_ro_sep a2 _ _ (rbDataElemPtr aid tRB [] 0) (rbDataElemPtr aid tRB [] k)
          tULong (Int.ofNat k) aid 32 (Qp.half 1) am Eeff (encodeInt tULong 0)
          iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
                Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong 0))
          (Var slI (.specified (.int tULong (Int.ofNat k))))
          (by rw [encodeInt_length]; decide) _hsh_k
          $$ [Hp Hh1] Hi Hh2
        · iframe Hp Hh1
        · iintro ⟨Hp', Hh1'⟩
          have hsm1 := Slice_split_merge (GF := GF) aid 32 am Eeff (encodeInt tULong 0)
            (Qp.half (Qp.half 1)) (Qp.half (Qp.half 1))
          have hmp1 := hsm1.mp; rw [Qp.half_add_half (Qp.half 1)] at hmp1
          have hmpr1 := hsm1.mpr; rw [Qp.half_add_half (Qp.half 1)] at hmpr1
          icases hmp1 $$ Hh1' with ⟨Hh1a, Hh1b⟩
          iapply wpΔ_arrayDecay_ro_sep a2 _ (rbDataFieldPtr aid tRB []) (rbDataElemPtr aid tRB [] 0)
            aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong 0)
            iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
                  Slice aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong 0))
            (by rw [encodeInt_length]; decide) _hdec_k
            $$ [Hp' Hh1a] Hh1b
          · iframe Hp' Hh1a
          · iintro ⟨Hp'', Hh1a'⟩
            iapply wpΔ_memberShift_ro_sep a2 _ "ring_buffer" "data"
              (.obj aid (.single tRB []) 0) (rbDataFieldPtr aid tRB [])
              aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong 0) _
              (by rw [encodeInt_length]; decide) _hmsD $$ Hp'' Hh1a'
            · iapply hloadP2
            · iintro Hp''' Hh1a''; isplitr; · ipureintro; rfl
              iframe Hp''' Hh1a''
          · iintro ⟨Hp'', Hh1a'⟩ Hh1b'
            isplitr; · ipureintro; rfl
            ihave Hh1'' : Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong 0) $$ [Hh1a' Hh1b']
            · iapply hmpr1; iframe Hh1a' Hh1b'
            iframe Hp'' Hh1''
        · iapply hloadI2
        · iintro ⟨Hp', Hh1'⟩ Hi' Hh2'
          isplitr; · ipureintro; rfl
          ihave Hh' : Slice aid 32 1 am Eeff (encodeInt tULong 0) $$ [Hh1' Hh2']
          · iapply hmpr; iframe Hh1' Hh2'
          iframe Hp' Hh' Hi'
      · iintro _
        rw [show ({ signedness := .signed, rank := .int } : IntType) = tInt from rfl]
        rw [show Val.loaded (.specified (.int tUInt 0)) = .ofInt tUInt (C11.convInt tUInt 0) from rfl]
        c11_pures; isplitr; (ipureintro; rfl); itrivial
      · iintro ⟨HvarP, HsH, HvarIk⟩ _ HwptK0
        dsimp only [finish]
        c11_cfg
        -- Exit scope 2 -> Block 3 (in scope 3): i = i + (ulong) 1
        iapply wp_transfer_pop_empty a2 2 [⟨3, [(2, slI.aid)]⟩, ⟨1, []⟩] (.block 3) ks
          ringBufProg_fn_rb_init [1, 3] hfn2 rfl rfl (by simp [a2, C11.Activation.scopePath, C11.commonPrefixLen])
        iintro !>
        c11_cfg
        have hbig : 8 < 2 ^ 64 := by decide
        have hk1L : inRange tULong (Int.ofNat (k + 1)) = true := inRange_ulong_of_lt (k + 1) (by omega)
        have hwrap : wrapUnsigned 64 (Int.ofNat k + 1) = Int.ofNat (k + 1) := by
          have : Int.ofNat k + (1 : Int) = Int.ofNat (k + 1) := rfl
          rw [this]; exact wrapUnsigned_64_of_nat (k + 1) (by omega)
        have hevalInc : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat k)) (.ofInt tULong 1) =
            .ok (.ofInt tULong (Int.ofNat (k + 1))) := by
          rw [evalTermBinOp_add_ulong _ _ hkL h1L, hwrap]
        c11_store HvarIk
        rw [show Int.ofNat k + (1 : Int) = Int.ofNat (k + 1) from rfl] at *
        iapply wp_resume_stmt_next
        iintro !>
        iapply wp_transfer_block a3 1 ks ringBufProg_fn_rb_init ringBufProg_fn_rb_init.blocks[1] hfn3 rfl rfl
        iapply rb_unpack_int aid am Eeff (rbDataElemPtr aid tRB [] k) tUInt (k * 4) 0
          (rb_loc_unique_data aid am Eeff k htag) $$ HwptK0
        iintro HsK0
        ihave Hdone' : RBDataSlicesFrom aid am Eeff 0 1 (fun _ => 0) 0 (k + 1) $$ [Hdone HsK0]
        · iapply RBDataSlicesFrom_append_one aid am Eeff 0 1 (fun _ => 0) 0 k $$ Hdone
          rw [show 0 + (0 + k) * 4 = k * 4 by omega]
          iexact HsK0
        iapply IH
        iintro !>
        iexists (k + 1)
        isplitr
        · ipureintro; omega
        · unfold RBDataInitLoop ArrayInitLoop
          iframe Hdone' Hrem' HsH HsC HvarIk HvarP Hcont
    · have hge : k = 8 := by omega
      subst hge
      have hcond : (if Int.ofNat 8 < 8 then (1 : Int) else 0) = 0 := by decide
      rw [hcond]
      iapply wp_resume_branch_false a3 4 0 _ ks (fun _ => by
        simp [C11.valAsTruthy, Val.ofInt])
      iintro !>
      -- Exit scope 3 (kill `i`), exit scope 1 -> bb0 -> return unit
      dsimp only [a3]
      c11_pop_scope
      c11_cfg
      c11_return
      dsimp only [Qpost, finish]
      iapply Hcont
      unfold WritableRingBuf RingBufRep
      iexists aid, am, Eeff, tRB, [], 0, (fun _ => 0), 0
      isplitr [Hloop HsH HsC]
      · ipureintro
        refine ⟨rfl, hov, by decide, by decide, fun _ _ => rfl, ?_⟩
        intro k hk; cases hk
      · icases RBDataInitLoop_done aid am Eeff tRB [] 0 $$ Hloop with Hdata0
        iframe Hdata0 HsH HsC
  · iexists 0; isplitr; · ipureintro; omega
    · dsimp only [Qpost]; iframe Hinit0 HsHead HsCount HvarI0 HvarP
      iintro Hrb; dsimp only [finish]; iapply Hcont $$ Hrb

-- -------------------------------------------------------------------------
-- Helpers for `rb_push` and `rb_pop`
-- -------------------------------------------------------------------------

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
  have hszU : sizeof G.prog.tagEnv tUInt32 = 4 := by rw [htag]; decide
  have hcap : RB_CAPACITY = 8 := rfl
  have hbig : 8 < 2 ^ 64 := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  iintro Hrb Hcont
  unfold WritableRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsHead, HsCount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have _hmsH := hsh.1
  have _hmsC := hsh.2.1
  have _hmsD := hsh.2.2.1
  have _hvtaH := rb_vta_head true aid am Eeff tRB [] 0 htag hov
  have _hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
  have _hokH := rb_storeOK_head true aid am Eeff htag hov
  have _hokC := rb_storeOK_count true aid am Eeff htag hov
  have hhr : inRange tULong (Int.ofNat head) = true := inRange_ulong_of_lt head (by omega)
  have hcr : inRange tULong (Int.ofNat elems.length) = true := inRange_ulong_of_lt elems.length (by omega)
  -- Bind params `rb` (3) and `value` (4) as bundled `Var`s
  c11_enter_fn [HvarP, HvarV] [HrawT]
  rename_i aid_3 aid_4 aid_5
  let slP : Slot := ⟨3, aid_3, pRB, false⟩
  let slV : Slot := ⟨4, aid_4, tUInt32, false⟩
  let slT : Slot := ⟨5, aid_5, tSize, false⟩
  let a1 : Activation := ⟨some 1, [⟨3, [(5, aid_5)]⟩], [(4, aid_4), (3, aid_3)]⟩
  let a2 : Activation := ⟨some 1, [⟨4, []⟩, ⟨3, [(5, aid_5)]⟩], [(4, aid_4), (3, aid_3)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_push := by rw [hprog]; rfl
  have hloadP1 : ⊢ ROEval (GF := GF) ⊤ a1 (.load pRB (.localAddr 3))
      (.ofPtr (.obj aid (.single tRB []) 0))
      (Var slP (.specified (.ptr (.obj aid (.single tRB []) 0)))) :=
    roEval_load_var_ptr a1 slP qNone tRB (.obj aid (.single tRB []) 0)
      ringBufProg_fn_rb_push rfl hfn1 rfl rfl
  -- Block 6: branch (rb->count == (ulong) 8) 5 4
  simp only [qNone_eq]
  c11_eval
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
    c11_cfg
    iapply wp_term_val
    iintro !>
    dsimp only [finish, a2]
    c11_return
    dsimp only [a1]
    c11_return
    dsimp only [finish]
    rw [ite_eq_left hfull]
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
    have _htail_range : inRange tULong (Int.ofNat tail) = true :=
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
    simp only [qNone_eq]
    have htail_eq : (Int.ofNat head + Int.ofNat elems.length) % 8 = Int.ofNat tail := by
      dsimp only [tail]
      change ((head : Int) + (elems.length : Int)) % (8 : Nat) = (((head + elems.length) % 8 : Nat) : Int)
      omega
    c11_eval
    c11_init as HvarT
    rw [htail_eq] at *
    have hloadT1 : ⊢ ROEval (GF := GF) ⊤ a1 (.load tSize (.localAddr 5))
        (.ofInt tULong (Int.ofNat tail))
        (Var slT (.specified (.int tULong (Int.ofNat tail)))) :=
      roEval_load_var_int a1 slT tULong (Int.ofNat tail)
        ringBufProg_fn_rb_push rfl hfn1 rfl rfl
    -- Block 3: rb->data[tail] = value
    c11_cfg; simp only [qNone_eq]
    unfold RBDataSlices RBDataSlicesFrom at *
    c11_array_acc Hdata at tail as [HslotTail HdataRest]
    have _hvtaTail := rb_vta_data true aid am Eeff tRB [] 0 tail htail_lt htag hov
    have _hokTail := rb_storeOK_data true aid am Eeff tail htail_lt htag hov
    have _hdec := hsh.2.2.2.1
    have _hshT := hsh.2.2.2.2 tail htail_lt
    ihave HwptTail : WritablePointsTo am Eeff (rbDataElemPtr aid tRB [] tail) tUInt32 1
        (.specified (.int tUInt (arr tail))) $$ [HslotTail]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hro
      · iapply slice_uint_to_wpt aid am Eeff (tail * 4) (rbDataElemPtr aid tRB [] tail) 1 (arr tail) _hvtaTail (harr tail htail_lt)
        rw [Nat.zero_add]; iexact HslotTail
    iapply wp_store_ro_sep a1 am Eeff (rbDataElemPtr aid tRB [] tail) tUInt32
      (.specified (.int tUInt (arr tail))) (.specified (.int tUInt val)) (encodeInt tUInt val)
      _ _ (Frame.stmt a1 (.next 2) :: ks)
      iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
            Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) ∗
            Var slT (.specified (.int tULong (Int.ofNat tail))))
      iprop(Var slV (.specified (.int tUInt val)))
      _hokTail.path (encodeObj_uint_ok G.prog.tagEnv val hval)
      (by rw [encodeInt_length, hszU]; rfl) (represents_uint_ok G.prog.tagEnv val hval) _hokTail.stable
      $$ [HvarP HsHead HvarT] HvarV HwptTail
    · iframe HvarP HsHead HvarT
    · iintro ⟨Hp, Hh, Ht⟩
      have hsm := Slice_split_merge (GF := GF) aid 32 am Eeff (encodeInt tULong (Int.ofNat head)) (Qp.half 1) (Qp.half 1)
      have hmp := hsm.mp; rw [Qp.half_add_half 1] at hmp
      have hmpr := hsm.mpr; rw [Qp.half_add_half 1] at hmpr
      icases hmp $$ Hh with ⟨Hh1, Hh2⟩
      iapply wpΔ_arrayShift_ro_sep a1 _ _ (rbDataElemPtr aid tRB [] 0) (rbDataElemPtr aid tRB [] tail)
        tULong (Int.ofNat tail) aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head))
        iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
              Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)))
        (Var slT (.specified (.int tULong (Int.ofNat tail))))
        (by rw [encodeInt_length]; decide) _hshT
        $$ [Hp Hh1] Ht Hh2
      · iframe Hp Hh1
      · iintro ⟨Hp', Hh1'⟩
        have hsm1 := Slice_split_merge (GF := GF) aid 32 am Eeff (encodeInt tULong (Int.ofNat head))
          (Qp.half (Qp.half 1)) (Qp.half (Qp.half 1))
        have hmp1 := hsm1.mp; rw [Qp.half_add_half (Qp.half 1)] at hmp1
        have hmpr1 := hsm1.mpr; rw [Qp.half_add_half (Qp.half 1)] at hmpr1
        icases hmp1 $$ Hh1' with ⟨Hh1a, Hh1b⟩
        iapply wpΔ_arrayDecay_ro_sep a1 _ (rbDataFieldPtr aid tRB []) (rbDataElemPtr aid tRB [] 0)
          aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong (Int.ofNat head))
          iprop(Var slP (.specified (.ptr (.obj aid (.single tRB []) 0))) ∗
                Slice aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong (Int.ofNat head)))
          (by rw [encodeInt_length]; decide) _hdec
          $$ [Hp' Hh1a] Hh1b
        · iframe Hp' Hh1a
        · iintro ⟨Hp'', Hh1a'⟩
          iapply wpΔ_memberShift_ro_sep a1 _ "ring_buffer" "data"
            (.obj aid (.single tRB []) 0) (rbDataFieldPtr aid tRB [])
            aid 32 (Qp.half (Qp.half 1)) am Eeff (encodeInt tULong (Int.ofNat head)) _
            (by rw [encodeInt_length]; decide) _hmsD $$ Hp'' Hh1a'
          · iapply hloadP1
          · iintro Hp''' Hh1a''; isplitr; · ipureintro; rfl
            iframe Hp''' Hh1a''
        · iintro ⟨Hp'', Hh1a'⟩ Hh1b'
          isplitr; · ipureintro; rfl
          ihave Hh1'' : Slice aid 32 (Qp.half 1) am Eeff (encodeInt tULong (Int.ofNat head)) $$ [Hh1a' Hh1b']
          · iapply hmpr1; iframe Hh1a' Hh1b'
          iframe Hp'' Hh1''
      · iapply hloadT1
      · iintro ⟨Hp', Hh1'⟩ Ht' Hh2'
        isplitr; · ipureintro; rfl
        ihave Hh' : Slice aid 32 1 am Eeff (encodeInt tULong (Int.ofNat head)) $$ [Hh1' Hh2']
        · iapply hmpr; iframe Hh1' Hh2'
        iframe Hp' Hh' Ht'
    · iintro Hv
      iapply wpΔ_wand $$ [Hv] []
      · iapply roEval_load_var_int a1 slV tUInt val ringBufProg_fn_rb_push rfl hfn1 rfl rfl $$ Hv
      · iintro %v ⟨%hv, Hv'⟩; subst hv
        isplitr; · ipureintro; rfl
        · iexact Hv'
    · iintro ⟨HvarP, HsHead, HvarT⟩ HvarV HwptTailNew
      dsimp only [finish]
      c11_cfg
      iapply rb_unpack_int aid am Eeff (rbDataElemPtr aid tRB [] tail) tUInt (tail * 4) val
        (rb_loc_unique_data aid am Eeff tail htag) $$ HwptTailNew
      iintro HsTailNew
      let arr' : Nat → Int := fun j => if j = tail then val else arr j
      ihave HdataNew : RBDataSlices aid am Eeff 0 1 arr' $$ [HdataRest HsTailNew]
      · unfold RBDataSlices RBDataSlicesFrom; iapply HdataRest $$ %val [HsTailNew]
        rw [Nat.zero_add]; iexact HsTailNew
      -- Block 2: rb->count = rb->count + (ulong) 1
      simp only [qNone_eq]
      have _hc1r : inRange tULong (Int.ofNat (elems.length + 1)) = true :=
        inRange_ulong_of_lt (elems.length + 1) (by omega)
      have hinc_eval : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat elems.length)) (.ofInt tULong 1) =
          .ok (.ofInt tULong (Int.ofNat (elems.length + 1))) := by
        rw [evalTermBinOp_add_ulong _ _ hcr h1L]
        have : Int.ofNat elems.length + (1 : Int) = Int.ofNat (elems.length + 1) := rfl
        rw [this, wrapUnsigned_64_of_nat _ (by omega)]
      c11_store HsCount
      try rw [show Int.ofNat elems.length + (1 : Int) = Int.ofNat (elems.length + 1) from rfl] at *
      iapply wp_resume_stmt_next
      iintro !>
      -- Block 1: return 1
      iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[1]
        hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_push ringBufProg_fn_rb_push.blocks[1]
        hfn1 rfl rfl
      iintro !>
      iapply wp_term_val
      iintro !>
      dsimp only [finish, a1]
      c11_return
      dsimp only [finish]
      rw [ite_eq_right hfull]
      iapply Hcont
      iexists aid, am, Eeff, tRB, [], 0, arr', head
      isplitr [HdataNew HsHead HsCount]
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
        unfold RBDataSlices RBDataSlicesFrom at *
        iframe HdataNew HsHead HsCount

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
  have hcap : RB_CAPACITY = 8 := rfl
  have hbig : 8 < 2 ^ 64 := by decide
  have h0L : inRange tULong 0 = true := by decide
  have h1L : inRange tULong 1 = true := by decide
  have h8L : inRange tULong 8 = true := by decide
  iintro Hrb Hout Hcont
  unfold WritableRingBuf RingBufRep
  icases Hrb with ⟨%aid, %am, %Eeff, %root, %basePath, %baseOff, %arr, %head,
    %⟨hp, hov, hhead, hlen, harr, hfifo⟩, Hdata, HsHead, HsCount⟩
  have hroot := hov.2.1; have hbp := hov.2.2.1; have hbo := hov.2.2.2.1
  have hro := hov.2.2.2.2.2.2 rfl
  subst hroot hbp hbo hp
  have hsh := rb_shifts_ok aid am htag
  have _hmsH := hsh.1
  have _hmsC := hsh.2.1
  have _hmsD := hsh.2.2.1
  have _hvtaH := rb_vta_head true aid am Eeff tRB [] 0 htag hov
  have _hvtaC := rb_vta_count true aid am Eeff tRB [] 0 htag hov
  have _hokH := rb_storeOK_head true aid am Eeff htag hov
  have _hokC := rb_storeOK_count true aid am Eeff htag hov
  have hhr : inRange tULong (Int.ofNat head) = true := inRange_ulong_of_lt head (by omega)
  have hcr : inRange tULong (Int.ofNat elems.length) = true := inRange_ulong_of_lt elems.length (by omega)
  -- Bind params `rb` (6) and `out` (7) as bundled `Var`s
  c11_enter_fn [HvarP, HvarO]
  rename_i aid_6 aid_7
  let a1 : Activation := ⟨some 2, [⟨5, []⟩], [(7, aid_7), (6, aid_6)]⟩
  let a2 : Activation := ⟨some 2, [⟨6, []⟩, ⟨5, []⟩], [(7, aid_7), (6, aid_6)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some ringBufProg_fn_rb_pop := by rw [hprog]; rfl
  -- Block 6: branch (rb->count == (ulong) 0) 5 4
  simp only [qNone_eq]
  c11_eval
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
    c11_cfg
    iapply wp_term_val
    iintro !>
    dsimp only [finish, a2]
    c11_return
    dsimp only [a1]
    c11_return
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
    have hax_range : inRange tUInt (arr head) = true := harr head hhead
    -- Block 4: *out = rb->data[rb->head]
    iapply wp_transfer_block a1 4 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[4] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval a1 4 _ _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[4] hfn1 rfl rfl
    iintro !>
    simp only [tULong_eq, tUInt_eq, qNone_eq]
    unfold WritableUInt
    icases Hout with ⟨%aidOut, %amOut, %⟨hpOut_eq, horigOut, heffOut, hroOut, hszOut⟩, HwptOut⟩
    subst hpOut_eq
    have _hokOut : StoreOK G.prog.tagEnv G.cfg.strictAliasing
        ⟨C11.initialDeclaredPtr aidOut tUInt32, amOut, EOut⟩ tUInt32 :=
      ⟨fun a' dom idx heq => by
          have ha : a' = aidOut := by simp [C11.initialDeclaredPtr] at heq; exact heq.1.symm
          subst ha; exact rb_notConst_uint amOut htag horigOut a' dom idx heq,
       rb_effWrite_uint aidOut amOut EOut htag heffOut⟩
    have _hvtaSlotH := rb_vta_data true aid am Eeff tRB [] 0 head hhead htag hov
    have _hdec := hsh.2.2.2.1
    have _hshH := hsh.2.2.2.2 head hhead
    unfold RBDataSlices RBDataSlicesFrom at *
    c11_store HwptOut
    rw [hax] at *
    iapply wp_resume_stmt_next
    iintro !>
    -- Block 3: rb->head = (rb->head + (ulong) 1) % (ulong) 8
    iapply wp_transfer_block a1 3 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[3] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval a1 3 _ _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[3] hfn1 rfl rfl
    iintro !>
    let newHead : Nat := (head + 1) % 8
    have hnh_lt : newHead < 8 := Nat.mod_lt _ (by omega)
    have hh1_r : inRange tULong (Int.ofNat (head + 1)) = true := inRange_ulong_of_lt (head + 1) (by omega)
    have hadd_h : C11.evalTermBinOp .add tULong (.ofInt tULong (Int.ofNat head)) (.ofInt tULong 1) =
        .ok (.ofInt tULong (Int.ofNat (head + 1))) := by
      rw [evalTermBinOp_add_ulong _ _ hhr h1L]
      have : Int.ofNat head + (1 : Int) = Int.ofNat (head + 1) := rfl
      rw [this, wrapUnsigned_64_of_nat _ (by omega)]
    have hrem_h : C11.evalTermBinOp .rem tULong (.ofInt tULong (Int.ofNat (head + 1))) (.ofInt tULong 8) =
        .ok (.ofInt tULong (Int.ofNat newHead)) := by
      rw [evalTermBinOp_rem_ulong _ _ hh1_r h8L (by decide), rb_tmod_8]
    simp only [tULong_eq, tInt_eq, qNone_eq]
    have _hnh_r : inRange tULong (Int.ofNat newHead) = true := inRange_ulong_of_lt newHead (by omega)
    c11_store HsHead
    iapply wp_resume_stmt_next
    iintro !>
    -- Block 2: rb->count = rb->count - (ulong) 1
    iapply wp_transfer_block a1 2 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[2] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval a1 2 _ _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[2] hfn1 rfl rfl
    iintro !>
    have hsub_eval : C11.evalTermBinOp .sub tULong (.ofInt tULong (Int.ofNat (x :: rest).length)) (.ofInt tULong 1) =
        .ok (.ofInt tULong (Int.ofNat rest.length)) := by
      rw [evalTermBinOp_sub_ulong _ _ hcr h1L]
      have : Int.ofNat (x :: rest).length - (1 : Int) = Int.ofNat rest.length := by
        simp [List.length_cons]
      rw [this, wrapUnsigned_64_of_nat _ (by simp at hlen; omega)]
    simp only [tULong_eq, qNone_eq]
    have _hrest_r : inRange tULong (Int.ofNat rest.length) = true :=
      inRange_ulong_of_lt rest.length (by simp [List.length_cons] at hlen; omega)
    have _hsub_eq : Int.ofNat (x :: rest).length - (1 : Int) = Int.ofNat rest.length := by
      simp [List.length_cons]
    have _hsub_r : inRange tULong (Int.ofNat (x :: rest).length - 1) = true := by
      rw [_hsub_eq]; exact _hrest_r
    c11_store HsCount
    rw [_hsub_eq] at *
    have _hrem_eq : (Int.ofNat head + (1 : Int)) % 8 = Int.ofNat newHead := by
      dsimp only [newHead]
      change ((head : Int) + 1) % (8 : Nat) = (((head + 1) % 8 : Nat) : Int)
      omega
    rw [_hrem_eq] at *
    iapply wp_resume_stmt_next
    iintro !>
    -- Block 1: return 1
    iapply wp_transfer_block a1 1 ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[1] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_ret_some a1 1 _ ks ringBufProg_fn_rb_pop ringBufProg_fn_rb_pop.blocks[1] hfn1 rfl rfl
    iintro !>
    iapply wp_term_val
    iintro !>
    dsimp only [finish, a1]
    c11_return
    dsimp only [finish]
    iapply Hcont $$ [Hdata HsHead HsCount] [HwptOut]
    · iexists aid, am, Eeff, tRB, [], 0, arr, newHead
      isplitr [Hdata HsHead HsCount]
      · ipureintro
        refine ⟨rfl, hov, hnh_lt, by simp [List.length_cons] at hlen; omega, harr, ?_⟩
        intro k hk
        have hk' : k + 1 < (x :: rest).length := by simp [List.length_cons]; omega
        have hmod : (newHead + k) % 8 = (head + (k + 1)) % 8 := by
          dsimp only [newHead]; omega
        rw [hcap] at hfifo ⊢
        rw [hmod, hfifo (k + 1) hk']; rfl
      · iframe Hdata HsHead HsCount
    · iexists aidOut, amOut
      isplitr [HwptOut]; · ipureintro; exact ⟨rfl, horigOut, heffOut, hroOut, hszOut⟩
      · iexact HwptOut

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
      @ Stuckness.NotStuck; ⊤ {{ Φ }} :=
  rb_size_rep_spec hprog true p 1 elems ks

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
      simp only [ArraySliceFrom]; iintro H; isplitr [H]; · itrivial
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
      simp only [ArraySliceFrom, Nat.zero_add]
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
      simp only [ArrayRawFrom]; iintro H; isplitr [H]; · itrivial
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
      simp only [ArrayRawFrom]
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
  have _ := hprog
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
    simp only [ArraySliceFrom]
    iintro Hσ _; isplitl [Hσ]; · iexact Hσ
    · ipureintro; intro k h1 h2; omega
  | succ k ih =>
    simp only [ArraySliceFrom, Nat.zero_add]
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
  have _ := hcfg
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
      simp [ringBufProg_fn_rb_init, pRB, tRB, qNone, Examples.Common.qNone]
    rw [hps]
    iapply rb_init_spec hp' p [Frame.call Activation.empty] $$ Hrb
    iintro Hrb'
    dsimp only [finish]
    c11_cfg
    c11_val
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
  have _ := hcfg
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
      simp [ringBufProg_fn_rb_size, pRB, tRB, qNone, Examples.Common.qNone]
    rw [hps]
    iapply rb_size_spec hp' p 1 elems [Frame.call Activation.empty] $$ Hrb
    iintro %hlen Hrb'
    dsimp only [finish]
    c11_cfg
    c11_val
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
  have _ := hcfg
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
      simp [ringBufProg_fn_rb_push, pRB, tRB, tUInt32, tUInt, qNone, Examples.Common.qNone]
    rw [hps]
    iapply rb_push_spec hp' p elems val [Frame.call Activation.empty] hval $$ Hrb
    by_cases hfull : elems.length = RB_CAPACITY <;> simp only [hfull, ↓reduceIte]
    · iintro Hrb'
      dsimp only [finish]
      c11_cfg
      c11_val
      isplitr
      · ipureintro; rfl
      · iexact Hrb'
    · iintro Hrb'
      dsimp only [finish]
      c11_cfg
      c11_val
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
  have _ := hcfg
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
      simp [ringBufProg_fn_rb_pop, pRB, pUInt, tRB, tUInt32, tUInt, qNone, Examples.Common.qNone]
    rw [hps]
    iapply rb_pop_spec hp' p pOut elems vOut [Frame.call Activation.empty] $$ Hrb Hout
    cases elems with
    | nil =>
      iintro Hrb' Hout'
      dsimp only [finish]
      c11_cfg
      c11_val
      isplitr
      · ipureintro; rfl
      · iframe Hrb' Hout'
    | cons x rest =>
      iintro Hrb' Hout'
      dsimp only [finish]
      c11_cfg
      c11_val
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
  let bs1L := encodeInt tULong 1
  let bs7L := encodeInt tULong 7
  let pRB0 : PtrVal := .obj (.stack 1) (.single tRB []) 0
  let pH   : PtrVal := rbHeadPtr (.stack 1) tRB []
  let pC   : PtrVal := rbCountPtr (.stack 1) tRB []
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
  let σ3 : State := { prog := P0, cfg := cfg, mem := m3 }
  have hSzL : sizeof te tSize = 8 := by rw [hte]; decide
  have hAlL : alignof te tSize = 8 := by rw [hte]; decide
  have hLen1L : bs1L.length = 8 := encodeInt_length tULong 1
  have hLen7L : bs7L.length = 8 := encodeInt_length tULong 7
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
  have hrb3 : RingBufState m3 pRB0 [0, 0, 0, 0, 0, 0, 0] := by
    refine ⟨.stack 1, amRB, .declared tRB, fun _ => 0, 1, rfl,
      ⟨Or.inl ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩,
      by decide, by decide, fun _ _ => by dsimp only; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ => rfl
    · simp [hm3, hm2, hm0]
    · simp [hm3, hm2, hm0]
    · simp [hm3, hm2, hm0]
    · intro k hk
      rw [hm3, hm2, hm0]; dsimp only
      rw [C11.IrisLogic.readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega))),
          C11.IrisLogic.readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega))),
          C11.readBytesFromHeap_writeBytesToHeap_inside (by omega) (by simp; omega)]
      simp only [Nat.sub_zero, List.drop_replicate, List.take_replicate]
      rw [Nat.min_eq_left (by omega)]
      rfl
    · rw [hm3, hm2]; dsimp only
      rw [C11.IrisLogic.readBytesFromHeap_writeBytesToHeap_disjoint (Or.inr (Or.inl (by omega)))]
      simpa [hLen1L] using C11.readBytesFromHeap_writeBytesToHeap (h := m0.heap) (aid := .stack 1) (start := 32) (bs := bs1L)
    · rw [hm3]; dsimp only
      change C11.readBytesFromHeap (C11.writeBytesToHeap m2.heap (.stack 1) 40 bs7L) (.stack 1) 40 8 = some bs7L
      simpa [hLen7L] using C11.readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .stack 1) (start := 40) (bs := bs7L)
  refine ⟨σ3, pRB0, hwf3, rfl, rfl, hrb3, ?_⟩
  intro φ
  c11_fault_trace

#print axioms Examples.RingBuffer.rb_fifo_order
#print axioms Examples.RingBuffer.rb_init_adequate
#print axioms Examples.RingBuffer.rb_size_adequate
#print axioms Examples.RingBuffer.rb_push_adequate
#print axioms Examples.RingBuffer.rb_pop_adequate
#print axioms Examples.RingBuffer.rb_push_buggy_not_adequate

end Examples.RingBuffer





