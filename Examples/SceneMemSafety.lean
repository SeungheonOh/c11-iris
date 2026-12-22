module

public import Examples.Common
public import C11.Frontend.Macros

@[expose] public section

/-!
# Proscenium Scene-Graph Memory Safety Proof (`src/scene.c` port)

Ports the core retained scene-graph memory-safety (R-1), shutdown leak-freedom (R-2),
and doubly-linked child-list integrity (R-4.1–R-4.3) proof outlined in Aristotle's
Proscenium `src/scene.c` target (`node_new`, `node_ref`, `node_unref`, `detach`,
`attach_last`, `destroy_node`, `scene_init`, `scene_finish`, `main`), loaded
directly from `examples/scene_mem_safety.c` via the real Clang ISO C11 frontend
macro `#c11_load_c` (zero hand-written ASTs or CFGs).

All proofs are checked in `iris-lean` against the full ISO C11 small-step semantics
under strict aliasing and nondeterministic `malloc`, with zero custom axioms.

## Representation Predicates
- `NodeOriginValid` — characterizes valid `struct Node` origins:
  1. Heap-allocated `struct Node` (root `.struct "Node"`, base path `[]`, `.planned (.struct "Node")`)
  2. Embedded `s->root` inside a stack-allocated `struct Scene` (root `.struct "Scene"`,
     base path `[.field 0]`, `.declared (.struct "Scene")`)
- `NodeFields` — owns all 9 contiguous field `Slice`s of a 56-byte LP64 `struct Node`
  (offsets `0, 4, 8, 12, 16, 24, 32, 40, 48`, zero padding).
- `HeapNode` — exclusive `malloced p (.struct "Node")` paired with `NodeFields`.
- `DLLSeg` — inductive doubly-linked child-list segment proving acyclicity (R-4.1),
  bidirectional link integrity (R-4.2), and unique list membership (R-4.3).
- `SceneInv` — owns the root `NodeFields` and the `DLLSeg` of all attached children
  with `refs = 1` (ensuring `scene_finish` frees every allocated node with zero leaks).
-/

namespace Examples.SceneMemSafety

open Iris Iris.BI
open Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic (C11S C11GS C11IrisGS Slice PointsTo WritablePointsTo
  malloced stackAlloc FullBlock c11_adequacy_C11S
  wp_val wp_term_val wp_bind_list plugList_expr plugList_unseq
  wp_enterScope_cons wp_enterScope_nil
  wp_transfer_block wp_transfer_pop_slot wp_transfer_pop_empty wp_transfer_ret_done
  wp_stmt_init wp_stmt_eval wp_stmt_branch wp_stmt_ret_none wp_stmt_ret_some
  wp_resume_initDecl wp_resume_stmt_next wp_resume_stmt_ret
  wp_resume_branch_true wp_resume_branch_false wp_resume_call
  wp_call_direct wp_call_tuple wp_bindParams_nil_any wp_bindParams_cons
  wp_malloc_nondet wp_free wp_cfg_invariants
  wp_term_free wp_term_call_args wp_step_det_pure wpΔ_step_det_pure
  wpΔ_bind_frame wpΔ_erase wpΔ_wand wpΔ_val
  boundIndep_readOnly bound_readOnly_union wp_unseq)
open C11.Frontend (lower lower_ok_wf ProgramWF)
open Examples.Common (encodeObj_int_ok represents_int_ok encodeObj_ptr_ok represents_ptr_ok
  rep_int_bytes slice_int_to_wpt slice_ptr_to_wpt slice_unspec4_to_wpt_int slice_unspec8_to_wpt_ptr
  wpt_int_to_fullBlock wpt_ptr_to_fullBlock
  wp_store_ro_sep wp_store_self_ro wpΔ_val_ro wpΔ_localAddr_ro wp_transfer_enter
  wp_transfer_enter_empty qNone_eq tInt_eq loaded_ofInt loaded_ofPtr
  wpΔ_load_int_ro wpΔ_load_ptr_ro wpΔ_binOp_ro wpΔ_memberShift_ro_sep wpΔ_ptrCmp_ro
  wp_call2_ro evalTermBinOp_add_int evalTermBinOp_sub_int wp_expr_ro)

-- =========================================================================
-- Section 1: Types, Compiled Program (`#c11_load_c`), and Layout Helpers
-- =========================================================================

abbrev qNone : Qualifiers := Examples.Common.qNone
abbrev tNode : CType := .struct "Node"
abbrev tScene : CType := .struct "Scene"
abbrev pNode : CType := .ptr qNone tNode
abbrev pScene : CType := .ptr qNone tScene

#c11_load_c sceneMemSafetyProg "examples/scene_mem_safety.c"

abbrev sceneTagEnv : C11.TagEnv := sceneMemSafetyProg.tagEnv
abbrev nodeFieldsDef : List C11.FieldDef :=
  match C11.lookupTag sceneTagEnv "Node" with
  | some (.structDef fs _ _ _) => fs
  | _ => []

abbrev sceneInitFun : FunDef := sceneMemSafetyProg_fn_scene_init
abbrev nodeNewFun : FunDef := sceneMemSafetyProg_fn_node_new
abbrev nodeRefFun : FunDef := sceneMemSafetyProg_fn_node_ref
abbrev nodeUnrefFun : FunDef := sceneMemSafetyProg_fn_node_unref
abbrev attachLastFun : FunDef := sceneMemSafetyProg_fn_attach_last
abbrev detachFun : FunDef := sceneMemSafetyProg_fn_detach
abbrev destroyNodeFun : FunDef := sceneMemSafetyProg_fn_destroy_node
abbrev sceneFinishFun : FunDef := sceneMemSafetyProg_fn_scene_finish
abbrev sceneMainFun : FunDef := sceneMemSafetyProg_fn_main

theorem node_sizeof : C11.sizeof sceneTagEnv tNode = 56 := by decide
theorem node_alignof : C11.alignof sceneTagEnv tNode = 8 := by decide
theorem scene_sizeof : C11.sizeof sceneTagEnv tScene = 56 := by decide
theorem scene_alignof : C11.alignof sceneTagEnv tScene = 8 := by decide
theorem pNode_sizeof : C11.sizeof sceneTagEnv pNode = 8 := by decide
theorem pNode_alignof : C11.alignof sceneTagEnv pNode = 8 := by decide
theorem pScene_sizeof : C11.sizeof sceneTagEnv pScene = 8 := by decide
theorem pScene_alignof : C11.alignof sceneTagEnv pScene = 8 := by decide
theorem int_sizeof_s : C11.sizeof sceneTagEnv (.int tInt) = 4 := by decide
theorem int_alignof_s : C11.alignof sceneTagEnv (.int tInt) = 4 := by decide

abbrev tRoot (sptr : Term) : Term := .memberShift sptr "Scene" "root"
abbrev tNf (b : Term) (f : String) : Term := .memberShift b "Node" f
abbrev tNullN : Term := .val (.ofPtr .null)
abbrev tIntV (n : Int) : Term := .val (.ofInt tInt n)
abbrev tLdN (d : C11.DeclId) : Term := .load pNode (.localAddr d)
abbrev tLdS (d : C11.DeclId) : Term := .load pScene (.localAddr d)
abbrev tLdI (d : C11.DeclId) : Term := .load (.int tInt) (.localAddr d)

theorem scene_fld_id : C11.lookupField sceneTagEnv "Node" "id" = some (0, .int tInt) := by decide
theorem scene_fld_refs : C11.lookupField sceneTagEnv "Node" "references" = some (4, .int tInt) := by decide
theorem scene_fld_state : C11.lookupField sceneTagEnv "Node" "state" = some (8, .int tInt) := by decide
theorem scene_fld_active : C11.lookupField sceneTagEnv "Node" "active" = some (12, .int tInt) := by decide
theorem scene_fld_parent : C11.lookupField sceneTagEnv "Node" "parent" = some (16, pNode) := by decide
theorem scene_fld_first : C11.lookupField sceneTagEnv "Node" "first_child" = some (24, pNode) := by decide
theorem scene_fld_last : C11.lookupField sceneTagEnv "Node" "last_child" = some (32, pNode) := by decide
theorem scene_fld_prev : C11.lookupField sceneTagEnv "Node" "previous" = some (40, pNode) := by decide
theorem scene_fld_next : C11.lookupField sceneTagEnv "Node" "next" = some (48, pNode) := by decide
theorem scene_fld_root : C11.lookupField sceneTagEnv "Scene" "root" = some (0, tNode) := by decide
private theorem ir0 : C11.inRange tInt 0 = true := by decide
private theorem ir1 : C11.inRange tInt 1 = true := by decide
private theorem ir2 : C11.inRange tInt 2 = true := by decide
private theorem ir3 : C11.inRange tInt 3 = true := by decide

/-- Evaluate `(struct Node *)NULL` (as emitted by Clang for `<stddef.h>` `NULL`) in read-only mode. -/
theorem wpΔ_convNull_ro {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (ty : CType) {E : CoPset} {Φ : Val → IProp GF} :
    Φ (.ofPtr .null) ⊢
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
        (.expr a (.convPtr ty (.val (.ofPtr .null))) []) Φ := by
  iintro HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
    simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]; rfl)
  iintro !>
  c11_val
  dsimp only [Val.ofPtr]
  iexact HΦ

theorem lower_sceneMemSafety_eq : lower sceneMemSafetyProg_tu = .ok sceneMemSafetyProg :=
  sceneMemSafetyProg_lower

-- =========================================================================
-- Section 2: Representation Predicates & Field Access Helpers

-- =========================================================================

section RepPreds

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- Valid origins for a `struct Node`: either a heap-allocated `struct Node` or
    the `root` field embedded at offset 0 of a stack-allocated `struct Scene`. -/
def NodeOriginValid (rootTy : CType) (basePath : ObjPath) (Eeff : EffTypeState) (am : AllocMeta) : Prop :=
  (rootTy = tNode ∧ basePath = [] ∧ Eeff = .planned tNode ∧
    am.origin = .heap (some tNode) ∧ am.duration = .allocated ∧ am.size = 56 ∧ am.align = 8 ∧ am.readOnly = false) ∨
  (rootTy = tScene ∧ basePath = [.field 0] ∧ Eeff = .declared tScene ∧
    am.origin = .declared tScene ∧ am.duration = .automatic ∧ am.size = 56 ∧ am.align = 8 ∧ am.readOnly = false)

/-- Canonical `struct Node*` pointing at a node subobject. -/
def nodePtr (aid : AllocId) (rootTy : CType) (basePath : ObjPath) : PtrVal :=
  .obj aid (.single rootTy basePath) 0

/-- Field pointer inside a `struct Node` (ordinal `0..8`). -/
def nodeFldPtr (aid : AllocId) (rootTy : CType) (basePath : ObjPath) (ord : Nat) : PtrVal :=
  .obj aid (.single rootTy (basePath ++ [.field ord])) 0

theorem lookupTag_node :
    C11.lookupTag sceneTagEnv "Node" = some (.structDef nodeFieldsDef none 56 8) := by decide
theorem lookupTag_scene :
    C11.lookupTag sceneTagEnv "Scene" = some (.structDef [{ name := "root", ty := tNode, offset := 0, isConst := false }] none 56 8) := by decide

theorem node_fld_info (ord : Nat) (hord : ord < 9) :
    ∃ off ty,
      C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, ty) ∧
      C11.resolvePath sceneTagEnv tScene [.field 0, .field ord] = some (off, ty) ∧
      C11.resolveEffSubobj sceneTagEnv tNode [.field ord] off ty = true ∧
      C11.resolveDomain sceneTagEnv (.single tNode [.field ord]) =
        some ⟨off, ty, C11.sizeof sceneTagEnv ty, 1⟩ ∧
      C11.resolveDomain sceneTagEnv (.single tScene [.field 0, .field ord]) =
        some ⟨off, ty, C11.sizeof sceneTagEnv ty, 1⟩ ∧
      C11.resolveEffSubobj sceneTagEnv tScene [.field 0, .field ord] off ty = true ∧
      C11.effCompatible ty ty = true := by
  rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨0, .int tInt, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨4, .int tInt, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨8, .int tInt, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨12, .int tInt, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨16, pNode, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨24, pNode, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨32, pNode, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨40, pNode, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩
    | exact ⟨48, pNode, by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Owns all 9 contiguous fields of a `struct Node` (56 bytes total, zero padding).
    The 4 `int` fields hold exact `Slice`s; the 5 `struct Node*` fields hold `WritablePointsTo`. -/
def NodeFields (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (rootTy : CType) (basePath : ObjPath)
    (id refs st act : Int) (parent first last prev next : PtrVal) : IProp GF :=
  iprop(⌜NodeOriginValid rootTy basePath Eeff am ∧
         C11.inRange tInt id = true ∧ C11.inRange tInt refs = true ∧
         C11.inRange tInt st = true ∧ C11.inRange tInt act = true⌝ ∗
        Slice aid 0  1 am Eeff (encodeInt tInt id) ∗
        Slice aid 4  1 am Eeff (encodeInt tInt refs) ∗
        Slice aid 8  1 am Eeff (encodeInt tInt st) ∗
        Slice aid 12 1 am Eeff (encodeInt tInt act) ∗
        WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 4) pNode 1 (.specified (.ptr parent)) ∗
        WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 5) pNode 1 (.specified (.ptr first)) ∗
        WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 6) pNode 1 (.specified (.ptr last)) ∗
        WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 7) pNode 1 (.specified (.ptr prev)) ∗
        WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 8) pNode 1 (.specified (.ptr next)))

/-- Metadata snapshot for a heap-allocated `struct Node` owned by the scene graph. -/
structure NodeEntry where
  aid    : AllocId
  am     : AllocMeta
  id     : Int
  refs   : Int
  st     : Int
  act    : Int
  first  : PtrVal
  last   : PtrVal

def NodeEntry.ptr (x : NodeEntry) : PtrVal := nodePtr x.aid tNode []

/-- Heap-allocated `struct Node` owning both `malloced` and all 9 initialized field `Slice`s. -/
def HeapNode (x : NodeEntry) (parent first last prev next : PtrVal) : IProp GF :=
  iprop(malloced (GF := GF) x.ptr tNode ∗
        NodeFields (GF := GF) x.aid x.am (.planned tNode) tNode [] x.id x.refs x.st x.act parent first last prev next)

/-- Inductive doubly-linked child-list segment under `parentPtr`.
    Encodes:
    - R-1 (memory safety): owns every node's `malloced` token and all 9 field slices.
    - R-2 (leak freedom): exact list of every allocated node in the scene.
    - R-4.1 (acyclicity): every node's `parent` equals `parentPtr`.
    - R-4.2 (bidirectional integrity): `first -> next -> ... -> last -> rightPtr`
      and `last -> prev -> ... -> first -> leftPtr`.
    - R-4.3 (unique membership): separating conjunction `∗` forbids duplicate nodes. -/
def DLLSeg (parentPtr leftPtr : PtrVal) : PtrVal → PtrVal → PtrVal → List NodeEntry → IProp GF
  | firstPtr, lastPtr, rightPtr, [] =>
    iprop(⌜firstPtr = rightPtr ∧ lastPtr = leftPtr⌝)
  | firstPtr, lastPtr, rightPtr, x :: xs =>
    iprop(⌜firstPtr = x.ptr⌝ ∗
          ∃ nextPtr : PtrVal,
            HeapNode (GF := GF) x parentPtr x.first x.last leftPtr nextPtr ∗
            DLLSeg parentPtr x.ptr nextPtr lastPtr rightPtr xs)

/-- Split a nonempty `DLLSeg` at its tail element, exposing the tail node for `attach_last`. -/
theorem DLLSeg_split_last (parentPtr leftPtr firstPtr lastPtr rightPtr : PtrVal)
    (xs : List NodeEntry) (z : NodeEntry) :
    DLLSeg (GF := GF) parentPtr leftPtr firstPtr lastPtr rightPtr (xs ++ [z]) ⊢
      ∃ prevPtr : PtrVal,
        DLLSeg (GF := GF) parentPtr leftPtr firstPtr prevPtr z.ptr xs ∗
        ⌜lastPtr = z.ptr⌝ ∗
        HeapNode (GF := GF) z parentPtr z.first z.last prevPtr rightPtr := by
  induction xs generalizing firstPtr leftPtr with
  | nil =>
    simp only [List.nil_append, DLLSeg]
    iintro ⟨%hf, %nxt, Hz, %⟨hn, hl⟩⟩
    subst hf hn hl
    iexists leftPtr
    isplitr; · ipureintro; exact ⟨rfl, rfl⟩
    · isplitr; · ipureintro; rfl
      · iexact Hz
  | cons x xs ih =>
    simp only [List.cons_append, DLLSeg]
    iintro ⟨%hf, %nxt, Hx, Hrest⟩
    icases ih x.ptr nxt $$ Hrest with ⟨%prevPtr, Hinit, %hl, Hz⟩
    iexists prevPtr
    isplitl [Hx Hinit]
    · isplitr; · ipureintro; exact hf
      · iexists nxt; iframe Hx Hinit
    · isplitr; · ipureintro; exact hl
      · iexact Hz

/-- Re-append a node `z` whose predecessor link already points to `z.ptr`. -/
theorem DLLSeg_join_last (parentPtr leftPtr firstPtr prevPtr rightPtr : PtrVal)
    (xs : List NodeEntry) (z : NodeEntry) :
    DLLSeg (GF := GF) parentPtr leftPtr firstPtr prevPtr z.ptr xs ∗
    HeapNode (GF := GF) z parentPtr z.first z.last prevPtr rightPtr ⊢
      DLLSeg (GF := GF) parentPtr leftPtr firstPtr z.ptr rightPtr (xs ++ [z]) := by
  induction xs generalizing firstPtr leftPtr with
  | nil =>
    simp only [List.nil_append, DLLSeg]
    iintro ⟨%⟨hf, hl⟩, Hz⟩
    subst hf hl
    isplitr; · ipureintro; rfl
    · iexists rightPtr; iframe Hz; ipureintro; simp
  | cons x xs ih =>
    simp only [List.cons_append, DLLSeg]
    iintro ⟨⟨%hf, %nxt, Hx, Hrest⟩, Hz⟩
    isplitr; · ipureintro; exact hf
    · iexists nxt; iframe Hx
      iapply ih x.ptr nxt; iframe Hrest Hz

/-- Full scene-graph representation invariant (`SceneInv`). -/
def SceneInv (aidS : AllocId) (amS : AllocMeta) (xs : List NodeEntry) : IProp GF :=
  iprop(∃ (first last : PtrVal),
    ⌜∀ x ∈ xs, x.refs = 1⌝ ∗
    NodeFields (GF := GF) aidS amS (.declared tScene) tScene [.field 0]
      0 1 0 0 .null first last .null .null ∗
    DLLSeg (GF := GF) (nodePtr aidS tScene [.field 0]) .null first last .null xs)

/-- Unpack `NodeFields` into its pure origin/range invariants and all 9 field assertions. -/
theorem NodeFields_elim (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (rootTy : CType) (basePath : ObjPath)
    (id refs st act : Int) (parent first last prev next : PtrVal) :
    NodeFields (GF := GF) aid am Eeff rootTy basePath id refs st act parent first last prev next ⊢
      ⌜NodeOriginValid rootTy basePath Eeff am ∧
       C11.inRange tInt id = true ∧ C11.inRange tInt refs = true ∧
       C11.inRange tInt st = true ∧ C11.inRange tInt act = true⌝ ∗
      Slice aid 0  1 am Eeff (encodeInt tInt id) ∗
      Slice aid 4  1 am Eeff (encodeInt tInt refs) ∗
      Slice aid 8  1 am Eeff (encodeInt tInt st) ∗
      Slice aid 12 1 am Eeff (encodeInt tInt act) ∗
      WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 4) pNode 1 (.specified (.ptr parent)) ∗
      WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 5) pNode 1 (.specified (.ptr first)) ∗
      WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 6) pNode 1 (.specified (.ptr last)) ∗
      WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 7) pNode 1 (.specified (.ptr prev)) ∗
      WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 8) pNode 1 (.specified (.ptr next)) := .rfl

/-- Unpack `SceneInv` into its pure and spatial components. -/
theorem SceneInv_elim (aidS : AllocId) (amS : AllocMeta) (xs : List NodeEntry) :
    SceneInv (GF := GF) aidS amS xs ⊢
      ∃ (first last : PtrVal),
        ⌜∀ x ∈ xs, x.refs = 1⌝ ∗
        NodeFields (GF := GF) aidS amS (.declared tScene) tScene [.field 0]
          0 1 0 0 .null first last .null .null ∗
        DLLSeg (GF := GF) (nodePtr aidS tScene [.field 0]) .null first last .null xs := .rfl

end RepPreds

-- =========================================================================
-- Section 2.5: Reusable Node Field, Call, and Block Helpers
-- =========================================================================

section FieldHelpers

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

theorem NodeOriginValid.ro_false {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (h : NodeOriginValid rootTy basePath Eeff am) : am.readOnly = false := by
  rcases h with ⟨_, _, _, _, _, _, _, hro⟩ | ⟨_, _, _, _, _, _, _, hro⟩ <;> exact hro

theorem NodeOriginValid.size_eq {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (h : NodeOriginValid rootTy basePath Eeff am) : am.size = 56 := by
  rcases h with ⟨_, _, _, _, _, hsz, _, _⟩ | ⟨_, _, _, _, _, hsz, _, _⟩ <;> exact hsz

theorem NodeOriginValid.align_eq {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (h : NodeOriginValid rootTy basePath Eeff am) : am.align = 8 := by
  rcases h with ⟨_, _, _, _, _, _, hal, _⟩ | ⟨_, _, _, _, _, _, hal, _⟩ <;> exact hal

def nodeFldName : Nat → String
  | 0 => "id"
  | 1 => "references"
  | 2 => "state"
  | 3 => "active"
  | 4 => "parent"
  | 5 => "first_child"
  | 6 => "last_child"
  | 7 => "previous"
  | _ => "next"

theorem node_valid_memberShift (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am) (ord : Nat) (hord : ord < 9) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift G.prog.tagEnv m (nodePtr aid rootTy basePath) "Node" (nodeFldName ord) =
        .ok (nodeFldPtr aid rootTy basePath ord) := by
  intro m hreq
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag]
  have hdomN : C11.resolveDomain sceneTagEnv (.single tNode []) = some ⟨0, tNode, 56, 1⟩ := by decide
  have hdomS : C11.resolveDomain sceneTagEnv (.single tScene [.field 0]) = some ⟨0, tNode, 56, 1⟩ := by decide
  have hff : ∃ fd, C11.findFieldOrd nodeFieldsDef (nodeFldName ord) = some (ord, fd) := by
    rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨{ name := "id", ty := .int tInt, offset := 0, isConst := false }, by decide⟩
    · exact ⟨{ name := "references", ty := .int tInt, offset := 4, isConst := false }, by decide⟩
    · exact ⟨{ name := "state", ty := .int tInt, offset := 8, isConst := false }, by decide⟩
    · exact ⟨{ name := "active", ty := .int tInt, offset := 12, isConst := false }, by decide⟩
    · exact ⟨{ name := "parent", ty := pNode, offset := 16, isConst := false }, by decide⟩
    · exact ⟨{ name := "first_child", ty := pNode, offset := 24, isConst := false }, by decide⟩
    · exact ⟨{ name := "last_child", ty := pNode, offset := 32, isConst := false }, by decide⟩
    · exact ⟨{ name := "previous", ty := pNode, offset := 40, isConst := false }, by decide⟩
    · exact ⟨{ name := "next", ty := pNode, offset := 48, isConst := false }, by decide⟩
  obtain ⟨fd, hff⟩ := hff
  rcases hv with ⟨rfl, rfl, _, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩
  · simp [C11.memberShift, nodePtr, nodeFldPtr, hreq, hdomN, lookupTag_node, hff,
      C11.SubobjDomain.elemPath, bind, Except.bind]
  · simp [C11.memberShift, nodePtr, nodeFldPtr, hreq, hdomS, lookupTag_node, hff,
      C11.SubobjDomain.elemPath, bind, Except.bind]

theorem scene_root_memberShift (hprog : G.prog = sceneMemSafetyProg)
    {aidS : AllocId} {amS : AllocMeta} :
    ∀ m, C11.requireLive m aidS = .ok amS →
      C11.memberShift G.prog.tagEnv m (C11.initialDeclaredPtr aidS tScene) "Scene" "root" =
        .ok (nodePtr aidS tScene [.field 0]) := by
  intro m hreq
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag]
  have hdomS : C11.resolveDomain sceneTagEnv (.single tScene []) = some ⟨0, tScene, 56, 1⟩ := by decide
  simp [C11.memberShift, C11.initialDeclaredPtr, nodePtr, hreq, hdomS, lookupTag_scene,
    C11.findFieldOrd, C11.SubobjDomain.elemPath, bind, Except.bind]

theorem node_valid_vta (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (off : Nat) (ty : CType)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, ty)) :
    C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff
      (nodeFldPtr aid rootTy basePath ord) ty aid off := by
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag]
  obtain ⟨off', ty', hrp', hrpS, _, hdomN, hdomS, _, hcompat⟩ := node_fld_info ord hord
  rw [hrp] at hrp'
  injection hrp' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hsz_am : am.size = 56 := hv.size_eq
  have hbd : 0 < C11.sizeof sceneTagEnv ty ∧ off + C11.sizeof sceneTagEnv ty ≤ 56 ∧
      off % max 1 (C11.alignof sceneTagEnv ty) = 0 := by
    rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only [C11.resolvePath, C11.resolvePath.go, sceneTagEnv, sceneMemSafetyProg] at hrp;
       obtain ⟨rfl, rfl⟩ := hrp;
       decide)
  rcases hv with ⟨rfl, rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, rfl, _, _, _, _, _⟩
  · refine ⟨rfl, ⟨off, ty, C11.sizeof sceneTagEnv ty, 1⟩, hdomN, Nat.zero_lt_one, hbd.1, by simp,
      by rw [hsz_am]; exact hbd.2.1, hbd.2.2,
      .inr ⟨off, ty, hrp, rfl, rfl, hcompat⟩⟩
  · refine ⟨rfl, ⟨off, ty, C11.sizeof sceneTagEnv ty, 1⟩, hdomS, Nat.zero_lt_one, hbd.1, by simp,
      by rw [hsz_am]; exact hbd.2.1, hbd.2.2,
      .inr ⟨off, ty, hrpS, rfl, rfl, hcompat⟩⟩

theorem node_valid_notConst (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) :
    ∀ a' dom idx, nodeFldPtr aid rootTy basePath ord = .obj a' dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false := by
  intro a' dom idx heq
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag]
  dsimp only [nodeFldPtr] at heq; cases heq
  rcases hv with ⟨rfl, rfl, _, horig, _, _, _, _⟩ | ⟨rfl, rfl, _, horig, _, _, _, _⟩ <;>
  rw [horig] <;>
  rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
    with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem node_valid_effWrite (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (off : Nat) (ty : CType)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, ty)) :
    ∀ (σ₁ : State) a' dom idx off', nodeFldPtr aid rootTy basePath ord = .obj a' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off' = di.base + idx * di.stride) →
      σ₁.mem.effective.get? a' = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem a' am
        (C11.accessPathOf dom idx) off' ty = .ok Eeff := by
  intro σ₁ a' dom idx off' heq ⟨di, hdom, hoff⟩ he
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag] at hdom ⊢
  dsimp only [nodeFldPtr] at heq; cases heq
  obtain ⟨off0, ty0, hrp0, _, heffN, hdomN, hdomS, heffS, _⟩ := node_fld_info ord hord
  rw [hrp] at hrp0
  injection hrp0 with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hnc : C11.isCharacterType ty = false := by
    rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [C11.resolvePath, C11.resolvePath.go, sceneTagEnv, sceneMemSafetyProg] at hrp
     cases hrp; decide)
  rcases hv with ⟨rfl, rfl, rfl, _, _, _, _, _⟩ | ⟨rfl, rfl, rfl, _, _, _, _, _⟩
  · simp only [List.nil_append] at hdom
    rw [hdomN] at hdom; injection hdom with hdi; subst hdi
    simp only [Nat.zero_mul, Nat.add_zero] at hoff; subst hoff
    unfold C11.checkEffectiveWrite
    rw [he, hnc]
    cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, heffN]
  · simp only [List.cons_append, List.nil_append] at hdom
    rw [hdomS] at hdom; injection hdom with hdi; subst hdi
    simp only [Nat.zero_mul, Nat.add_zero] at hoff; subst hoff
    unfold C11.checkEffectiveWrite
    rw [he, hnc]
    cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, heffS]

theorem evalTermBinOp_eq_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) :
    C11.evalTermBinOp .eq tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (if a == b then 1 else 0)) := by
  by_cases h : a = b
  · subst h; simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha]
  · simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, h]

/-- Call a 1-argument function via read-only argument evaluation, leaving `bindParams` in `ks`. -/
theorem wp_call1_ro (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 : Term) (v1 : Val) (R1 : IProp GF) (ks : List Frame)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (h1 : R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = v1⌝ ∗ R1)))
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
  iapply wpΔ_erase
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
    iapply wp_call_tuple a name fid fdef none 1 _ [v1] ks rfl hlk rfl (by simp [hlen])
    iintro !>
    iapply Hcont $$ HR1'

/-- Split a 56-byte uninitialized `struct Node` slice into its 9 field slices. -/
theorem fullBlock_unspec56_to_slices (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) :
    Slice (GF := GF) aid 0 1 am Eeff (List.replicate 56 .unspec) ⊢
      Slice aid 0  1 am Eeff (List.replicate 4 .unspec) ∗
      Slice aid 4  1 am Eeff (List.replicate 4 .unspec) ∗
      Slice aid 8  1 am Eeff (List.replicate 4 .unspec) ∗
      Slice aid 12 1 am Eeff (List.replicate 4 .unspec) ∗
      Slice aid 16 1 am Eeff (List.replicate 8 .unspec) ∗
      Slice aid 24 1 am Eeff (List.replicate 8 .unspec) ∗
      Slice aid 32 1 am Eeff (List.replicate 8 .unspec) ∗
      Slice aid 40 1 am Eeff (List.replicate 8 .unspec) ∗
      Slice aid 48 1 am Eeff (List.replicate 8 .unspec) := by
  have rep_add : ∀ (a b : Nat),
      List.replicate (a + b) MemByte.unspec = List.replicate a .unspec ++ List.replicate b .unspec := by
    intro a b; induction a with
    | zero => simp
    | succ a ih => rw [Nat.succ_add, List.replicate_succ, List.replicate_succ, ih, List.cons_append]
  have splitAt : ∀ (off a b : Nat),
      Slice (GF := GF) aid off 1 am Eeff (List.replicate (a + b) .unspec) ⊢
        Slice aid off 1 am Eeff (List.replicate a .unspec) ∗
        Slice aid (off + a) 1 am Eeff (List.replicate b .unspec) := by
    intro off a b
    have h := (C11.IrisLogic.Slice_append (GF := GF) aid off 1 am Eeff
      (List.replicate a .unspec) (List.replicate b .unspec)).mp
    rw [← rep_add a b, List.length_replicate] at h
    exact h
  iintro H
  icases splitAt 0 4 52 $$ H with ⟨H0, H⟩
  icases splitAt 4 4 48 $$ H with ⟨H1, H⟩
  icases splitAt 8 4 44 $$ H with ⟨H2, H⟩
  icases splitAt 12 4 40 $$ H with ⟨H3, H⟩
  icases splitAt 16 8 32 $$ H with ⟨H4, H⟩
  icases splitAt 24 8 24 $$ H with ⟨H5, H⟩
  icases splitAt 32 8 16 $$ H with ⟨H6, H⟩
  icases splitAt 40 8 8  $$ H with ⟨H7, H8⟩
  iframe H0 H1 H2 H3 H4 H5 H6 H7 H8

/-- Helper: extract the underlying 8-byte `Slice` from a `struct Node*` `WritablePointsTo`. -/
theorem node_wpt_ptr_to_ex_slice (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {am : AllocMeta} {Eeff : EffTypeState}
    {rootTy : CType} {basePath : ObjPath}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (tgt : PtrVal) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode)) :
    WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) ⊢
      ∃ bs : List MemByte, ⌜bs.length = 8⌝ ∗ Slice (GF := GF) aid off 1 am Eeff bs := by
  unfold WritablePointsTo PointsTo
  iintro ⟨_, %aid', %off', %bs, %⟨hvta, hlen, _⟩, Hs⟩
  obtain ⟨ha, di, hdom, _, _, hoff, _, _, _⟩ := hvta
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag] at hdom hlen
  obtain ⟨off0, ty0, hrp0, _, _, hdomN, hdomS, _, _⟩ := node_fld_info ord hord
  rw [hrp] at hrp0; injection hrp0 with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hoff_eq : off' = off := by
    rcases hv with ⟨rfl, rfl, _, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩
    · simp only [List.nil_append] at hdom; rw [hdomN] at hdom; injection hdom with hdi; subst hdi; simp at hoff; omega
    · simp only [List.cons_append, List.nil_append] at hdom; rw [hdomS] at hdom; injection hdom with hdi; subst hdi; simp at hoff; omega
  iexists bs
  isplitr; · ipureintro; exact hlen.trans pNode_sizeof
  · rw [ha, hoff_eq]; iexact Hs

/-- Merge all 9 initialized fields of a `struct Node` back into a 56-byte `FullBlock`. -/
theorem nodeFields_to_fullBlock (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {am : AllocMeta} {Eeff : EffTypeState}
    {rootTy : CType} {basePath : ObjPath}
    {id refs st act : Int} {parent first last prev next : PtrVal} :
    NodeFields (GF := GF) aid am Eeff rootTy basePath id refs st act parent first last prev next ⊢
      FullBlock (GF := GF) aid am Eeff := by
  unfold NodeFields
  iintro ⟨%⟨hv, _, _, _, _⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
  have hsz : am.size = 56 := hv.size_eq
  have hl4 : ∀ n : Int, (encodeInt tInt n).length = 4 := fun n => encodeInt_length tInt n
  icases node_wpt_ptr_to_ex_slice hprog hv 4 16 parent (by decide) (by decide) $$ H4 with ⟨%b4, %hlb4, H4⟩
  icases node_wpt_ptr_to_ex_slice hprog hv 5 24 first (by decide) (by decide) $$ H5 with ⟨%b5, %hlb5, H5⟩
  icases node_wpt_ptr_to_ex_slice hprog hv 6 32 last (by decide) (by decide) $$ H6 with ⟨%b6, %hlb6, H6⟩
  icases node_wpt_ptr_to_ex_slice hprog hv 7 40 prev (by decide) (by decide) $$ H7 with ⟨%b7, %hlb7, H7⟩
  icases node_wpt_ptr_to_ex_slice hprog hv 8 48 next (by decide) (by decide) $$ H8 with ⟨%b8, %hlb8, H8⟩
  have merge : ∀ (off : Nat) (xs ys : List MemByte),
      Slice (GF := GF) aid off 1 am Eeff xs -∗
      Slice aid (off + xs.length) 1 am Eeff ys -∗
      Slice aid off 1 am Eeff (xs ++ ys) := by
    intro off xs ys; iintro Hx Hy
    iapply (C11.IrisLogic.Slice_append (GF := GF) aid off 1 am Eeff xs ys).mpr
    iframe Hx Hy
  ihave H78 : Slice aid 40 1 am Eeff (b7 ++ b8) $$ [H7 H8]
  · iapply merge 40 _ _ $$ H7; rw [hlb7]; iexact H8
  ihave H68 : Slice aid 32 1 am Eeff (b6 ++ (b7 ++ b8)) $$ [H6 H78]
  · iapply merge 32 _ _ $$ H6; rw [hlb6]; iexact H78
  ihave H58 : Slice aid 24 1 am Eeff (b5 ++ (b6 ++ (b7 ++ b8))) $$ [H5 H68]
  · iapply merge 24 _ _ $$ H5; rw [hlb5]; iexact H68
  ihave H48 : Slice aid 16 1 am Eeff (b4 ++ (b5 ++ (b6 ++ (b7 ++ b8)))) $$ [H4 H58]
  · iapply merge 16 _ _ $$ H4; rw [hlb4]; iexact H58
  ihave H38 : Slice aid 12 1 am Eeff (encodeInt tInt act ++ _) $$ [H3 H48]
  · iapply merge 12 _ _ $$ H3; rw [hl4]; iexact H48
  ihave H28 : Slice aid 8 1 am Eeff (encodeInt tInt st ++ _) $$ [H2 H38]
  · iapply merge 8 _ _ $$ H2; rw [hl4]; iexact H38
  ihave H18 : Slice aid 4 1 am Eeff (encodeInt tInt refs ++ _) $$ [H1 H28]
  · iapply merge 4 _ _ $$ H1; rw [hl4]; iexact H28
  ihave H08 : Slice aid 0 1 am Eeff (encodeInt tInt id ++ _) $$ [H0 H18]
  · iapply merge 0 _ _ $$ H0; rw [hl4]; iexact H18
  unfold FullBlock
  iexists (encodeInt tInt id ++ (encodeInt tInt refs ++ (encodeInt tInt st ++ (encodeInt tInt act ++
    (b4 ++ (b5 ++ (b6 ++ (b7 ++ b8))))))))
  isplitr
  · ipureintro; rw [hsz]; simp [List.length_append, hl4, hlb4, hlb5, hlb6, hlb7, hlb8]
  · iexact H08

/-- Helper: build a `WritablePointsTo` for an `int` field slice from `NodeOriginValid`. -/
theorem node_slice_int_to_wpt (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {am : AllocMeta} {Eeff : EffTypeState}
    {rootTy : CType} {basePath : ObjPath}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (n : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hn : C11.inRange tInt n = true) :
    Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt n) ⊢
      WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.specified (.int tInt n)) := by
  iintro Hs
  unfold WritablePointsTo PointsTo
  isplitr; · ipureintro; exact hv.ro_false
  · iexists aid, off, (encodeInt tInt n)
    isplitr
    · ipureintro
      exact ⟨node_valid_vta hprog hv ord hord off (.int tInt) hrp,
        by rw [hprog]; exact (encodeInt_length tInt n).trans int_sizeof_s.symm,
        by rw [hprog]; exact represents_int_ok sceneTagEnv n hn⟩
    · iexact Hs

/-- Helper: build an unspecified `WritablePointsTo` for a `struct Node*` field slice. -/
theorem node_unspec8_to_wpt_ptr (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {am : AllocMeta} {Eeff : EffTypeState}
    {rootTy : CType} {basePath : ObjPath}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode)) :
    Slice (GF := GF) aid off 1 am Eeff (List.replicate 8 .unspec) ⊢
      WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.unspecified pNode) := by
  iintro Hs
  unfold WritablePointsTo PointsTo
  isplitr; · ipureintro; exact hv.ro_false
  · iexists aid, off, (List.replicate 8 .unspec)
    isplitr
    · ipureintro
      refine ⟨node_valid_vta hprog hv ord hord off pNode hrp,
        by rw [hprog]; change (List.replicate 8 MemByte.unspec).length = C11.sizeof sceneTagEnv pNode
           rw [List.length_replicate, pNode_sizeof],
        ?_⟩
      rw [hprog]
      unfold C11.Represents
      simp only [C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux]
      exact ⟨by change (List.replicate 8 MemByte.unspec).length = C11.sizeof sceneTagEnv pNode
                rw [List.length_replicate, pNode_sizeof],
        trivial, fun _ h => List.eq_of_mem_replicate h⟩
    · iexact Hs

/-- Helper: recover a `Slice` from an `int` `WritablePointsTo` on a node field. -/
theorem node_wpt_int_to_slice (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {am : AllocMeta} {Eeff : EffTypeState}
    {rootTy : CType} {basePath : ObjPath}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (n : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt)) :
    WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.specified (.int tInt n)) ⊢
      Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt n) := by
  unfold WritablePointsTo PointsTo
  iintro ⟨_, %aid', %off', %bs, %⟨hvta, _, hrep⟩, Hs⟩
  have hbytes : bs = encodeInt tInt n := rep_int_bytes hrep
  obtain ⟨ha, di, hdom, _, _, hoff, _, _, _⟩ := hvta
  change aid = aid' at ha; subst ha
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag] at hdom
  obtain ⟨off0, ty0, hrp0, _, _, hdomN, hdomS, _, _⟩ := node_fld_info ord hord
  rw [hrp] at hrp0; injection hrp0 with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hoff_eq : off' = off := by
    rcases hv with ⟨rfl, rfl, _, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩
    · simp only [List.nil_append] at hdom; rw [hdomN] at hdom; injection hdom with hdi; subst hdi; simp at hoff; omega
    · simp only [List.cons_append, List.nil_append] at hdom; rw [hdomS] at hdom; injection hdom with hdi; subst hdi; simp at hoff; omega
  rw [hoff_eq, hbytes]; iexact Hs

/-- Evaluate `node->fld` (`ord ∈ 0..8`) read-only using any positive-length witness slice from the node. -/
theorem wpΔ_node_fld_ro (hprog : G.prog = sceneMemSafetyProg)
    (a : Activation) (ep : Term)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0) (R : IProp GF) :
    R -∗ Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    (R -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr (nodePtr aid rootTy basePath)⌝ ∗ R))) -∗
    (R -∗ Slice aid offW 1 am Eeff bsW -∗ Φ (.ofPtr (nodeFldPtr aid rootTy basePath ord))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly E
      (.expr a (.memberShift ep "Node" (nodeFldName ord)) []) Φ := by
  iintro HR Hs hep HΦ
  iapply wpΔ_memberShift_ro_sep a ep "Node" (nodeFldName ord)
    (nodePtr aid rootTy basePath) (nodeFldPtr aid rootTy basePath ord)
    aid offW 1 am Eeff bsW R hne (node_valid_memberShift hprog hv ord hord)
    $$ HR Hs hep HΦ

/-- Helper: `node_new` / `scene_init` store of an `int` into an uninitialized field slice. -/
theorem wp_node_init_int (hprog : G.prog = sceneMemSafetyProg)
    (a : Activation) (ks : List Frame)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (n : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hn : C11.inRange tInt n = true)
    (ep ev : Term) (R1 R2 : IProp GF) :
    R1 -∗ R2 -∗ Slice (GF := GF) aid off 1 am Eeff (List.replicate 4 .unspec) -∗
    (R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath ord)⌝ ∗ R1))) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofInt tInt n⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ Slice aid off 1 am Eeff (encodeInt tInt n) -∗
      WP (finish (.ofInt tInt n) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store (.int tInt) ep ev) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HR1 HR2 Hs hep hev Hcont
  ihave Hw : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.unspecified (.int tInt)) $$ [Hs]
  · iapply slice_unspec4_to_wpt_int aid am Eeff off _ (node_valid_vta hprog hv ord hord off (.int tInt) hrp) hv.ro_false $$ Hs
  have henc : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt n)) = some (encodeInt tInt n) :=
    encodeObj_int_ok G.prog.tagEnv n hn
  have hlen : (encodeInt tInt n).length = C11.sizeof G.prog.tagEnv (.int tInt) := by
    rw [hprog]; exact (encodeInt_length tInt n).trans int_sizeof_s.symm
  have hrep : C11.Represents G.prog.tagEnv (.int tInt) (encodeInt tInt n) (.specified (.int tInt n)) := by
    rw [hprog]; exact represents_int_ok sceneTagEnv n hn
  iapply wp_store_ro_sep a am Eeff _ (.int tInt) (.unspecified (.int tInt)) (.specified (.int tInt n))
    (encodeInt tInt n) ep ev ks R1 R2 (node_valid_notConst hprog hv ord hord)
    henc hlen hrep (node_valid_effWrite hprog hv ord hord off (.int tInt) hrp)
    $$ HR1 HR2 Hw [hep] [hev] [Hcont]
  · iexact hep
  · dsimp only [Val.ofInt]; iexact hev
  · iintro HR1' HR2' Hw'
    dsimp only [Val.ofInt]
    iapply Hcont $$ HR1' HR2'
    iapply node_wpt_int_to_slice hprog hv ord off n hord hrp $$ Hw'

/-- Helper: `node_new` / `scene_init` store of a `struct Node*` into an uninitialized field slice. -/
theorem wp_node_init_ptr (hprog : G.prog = sceneMemSafetyProg)
    (a : Activation) (ks : List Frame)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (tgt : PtrVal) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
    (ep ev : Term) (R1 R2 : IProp GF) :
    R1 -∗ R2 -∗ Slice (GF := GF) aid off 1 am Eeff (List.replicate 8 .unspec) -∗
    (R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath ord)⌝ ∗ R1))) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofPtr tgt⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) -∗
      WP (finish (.ofPtr tgt) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store pNode ep ev) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HR1 HR2 Hs hep hev Hcont
  ihave Hw : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.unspecified pNode) $$ [Hs]
  · iapply node_unspec8_to_wpt_ptr hprog hv ord off hord hrp $$ Hs
  have henc : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr tgt)) = some (C11.encodePtr tgt) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode tgt
  have hlen8 : (C11.encodePtr tgt).length = 8 := C11.encodePtr_length tgt
  have hlen : (C11.encodePtr tgt).length = C11.sizeof G.prog.tagEnv pNode := by
    rw [hprog]; exact hlen8.trans pNode_sizeof.symm
  have hrep : C11.Represents G.prog.tagEnv pNode (C11.encodePtr tgt) (.specified (.ptr tgt)) := by
    rw [hprog]; exact represents_ptr_ok sceneTagEnv tNode tgt pNode_sizeof
  iapply wp_store_ro_sep a am Eeff _ pNode (.unspecified pNode) (.specified (.ptr tgt))
    (C11.encodePtr tgt) ep ev ks R1 R2 (node_valid_notConst hprog hv ord hord)
    henc hlen hrep (node_valid_effWrite hprog hv ord hord off pNode hrp)
    $$ HR1 HR2 Hw [hep] [hev] [Hcont]
  · iexact hep
  · dsimp only [Val.ofPtr]; iexact hev
  · iintro HR1' HR2' Hw'
    dsimp only [Val.ofPtr]
    iapply Hcont $$ HR1' HR2' Hw'

/-- Helper: overwrite an initialized `int` field slice on a `struct Node`. -/
theorem wp_node_store_int (hprog : G.prog = sceneMemSafetyProg)
    (a : Activation) (ks : List Frame)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldV newV : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hold : C11.inRange tInt oldV = true) (hnew : C11.inRange tInt newV = true)
    (ep ev : Term) (R1 R2 : IProp GF) :
    R1 -∗ R2 -∗ Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt oldV) -∗
    (R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath ord)⌝ ∗ R1))) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofInt tInt newV⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ Slice aid off 1 am Eeff (encodeInt tInt newV) -∗
      WP (finish (.ofInt tInt newV) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store (.int tInt) ep ev) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HR1 HR2 Hs hep hev Hcont
  ihave Hw : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.specified (.int tInt oldV)) $$ [Hs]
  · iapply node_slice_int_to_wpt hprog hv ord off oldV hord hrp hold $$ Hs
  have henc : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt newV)) = some (encodeInt tInt newV) :=
    encodeObj_int_ok G.prog.tagEnv newV hnew
  have hlen : (encodeInt tInt newV).length = C11.sizeof G.prog.tagEnv (.int tInt) := by
    rw [hprog]; exact (encodeInt_length tInt newV).trans int_sizeof_s.symm
  have hrep : C11.Represents G.prog.tagEnv (.int tInt) (encodeInt tInt newV) (.specified (.int tInt newV)) := by
    rw [hprog]; exact represents_int_ok sceneTagEnv newV hnew
  iapply wp_store_ro_sep a am Eeff _ (.int tInt) (.specified (.int tInt oldV)) (.specified (.int tInt newV))
    (encodeInt tInt newV) ep ev ks R1 R2 (node_valid_notConst hprog hv ord hord)
    henc hlen hrep (node_valid_effWrite hprog hv ord hord off (.int tInt) hrp)
    $$ HR1 HR2 Hw [hep] [hev] [Hcont]
  · iexact hep
  · dsimp only [Val.ofInt]; iexact hev
  · iintro HR1' HR2' Hw'
    dsimp only [Val.ofInt]
    iapply Hcont $$ HR1' HR2'
    iapply node_wpt_int_to_slice hprog hv ord off newV hord hrp $$ Hw'

/-- Helper: overwrite an initialized `struct Node*` field on a `struct Node`. -/
theorem wp_node_store_ptr (hprog : G.prog = sceneMemSafetyProg)
    (a : Activation) (ks : List Frame)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldTgt newTgt : PtrVal) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
    (ep ev : Term) (R1 R2 : IProp GF) :
    R1 -∗ R2 -∗ WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr oldTgt)) -∗
    (R1 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ep [])
      (fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath ord)⌝ ∗ R1))) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofPtr newTgt⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr newTgt)) -∗
      WP (finish (.ofPtr newTgt) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store pNode ep ev) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HR1 HR2 Hw hep hev Hcont
  have henc : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr newTgt)) = some (C11.encodePtr newTgt) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode newTgt
  have hlen8 : (C11.encodePtr newTgt).length = 8 := C11.encodePtr_length newTgt
  have hlen : (C11.encodePtr newTgt).length = C11.sizeof G.prog.tagEnv pNode := by
    rw [hprog]; exact hlen8.trans pNode_sizeof.symm
  have hrep : C11.Represents G.prog.tagEnv pNode (C11.encodePtr newTgt) (.specified (.ptr newTgt)) := by
    rw [hprog]; exact represents_ptr_ok sceneTagEnv tNode newTgt pNode_sizeof
  iapply wp_store_ro_sep a am Eeff _ pNode (.specified (.ptr oldTgt)) (.specified (.ptr newTgt))
    (C11.encodePtr newTgt) ep ev ks R1 R2 (node_valid_notConst hprog hv ord hord)
    henc hlen hrep (node_valid_effWrite hprog hv ord hord off pNode hrp)
    $$ HR1 HR2 Hw [hep] [hev] [Hcont]
  · iexact hep
  · dsimp only [Val.ofPtr]; iexact hev
  · iintro HR1' HR2' Hw'
    dsimp only [Val.ofPtr]
    iapply Hcont $$ HR1' HR2' Hw'

/-- Helper: compare a live `nodePtr` against `NULL` (`eq` -> `0`, `ne` -> `1`). -/
theorem nodePtr_cmp_null (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am) (op : BinOp) (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp G.prog.tagEnv m op (nodePtr aid rootTy basePath) .null =
        .ok (if op == .eq then 0 else 1) := by
  intro m hreq
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
  rw [htag]
  have hdomN : C11.resolveDomain sceneTagEnv (.single tNode []) = some ⟨0, tNode, 56, 1⟩ := by decide
  have hdomS : C11.resolveDomain sceneTagEnv (.single tScene [.field 0]) = some ⟨0, tNode, 56, 1⟩ := by decide
  rcases hop with rfl | rfl <;>
  rcases hv with ⟨rfl, rfl, _, _, _, _, _, _⟩ | ⟨rfl, rfl, _, _, _, _, _, _⟩ <;>
  simp [C11.ptrCmp, nodePtr, hreq, hdomN, hdomS, bind, Except.bind]

end FieldHelpers

-- =========================================================================
-- Section 3: Compositional Iris Specifications
-- =========================================================================

section Specs

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- Generic read-only evaluator for `(&s->root)->fld` (`ord ∈ 0..8`) using an abstract
    `ROEval` for `s` and a witness slice in `s`. -/
private theorem eval_scene_root_fld_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF}
    {aidS : AllocId} {amS : AllocMeta}
    (hv : NodeOriginValid tScene [.field 0] (.declared tScene) amS)
    (ord : Nat) (hord : ord < 9) (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hloadS : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdS did)
      (.ofPtr (C11.initialDeclaredPtr aidS tScene)) RP) :
    RP -∗
    Slice (GF := GF) aidS offW 1 amS (.declared tScene) bsW -∗
    (RP -∗
     Slice aidS offW 1 amS (.declared tScene) bsW -∗
     Φ (.ofPtr (nodeFldPtr aidS tScene [.field 0] ord))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (tNf (tRoot (tLdS did)) (nodeFldName ord)) []) Φ := by
  iintro HS HsW HΦ
  have hmsR := scene_root_memberShift hprog (aidS := aidS) (amS := amS)
  have hmsF := node_valid_memberShift hprog (aid := aidS) hv ord hord
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb1 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.memberShift "Node" (nodeFldName ord))) (.expr a (tRoot (tLdS did)) [])
  dsimp only [plug, List.nil_append] at hb1
  iapply hb1
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb2 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤)
    (Φ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (ExecExpr.resume (.expr a (.memberShift "Node" (nodeFldName ord))) v []) Φ))
    (δ := C11.Bound.readOnly)
    (.expr a (.memberShift "Scene" "root")) (.expr a (tLdS did) [])
  dsimp only [plug, List.nil_append] at hb2
  iapply hb2
  iapply C11.IrisLogic.wpΔ_wand $$ [HS] [HsW HΦ]
  · iapply hloadS $$ HS
  · iintro %v ⟨%hv', HS'⟩
    subst hv'
    iapply C11.IrisLogic.wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hm := hmsR σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hm, finish]
      rfl) $$ HsW
    iintro !> HsW'
    iapply C11.IrisLogic.wpΔ_val
    iapply C11.IrisLogic.wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hm := hmsF σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hm, finish]
      rfl) $$ HsW'
    iintro !> HsW''
    iapply C11.IrisLogic.wpΔ_val
    have : Val.loaded (.specified (.ptr (nodeFldPtr aidS tScene [.field 0] ord))) =
        Val.ofPtr (nodeFldPtr aidS tScene [.field 0] ord) := rfl
    rw [this]
    iapply HΦ $$ HS' HsW''

/-- Generic read-only evaluator for `n->fld` given an abstract `ROEval` for `n` and witness slice. -/
private theorem eval_local_node_fld_ro_q (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF} {qW : Qp}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hloadP : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdN did)
      (.ofPtr (nodePtr aid rootTy basePath)) RP) :
    RP -∗
    Slice (GF := GF) aid offW qW am Eeff bsW -∗
    (RP -∗
     Slice aid offW qW am Eeff bsW -∗
     Φ (.ofPtr (nodeFldPtr aid rootTy basePath ord))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (tNf (tLdN did) (nodeFldName ord)) []) Φ := by
  iintro HP HsW HΦ
  dsimp only [tNf]
  iapply wpΔ_memberShift_ro_sep a (tLdN did) "Node" (nodeFldName ord)
    (nodePtr aid rootTy basePath) (nodeFldPtr aid rootTy basePath ord)
    aid offW qW am Eeff bsW _ hne (node_valid_memberShift hprog hv ord hord)
    $$ HP HsW [] HΦ
  iintro HP'
  iapply hloadP $$ HP'

/-- Generic single-step wrapper: load a `struct Node*` field from `n->fld` (read-only),
    using an abstract `ROEval` for `n` and a disjoint witness slice `HsW` from `n`. -/
private theorem load_node_fld_ptr_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (tgt : PtrVal)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hloadP : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdN did)
      (.ofPtr (nodePtr aid rootTy basePath)) RP) :
    RP -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    PointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) -∗
    (RP -∗
     Slice aid offW 1 am Eeff bsW -∗
     PointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) -∗
     Φ (.ofPtr tgt)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (.load pNode (tNf (tLdN did) (nodeFldName ord))) []) Φ := by
  iintro HP HsW Hp HΦ
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load pNode)) (.expr a (tNf (tLdN did) (nodeFldName ord)) [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hloadP
    $$ HP HsW [Hp HΦ]
  iintro HP' HsW'
  iapply C11.IrisLogic.wpΔ_load_ptr a am Eeff _ tgt qNone tNode 1 [] $$ Hp
  iintro !> Hp'
  dsimp only [finish]
  iapply C11.IrisLogic.wpΔ_val
  dsimp only [Val.ofPtr]
  iapply HΦ $$ HP' HsW' Hp'

/-- Generic single-step wrapper: load a `struct Node*` field from `(&s->root)->fld` (read-only),
    using an abstract `ROEval` for `s` and a disjoint witness slice `HsW` from `s`. -/
private theorem load_scene_root_fld_ptr_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF}
    {aidS : AllocId} {amS : AllocMeta}
    (hv : NodeOriginValid tScene [.field 0] (.declared tScene) amS)
    (ord : Nat) (hord : ord < 9) (tgt : PtrVal)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hloadS : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdS did)
      (.ofPtr (C11.initialDeclaredPtr aidS tScene)) RP) :
    RP -∗
    Slice (GF := GF) aidS offW 1 amS (.declared tScene) bsW -∗
    PointsTo (GF := GF) amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr tgt)) -∗
    (RP -∗
     Slice aidS offW 1 amS (.declared tScene) bsW -∗
     PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr tgt)) -∗
     Φ (.ofPtr tgt)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (.load pNode (tNf (tRoot (tLdS did)) (nodeFldName ord))) []) Φ := by
  iintro HS HsW Hp HΦ
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load pNode)) (.expr a (tNf (tRoot (tLdS did)) (nodeFldName ord)) [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply eval_scene_root_fld_ro hprog hv ord hord offW bsW hne hloadS
    $$ HS HsW [Hp HΦ]
  iintro HS' HsW'
  iapply C11.IrisLogic.wpΔ_load_ptr a amS (.declared tScene) _ tgt qNone tNode 1 [] $$ Hp
  iintro !> Hp'
  dsimp only [finish]
  iapply C11.IrisLogic.wpΔ_val
  dsimp only [Val.ofPtr]
  iapply HΦ $$ HS' HsW' Hp'

/-- Generic single-step wrapper: store a `struct Node*` into `n->fld` using an abstract `ROEval`
    for `n`, a disjoint witness slice `HsW` from `n`, and a read-only RHS evaluator. -/
private theorem store_local_node_ptr (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF} {ks : List Frame}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldTgt newTgt : PtrVal) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (ev : Term) (R2 : IProp GF)
    (hloadP : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdN did)
      (.ofPtr (nodePtr aid rootTy basePath)) RP) :
    RP -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    R2 -∗
    WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr oldTgt)) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofPtr newTgt⌝ ∗ R2))) -∗
    (RP -∗
     Slice aid offW 1 am Eeff bsW -∗
     R2 -∗
     WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr newTgt)) -∗
     WP (finish (.ofPtr newTgt) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store pNode (tNf (tLdN did) (nodeFldName ord)) ev) ks)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HP HsW HR2 Hw hev Hcont
  iapply wp_node_store_ptr hprog a ks hv ord off oldTgt newTgt hord hrp
    (tNf (tLdN did) (nodeFldName ord)) ev
    iprop(RP ∗ Slice aid offW 1 am Eeff bsW) R2
    $$ [HP HsW] HR2 Hw [] [hev] [Hcont]
  · iframe HP HsW
  · iintro ⟨HP', HsW'⟩
    iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hloadP
      $$ HP' HsW' []
    iintro HP'' HsW''
    isplitr; · ipureintro; rfl
    · iframe HP'' HsW''
  · iexact hev
  · iintro ⟨HP', HsW'⟩ HR2' Hw'
    iapply Hcont $$ HP' HsW' HR2' Hw'

/-- Generic single-step wrapper: store an `int` into `n->fld` using an abstract `ROEval`
    for `n`, a disjoint witness slice `HsW` from `n`, and a read-only RHS evaluator. -/
private theorem store_local_node_int (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {did : C11.DeclId} {RP : IProp GF} {ks : List Frame}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldV newV : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hold : C11.inRange tInt oldV = true) (hnew : C11.inRange tInt newV = true)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (ev : Term) (R2 : IProp GF)
    (hloadP : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a (tLdN did)
      (.ofPtr (nodePtr aid rootTy basePath)) RP) :
    RP -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    R2 -∗
    Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt oldV) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofInt tInt newV⌝ ∗ R2))) -∗
    (RP -∗
     Slice aid offW 1 am Eeff bsW -∗
     R2 -∗
     Slice aid off 1 am Eeff (encodeInt tInt newV) -∗
     WP (finish (.ofInt tInt newV) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store (.int tInt) (tNf (tLdN did) (nodeFldName ord)) ev) ks)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HP HsW HR2 Hs hev Hcont
  iapply wp_node_store_int hprog a ks hv ord off oldV newV hord hrp hold hnew
    (tNf (tLdN did) (nodeFldName ord)) ev
    iprop(RP ∗ Slice aid offW 1 am Eeff bsW) R2
    $$ [HP HsW] HR2 Hs [] [hev] [Hcont]
  · iframe HP HsW
  · iintro ⟨HP', HsW'⟩
    iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hloadP
      $$ HP' HsW' []
    iintro HP'' HsW''
    isplitr; · ipureintro; rfl
    · iframe HP'' HsW''
  · iexact hev
  · iintro ⟨HP', HsW'⟩ HR2' Hs'
    iapply Hcont $$ HP' HsW' HR2' Hs'

/-- Unpack `WritablePointsTo` into writability and `PointsTo`. -/
private theorem wpt_split {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {τ : CType} {q : Qp} {lv : LoadedVal} :
    WritablePointsTo (GF := GF) am Eeff p τ q lv ⊢
      ⌜am.readOnly = false⌝ ∗ PointsTo am Eeff p τ q lv := by
  unfold WritablePointsTo; exact .rfl

/-- Unpack `HeapNode` into `malloced`, pure origin/range invariants, and all 9 field assertions. -/
private theorem HeapNode_elim (x : NodeEntry) (parent first last prev next : PtrVal) :
    HeapNode (GF := GF) x parent first last prev next ⊢
      malloced (GF := GF) x.ptr tNode ∗
      ⌜NodeOriginValid tNode [] (.planned tNode) x.am ∧
       C11.inRange tInt x.id = true ∧ C11.inRange tInt x.refs = true ∧
       C11.inRange tInt x.st = true ∧ C11.inRange tInt x.act = true⌝ ∗
      Slice x.aid 0  1 x.am (.planned tNode) (encodeInt tInt x.id) ∗
      Slice x.aid 4  1 x.am (.planned tNode) (encodeInt tInt x.refs) ∗
      Slice x.aid 8  1 x.am (.planned tNode) (encodeInt tInt x.st) ∗
      Slice x.aid 12 1 x.am (.planned tNode) (encodeInt tInt x.act) ∗
      WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 4) pNode 1 (.specified (.ptr parent)) ∗
      WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 5) pNode 1 (.specified (.ptr first)) ∗
      WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 6) pNode 1 (.specified (.ptr last)) ∗
      WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 7) pNode 1 (.specified (.ptr prev)) ∗
      WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 8) pNode 1 (.specified (.ptr next)) := by
  unfold HeapNode NodeFields
  exact .rfl

private theorem DLLSeg_nil_elim (p l f la r : PtrVal) :
    DLLSeg (GF := GF) p l f la r [] ⊢ (iprop(⌜f = r ∧ la = l⌝) : IProp GF) :=
  .rfl

private theorem DLLSeg_cons_elim (p l f la r : PtrVal) (y : NodeEntry) (ys : List NodeEntry) :
    DLLSeg (GF := GF) p l f la r (y :: ys) ⊢
      (iprop(⌜f = y.ptr⌝ ∗ ∃ nxt : PtrVal,
        HeapNode (GF := GF) y p y.first y.last l nxt ∗
        DLLSeg (GF := GF) p y.ptr nxt la r ys) : IProp GF) :=
  .rfl

-- -------------------------------------------------------------------------
-- Spec 1: `node_ref(struct Node *n)`
-- -------------------------------------------------------------------------

theorem node_ref_spec (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    {id refs st act : Int} {parent first last prev next : PtrVal}
    (hrefs1 : C11.inRange tInt (refs + 1) = true) :
    ∀ (Φ : Val → IProp GF),
      NodeFields (GF := GF) aid am Eeff rootTy basePath id refs st act parent first last prev next -∗
      (NodeFields aid am Eeff rootTy basePath id (refs + 1) st act parent first last prev next -∗ Φ .unit) -∗
      WP (ExecExpr.bindParams 2 [(4, pNode, .ofPtr (nodePtr aid rootTy basePath))] [] 1 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hencP : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr (nodePtr aid rootTy basePath))) =
      some (C11.encodePtr (nodePtr aid rootTy basePath)) := encodeObj_ptr_ok G.prog.tagEnv tNode _
  have hlenP : (C11.encodePtr (nodePtr aid rootTy basePath)).length = 8 := C11.encodePtr_length _
  have hrepP : C11.Represents G.prog.tagEnv pNode (C11.encodePtr (nodePtr aid rootTy basePath))
      (.specified (.ptr (nodePtr aid rootTy basePath))) :=
    Examples.Common.represents_ptr_ok G.prog.tagEnv tNode _ hszP8
  unfold NodeFields
  iintro ⟨%⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 2 4 pNode (.ofPtr (nodePtr aid rootTy basePath))
    (.specified (.ptr (nodePtr aid rootTy basePath))) [] [] 1 [] []
    (C11.encodePtr _) rfl (by omega) hencP (by omega) hrepP
  iintro !> %slP %⟨hdP, htP, _hroP⟩ HvarP
  iapply wp_bindParams_nil_any 2 [(4, slP.aid)] 1 [] []
  iintro !>
  let a0 : Activation := ⟨some 2, [], [(4, slP.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeRefFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 1 4 nodeRefFun nodeRefFun.blocks[1] nodeRefFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeRefFun, sceneMemSafetyProg_fn_node_ref, List.getElem_cons_zero]
  c11_cfg
  let a1 : Activation := ⟨some 2, [⟨4, []⟩], [(4, slP.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeRefFun := by rw [hprog]; rfl
  simp only [qNone_eq]
  have hloadP1Pt : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 4)
      (.ofPtr (nodePtr aid rootTy basePath))
      (PointsTo (slP.place G.prog.tagEnv).am (.declared pNode)
        (C11.initialDeclaredPtr slP.aid pNode) pNode (Qp.half 1)
        (.specified (.ptr (nodePtr aid rootTy basePath)))) := by
    have h := C11.IrisLogic.roEval_load_local_pt_ptr (GF := GF) (E := ⊤) a1 slP qNone tNode (Qp.half 1)
      (nodePtr aid rootTy basePath) nodeRefFun htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
    simpa only [hdP, htP] using h
  -- Split `HvarP` and witness `H0` in half so LHS and RHS run independently under `Bound.readOnly`.
  have hshP := C11.IrisLogic.var_share_half (GF := GF) slP (.specified (.ptr (nodePtr aid rootTy basePath)))
  simp only [htP] at hshP
  icases hshP $$ HvarP with ⟨HpP1, HpP2, HcloseP⟩
  have h0split := (C11.IrisLogic.Slice_split_merge (GF := GF) aid 0 am Eeff (encodeInt tInt id) (Qp.half 1) (Qp.half 1)).mp
  rw [Qp.half_add_half 1] at h0split
  icases h0split $$ H0 with ⟨H01, H02⟩
  have hne0 : (encodeInt tInt id).length > 0 := by rw [encodeInt_length]; decide
  iapply C11.IrisLogic.wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) [.stmt a1 (.next 0)]
    (.unseq (.expr a1 (tNf (tLdN 4) "references") [])
      (.expr a1 (.binOp .add tInt (.load (.int tInt) (tNf (tLdN 4) "references")) (tIntV 1)) [])
      .empty .empty [] .empty .empty (some (a1, .int tInt)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := C11.IrisLogic.wp_unseq_store (GF := GF) (E := ⊤)
    (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a1 (tNf (tLdN 4) "references") [])
    (e2 := .expr a1 (.binOp .add tInt (.load (.int tInt) (tNf (tLdN 4) "references")) (tIntV 1)) [])
    (a := a1) (τ := .int tInt)
    (Φ1 := fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath 1)⌝ ∗
      PointsTo (slP.place G.prog.tagEnv).am (.declared pNode) (C11.initialDeclaredPtr slP.aid pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
      Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id)))
    (Φ2 := fun v => iprop(⌜v = .ofInt tInt (refs + 1)⌝ ∗
      PointsTo (slP.place G.prog.tagEnv).am (.declared pNode) (C11.initialDeclaredPtr slP.aid pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
      Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id) ∗
      Slice aid 4 1 am Eeff (encodeInt tInt refs)))
    (Ψ := fun v => iprop(WP (finish v [.stmt a1 (.next 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [HpP1 H01] [HpP2 H02 H1] [HΦ H2 H3 H4 H5 H6 H7 H8 HcloseP]
  · rw [show "references" = nodeFldName 1 from rfl]
    iapply eval_local_node_fld_ro_q hprog (did := 4) hv 1 (by decide) 0 (encodeInt tInt id) hne0 hloadP1Pt
      $$ HpP1 H01 []
    iintro HpP1' H01'; isplitr; · ipureintro; rfl
    · iframe HpP1' H01'
  · iapply wpΔ_binOp_ro a1 .add tInt _ _ (.ofInt tInt refs) (.ofInt tInt 1) (.ofInt tInt (refs + 1))
      iprop(PointsTo (slP.place G.prog.tagEnv).am (.declared pNode) (C11.initialDeclaredPtr slP.aid pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
            Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id) ∗
            Slice aid 4 1 am Eeff (encodeInt tInt refs))
      iprop(True)
      (evalTermBinOp_add_int refs 1 hrefs (by decide) hrefs1)
      $$ [HpP2 H02 H1] [] []
    · iframe HpP2 H02 H1
    · itrivial
    · iintro ⟨HpP2', H02', H1'⟩
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
      iintro !>
      have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
        (Φ := fun v => iprop(⌜v = .ofInt tInt refs⌝ ∗
          PointsTo (slP.place G.prog.tagEnv).am (.declared pNode) (C11.initialDeclaredPtr slP.aid pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
          Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id) ∗
          Slice aid 4 1 am Eeff (encodeInt tInt refs)))
        (.expr a1 (.load (.int tInt))) (.expr a1 (tNf (tLdN 4) "references") [])
      dsimp only [plug, List.nil_append] at hb
      iapply hb
      rw [show "references" = nodeFldName 1 from rfl]
      iapply eval_local_node_fld_ro_q hprog (did := 4) hv 1 (by decide) 0 (encodeInt tInt id) hne0 hloadP1Pt
        $$ HpP2' H02' [H1']
      iintro HpP2'' H02''
      ihave Hw1 : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 1) (.int tInt) 1 (.specified (.int tInt refs)) $$ [H1']
      · iapply node_slice_int_to_wpt hprog hv 1 4 refs (by decide) (by decide) hrefs $$ H1'
      ihave Hp1 : PointsTo am Eeff (nodeFldPtr aid rootTy basePath 1) (.int tInt) 1 (.specified (.int tInt refs)) $$ [Hw1]
      · unfold WritablePointsTo; icases Hw1 with ⟨_, Hp⟩; iexact Hp
      iapply C11.IrisLogic.wpΔ_load_int a1 am Eeff _ tInt 1 refs [] $$ Hp1
      iintro !> Hp1'
      dsimp only [finish]
      iapply C11.IrisLogic.wpΔ_val
      isplitr; · ipureintro; rfl
      · iframe HpP2'' H02''
        iapply node_wpt_int_to_slice hprog hv 1 4 refs (by decide) (by decide)
        unfold WritablePointsTo; isplitr; · ipureintro; exact hv.ro_false
        · iexact Hp1'
    · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro ⟨HpP2', H02', H1'⟩ _
      isplitr; · ipureintro; rfl
      · iframe HpP2' H02' H1'
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hv1, HpP1', H01'⟩ ⟨%hv2, HpP2', H02', H1'⟩
    subst hv1 hv2
    have hpw1 := C11.IrisLogic.fpWithin_readOnly_writes_nil hpl
    have hpw2 := C11.IrisLogic.fpWithin_readOnly_writes_nil hpr
    have hnoConf : C11.Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv (nodeFldPtr aid rootTy basePath 1) (.int tInt)).exposed = false := by
      simp [C11.Footprint.union, hpw1, hpw2, C11.Footprint.conflicts]
    ihave Hw1 : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath 1) (.int tInt) 1 (.specified (.int tInt refs)) $$ [H1']
    · iapply node_slice_int_to_wpt hprog hv 1 4 refs (by decide) (by decide) hrefs $$ H1'
    have henc1 : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt (refs + 1))) = some (encodeInt tInt (refs + 1)) :=
      encodeObj_int_ok G.prog.tagEnv (refs + 1) hrefs1
    have hlen1 : (encodeInt tInt (refs + 1)).length = C11.sizeof G.prog.tagEnv (.int tInt) := by
      rw [hprog]; exact (encodeInt_length tInt (refs + 1)).trans int_sizeof_s.symm
    have hrep1 : C11.Represents G.prog.tagEnv (.int tInt) (encodeInt tInt (refs + 1)) (.specified (.int tInt (refs + 1))) := by
      rw [hprog]; exact represents_int_ok sceneTagEnv (refs + 1) hrefs1
    dsimp only [Val.ofInt]
    iapply C11.IrisLogic.wp_store_unseq_val a1 am Eeff _ (.int tInt)
      (.specified (.int tInt refs)) (.specified (.int tInt (refs + 1))) (encodeInt tInt (refs + 1))
      hl hr pl pr [] hnoConf (node_valid_notConst hprog hv 1 (by decide)) henc1 hlen1 hrep1
      (node_valid_effWrite hprog hv 1 (by decide) 4 (.int tInt) (by decide)) $$ Hw1
    iintro !> Hw1'
    dsimp only [finish]
    iapply wp_val
    c11_cfg
    iapply wp_transfer_pop_empty a1 4 [] (.block 0) [] nodeRefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
    iintro !>
    c11_cfg
    ihave HvarP : C11.IrisLogic.Var slP (.specified (.ptr (nodePtr aid rootTy basePath))) $$ [HcloseP HpP1' HpP2']
    · iapply HcloseP $$ HpP1' HpP2'
    ihave H0_all : Slice aid 0 1 am Eeff (encodeInt tInt id) $$ [H01' H02']
    · have hsm := (C11.IrisLogic.Slice_split_merge (GF := GF) aid 0 am Eeff (encodeInt tInt id) (Qp.half 1) (Qp.half 1)).mpr
      rw [Qp.half_add_half 1] at hsm
      iapply hsm; iframe H01' H02'
    ihave H1_all : Slice aid 4 1 am Eeff (encodeInt tInt (refs + 1)) $$ [Hw1']
    · iapply node_wpt_int_to_slice hprog hv 1 4 (refs + 1) (by decide) (by decide) $$ Hw1'
    iapply C11.IrisLogic.wp_transfer_ret_var a0 slP [] .unit [] nodeRefFun
      (.specified (.ptr (nodePtr aid rootTy basePath))) hfn0 rfl (by simp [a0, hdP]) $$ HvarP
    iintro !>
    c11_cfg
    c11_val
    iapply HΦ
    isplitr; · ipureintro; exact ⟨hv, hid, hrefs1, hst, hact⟩
    · iframe H0_all H1_all H2 H3 H4 H5 H6 H7 H8

-- -------------------------------------------------------------------------
-- Spec 2: `node_unref(struct Node *n)`
-- -------------------------------------------------------------------------

theorem node_unref_spec (hprog : G.prog = sceneMemSafetyProg)
    (x : NodeEntry) {parent first last prev next : PtrVal}
    (hpos : x.refs ≥ 1) (hrefs_range : C11.inRange tInt x.refs = true)
    (hrm1_range : C11.inRange tInt (x.refs - 1) = true) :
    ∀ (Φ : Val → IProp GF),
      HeapNode (GF := GF) x parent first last prev next -∗
      ((if x.refs = 1 then iprop(emp)
        else HeapNode { x with refs := x.refs - 1 } parent first last prev next) -∗ Φ .unit) -∗
      WP (ExecExpr.bindParams 3 [(5, pNode, .ofPtr x.ptr)] [] 4 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have _ := hpos
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hencP : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) =
      some (C11.encodePtr x.ptr) := encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : (C11.encodePtr x.ptr).length = 8 := C11.encodePtr_length x.ptr
  have hrepP : C11.Represents G.prog.tagEnv pNode (C11.encodePtr x.ptr) (.specified (.ptr x.ptr)) :=
    Examples.Common.represents_ptr_ok G.prog.tagEnv tNode x.ptr hszP8
  unfold HeapNode NodeFields
  iintro ⟨Hm, %⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 3 5 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 4 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencP (by omega) hrepP
  iintro !> %slP %⟨hdP, htP, _hroP⟩ HvarP
  iapply wp_bindParams_nil_any 3 [(5, slP.aid)] 4 [] []
  iintro !>
  let a0 : Activation := ⟨some 3, [], [(5, slP.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 4 5 nodeUnrefFun nodeUnrefFun.blocks[4] nodeUnrefFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeUnrefFun, sceneMemSafetyProg_fn_node_unref, List.getElem_cons_zero, tInt_eq]
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 5 6 (.int tInt) [] [] (.block 4) [] (by omega)
  iintro !> %slR %⟨hdR, htR, _hroR⟩ HrawR
  c11_cfg
  let a1 : Activation := ⟨some 3, [⟨5, [(6, slR.aid)]⟩], [(5, slP.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := by rw [hprog]; rfl
  have hloadP1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 5) (.ofPtr x.ptr)
      (C11.IrisLogic.Var slP (.specified (.ptr x.ptr))) := by
    simpa only [hdP] using C11.IrisLogic.roEval_load_var_ptr a1 slP qNone tNode x.ptr
      nodeUnrefFun htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
  -- Block 4: int r = n->references - 1;
  have hne0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  simp only [qNone_eq]
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 6 3)]
  iapply wpΔ_binOp_ro a1 .sub tInt _ _ (.ofInt tInt x.refs) (.ofInt tInt 1) (.ofInt tInt (x.refs - 1))
    iprop(C11.IrisLogic.Var slP (.specified (.ptr x.ptr)) ∗
          Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) ∗
          Slice x.aid 4 1 x.am (.planned tNode) (encodeInt tInt x.refs))
    iprop(True)
    (evalTermBinOp_sub_int x.refs 1 hrefs_range (by decide) hrm1_range)
    $$ [HvarP H0 H1] [] [] [] [Hm H2 H3 H4 H5 H6 H7 H8 HrawR HΦ]
  · iframe HvarP H0 H1
  · itrivial
  · iintro ⟨HvarP', H0', H1'⟩
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(⌜v = .ofInt tInt x.refs⌝ ∗
        C11.IrisLogic.Var slP (.specified (.ptr x.ptr)) ∗
        Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) ∗
        Slice x.aid 4 1 x.am (.planned tNode) (encodeInt tInt x.refs)))
      (.expr a1 (.load (.int tInt))) (.expr a1 (tNf (tLdN 5) "references") [])
    dsimp only [plug, List.nil_append] at hb
    iapply hb
    rw [show "references" = nodeFldName 1 from rfl]
    dsimp only [NodeEntry.ptr] at *
    iapply eval_local_node_fld_ro_q hprog (did := 5) hv 1 (by decide) 0 (encodeInt tInt x.id) hne0 hloadP1
      $$ HvarP' H0' [H1']
    iintro HvarP'' H0''
    ihave Hw1 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 1) (.int tInt) 1 (.specified (.int tInt x.refs)) $$ [H1']
    · iapply node_slice_int_to_wpt hprog hv 1 4 x.refs (by decide) (by decide) hrefs_range $$ H1'
    ihave Hp1 : PointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 1) (.int tInt) 1 (.specified (.int tInt x.refs)) $$ [Hw1]
    · unfold WritablePointsTo; icases Hw1 with ⟨_, Hp⟩; iexact Hp
    iapply C11.IrisLogic.wpΔ_load_int a1 x.am (.planned tNode) _ tInt 1 x.refs [] $$ Hp1
    iintro !> Hp1'
    dsimp only [finish]
    iapply C11.IrisLogic.wpΔ_val
    isplitr; · ipureintro; rfl
    · iframe HvarP'' H0''
      iapply node_wpt_int_to_slice hprog hv 1 4 x.refs (by decide) (by decide)
      unfold WritablePointsTo; isplitr; · ipureintro; exact hv.ro_false
      · iexact Hp1'
  · iintro _; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
    · itrivial
  · iintro ⟨HvarP', H0', H1'⟩ _
    dsimp only [finish, Val.ofInt]
    have hlenM1 : (encodeInt tInt (x.refs - 1)).length = 4 := encodeInt_length tInt (x.refs - 1)
    have hresR := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slR 3 nodeUnrefFun
      (.specified (.int tInt (x.refs - 1))) (encodeInt tInt (x.refs - 1)) []
      hfn1 (by rw [hdR]; rfl) (by rw [hdR, htR]; rfl)
      (by rw [htR]; exact encodeObj_int_ok G.prog.tagEnv (x.refs - 1) hrm1_range)
      (by rw [htR, hlenM1, hszI4])
      (by rw [htR]; exact represents_int_ok G.prog.tagEnv (x.refs - 1) hrm1_range)
    rw [hdR] at hresR
    iapply hresR $$ HrawR
    iintro !> HvarR
    have hloadR1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdI 6) (.ofInt tInt (x.refs - 1))
        (C11.IrisLogic.Var slR (.specified (.int tInt (x.refs - 1)))) := by
      simpa only [hdR] using C11.IrisLogic.roEval_load_var_int a1 slR tInt (x.refs - 1)
        nodeUnrefFun htR hfn1 (by rw [hdR]; rfl) (by rw [hdR]; rfl)
    -- Block 3: n->references = r;
    c11_cfg
    rw [show "references" = nodeFldName 1 from rfl]
    dsimp only [NodeEntry.ptr] at *
    simp only [qNone_eq]
    iapply store_local_node_int hprog (did := 5) hv 1 4 x.refs (x.refs - 1) (by decide) (by decide)
      hrefs_range hrm1_range 0 (encodeInt tInt x.id) hne0 (tLdI 6) _ hloadP1
      $$ HvarP' H0' HvarR H1' [] [Hm H2 H3 H4 H5 H6 H7 H8 HΦ]
    · iapply hloadR1
    · iintro HvarP'' H0'' HvarR' H1''
      dsimp only [finish]
      c11_cfg
      -- Block 2: if (r == 0) free(n);
      iapply wp_expr_ro a1 _ [.stmt a1 (.branch 1 0)]
      iapply wpΔ_binOp_ro a1 .eq tInt _ _ (.ofInt tInt (x.refs - 1)) (.ofInt tInt 0)
        (.ofInt tInt (if (x.refs - 1) == 0 then 1 else 0)) _ iprop(True)
        (evalTermBinOp_eq_int (x.refs - 1) 0 hrm1_range (by decide))
        $$ HvarR' [] [] [] [Hm H0'' H1'' H2 H3 H4 H5 H6 H7 H8 HvarP'' HΦ]
      · itrivial
      · iapply hloadR1
      · iintro _; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
        · itrivial
      · iintro HvarR1 _
        by_cases h1 : x.refs = 1
        · simp only [h1, show ((1 - 1 : Int) == 0) = true from rfl, ↓reduceIte] at *
          dsimp only [finish]
          iapply wp_resume_branch_true a1 1 0 (.ofInt tInt 1) [] (fun _ => rfl)
          iintro !>
          -- Block 1: free((void *)n); (inside empty scope 6)
          let a1t : Activation := { a1 with scopes := ⟨6, []⟩ :: a1.scopes }
          have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := hfn1
          have hloadP1t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdN 5) (.ofPtr x.ptr)
              (C11.IrisLogic.Var slP (.specified (.ptr x.ptr))) := by
            simpa only [hdP] using C11.IrisLogic.roEval_load_var_ptr a1t slP qNone tNode x.ptr
              nodeUnrefFun htP hfn1t (by rw [hdP]; rfl) (by rw [hdP]; rfl)
          iapply wp_transfer_enter_empty a1 1 6 nodeUnrefFun nodeUnrefFun.blocks[1] nodeUnrefFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
          iintro !> !>
          c11_cfg
          iapply wp_term_free
          iintro !>
          iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
          iintro !>
          have hbf := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [.expr a1t (.convPtr .void), .expr a1t .free, .stmt a1t (.next 0)] (.expr a1t (tLdN 5) [])
          rw [plugList_expr] at hbf
          simp only [qNone_eq]
          iapply hbf
          iapply wpΔ_erase
          iapply C11.IrisLogic.wpΔ_wand $$ [HvarP''] [Hm H0'' H1'' H2 H3 H4 H5 H6 H7 H8 HvarR1 HΦ]
          · dsimp only [NodeEntry.ptr] at hloadP1t ⊢; iapply hloadP1t $$ HvarP''
          · iintro %v ⟨%hv', HvarP'''⟩
            subst hv'
            dsimp only [finish]
            have hneX0' : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
            have hcvVoid : ∀ m, C11.requireLive m x.aid = .ok x.am →
                C11.convPtr G.prog.tagEnv m .void (nodePtr x.aid tNode []) = .ok (nodePtr x.aid tNode []) := by
              intro m hreq; rw [hprog]
              have hdom : C11.resolveDomain sceneTagEnv (.single tNode []) = some ⟨0, tNode, 56, 1⟩ := by decide
              have hpath : C11.resolvePath sceneTagEnv tNode [] = some (0, tNode) := by decide
              simp [C11.convPtr, nodePtr, hreq, hdom, hpath,
                show C11.alignof sceneTagEnv .void = 1 by decide,
                show C11.isCharacterType .void = false by decide,
                show C11.typesCompatible tNode .void = false by decide]
              rfl
            iapply C11.IrisLogic.wp_step_det_slice hneX0' rfl (fun σ hp _ hreq => by
              have hcv' := hcvVoid σ.mem hreq
              simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcv', finish]
              rfl) $$ H0''
            iintro !> H0''
            have hsz_x : x.am.size = 56 := hv.size_eq
            have hpx : nodePtr x.aid tNode [] = C11.initialHeapPtr x.aid (some tNode) x.am.size := by
              rw [hsz_x]; rfl
            ihave Hfb : FullBlock x.aid x.am (.planned tNode) $$ [H0'' H1'' H2 H3 H4 H5 H6 H7 H8]
            · iapply nodeFields_to_fullBlock hprog (rootTy := tNode) (basePath := [])
                (id := x.id) (refs := 0) (st := x.st) (act := x.act)
                (parent := parent) (first := first) (last := last) (prev := prev) (next := next)
              unfold NodeFields
              isplitr; · ipureintro; exact ⟨hv, hid, by decide, hst, hact⟩
              · rw [show (1 - 1 : Int) = 0 from rfl] at *
                iframe H0'' H1'' H2 H3 H4 H5 H6 H7 H8
            simp only [loaded_ofPtr]
            iapply wp_free a1t (nodePtr x.aid tNode []) tNode x.aid x.am (.planned tNode) [.stmt a1t (.next 0)]
              (by omega) (by rw [hprog]; change C11.sizeof sceneTagEnv tNode > 0; rw [node_sizeof]; decide) hpx
              $$ [Hm] Hfb
            · iexact Hm
            · iintro !>
              dsimp only [finish]
              c11_cfg
              iapply wp_transfer_pop_empty a1t 6 [⟨5, [(6, slR.aid)]⟩] (.block 0) [] nodeUnrefFun [] hfn1t rfl rfl (by simp [a1t, a1, C11.Activation.scopePath, C11.commonPrefixLen])
              iintro !>
              iapply C11.IrisLogic.wp_transfer_pop_var a1 5 slR [] [] (.block 0) [] nodeUnrefFun []
                (.specified (.int tInt (1 - 1))) hfn1 (by simp [a1, hdR]) rfl (Nat.zero_lt_one) $$ HvarR1
              iintro !>
              iapply wp_transfer_pop_empty ⟨some 3, [⟨5, []⟩], [(5, slP.aid)]⟩ 5 [] (.block 0) [] nodeUnrefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
              iintro !>
              c11_cfg
              iapply C11.IrisLogic.wp_transfer_ret_var a0 slP [] .unit [] nodeUnrefFun
                (.specified (.ptr (nodePtr x.aid tNode []))) hfn0 rfl (by simp [a0, hdP]) $$ HvarP'''
              iintro !>
              c11_cfg
              c11_val
              iapply HΦ; iempintro
        · have hz : ((x.refs - 1) == 0) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [hz, Bool.false_eq_true, ↓reduceIte, h1] at *
          dsimp only [finish]
          iapply wp_resume_branch_false a1 1 0 (.ofInt tInt 0) [] (fun _ => rfl)
          iintro !>
          iapply C11.IrisLogic.wp_transfer_pop_var a1 5 slR [] [] (.block 0) [] nodeUnrefFun []
            (.specified (.int tInt (x.refs - 1))) hfn1 (by simp [a1, hdR]) rfl (Nat.zero_lt_one) $$ HvarR1
          iintro !>
          iapply wp_transfer_pop_empty ⟨some 3, [⟨5, []⟩], [(5, slP.aid)]⟩ 5 [] (.block 0) [] nodeUnrefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          c11_cfg
          iapply C11.IrisLogic.wp_transfer_ret_var a0 slP [] .unit [] nodeUnrefFun
            (.specified (.ptr (nodePtr x.aid tNode []))) hfn0 rfl (by simp [a0, hdP]) $$ HvarP''
          iintro !>
          c11_cfg
          c11_val
          iapply HΦ
          isplitl [Hm]
          · iexact Hm
          · isplitr; · ipureintro; exact ⟨hv, hid, hrm1_range, hst, hact⟩
            · iframe H0'' H1'' H2 H3 H4 H5 H6 H7 H8

-- -------------------------------------------------------------------------
-- Spec 3: `scene_init(struct Scene *s)`
-- -------------------------------------------------------------------------

theorem scene_init_spec (hprog : G.prog = sceneMemSafetyProg)
    (aidS : AllocId) (amS : AllocMeta)
    (horigS : amS.origin = .declared tScene) (hdurS : amS.duration = .automatic)
    (hszS : amS.size = 56) (halS : amS.align = 8) (hroS : amS.readOnly = false) :
    ∀ (Φ : Val → IProp GF),
      Slice (GF := GF) aidS 0 1 amS (.declared tScene) (List.replicate 56 .unspec) -∗
      (SceneInv (GF := GF) aidS amS [] -∗ Φ .unit) -∗
      WP (ExecExpr.bindParams 0 [(1, pScene, .ofPtr (C11.initialDeclaredPtr aidS tScene))] [] 9 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszPS8 : C11.sizeof G.prog.tagEnv pScene = 8 := by rw [hprog]; exact pScene_sizeof
  have hencPS : C11.encodeObj G.prog.tagEnv pScene (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) =
      some (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)) := encodeObj_ptr_ok G.prog.tagEnv tScene _
  have hlenPS : (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)).length = 8 := C11.encodePtr_length _
  have hrepPS : C11.Represents G.prog.tagEnv pScene (C11.encodePtr (C11.initialDeclaredPtr aidS tScene))
      (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) :=
    Examples.Common.represents_ptr_ok G.prog.tagEnv tScene _ hszPS8
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS, halS, hroS⟩
  iintro HsS HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 0 1 pScene (.ofPtr (C11.initialDeclaredPtr aidS tScene))
    (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) [] [] 9 [] []
    (C11.encodePtr _) rfl (by omega) hencPS (by omega) hrepPS
  iintro !> %slP %⟨hdP, htP, _hroP⟩ HvarP
  iapply wp_bindParams_nil_any 0 [(1, slP.aid)] 9 [] []
  iintro !>
  let a0 : Activation := ⟨some 0, [], [(1, slP.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneInitFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 9 1 sceneInitFun sceneInitFun.blocks[9] sceneInitFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sceneInitFun, sceneMemSafetyProg_fn_scene_init, List.getElem_cons_zero]
  c11_step
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(1, slP.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneInitFun := by rw [hprog]; rfl
  have hloadS1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdS 1)
      (.ofPtr (C11.initialDeclaredPtr aidS tScene))
      (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene)))) := by
    simpa only [hdP] using C11.IrisLogic.roEval_load_var_ptr a1 slP qNone tScene
      (C11.initialDeclaredPtr aidS tScene) sceneInitFun htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
  icases fullBlock_unspec56_to_slices aidS amS (.declared tScene) $$ HsS
    with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
  have hneU4 : (List.replicate 4 MemByte.unspec).length > 0 := by decide
  have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
  -- Local shorthand to step each of the 9 init blocks
  have stepInitInt : ∀ (pc pc' ord off : Nat) (n : Int) (offW : Nat) (bsW : List MemByte)
      (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
      (hn : C11.inRange tInt n = true) (hne : bsW.length > 0)
      (hblk : sceneInitFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) (nodeFldName ord)) (tIntV n)) pc' }),
      C11.IrisLogic.Var (GF := GF) slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
      Slice aidS offW 1 amS (.declared tScene) bsW -∗
      Slice aidS off 1 amS (.declared tScene) (List.replicate 4 .unspec) -∗
      (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
       Slice aidS offW 1 amS (.declared tScene) bsW -∗
       Slice aidS off 1 amS (.declared tScene) (encodeInt tInt n) -∗
       WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro pc pc' ord off n offW bsW hord hrp hn hne hblk
    iintro HvarP HsW Hs Hk
    iapply wp_transfer_block a1 pc [] sceneInitFun _ hfn1 hblk rfl; iintro !>
    iapply wp_stmt_eval a1 pc pc' _ [] sceneInitFun _ hfn1 hblk rfl; iintro !>
    iapply wp_node_init_int hprog a1 [.stmt a1 (.next pc')] hvS ord off n hord hrp hn
      (tNf (tRoot (tLdS 1)) (nodeFldName ord)) (tIntV n)
      iprop(C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
            Slice aidS offW 1 amS (.declared tScene) bsW) iprop(True)
      $$ [HvarP HsW] [] Hs [] [] [Hk]
    · iframe HvarP HsW
    · itrivial
    · iintro ⟨HvarP', HsW'⟩
      iapply eval_scene_root_fld_ro hprog hvS ord hord offW bsW hne hloadS1 $$ HvarP' HsW' []
      iintro HvarP'' HsW''; isplitr; · ipureintro; rfl
      · iframe HvarP'' HsW''
    · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro ⟨HvarP', HsW'⟩ _ Hs'
      dsimp only [finish]; c11_cfg
      iapply Hk $$ HvarP' HsW' Hs'
  have stepInitNull : ∀ (pc pc' ord off : Nat) (offW : Nat) (bsW : List MemByte)
      (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
      (hne : bsW.length > 0)
      (hblk : sceneInitFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) (nodeFldName ord)) tNullN) pc' }),
      C11.IrisLogic.Var (GF := GF) slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
      Slice aidS offW 1 amS (.declared tScene) bsW -∗
      Slice aidS off 1 amS (.declared tScene) (List.replicate 8 .unspec) -∗
      (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
       Slice aidS offW 1 amS (.declared tScene) bsW -∗
       WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr .null)) -∗
       WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro pc pc' ord off offW bsW hord hrp hne hblk
    iintro HvarP HsW Hs Hk
    iapply wp_transfer_block a1 pc [] sceneInitFun _ hfn1 hblk rfl; iintro !>
    iapply wp_stmt_eval a1 pc pc' _ [] sceneInitFun _ hfn1 hblk rfl; iintro !>
    iapply wp_node_init_ptr hprog a1 [.stmt a1 (.next pc')] hvS ord off .null hord hrp
      (tNf (tRoot (tLdS 1)) (nodeFldName ord)) tNullN
      iprop(C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
            Slice aidS offW 1 amS (.declared tScene) bsW) iprop(True)
      $$ [HvarP HsW] [] Hs [] [] [Hk]
    · iframe HvarP HsW
    · itrivial
    · iintro ⟨HvarP', HsW'⟩
      iapply eval_scene_root_fld_ro hprog hvS ord hord offW bsW hne hloadS1 $$ HvarP' HsW' []
      iintro HvarP'' HsW''; isplitr; · ipureintro; rfl
      · iframe HvarP'' HsW''
    · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro ⟨HvarP', HsW'⟩ _ Hw'
      dsimp only [finish]; c11_cfg
      iapply Hk $$ HvarP' HsW' Hw'
  iapply stepInitInt 9 8 0 0 0 4 _ (by decide) (by decide) ir0 hneU4 rfl $$ HvarP H1 H0
  iintro HvarP H1 H0
  iapply stepInitInt 8 7 1 4 1 0 _ (by decide) (by decide) ir1 hne0 rfl $$ HvarP H0 H1
  iintro HvarP H0 H1
  iapply stepInitInt 7 6 2 8 0 0 _ (by decide) (by decide) ir0 hne0 rfl $$ HvarP H0 H2
  iintro HvarP H0 H2
  iapply stepInitInt 6 5 3 12 0 0 _ (by decide) (by decide) ir0 hne0 rfl $$ HvarP H0 H3
  iintro HvarP H0 H3
  iapply stepInitNull 5 4 4 16 0 _ (by decide) (by decide) hne0 rfl $$ HvarP H0 H4
  iintro HvarP H0 H4
  iapply stepInitNull 4 3 5 24 0 _ (by decide) (by decide) hne0 rfl $$ HvarP H0 H5
  iintro HvarP H0 H5
  iapply stepInitNull 3 2 6 32 0 _ (by decide) (by decide) hne0 rfl $$ HvarP H0 H6
  iintro HvarP H0 H6
  iapply stepInitNull 2 1 7 40 0 _ (by decide) (by decide) hne0 rfl $$ HvarP H0 H7
  iintro HvarP H0 H7
  iapply stepInitNull 1 0 8 48 0 _ (by decide) (by decide) hne0 rfl $$ HvarP H0 H8
  iintro HvarP H0 H8
  iapply wp_transfer_pop_empty a1 1 [] (.block 0) [] sceneInitFun [] hfn1 rfl rfl (Nat.zero_lt_one)
  iintro !>
  c11_cfg
  iapply C11.IrisLogic.wp_transfer_ret_var a0 slP [] .unit [] sceneInitFun
    (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) hfn0 rfl (by simp [a0, hdP]) $$ HvarP
  iintro !>
  c11_cfg
  c11_val
  iapply HΦ
  unfold SceneInv NodeFields DLLSeg
  iexists .null, .null
  isplitr; · ipureintro; simp
  · isplitl [H0 H1 H2 H3 H4 H5 H6 H7 H8]
    · isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
      · iframe H0 H1 H2 H3 H4 H5 H6 H7 H8
    · ipureintro; exact ⟨rfl, rfl⟩

-- -------------------------------------------------------------------------
-- Spec 4: `node_new(int id)`
-- -------------------------------------------------------------------------

theorem node_new_spec (hprog : G.prog = sceneMemSafetyProg)
    (id : Int) (hid : C11.inRange tInt id = true) :
    ∀ (Φ : Val → IProp GF),
      ((∀ v,
        (⌜v = .ofPtr .null⌝ ∨
         ∃ x : NodeEntry,
           ⌜v = .ofPtr x.ptr ∧ x.id = id ∧ x.refs = 1 ∧ x.st = 0 ∧ x.act = 0 ∧
            x.first = .null ∧ x.last = .null⌝ ∗
           HeapNode (GF := GF) x .null .null .null .null .null) -∗ Φ v)) -∗
      WP (ExecExpr.bindParams 1 [(2, .int tInt, .ofInt tInt id)] [] 13 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hszN56 : C11.sizeof G.prog.tagEnv tNode = 56 := by rw [hprog]; exact node_sizeof
  have halN8 : C11.alignof G.prog.tagEnv tNode = 8 := by rw [hprog]; exact node_alignof
  have hencI : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt id)) = some (encodeInt tInt id) :=
    encodeObj_int_ok G.prog.tagEnv id hid
  have hlenI : (encodeInt tInt id).length = 4 := encodeInt_length tInt id
  have hrepI : C11.Represents G.prog.tagEnv (.int tInt) (encodeInt tInt id) (.specified (.int tInt id)) :=
    represents_int_ok G.prog.tagEnv id hid
  iintro HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 1 2 (.int tInt) (.ofInt tInt id) (.specified (.int tInt id))
    [] [] 13 [] [] (encodeInt tInt id) rfl (by omega) hencI (by omega) hrepI
  iintro !> %slId %⟨hdId, htId, _hroId⟩ HvarId
  iapply wp_bindParams_nil_any 1 [(2, slId.aid)] 13 [] []
  iintro !>
  let a0 : Activation := ⟨some 1, [], [(2, slId.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 13 2 nodeNewFun nodeNewFun.blocks[13] nodeNewFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeNewFun, sceneMemSafetyProg_fn_node_new, List.getElem_cons_zero, qNone_eq]
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 2 3 pNode [] [] (.block 13) [] (by omega)
  iintro !> %slN %⟨hdN, htN, _hroN⟩ HrawN
  c11_cfg
  let a1 : Activation := ⟨some 1, [⟨2, [(3, slN.aid)]⟩], [(2, slId.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := by rw [hprog]; rfl
  have hloadId1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdI 2) (.ofInt tInt id)
      (C11.IrisLogic.Var slId (.specified (.int tInt id))) := by
    simpa only [hdId] using C11.IrisLogic.roEval_load_var_int a1 slId tInt id
      nodeNewFun htId hfn1 (by rw [hdId]; rfl) (by rw [hdId]; rfl)
  -- Block 13: struct Node *n = malloc(sizeof(struct Node));
  iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
  iintro !>
  iapply wp_malloc_nondet a1 tNode 56 8 [.expr a1 (.convPtr tNode), .stmt a1 (.initDecl 3 12)]
    (by decide) (by decide) (by rw [hszN56]; decide) (by rw [hszN56]; omega) (by rw [halN8]; decide)
  iintro !>
  isplit
  · -- Branch A: malloc returned NULL -> return NULL
    dsimp only [finish]
    iapply wp_step_det_pure rfl (fun σ _ _ => by
      simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]; rfl)
    iintro !>
    have hresN := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slN 12 nodeNewFun
      (.specified (.ptr .null)) (C11.encodePtr .null) []
      hfn1 (by rw [hdN]; rfl) (by rw [hdN, htN]; rfl)
      (by rw [htN]; exact encodeObj_ptr_ok G.prog.tagEnv tNode .null)
      (by rw [htN, C11.encodePtr_length]; omega)
      (by rw [htN]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode .null hszP8)
    rw [hdN] at hresN
    iapply hresN $$ HrawN
    iintro !> HvarN
    have hloadN1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 3) (.ofPtr .null)
        (C11.IrisLogic.Var slN (.specified (.ptr .null))) := by
      simpa only [hdN] using C11.IrisLogic.roEval_load_var_ptr a1 slN qNone tNode .null
        nodeNewFun htN hfn1 (by rw [hdN]; rfl) (by rw [hdN]; rfl)
    -- Block 12: if (n == NULL) return NULL;
    c11_cfg
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 11 10)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 3) []) (.expr a1 (.convPtr tNode tNullN) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append, tNullN] at hb ⊢
    simp only [qNone_eq]
    iapply hb
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 3) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var slN (.specified (.ptr .null))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu
    dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HvarN] [] [HvarId HΦ]
    · iapply hloadN1 $$ HvarN
    · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HvarN'⟩ %hv2
      subst hv1 hv2
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]
        rfl)
      iintro !>
      iapply C11.IrisLogic.wpΔ_val
      dsimp only [finish]
      iapply wp_resume_branch_true a1 11 10 (.ofInt tInt 1) [] (fun _ => rfl)
      iintro !>
      -- Block 11: return NULL; (inside empty scope 3)
      let a1t : Activation := { a1 with scopes := ⟨3, []⟩ :: a1.scopes }
      have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := hfn1
      iapply wp_transfer_enter_empty a1 11 3 nodeNewFun nodeNewFun.blocks[11] nodeNewFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
      iintro !> !>
      c11_cfg
      iapply wp_term_val a1t (.ofPtr .null) _
      iintro !>
      dsimp only [finish, a1t, a1]
      c11_cfg
      iapply C11.IrisLogic.wp_transfer_pop_var a1 2 slN [] [] (.ret (.ofPtr .null)) [] nodeNewFun []
        (.specified (.ptr .null)) hfn1 (by simp [a1, hdN]) rfl (Nat.zero_lt_one) $$ HvarN'
      iintro !>
      iapply wp_transfer_pop_empty ⟨some 1, [⟨2, []⟩], [(2, slId.aid)]⟩ 2 [] (.ret (.ofPtr .null)) [] nodeNewFun [] hfn1 rfl rfl (Nat.zero_lt_one)
      iintro !>
      iapply C11.IrisLogic.wp_transfer_ret_var a0 slId [] (.ofPtr .null) [] nodeNewFun
        (.specified (.int tInt id)) hfn0 rfl (by simp [a0, hdId]) $$ HvarId
      iintro !>
      c11_cfg
      c11_val
      iapply HΦ
      ileft; ipureintro; rfl
  · -- Branch B: malloc succeeded -> initialize all 9 fields and return `x.ptr`
    iintro %aidH %pH %amH %⟨hpH_eq, hdurH, horigH, hszH, halH, hroH⟩ HmH HsH
    dsimp only [finish]
    have hvH : NodeOriginValid tNode [] (.planned tNode) amH :=
      .inl ⟨rfl, rfl, rfl, horigH, hdurH, hszH, halH, hroH⟩
    have hpH_node : pH = nodePtr aidH tNode [] := hpH_eq
    have hcvH : ∀ m, C11.requireLive m aidH = .ok amH →
        C11.convPtr G.prog.tagEnv m tNode pH = .ok pH := by
      intro m hreq
      rw [show G.prog.tagEnv = sceneTagEnv by rw [hprog], hpH_eq]
      have hdomN : C11.resolveDomain sceneTagEnv (.single tNode []) = some ⟨0, tNode, 56, 1⟩ := by decide
      have hrpN : C11.resolvePath sceneTagEnv tNode [] = some (0, tNode) := by decide
      simp [C11.convPtr, C11.initialHeapPtr, hreq, hdomN, hrpN, node_alignof,
        show C11.isCharacterType tNode = false by decide,
        show C11.typesCompatible tNode tNode = true by decide]
      rfl
    iapply C11.IrisLogic.wp_step_det_slice (by decide : (List.replicate 56 MemByte.unspec).length > 0) rfl
      (fun σ hp _ hreq => by
        have hcv' := hcvH σ.mem hreq
        simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcv', finish]
        rfl) $$ HsH
    iintro !> HsH
    have hresN := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slN 12 nodeNewFun
      (.specified (.ptr pH)) (C11.encodePtr pH) []
      hfn1 (by rw [hdN]; rfl) (by rw [hdN, htN]; rfl)
      (by rw [htN]; exact encodeObj_ptr_ok G.prog.tagEnv tNode pH)
      (by rw [htN, C11.encodePtr_length]; omega)
      (by rw [htN]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode pH hszP8)
    rw [hdN] at hresN
    iapply hresN $$ HrawN
    iintro !> HvarN
    have hloadN1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 3) (.ofPtr pH)
        (C11.IrisLogic.Var slN (.specified (.ptr pH))) := by
      simpa only [hdN] using C11.IrisLogic.roEval_load_var_ptr a1 slN qNone tNode pH
        nodeNewFun htN hfn1 (by rw [hdN]; rfl) (by rw [hdN]; rfl)
    icases fullBlock_unspec56_to_slices aidH amH (.planned tNode) $$ HsH
      with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
    have hneU4 : (List.replicate 4 MemByte.unspec).length > 0 := by decide
    have hne0 : (encodeInt tInt id).length > 0 := by rw [encodeInt_length]; decide
    -- Block 12: if (n == NULL) -> false
    c11_cfg
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 11 10)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 3) []) (.expr a1 (.convPtr tNode tNullN) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append, tNullN] at hb ⊢
    simp only [qNone_eq]
    iapply hb
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 3) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr pH⌝ ∗ C11.IrisLogic.Var slN (.specified (.ptr pH))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu
    dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HvarN] [] [HmH H0 H1 H2 H3 H4 H5 H6 H7 H8 HvarId HΦ]
    · iapply hloadN1 $$ HvarN
    · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HvarN'⟩ %hv2
      subst hv1 hv2
      have hcmp0 := nodePtr_cmp_null hprog (aid := aidH) hvH .eq (.inl rfl)
      iapply C11.IrisLogic.wpΔ_step_det_slice hneU4 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
        have hc' := hcmp0 σ.mem hreq
        rw [← hpH_node] at hc'
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]
        rfl) $$ H0
      iintro !> H0
      iapply C11.IrisLogic.wpΔ_val
      dsimp only [finish]
      iapply wp_resume_branch_false a1 11 10 (.ofInt tInt 0) [] (fun _ => rfl)
      iintro !>
      -- Rewrite `pH` to `nodePtr aidH tNode []` for field helpers
      rw [hpH_node] at *
      have hloadN1' : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 3) (.ofPtr (nodePtr aidH tNode []))
          (C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode [])))) := by
        simpa only [hdN] using C11.IrisLogic.roEval_load_var_ptr a1 slN qNone tNode (nodePtr aidH tNode [])
          nodeNewFun htN hfn1 (by rw [hdN]; rfl) (by rw [hdN]; rfl)
      -- Block 10: n->id = id;
      c11_cfg
      simp only [qNone_eq]
      iapply wp_node_init_int hprog a1 [.stmt a1 (.next 9)] hvH 0 0 id (by decide) (by decide) hid
        (tNf (tLdN 3) "id") (tLdI 2)
        iprop(C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode []))) ∗
              Slice aidH 4 1 amH (.planned tNode) (List.replicate 4 .unspec))
        (C11.IrisLogic.Var slId (.specified (.int tInt id)))
        $$ [HvarN' H1] HvarId H0 [] [] [HmH H2 H3 H4 H5 H6 H7 H8 HΦ]
      · iframe HvarN' H1
      · iintro ⟨HvarN1, H1'⟩
        rw [show "id" = nodeFldName 0 from rfl]
        iapply eval_local_node_fld_ro_q hprog (did := 3) hvH 0 (by decide) 4 _ hneU4 hloadN1' $$ HvarN1 H1' []
        iintro HvarN2 H1''; isplitr; · ipureintro; rfl
        · iframe HvarN2 H1''
      · iapply hloadId1
      · iintro ⟨HvarN', H1⟩ HvarId' H0
        dsimp only [finish]; c11_step
        have stepInitInt : ∀ (pc pc' ord off : Nat) (n : Int)
            (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
            (hn : C11.inRange tInt n = true)
            (hblk : nodeNewFun.blocks[pc]? = some { scopes := [2], instr := .eval (.store (.int tInt) (tNf (tLdN 3) (nodeFldName ord)) (tIntV n)) pc' }),
            C11.IrisLogic.Var (GF := GF) slN (.specified (.ptr (nodePtr aidH tNode []))) -∗
            Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
            Slice aidH off 1 amH (.planned tNode) (List.replicate 4 .unspec) -∗
            (C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode []))) -∗
             Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
             Slice aidH off 1 amH (.planned tNode) (encodeInt tInt n) -∗
             WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
            WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
          intro pc pc' ord off n hord hrp hn hblk
          iintro HvarP HsW Hs Hk
          iapply wp_transfer_block a1 pc [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_stmt_eval a1 pc pc' _ [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_node_init_int hprog a1 [.stmt a1 (.next pc')] hvH ord off n hord hrp hn
            (tNf (tLdN 3) (nodeFldName ord)) (tIntV n)
            iprop(C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode []))) ∗
                  Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id)) iprop(True)
            $$ [HvarP HsW] [] Hs [] [] [Hk]
          · iframe HvarP HsW
          · itrivial
          · iintro ⟨HvarP', HsW'⟩
            iapply eval_local_node_fld_ro_q hprog hvH ord hord 0 _ hne0 hloadN1' $$ HvarP' HsW' []
            iintro HvarP'' HsW''; isplitr; · ipureintro; rfl
            · iframe HvarP'' HsW''
          · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro ⟨HvarP', HsW'⟩ _ Hs'
            dsimp only [finish]; c11_cfg
            iapply Hk $$ HvarP' HsW' Hs'
        have stepInitNull : ∀ (pc pc' ord off : Nat)
            (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
            (hblk : nodeNewFun.blocks[pc]? = some { scopes := [2], instr := .eval (.store pNode (tNf (tLdN 3) (nodeFldName ord)) tNullN) pc' }),
            C11.IrisLogic.Var (GF := GF) slN (.specified (.ptr (nodePtr aidH tNode []))) -∗
            Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
            Slice aidH off 1 amH (.planned tNode) (List.replicate 8 .unspec) -∗
            (C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode []))) -∗
             Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
             WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] ord) pNode 1 (.specified (.ptr .null)) -∗
             WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
            WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
          intro pc pc' ord off hord hrp hblk
          iintro HvarP HsW Hs Hk
          iapply wp_transfer_block a1 pc [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_stmt_eval a1 pc pc' _ [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_node_init_ptr hprog a1 [.stmt a1 (.next pc')] hvH ord off .null hord hrp
            (tNf (tLdN 3) (nodeFldName ord)) tNullN
            iprop(C11.IrisLogic.Var slN (.specified (.ptr (nodePtr aidH tNode []))) ∗
                  Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id)) iprop(True)
            $$ [HvarP HsW] [] Hs [] [] [Hk]
          · iframe HvarP HsW
          · itrivial
          · iintro ⟨HvarP', HsW'⟩
            iapply eval_local_node_fld_ro_q hprog hvH ord hord 0 _ hne0 hloadN1' $$ HvarP' HsW' []
            iintro HvarP'' HsW''; isplitr; · ipureintro; rfl
            · iframe HvarP'' HsW''
          · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro ⟨HvarP', HsW'⟩ _ Hw'
            dsimp only [finish]; c11_cfg
            iapply Hk $$ HvarP' HsW' Hw'
        iapply stepInitInt 9 8 1 4 1 (by decide) (by decide) ir1 rfl $$ HvarN' H0 H1
        iintro HvarN' H0 H1
        iapply stepInitInt 8 7 2 8 0 (by decide) (by decide) ir0 rfl $$ HvarN' H0 H2
        iintro HvarN' H0 H2
        iapply stepInitInt 7 6 3 12 0 (by decide) (by decide) ir0 rfl $$ HvarN' H0 H3
        iintro HvarN' H0 H3
        iapply stepInitNull 6 5 4 16 (by decide) (by decide) rfl $$ HvarN' H0 H4
        iintro HvarN' H0 H4
        iapply stepInitNull 5 4 5 24 (by decide) (by decide) rfl $$ HvarN' H0 H5
        iintro HvarN' H0 H5
        iapply stepInitNull 4 3 6 32 (by decide) (by decide) rfl $$ HvarN' H0 H6
        iintro HvarN' H0 H6
        iapply stepInitNull 3 2 7 40 (by decide) (by decide) rfl $$ HvarN' H0 H7
        iintro HvarN' H0 H7
        iapply stepInitNull 2 1 8 48 (by decide) (by decide) rfl $$ HvarN' H0 H8
        iintro HvarN' H0 H8
        -- Block 1: return n;
        c11_cfg
        iapply wp_expr_ro a1 _ [.stmt a1 .ret]
        simp only [qNone_eq]
        iapply C11.IrisLogic.wpΔ_wand $$ [HvarN'] [HmH H0 H1 H2 H3 H4 H5 H6 H7 H8 HvarId' HΦ]
        · iapply hloadN1' $$ HvarN'
        · iintro %v ⟨%hv', HvarN''⟩; subst hv'; dsimp only [finish]
          c11_cfg
          iapply C11.IrisLogic.wp_transfer_pop_var a1 2 slN [] [] (.ret (.ofPtr (nodePtr aidH tNode []))) [] nodeNewFun []
            (.specified (.ptr (nodePtr aidH tNode []))) hfn1 (by simp [a1, hdN]) rfl (Nat.zero_lt_one) $$ HvarN''
          iintro !>
          iapply wp_transfer_pop_empty ⟨some 1, [⟨2, []⟩], [(2, slId.aid)]⟩ 2 [] (.ret (.ofPtr (nodePtr aidH tNode []))) [] nodeNewFun [] hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply C11.IrisLogic.wp_transfer_ret_var a0 slId [] (.ofPtr (nodePtr aidH tNode [])) [] nodeNewFun
            (.specified (.int tInt id)) hfn0 rfl (by simp [a0, hdId]) $$ HvarId'
          iintro !>
          c11_cfg
          c11_val
          let x : NodeEntry := ⟨aidH, amH, id, 1, 0, 0, .null, .null⟩
          iapply HΦ
          iright; iexists x
          isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          · unfold HeapNode NodeFields
            isplitl [HmH]; · dsimp only [x, NodeEntry.ptr]; iexact HmH
            isplitr; · ipureintro; exact ⟨hvH, hid, ir1, ir0, ir0⟩
            · iframe H0 H1 H2 H3 H4 H5 H6 H7 H8

-- -------------------------------------------------------------------------
-- Spec 5: `attach_last(struct Node *parent, struct Node *n)`
-- -------------------------------------------------------------------------

theorem attach_last_spec (hprog : G.prog = sceneMemSafetyProg)
    {aidPar : AllocId} {rootPar : CType} {pathPar : ObjPath} {Epar : EffTypeState} {amPar : AllocMeta}
    {idP refsP stP actP : Int} {parPar first last prevP nextP : PtrVal}
    (xs : List NodeEntry) (z : NodeEntry) :
    let first' := if xs.isEmpty then z.ptr else first
    ∀ (Φ : Val → IProp GF),
      NodeFields (GF := GF) aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar first last prevP nextP -∗
      DLLSeg (GF := GF) (nodePtr aidPar rootPar pathPar) .null first last .null xs -∗
      HeapNode (GF := GF) z .null z.first z.last .null .null -∗
      (NodeFields aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar first' z.ptr prevP nextP -∗
       DLLSeg (nodePtr aidPar rootPar pathPar) .null first' z.ptr .null (xs ++ [z]) -∗
       Φ .unit) -∗
      WP (ExecExpr.bindParams 4
          [(7, pNode, .ofPtr (nodePtr aidPar rootPar pathPar)), (8, pNode, .ofPtr z.ptr)] [] 8 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro first' Φ
  let pPar := nodePtr aidPar rootPar pathPar
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hencPar : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr pPar)) = some (C11.encodePtr pPar) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode pPar
  have hencZ : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr z.ptr)) = some (C11.encodePtr z.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode z.ptr
  have hlenP : ∀ p, (C11.encodePtr p).length = 8 := C11.encodePtr_length
  have hrepP : ∀ p, C11.Represents G.prog.tagEnv pNode (C11.encodePtr p) (.specified (.ptr p)) :=
    fun p => Examples.Common.represents_ptr_ok G.prog.tagEnv tNode p hszP8
  unfold HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    Hseg ⟨HmZ, %⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩, HZ0, HZ1, HZ2, HZ3, HZ4, HZ5, HZ6, HZ7, HZ8⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneZ0 : (encodeInt tInt z.id).length > 0 := by rw [encodeInt_length]; decide
  iapply C11.IrisLogic.wp_bindParams_cons_var 4 7 pNode (.ofPtr pPar) (.specified (.ptr pPar))
    [(8, pNode, .ofPtr z.ptr)] [] 8 [] [] (C11.encodePtr pPar) rfl (by omega) hencPar (by rw [hlenP]; omega) (hrepP pPar)
  iintro !> %sl1 %⟨hd1, ht1, _hro1⟩ Hvar1
  iapply C11.IrisLogic.wp_bindParams_cons_var 4 8 pNode (.ofPtr z.ptr) (.specified (.ptr z.ptr))
    [] [(7, sl1.aid)] 8 [] [] (C11.encodePtr z.ptr) rfl (by omega) hencZ (by rw [hlenP]; omega) (hrepP z.ptr)
  iintro !> %sl2 %⟨hd2, ht2, _hro2⟩ Hvar2
  iapply wp_bindParams_nil_any 4 [(8, sl2.aid), (7, sl1.aid)] 8 [] []
  iintro !>
  let a0 : Activation := ⟨some 4, [], [(8, sl2.aid), (7, sl1.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 8 7 attachLastFun attachLastFun.blocks[8] attachLastFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [attachLastFun, sceneMemSafetyProg_fn_attach_last, List.getElem_cons_zero, qNone_eq]
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 7 9 pNode [] [] (.block 8) [] (by omega)
  iintro !> %slPr %⟨hdPr, htPr, _hroPr⟩ HrawPr
  c11_cfg
  let a1 : Activation := ⟨some 4, [⟨7, [(9, slPr.aid)]⟩], [(8, sl2.aid), (7, sl1.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := by rw [hprog]; rfl
  have hload1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 7) (.ofPtr pPar)
      (C11.IrisLogic.Var sl1 (.specified (.ptr pPar))) := by
    simpa only [hd1] using C11.IrisLogic.roEval_load_var_ptr a1 sl1 qNone tNode pPar
      attachLastFun ht1 hfn1 (by rw [hd1]; rfl) (by rw [hd1]; rfl)
  have hload2 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 8) (.ofPtr z.ptr)
      (C11.IrisLogic.Var sl2 (.specified (.ptr z.ptr))) := by
    simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1 sl2 qNone tNode z.ptr
      attachLastFun ht2 hfn1 (by rw [hd2]; rfl) (by rw [hd2]; rfl)
  -- Block 8: struct Node *prev = parent->last_child;
  simp only [qNone_eq]
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 9 7)]
  icases wpt_split $$ HP6 with ⟨%hroP6, HpP6⟩
  rw [show "last_child" = nodeFldName 6 from rfl]
  iapply load_node_fld_ptr_ro hprog (did := 7) hvP 6 (by decide) last 0 (encodeInt tInt idP) hneP0 hload1
    $$ Hvar1 HP0 HpP6
  iintro Hvar1 HP0 HpP6
  ihave HP6 : WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr last)) $$ [HpP6]
  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroP6
    · iexact HpP6
  dsimp only [finish, Val.ofPtr]
  have hresPr := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slPr 7 attachLastFun
    (.specified (.ptr last)) (C11.encodePtr last) []
    hfn1 (by rw [hdPr]; rfl) (by rw [hdPr, htPr]; rfl)
    (by rw [htPr]; exact encodeObj_ptr_ok G.prog.tagEnv tNode last)
    (by rw [htPr, hlenP]; omega) (by rw [htPr]; exact hrepP last)
  rw [hdPr] at hresPr
  iapply hresPr $$ HrawPr
  iintro !> HvarPr
  have hloadPr : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 9) (.ofPtr last)
      (C11.IrisLogic.Var slPr (.specified (.ptr last))) := by
    simpa only [hdPr] using C11.IrisLogic.roEval_load_var_ptr a1 slPr qNone tNode last
      attachLastFun htPr hfn1 (by rw [hdPr]; rfl) (by rw [hdPr]; rfl)
  -- Block 7: n->parent = parent;
  c11_cfg
  rw [show "parent" = nodeFldName 4 from rfl]
  dsimp only [NodeEntry.ptr] at *
  simp only [qNone_eq]
  iapply store_local_node_ptr hprog (did := 8) hvZ 4 16 .null pPar (by decide) (by decide)
    0 (encodeInt tInt z.id) hneZ0 (tLdN 7) _ hload2
    $$ Hvar2 HZ0 Hvar1 HZ4 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ5 HZ6 HZ7 HZ8 HvarPr HΦ]
  · iapply hload1
  · iintro Hvar2 HZ0 Hvar1 HZ4
    dsimp only [finish]; c11_cfg
    -- Block 6: n->next = NULL;
    rw [show "next" = nodeFldName 8 from rfl]
    simp only [qNone_eq]
    iapply store_local_node_ptr hprog (did := 8) hvZ 8 48 .null .null (by decide) (by decide)
      0 (encodeInt tInt z.id) hneZ0 tNullN iprop(True) hload2
      $$ Hvar2 HZ0 [] HZ8 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HvarPr Hvar1 HΦ]
    · itrivial
    · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro Hvar2 HZ0 _ HZ8
      dsimp only [finish]; c11_cfg
      -- Block 5: n->previous = prev;
      rw [show "previous" = nodeFldName 7 from rfl]
      simp only [qNone_eq]
      iapply store_local_node_ptr hprog (did := 8) hvZ 7 40 .null last (by decide) (by decide)
        0 (encodeInt tInt z.id) hneZ0 (tLdN 9) _ hload2
        $$ Hvar2 HZ0 HvarPr HZ7 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ8 Hvar1 HΦ]
      · iapply hloadPr
      · iintro Hvar2 HZ0 HvarPr HZ7
        dsimp only [finish]; c11_cfg
        -- Block 4: if (prev != NULL) prev->next = n; else parent->first_child = n;
        rcases List.eq_nil_or_concat xs with rfl | ⟨xs', w, hxs⟩
        · -- Empty list: `first = .null ∧ last = .null`
          simp only [DLLSeg, List.nil_append]
          icases Hseg with %⟨hf_eq, hl_eq⟩
          subst hf_eq hl_eq
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 2 3)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
          iintro !>
          have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 9) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append, tNullN] at hb ⊢
          simp only [qNone_eq]
          iapply hb
          have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 9) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var slPr (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu
          dsimp only [ExecExpr.unseqInit] at hu
          iapply hu $$ [HvarPr] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 Hvar1 Hvar2 HΦ]
          · iapply hloadPr $$ HvarPr
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HvarPr⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            simp only [Bool.true_eq_false, ↓reduceIte]
            iapply wp_resume_branch_false a1 2 3 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
            -- Block 3: parent->first_child = n; (inside empty scope 9)
            let a1e : Activation := { a1 with scopes := ⟨9, []⟩ :: a1.scopes }
            have hfn1e : a1e.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := hfn1
            have hload1e : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1e (tLdN 7) (.ofPtr pPar)
                (C11.IrisLogic.Var sl1 (.specified (.ptr pPar))) := by
              simpa only [hd1] using C11.IrisLogic.roEval_load_var_ptr a1e sl1 qNone tNode pPar
                attachLastFun ht1 hfn1e (by rw [hd1]; rfl) (by rw [hd1]; rfl)
            have hload2e : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1e (tLdN 8) (.ofPtr (nodePtr z.aid tNode []))
                (C11.IrisLogic.Var sl2 (.specified (.ptr (nodePtr z.aid tNode [])))) := by
              simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1e sl2 qNone tNode (nodePtr z.aid tNode [])
                attachLastFun ht2 hfn1e (by rw [hd2]; rfl) (by rw [hd2]; rfl)
            iapply wp_transfer_enter_empty a1 3 9 attachLastFun attachLastFun.blocks[3] attachLastFun.scopes[2] [] hfn1 rfl rfl rfl rfl rfl
            iintro !> !>
            c11_cfg
            rw [show "first_child" = nodeFldName 5 from rfl]
            simp only [qNone_eq]
            iapply store_local_node_ptr hprog (did := 7) hvP 5 24 .null (nodePtr z.aid tNode []) (by decide) (by decide)
              0 (encodeInt tInt idP) hneP0 (tLdN 8) _ hload1e
              $$ Hvar1 HP0 Hvar2 HP5 [] [HP1 HP2 HP3 HP4 HP6 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HvarPr HΦ]
            · iapply hload2e
            · iintro Hvar1 HP0 Hvar2 HP5
              dsimp only [finish]; c11_cfg
              iapply wp_transfer_pop_empty a1e 9 [⟨7, [(9, slPr.aid)]⟩] (.block 1) [] attachLastFun [7] hfn1e rfl rfl (by simp [a1e, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
              -- Block 1: parent->last_child = n;
              c11_cfg
              rw [show "last_child" = nodeFldName 6 from rfl]
              simp only [qNone_eq]
              iapply store_local_node_ptr hprog (did := 7) hvP 6 32 .null (nodePtr z.aid tNode []) (by decide) (by decide)
                0 (encodeInt tInt idP) hneP0 (tLdN 8) _ hload1
                $$ Hvar1 HP0 Hvar2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HvarPr HΦ]
              · iapply hload2
              · iintro Hvar1 HP0 Hvar2 HP6
                dsimp only [finish]; c11_cfg
                iapply C11.IrisLogic.wp_transfer_pop_var a1 7 slPr [] [] (.block 0) [] attachLastFun []
                  (.specified (.ptr .null)) hfn1 (by simp [a1, hdPr]) rfl (Nat.zero_lt_one) $$ HvarPr; iintro !>
                iapply wp_transfer_pop_empty ⟨some 4, [⟨7, []⟩], [(8, sl2.aid), (7, sl1.aid)]⟩ 7 [] (.block 0) [] attachLastFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
                c11_cfg
                iapply C11.IrisLogic.wp_transfer_ret_var a0 sl2 [(7, sl1.aid)] .unit [] attachLastFun
                  (.specified (.ptr (nodePtr z.aid tNode []))) hfn0 rfl (by simp [a0, hd2]) $$ Hvar2; iintro !>
                iapply C11.IrisLogic.wp_transfer_ret_var ⟨some 4, [], [(7, sl1.aid)]⟩ sl1 [] .unit [] attachLastFun
                  (.specified (.ptr pPar)) hfn0 rfl (by simp [hd1]) $$ Hvar1; iintro !>
                c11_cfg
                c11_val
                iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8]
                · rw [show first' = nodePtr z.aid tNode [] from rfl]
                  isplitr; · ipureintro; exact ⟨hvP, hidP, hrefsP, hstP, hactP⟩
                  · iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
                · rw [show first' = nodePtr z.aid tNode [] from rfl]
                  isplitr; · ipureintro; rfl
                  · iexists .null
                    isplitl [HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8]
                    · unfold HeapNode NodeFields
                      isplitl [HmZ]; · dsimp only [NodeEntry.ptr]; iexact HmZ
                      isplitr; · ipureintro; exact ⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩
                      · iframe HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8
                    · ipureintro; exact ⟨rfl, rfl⟩
        · -- Nonempty list `xs' ++ [w]`: split tail `w`, update `w->next = n`, update `parent->last_child = n`
          rw [List.concat_eq_append] at hxs
          subst hxs
          icases (DLLSeg_split_last pPar .null first last .null xs' w) $$ Hseg with ⟨%prevW, Hinit, %hlast_eq, HW⟩
          subst hlast_eq
          icases HeapNode_elim $$ HW with ⟨HmW, %⟨hvW, hidW, hrefsW, hstW, hactW⟩, HW0, HW1, HW2, HW3, HW4, HW5, HW6, HW7, HW8⟩
          have hneW0 : (encodeInt tInt w.id).length > 0 := by rw [encodeInt_length]; decide
          have hne_empty : (xs' ++ [w]).isEmpty = false := by cases xs' <;> rfl
          have hf_eq' : first' = first := by simp only [first', hne_empty, Bool.false_eq_true, ↓reduceIte]
          rw [hf_eq'] at *
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 2 3)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 9) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append, tNullN] at hb ⊢
          simp only [qNone_eq]
          iapply hb
          have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 9) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr (nodePtr w.aid tNode [])⌝ ∗ C11.IrisLogic.Var slPr (.specified (.ptr (nodePtr w.aid tNode [])))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu
          dsimp only [ExecExpr.unseqInit] at hu
          iapply hu $$ [HvarPr] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hinit HmW HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 Hvar1 Hvar2 HΦ]
          · dsimp only [NodeEntry.ptr] at *
            iapply hloadPr $$ HvarPr
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HvarPr⟩ %hv2; subst hv1 hv2
            have hcmp1 := nodePtr_cmp_null hprog (aid := w.aid) hvW .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneW0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmp1 σ.mem hreq
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HW0
            iintro !> HW0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 2 3 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
            -- Block 2: prev->next = n; (inside empty scope 8)
            let a1t : Activation := { a1 with scopes := ⟨8, []⟩ :: a1.scopes }
            have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := hfn1
            have hloadPrt : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdN 9) (.ofPtr (nodePtr w.aid tNode []))
                (C11.IrisLogic.Var slPr (.specified (.ptr (nodePtr w.aid tNode [])))) := by
              simpa only [hdPr] using C11.IrisLogic.roEval_load_var_ptr a1t slPr qNone tNode (nodePtr w.aid tNode [])
                attachLastFun htPr hfn1t (by rw [hdPr]; rfl) (by rw [hdPr]; rfl)
            have hload2t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdN 8) (.ofPtr (nodePtr z.aid tNode []))
                (C11.IrisLogic.Var sl2 (.specified (.ptr (nodePtr z.aid tNode [])))) := by
              simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1t sl2 qNone tNode (nodePtr z.aid tNode [])
                attachLastFun ht2 hfn1t (by rw [hd2]; rfl) (by rw [hd2]; rfl)
            iapply wp_transfer_enter_empty a1 2 8 attachLastFun attachLastFun.blocks[2] attachLastFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
            iintro !> !>
            c11_cfg
            rw [show "next" = nodeFldName 8 from rfl]
            simp only [qNone_eq]
            iapply store_local_node_ptr hprog (did := 9) hvW 8 48 .null (nodePtr z.aid tNode []) (by decide) (by decide)
              0 (encodeInt tInt w.id) hneW0 (tLdN 8) _ hloadPrt
              $$ HvarPr HW0 Hvar2 HW8 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hinit HmW HW1 HW2 HW3 HW4 HW5 HW6 HW7 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 Hvar1 HΦ]
            · iapply hload2t
            · iintro HvarPr HW0 Hvar2 HW8
              dsimp only [finish]; c11_cfg
              iapply wp_transfer_pop_empty a1t 8 [⟨7, [(9, slPr.aid)]⟩] (.block 1) [] attachLastFun [7] hfn1t rfl rfl (by simp [a1t, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
              -- Block 1: parent->last_child = n;
              c11_cfg
              rw [show "last_child" = nodeFldName 6 from rfl]
              dsimp only [NodeEntry.ptr] at *
              simp only [qNone_eq]
              iapply store_local_node_ptr hprog (did := 7) hvP 6 32 (nodePtr w.aid tNode []) (nodePtr z.aid tNode []) (by decide) (by decide)
                0 (encodeInt tInt idP) hneP0 (tLdN 8)
                (C11.IrisLogic.Var sl2 (.specified (.ptr (nodePtr z.aid tNode [])))) hload1
                $$ Hvar1 HP0 Hvar2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 Hinit HmW HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HvarPr HΦ]
              · iapply hload2
              · iintro Hvar1 HP0 Hvar2 HP6
                dsimp only [finish]; c11_cfg
                iapply C11.IrisLogic.wp_transfer_pop_var a1 7 slPr [] [] (.block 0) [] attachLastFun []
                  (.specified (.ptr (nodePtr w.aid tNode []))) hfn1 (by simp [a1, hdPr]) rfl (Nat.zero_lt_one) $$ HvarPr; iintro !>
                iapply wp_transfer_pop_empty ⟨some 4, [⟨7, []⟩], [(8, sl2.aid), (7, sl1.aid)]⟩ 7 [] (.block 0) [] attachLastFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
                c11_cfg
                iapply C11.IrisLogic.wp_transfer_ret_var a0 sl2 [(7, sl1.aid)] .unit [] attachLastFun
                  (.specified (.ptr (nodePtr z.aid tNode []))) hfn0 rfl (by simp [a0, hd2]) $$ Hvar2; iintro !>
                iapply C11.IrisLogic.wp_transfer_ret_var ⟨some 4, [], [(7, sl1.aid)]⟩ sl1 [] .unit [] attachLastFun
                  (.specified (.ptr pPar)) hfn0 rfl (by simp [hd1]) $$ Hvar1; iintro !>
                c11_cfg
                c11_val
                iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8]
                · isplitr; · ipureintro; exact ⟨hvP, hidP, hrefsP, hstP, hactP⟩
                  · iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
                · ihave Hmid : DLLSeg pPar .null first (nodePtr w.aid tNode []) (nodePtr z.aid tNode []) (xs' ++ [w])
                      $$ [Hinit HmW HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8]
                  · have hj1 := DLLSeg_join_last (GF := GF) pPar .null first prevW (nodePtr z.aid tNode []) xs' w
                    dsimp only [NodeEntry.ptr] at hj1
                    iapply hj1
                    isplitl [Hinit]
                    · iexact Hinit
                    · unfold HeapNode NodeFields
                      dsimp only [NodeEntry.ptr]
                      iframe HmW
                      isplitr; · ipureintro; exact ⟨hvW, hidW, hrefsW, hstW, hactW⟩
                      · iframe HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8
                  have hj2 := DLLSeg_join_last (GF := GF) (nodePtr aidPar rootPar pathPar) .null first (nodePtr w.aid tNode []) .null (xs' ++ [w]) z
                  dsimp only [NodeEntry.ptr] at hj2
                  rw [show xs' ++ [w, z] = xs' ++ [w] ++ [z] by simp]
                  iapply hj2
                  isplitl [Hmid]
                  · iexact Hmid
                  · unfold HeapNode NodeFields
                    dsimp only [NodeEntry.ptr]
                    iframe HmZ
                    isplitr; · ipureintro; exact ⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩
                    · iframe HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8

-- -------------------------------------------------------------------------
-- Spec 6: `detach(struct Node *n)` (head element of parent's child list)
-- -------------------------------------------------------------------------

set_option maxHeartbeats 400000 in
theorem detach_head_spec (hprog : G.prog = sceneMemSafetyProg)
    {aidPar : AllocId} {rootPar : CType} {pathPar : ObjPath} {Epar : EffTypeState} {amPar : AllocMeta}
    {idP refsP stP actP : Int} {parPar last prevP nextP : PtrVal}
    (x : NodeEntry) (xs : List NodeEntry) :
    let next' := match xs with | [] => .null | y :: _ => y.ptr
    let last' := match xs with | [] => .null | _ :: _ => last
    ∀ (Φ : Val → IProp GF),
      NodeFields (GF := GF) aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar x.ptr last prevP nextP -∗
      DLLSeg (GF := GF) (nodePtr aidPar rootPar pathPar) .null x.ptr last .null (x :: xs) -∗
      (NodeFields aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar next' last' prevP nextP -∗
       DLLSeg (nodePtr aidPar rootPar pathPar) .null next' last' .null xs -∗
       HeapNode x .null x.first x.last .null .null -∗
       Φ .unit) -∗
      WP (ExecExpr.bindParams 5 [(10, pNode, .ofPtr x.ptr)] [] 14 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro next' last' Φ
  let pPar := nodePtr aidPar rootPar pathPar
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hencX : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) = some (C11.encodePtr x.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : ∀ p, (C11.encodePtr p).length = 8 := C11.encodePtr_length
  have hrepP : ∀ p, C11.Represents G.prog.tagEnv pNode (C11.encodePtr p) (.specified (.ptr p)) :=
    fun p => Examples.Common.represents_ptr_ok G.prog.tagEnv tNode p hszP8
  unfold DLLSeg HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    ⟨_, %nxt, ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩, Hrest⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  iapply C11.IrisLogic.wp_bindParams_cons_var 5 10 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 14 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencX (by rw [hlenP]; omega) (hrepP x.ptr)
  iintro !> %slA %⟨hdA, htA, _hroA⟩ HvarA
  iapply wp_bindParams_nil_any 5 [(10, slA.aid)] 14 [] []
  iintro !>
  let a0 : Activation := ⟨some 5, [], [(10, slA.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some detachFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 14 10 detachFun detachFun.blocks[14] detachFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [detachFun, sceneMemSafetyProg_fn_detach, List.getElem_cons_zero, qNone_eq]
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 10 11 pNode [(12, pNode), (13, pNode)] [] (.block 14) [] (by omega)
  iintro !> %sl1 %⟨hd1, ht1, _hro1⟩ Hraw1
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 10 12 pNode [(13, pNode)] [(11, sl1.aid)] (.block 14) [] (by omega)
  iintro !> %sl2 %⟨hd2, ht2, _hro2⟩ Hraw2
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 10 13 pNode [] [(12, sl2.aid), (11, sl1.aid)] (.block 14) [] (by omega)
  iintro !> %sl3 %⟨hd3, ht3, _hro3⟩ Hraw3
  c11_cfg
  let a1 : Activation := ⟨some 5, [⟨10, [(13, sl3.aid), (12, sl2.aid), (11, sl1.aid)]⟩], [(10, slA.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some detachFun := by rw [hprog]; rfl
  have hloadA : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 10) (.ofPtr x.ptr)
      (C11.IrisLogic.Var slA (.specified (.ptr x.ptr))) := by
    simpa only [hdA] using C11.IrisLogic.roEval_load_var_ptr a1 slA qNone tNode x.ptr
      detachFun htA hfn1 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
  -- Block 14: parent = n->parent;
  simp only [qNone_eq]
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 11 13)]
  icases wpt_split $$ HX4 with ⟨%hroX4, HpX4⟩
  rw [show "parent" = nodeFldName 4 from rfl]
  dsimp only [NodeEntry.ptr] at *
  iapply load_node_fld_ptr_ro hprog (did := 10) hvX 4 (by decide) pPar 0 (encodeInt tInt x.id) hneX0 hloadA
    $$ HvarA HX0 HpX4
  iintro HvarA HX0 HpX4
  ihave HX4 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 4) pNode 1 (.specified (.ptr pPar)) $$ [HpX4]
  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX4
    · iexact HpX4
  dsimp only [finish, Val.ofPtr]
  have hres1 := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 sl1 13 detachFun
    (.specified (.ptr pPar)) (C11.encodePtr pPar) []
    hfn1 (by rw [hd1]; rfl) (by rw [hd1, ht1]; rfl)
    (by rw [ht1]; exact encodeObj_ptr_ok G.prog.tagEnv tNode pPar)
    (by rw [ht1, hlenP]; omega) (by rw [ht1]; exact hrepP pPar)
  rw [hd1] at hres1
  iapply hres1 $$ Hraw1
  iintro !> Hvar1
  have hload1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 11) (.ofPtr pPar)
      (C11.IrisLogic.Var sl1 (.specified (.ptr pPar))) := by
    simpa only [hd1] using C11.IrisLogic.roEval_load_var_ptr a1 sl1 qNone tNode pPar
      detachFun ht1 hfn1 (by rw [hd1]; rfl) (by rw [hd1]; rfl)
  -- Block 13: if (parent == NULL) return; -> false
  c11_cfg
  iapply wp_expr_ro a1 _ [.stmt a1 (.branch 12 11)]
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
  have hb13 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
    (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 12 11)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
    (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 11) []) (.expr a1 (.convPtr tNode tNullN) []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb13 ⊢
  simp only [qNone_eq]
  iapply hb13
  have hu13 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a1 (tLdN 11) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr pPar⌝ ∗ C11.IrisLogic.Var sl1 (.specified (.ptr pPar))))
    (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
    (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
      (fun v => iprop(WP (finish v [.stmt a1 (.branch 12 11)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu13; dsimp only [ExecExpr.unseqInit] at hu13
  iapply hu13 $$ [Hvar1] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hraw2 Hraw3 HvarA HΦ]
  · iapply hload1 $$ Hvar1
  · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
  · iintro %v1 %v2 ⟨%hv1, Hvar1⟩ %hv2; subst hv1 hv2
    have hcmpP0 := nodePtr_cmp_null hprog (aid := aidPar) hvP .eq (.inl rfl)
    iapply C11.IrisLogic.wpΔ_step_det_slice hneP0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hc' := hcmpP0 σ.mem hreq
      change C11.ptrCmp G.prog.tagEnv σ.mem .eq pPar .null = .ok 0 at hc'
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HP0
    iintro !> HP0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
    iapply wp_resume_branch_false a1 12 11 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
    -- Block 11: prev = n->previous; (= NULL)
    c11_cfg
    simp only [qNone_eq]
    iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 12 10)]
    icases wpt_split $$ HX7 with ⟨%hroX7, HpX7⟩
    rw [show "previous" = nodeFldName 7 from rfl]
    iapply load_node_fld_ptr_ro hprog (did := 10) hvX 7 (by decide) .null 0 (encodeInt tInt x.id) hneX0 hloadA
      $$ HvarA HX0 HpX7
    iintro HvarA HX0 HpX7
    ihave HX7 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 7) pNode 1 (.specified (.ptr .null)) $$ [HpX7]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX7
      · iexact HpX7
    dsimp only [finish, Val.ofPtr]
    have hres2 := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 sl2 10 detachFun
      (.specified (.ptr .null)) (C11.encodePtr .null) []
      hfn1 (by rw [hd2]; rfl) (by rw [hd2, ht2]; rfl)
      (by rw [ht2]; exact encodeObj_ptr_ok G.prog.tagEnv tNode .null)
      (by rw [ht2, hlenP]; omega) (by rw [ht2]; exact hrepP .null)
    rw [hd2] at hres2
    iapply hres2 $$ Hraw2
    iintro !> Hvar2
    have hload2 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 12) (.ofPtr .null)
        (C11.IrisLogic.Var sl2 (.specified (.ptr .null))) := by
      simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1 sl2 qNone tNode .null
        detachFun ht2 hfn1 (by rw [hd2]; rfl) (by rw [hd2]; rfl)
    -- Block 10: next = n->next; (= nxt)
    c11_cfg
    simp only [qNone_eq]
    iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 13 9)]
    icases wpt_split $$ HX8 with ⟨%hroX8, HpX8⟩
    rw [show "next" = nodeFldName 8 from rfl]
    iapply load_node_fld_ptr_ro hprog (did := 10) hvX 8 (by decide) nxt 0 (encodeInt tInt x.id) hneX0 hloadA
      $$ HvarA HX0 HpX8
    iintro HvarA HX0 HpX8
    ihave HX8 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 8) pNode 1 (.specified (.ptr nxt)) $$ [HpX8]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX8
      · iexact HpX8
    dsimp only [finish, Val.ofPtr]
    have hres3 := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 sl3 9 detachFun
      (.specified (.ptr nxt)) (C11.encodePtr nxt) []
      hfn1 (by rw [hd3]; rfl) (by rw [hd3, ht3]; rfl)
      (by rw [ht3]; exact encodeObj_ptr_ok G.prog.tagEnv tNode nxt)
      (by rw [ht3, hlenP]; omega) (by rw [ht3]; exact hrepP nxt)
    rw [hd3] at hres3
    iapply hres3 $$ Hraw3
    iintro !> Hvar3
    have hload3 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 13) (.ofPtr nxt)
        (C11.IrisLogic.Var sl3 (.specified (.ptr nxt))) := by
      simpa only [hd3] using C11.IrisLogic.roEval_load_var_ptr a1 sl3 qNone tNode nxt
        detachFun ht3 hfn1 (by rw [hd3]; rfl) (by rw [hd3]; rfl)
    -- Block 9: if (prev != NULL) ... -> false (since prev = NULL)
    c11_cfg
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 7 8)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
    have hb9 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 7 8)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 12) []) (.expr a1 (.convPtr tNode tNullN) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb9 ⊢
    simp only [qNone_eq]
    iapply hb9
    have hu9 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 12) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var sl2 (.specified (.ptr .null))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 7 8)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu9; dsimp only [ExecExpr.unseqInit] at hu9
    iapply hu9 $$ [Hvar2] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hvar1 Hvar3 HvarA HΦ]
    · iapply hload2 $$ Hvar2
    · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, Hvar2⟩ %hv2; subst hv1 hv2
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
      iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
      iapply wp_resume_branch_false a1 7 8 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
      -- Block 8: parent->first_child = next; (inside empty scope 13)
      let a1t : Activation := { a1 with scopes := ⟨13, []⟩ :: a1.scopes }
      have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some detachFun := hfn1
      have hload1t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdN 11) (.ofPtr pPar)
          (C11.IrisLogic.Var sl1 (.specified (.ptr pPar))) := by
        simpa only [hd1] using C11.IrisLogic.roEval_load_var_ptr a1t sl1 qNone tNode pPar
          detachFun ht1 hfn1t (by rw [hd1]; rfl) (by rw [hd1]; rfl)
      have hload3t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdN 13) (.ofPtr nxt)
          (C11.IrisLogic.Var sl3 (.specified (.ptr nxt))) := by
        simpa only [hd3] using C11.IrisLogic.roEval_load_var_ptr a1t sl3 qNone tNode nxt
          detachFun ht3 hfn1t (by rw [hd3]; rfl) (by rw [hd3]; rfl)
      iapply wp_transfer_enter_empty a1 8 13 detachFun detachFun.blocks[8] detachFun.scopes[4] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
      c11_cfg
      rw [show "first_child" = nodeFldName 5 from rfl]
      simp only [qNone_eq]
      iapply store_local_node_ptr hprog (did := 11) hvP 5 24 (nodePtr x.aid tNode []) nxt (by decide) (by decide)
        0 (encodeInt tInt idP) hneP0 (tLdN 13) _ hload1t
        $$ Hvar1 HP0 Hvar3 HP5 [] [HP1 HP2 HP3 HP4 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hvar2 HvarA HΦ]
      · iapply hload3t
      · iintro Hvar1 HP0 Hvar3 HP5
        dsimp only [finish]; c11_cfg
        iapply wp_transfer_pop_empty a1t 13 [⟨10, [(13, sl3.aid), (12, sl2.aid), (11, sl1.aid)]⟩] (.block 6) [] detachFun [10] hfn1t rfl rfl (by simp [a1t, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
        -- Block 6: if (next != NULL) next->previous = prev; else parent->last_child = prev;
        c11_cfg
        -- Shared tail (blocks 3..0): null n->parent, n->previous, n->next, tear down locals & param
        have finishDetach : ∀ (lstFin : PtrVal) (Rtail : IProp GF),
            Rtail -∗
            C11.IrisLogic.Var slA (.specified (.ptr (nodePtr x.aid tNode []))) -∗
            C11.IrisLogic.Var sl1 (.specified (.ptr pPar)) -∗
            C11.IrisLogic.Var sl2 (.specified (.ptr .null)) -∗
            C11.IrisLogic.Var sl3 (.specified (.ptr nxt)) -∗
            Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
            WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 4) pNode 1 (.specified (.ptr pPar)) -∗
            WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 7) pNode 1 (.specified (.ptr .null)) -∗
            WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 8) pNode 1 (.specified (.ptr nxt)) -∗
            (Rtail -∗
             Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
             WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 4) pNode 1 (.specified (.ptr .null)) -∗
             WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 7) pNode 1 (.specified (.ptr .null)) -∗
             WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 8) pNode 1 (.specified (.ptr .null)) -∗
             Φ .unit) -∗
            WP (ExecExpr.transfer a1 (.block 3) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
          intro lstFin Rtail
          iintro HR HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8 Hk
          -- Block 3: n->parent = NULL;
          c11_cfg
          rw [show "parent" = nodeFldName 4 from rfl]
          simp only [qNone_eq]
          iapply store_local_node_ptr hprog (did := 10) hvX 4 16 pPar .null (by decide) (by decide)
            0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hloadA
            $$ HvarA HX0 [] HX4 [] [HR Hvar1 Hvar2 Hvar3 HX7 HX8 Hk]
          · itrivial
          · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro HvarA HX0 _ HX4
            dsimp only [finish]; c11_cfg
            -- Block 2: n->previous = NULL;
            rw [show "previous" = nodeFldName 7 from rfl]
            simp only [qNone_eq]
            iapply store_local_node_ptr hprog (did := 10) hvX 7 40 .null .null (by decide) (by decide)
              0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hloadA
              $$ HvarA HX0 [] HX7 [] [HR Hvar1 Hvar2 Hvar3 HX4 HX8 Hk]
            · itrivial
            · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
              · itrivial
            · iintro HvarA HX0 _ HX7
              dsimp only [finish]; c11_cfg
              -- Block 1: n->next = NULL;
              rw [show "next" = nodeFldName 8 from rfl]
              simp only [qNone_eq]
              iapply store_local_node_ptr hprog (did := 10) hvX 8 48 nxt .null (by decide) (by decide)
                0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hloadA
                $$ HvarA HX0 [] HX8 [] [HR Hvar1 Hvar2 Hvar3 HX4 HX7 Hk]
              · itrivial
              · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
                · itrivial
              · iintro HvarA HX0 _ HX8
                dsimp only [finish]; c11_cfg
                iapply C11.IrisLogic.wp_transfer_pop_var a1 10 sl3 [(12, sl2.aid), (11, sl1.aid)] [] (.block 0) [] detachFun []
                  (.specified (.ptr nxt)) hfn1 (by simp [a1, hd3]) rfl (by simp [a1, C11.commonPrefixLen]) $$ Hvar3; iintro !>
                iapply C11.IrisLogic.wp_transfer_pop_var ⟨some 5, [⟨10, [(12, sl2.aid), (11, sl1.aid)]⟩], [(10, slA.aid)]⟩ 10 sl2 [(11, sl1.aid)] [] (.block 0) [] detachFun []
                  (.specified (.ptr .null)) hfn1 (by simp [hd2]) rfl (by simp [C11.commonPrefixLen]) $$ Hvar2; iintro !>
                iapply C11.IrisLogic.wp_transfer_pop_var ⟨some 5, [⟨10, [(11, sl1.aid)]⟩], [(10, slA.aid)]⟩ 10 sl1 [] [] (.block 0) [] detachFun []
                  (.specified (.ptr pPar)) hfn1 (by simp [hd1]) rfl (by simp [C11.commonPrefixLen]) $$ Hvar1; iintro !>
                iapply wp_transfer_pop_empty ⟨some 5, [⟨10, []⟩], [(10, slA.aid)]⟩ 10 [] (.block 0) [] detachFun [] hfn1 rfl rfl (by simp [C11.commonPrefixLen]); iintro !>
                c11_cfg
                iapply C11.IrisLogic.wp_transfer_ret_var a0 slA [] .unit [] detachFun
                  (.specified (.ptr (nodePtr x.aid tNode []))) hfn0 rfl (by simp [a0, hdA]) $$ HvarA; iintro !>
                c11_cfg
                c11_val
                iapply Hk $$ HR HX0 HX4 HX7 HX8
        cases xs with
        | nil =>
          icases DLLSeg_nil_elim $$ Hrest with %⟨hnxt_eq, hlast_eq⟩
          subst hnxt_eq hlast_eq
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 5)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb6 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 13) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb6 ⊢
          simp only [qNone_eq]
          iapply hb6
          have hu6 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 13) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var sl3 (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu6; dsimp only [ExecExpr.unseqInit] at hu6
          iapply hu6 $$ [Hvar3] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hvar1 Hvar2 HvarA HΦ]
          · iapply hload3 $$ Hvar3
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, Hvar3⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            simp only [Bool.true_eq_false, ↓reduceIte]
            iapply wp_resume_branch_false a1 4 5 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
            -- Block 5: parent->last_child = prev; (= NULL, inside empty scope 15)
            let a1f : Activation := { a1 with scopes := ⟨15, []⟩ :: a1.scopes }
            have hfn1f : a1f.fn.bind (C11.lookupFunById G.prog) = some detachFun := hfn1
            have hload1f : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1f (tLdN 11) (.ofPtr pPar)
                (C11.IrisLogic.Var sl1 (.specified (.ptr pPar))) := by
              simpa only [hd1] using C11.IrisLogic.roEval_load_var_ptr a1f sl1 qNone tNode pPar
                detachFun ht1 hfn1f (by rw [hd1]; rfl) (by rw [hd1]; rfl)
            have hload2f : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1f (tLdN 12) (.ofPtr .null)
                (C11.IrisLogic.Var sl2 (.specified (.ptr .null))) := by
              simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1f sl2 qNone tNode .null
                detachFun ht2 hfn1f (by rw [hd2]; rfl) (by rw [hd2]; rfl)
            iapply wp_transfer_enter_empty a1 5 15 detachFun detachFun.blocks[5] detachFun.scopes[2] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
            c11_cfg
            rw [show "last_child" = nodeFldName 6 from rfl]
            simp only [qNone_eq]
            iapply store_local_node_ptr hprog (did := 11) hvP 6 32 (nodePtr x.aid tNode []) .null (by decide) (by decide)
              0 (encodeInt tInt idP) hneP0 (tLdN 12) _ hload1f
              $$ Hvar1 HP0 Hvar2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hvar3 HvarA HΦ]
            · iapply hload2f
            · iintro Hvar1 HP0 Hvar2 HP6
              dsimp only [finish, a1f, a1]; c11_step; c11_step
              iapply finishDetach .null
                iprop(Slice aidPar 0 1 amPar Epar (encodeInt tInt idP) ∗
                      WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 5) pNode 1 (.specified (.ptr .null)) ∗
                      WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr .null)))
                $$ [HP0 HP5 HP6] HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8
                [HP1 HP2 HP3 HP4 HP7 HP8 HmX HX1 HX2 HX3 HX5 HX6 HΦ]
              · iframe HP0 HP5 HP6
              · iintro ⟨HP0, HP5, HP6⟩ HX0 HX4 HX7 HX8
                iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8] []
                · isplitr; · ipureintro; exact ⟨hvP, hidP, hrefsP, hstP, hactP⟩
                  · iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
                · ipureintro; exact ⟨rfl, rfl⟩
                · iframe HmX
                  isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
                  · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
        | cons y ys =>
          icases DLLSeg_cons_elim $$ Hrest with ⟨%hnxt_eq, %nxtY, HY, Hys⟩
          icases HeapNode_elim $$ HY with ⟨HmY, %⟨hvY, hidY, hrefsY, hstY, hactY⟩, HY0, HY1, HY2, HY3, HY4, HY5, HY6, HY7, HY8⟩
          subst hnxt_eq
          have hneY0 : (encodeInt tInt y.id).length > 0 := by rw [encodeInt_length]; decide
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 5)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb6 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 13) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb6 ⊢
          simp only [qNone_eq]
          iapply hb6
          have hu6 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 13) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr (nodePtr y.aid tNode [])⌝ ∗ C11.IrisLogic.Var sl3 (.specified (.ptr (nodePtr y.aid tNode [])))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu6; dsimp only [ExecExpr.unseqInit] at hu6
          iapply hu6 $$ [Hvar3] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8 Hys Hvar1 Hvar2 HvarA HΦ]
          · dsimp only [NodeEntry.ptr] at *; iapply hload3 $$ Hvar3
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, Hvar3⟩ %hv2; subst hv1 hv2
            have hcmpY1 := nodePtr_cmp_null hprog (aid := y.aid) hvY .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneY0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmpY1 σ.mem hreq
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HY0
            iintro !> HY0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 4 5 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
            -- Block 4: next->previous = prev; (= NULL, inside empty scope 14)
            let a1t4 : Activation := { a1 with scopes := ⟨14, []⟩ :: a1.scopes }
            have hfn1t4 : a1t4.fn.bind (C11.lookupFunById G.prog) = some detachFun := hfn1
            have hload3t4 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t4 (tLdN 13) (.ofPtr (nodePtr y.aid tNode []))
                (C11.IrisLogic.Var sl3 (.specified (.ptr (nodePtr y.aid tNode [])))) := by
              simpa only [hd3] using C11.IrisLogic.roEval_load_var_ptr a1t4 sl3 qNone tNode (nodePtr y.aid tNode [])
                detachFun ht3 hfn1t4 (by rw [hd3]; rfl) (by rw [hd3]; rfl)
            have hload2t4 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t4 (tLdN 12) (.ofPtr .null)
                (C11.IrisLogic.Var sl2 (.specified (.ptr .null))) := by
              simpa only [hd2] using C11.IrisLogic.roEval_load_var_ptr a1t4 sl2 qNone tNode .null
                detachFun ht2 hfn1t4 (by rw [hd2]; rfl) (by rw [hd2]; rfl)
            iapply wp_transfer_enter_empty a1 4 14 detachFun detachFun.blocks[4] detachFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
            c11_cfg
            rw [show "previous" = nodeFldName 7 from rfl]
            simp only [qNone_eq]
            iapply store_local_node_ptr hprog (did := 13) hvY 7 40 (nodePtr x.aid tNode []) .null (by decide) (by decide)
              0 (encodeInt tInt y.id) hneY0 (tLdN 12) _ hload3t4
              $$ Hvar3 HY0 Hvar2 HY7 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HmY HY1 HY2 HY3 HY4 HY5 HY6 HY8 Hys Hvar1 HvarA HΦ]
            · iapply hload2t4
            · iintro Hvar3 HY0 Hvar2 HY7
              dsimp only [finish, a1t4, a1]; c11_step; c11_step
              dsimp only [NodeEntry.ptr] at *
              iapply finishDetach last
                iprop(Slice y.aid 0 1 y.am (.planned tNode) (encodeInt tInt y.id) ∗
                      WritablePointsTo y.am (.planned tNode) (nodeFldPtr y.aid tNode [] 7) pNode 1 (.specified (.ptr .null)))
                $$ [HY0 HY7] HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8
                [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX1 HX2 HX3 HX5 HX6 HmY HY1 HY2 HY3 HY4 HY5 HY6 HY8 Hys HΦ]
              · iframe HY0 HY7
              · iintro ⟨HY0, HY7⟩ HX0 HX4 HX7 HX8
                iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8] [HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8 Hys]
                · isplitr; · ipureintro; exact ⟨hvP, hidP, hrefsP, hstP, hactP⟩
                  · dsimp only [next', last', NodeEntry.ptr]
                    iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
                · isplitr; · ipureintro; rfl
                  · iexists nxtY
                    isplitl [HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8]
                    · iframe HmY; isplitr; · ipureintro; exact ⟨hvY, hidY, hrefsY, hstY, hactY⟩
                      · iframe HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8
                    · iexact Hys
                · iframe HmX
                  isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
                  · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8

-- -------------------------------------------------------------------------
-- Spec 7: `destroy_node(struct Node *n)` (head element with `refs = 1`)
-- -------------------------------------------------------------------------

theorem destroy_node_spec (hprog : G.prog = sceneMemSafetyProg)
    {aidPar : AllocId} {rootPar : CType} {pathPar : ObjPath} {Epar : EffTypeState} {amPar : AllocMeta}
    {idP refsP stP actP : Int} {parPar last prevP nextP : PtrVal}
    (x : NodeEntry) (xs : List NodeEntry) (hrefs1 : x.refs = 1) :
    let next' := match xs with | [] => .null | y :: _ => y.ptr
    let last' := match xs with | [] => .null | _ :: _ => last
    ∀ (Φ : Val → IProp GF),
      NodeFields (GF := GF) aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar x.ptr last prevP nextP -∗
      DLLSeg (GF := GF) (nodePtr aidPar rootPar pathPar) .null x.ptr last .null (x :: xs) -∗
      (NodeFields aidPar amPar Epar rootPar pathPar idP refsP stP actP parPar next' last' prevP nextP -∗
       DLLSeg (nodePtr aidPar rootPar pathPar) .null next' last' .null xs -∗
       Φ .unit) -∗
      WP (ExecExpr.bindParams 6 [(14, pNode, .ofPtr x.ptr)] [] 9 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro next' last' Φ
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hencX : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) = some (C11.encodePtr x.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : (C11.encodePtr x.ptr).length = 8 := C11.encodePtr_length x.ptr
  have hrepX : C11.Represents G.prog.tagEnv pNode (C11.encodePtr x.ptr) (.specified (.ptr x.ptr)) :=
    Examples.Common.represents_ptr_ok G.prog.tagEnv tNode x.ptr hszP8
  have hlkD : C11.lookupFunByName G.prog "detach" = some (5, detachFun) := by rw [hprog]; rfl
  have hlkU : C11.lookupFunByName G.prog "node_unref" = some (3, nodeUnrefFun) := by rw [hprog]; rfl
  iintro Hpar Hseg HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 6 14 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 9 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencX (by omega) hrepX
  iintro !> %slA %⟨hdA, htA, _hroA⟩ HvarA
  iapply wp_bindParams_nil_any 6 [(14, slA.aid)] 9 [] []
  iintro !>
  let a0 : Activation := ⟨some 6, [], [(14, slA.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some destroyNodeFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 9 16 destroyNodeFun destroyNodeFun.blocks[9] destroyNodeFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [destroyNodeFun, sceneMemSafetyProg_fn_destroy_node, List.getElem_cons_zero]
  c11_cfg
  let a1 : Activation := ⟨some 6, [⟨16, []⟩], [(14, slA.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some destroyNodeFun := by rw [hprog]; rfl
  have hloadA : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 14) (.ofPtr x.ptr)
      (C11.IrisLogic.Var slA (.specified (.ptr x.ptr))) := by
    simpa only [hdA] using C11.IrisLogic.roEval_load_var_ptr a1 slA qNone tNode x.ptr
      destroyNodeFun htA hfn1 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
  -- Block 9: detach(n);
  simp only [qNone_eq]
  iapply wp_call1_ro a1 "detach" 5 detachFun (tLdN 14) (.ofPtr x.ptr) _ [.stmt a1 (.next 8)] hlkD
    hloadA rfl $$ HvarA [Hpar Hseg HΦ]
  iintro HvarA
  have hblD := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
    [C11.Frame.call a1, .stmt a1 (.next 8)]
    (ExecExpr.bindParams 5 [(10, pNode, .ofPtr x.ptr)] [] 14 [] [])
  rw [C11.IrisLogic.plugList_bindParams] at hblD
  simp only [detachFun, sceneMemSafetyProg_fn_detach, qNone_eq, List.zip, List.map, List.zipWith] at hblD ⊢
  iapply hblD
  iapply detach_head_spec hprog x xs $$ Hpar Hseg [HvarA HΦ]
  iintro Hpar' Hseg' HX
  dsimp only [finish]; c11_cfg
  icases HeapNode_elim $$ HX with ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩
  have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  -- Block 8: n->state = 3;
  rw [show "state" = nodeFldName 2 from rfl]
  dsimp only [NodeEntry.ptr] at *
  simp only [qNone_eq]
  iapply store_local_node_int hprog (did := 14) hvX 2 8 x.st 3 (by decide) (by decide) hstX ir3
    0 (encodeInt tInt x.id) hneX0 (tIntV 3) iprop(True) hloadA
    $$ HvarA HX0 [] HX2 [] [Hpar' Hseg' HmX HX1 HX3 HX4 HX5 HX6 HX7 HX8 HΦ]
  · itrivial
  · iintro _; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
    · itrivial
  · iintro HvarA HX0 _ HX2
    dsimp only [finish]; c11_cfg
    -- Block 7: n->active = 0;
    rw [show "active" = nodeFldName 3 from rfl]
    simp only [qNone_eq]
    iapply store_local_node_int hprog (did := 14) hvX 3 12 x.act 0 (by decide) (by decide) hactX ir0
      0 (encodeInt tInt x.id) hneX0 (tIntV 0) iprop(True) hloadA
      $$ HvarA HX0 [] HX3 [] [Hpar' Hseg' HmX HX1 HX2 HX4 HX5 HX6 HX7 HX8 HΦ]
    · itrivial
    · iintro _; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro HvarA HX0 _ HX3
      dsimp only [finish]; c11_step
      -- Local shorthand for nulling pointer fields `4..8` (blocks `6..2`).
      have stepNull : ∀ (pc pc' ord off : Nat) (oldT : PtrVal)
          (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
          (hblk : destroyNodeFun.blocks[pc]? = some { scopes := [16], instr := .eval (.store pNode (tNf (tLdN 14) (nodeFldName ord)) tNullN) pc' }),
          C11.IrisLogic.Var (GF := GF) slA (.specified (.ptr (nodePtr x.aid tNode []))) -∗
          Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
          WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] ord) pNode 1 (.specified (.ptr oldT)) -∗
          (C11.IrisLogic.Var slA (.specified (.ptr (nodePtr x.aid tNode []))) -∗
           Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
           WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] ord) pNode 1 (.specified (.ptr .null)) -∗
           WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
          WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
        intro pc pc' ord off oldT hord hrp hblk
        iintro HvarA HX0 HW Hk
        iapply wp_transfer_block a1 pc [] destroyNodeFun _ hfn1 hblk rfl; iintro !>
        iapply wp_stmt_eval a1 pc pc' _ [] destroyNodeFun _ hfn1 hblk rfl; iintro !>
        iapply store_local_node_ptr hprog (did := 14) hvX ord off oldT .null hord hrp
          0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hloadA
          $$ HvarA HX0 [] HW [] [Hk]
        · itrivial
        · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
          · itrivial
        · iintro HvarA HX0 _ HW
          dsimp only [finish]; c11_cfg
          iapply Hk $$ HvarA HX0 HW
      iapply stepNull 6 5 4 16 .null (by decide) (by decide) rfl $$ HvarA HX0 HX4
      iintro HvarA HX0 HX4
      iapply stepNull 5 4 5 24 x.first (by decide) (by decide) rfl $$ HvarA HX0 HX5
      iintro HvarA HX0 HX5
      iapply stepNull 4 3 6 32 x.last (by decide) (by decide) rfl $$ HvarA HX0 HX6
      iintro HvarA HX0 HX6
      iapply stepNull 3 2 7 40 .null (by decide) (by decide) rfl $$ HvarA HX0 HX7
      iintro HvarA HX0 HX7
      iapply stepNull 2 1 8 48 .null (by decide) (by decide) rfl $$ HvarA HX0 HX8
      iintro HvarA HX0 HX8
      -- Block 1: node_unref(n); (frees `x` since `x.refs = 1`)
      c11_cfg
      simp only [qNone_eq]
      iapply wp_call1_ro a1 "node_unref" 3 nodeUnrefFun (tLdN 14) (.ofPtr (nodePtr x.aid tNode [])) _ [.stmt a1 (.next 0)] hlkU
        hloadA rfl $$ HvarA [Hpar' Hseg' HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HΦ]
      iintro HvarA
      have hblU := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.next 0)]
        (ExecExpr.bindParams 3 [(5, pNode, .ofPtr (nodePtr x.aid tNode []))] [] 4 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblU
      simp only [nodeUnrefFun, sceneMemSafetyProg_fn_node_unref, qNone_eq, List.zip, List.map, List.zipWith] at hblU ⊢
      iapply hblU
      let xDead : NodeEntry := ⟨x.aid, x.am, x.id, 1, 3, 0, .null, .null⟩
      rw [show nodePtr x.aid tNode [] = xDead.ptr from rfl]
      iapply node_unref_spec hprog xDead (parent := .null) (first := .null) (last := .null) (prev := .null) (next := .null)
        (by change (1 : Int) ≥ 1; omega) ir1 ir0 $$ [HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8] [Hpar' Hseg' HvarA HΦ]
      · unfold HeapNode NodeFields
        isplitl [HmX]; · iexact HmX
        isplitr; · ipureintro; exact ⟨hvX, hidX, ir1, ir3, ir0⟩
        · dsimp only [xDead]; rw [show (1 : Int) = x.refs from hrefs1.symm]
          iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
      · simp only [show xDead.refs = 1 from rfl, ↓reduceIte]
        iintro _
        dsimp only [finish, a1]; c11_cfg
        iapply C11.IrisLogic.wp_transfer_ret_var a0 slA [] .unit [] destroyNodeFun
          (.specified (.ptr xDead.ptr)) hfn0 rfl (by simp [a0, hdA]) $$ HvarA; iintro !>
        c11_cfg
        c11_val
        iapply HΦ $$ [Hpar'] [Hseg']
        · dsimp only [next', last', NodeEntry.ptr]; iexact Hpar'
        · dsimp only [next', last', NodeEntry.ptr]; iexact Hseg'

-- -------------------------------------------------------------------------
-- Spec 8: `scene_finish(struct Scene *s)` (drains and frees all nodes)
-- -------------------------------------------------------------------------

theorem scene_finish_spec (hprog : G.prog = sceneMemSafetyProg)
    (aidS : AllocId) (amS : AllocMeta) (xs : List NodeEntry) :
    ∀ (Φ : Val → IProp GF),
      SceneInv (GF := GF) aidS amS xs -∗
      (SceneInv (GF := GF) aidS amS [] -∗ Φ .unit) -∗
      WP (ExecExpr.bindParams 7 [(15, pScene, .ofPtr (C11.initialDeclaredPtr aidS tScene))] [] 1 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszPS8 : C11.sizeof G.prog.tagEnv pScene = 8 := by rw [hprog]; exact pScene_sizeof
  have hencPS : C11.encodeObj G.prog.tagEnv pScene (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) =
      some (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)) := encodeObj_ptr_ok G.prog.tagEnv tScene _
  have hlenPS : (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)).length = 8 := C11.encodePtr_length _
  have hrepPS : C11.Represents G.prog.tagEnv pScene (C11.encodePtr (C11.initialDeclaredPtr aidS tScene))
      (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) :=
    Examples.Common.represents_ptr_ok G.prog.tagEnv tScene _ hszPS8
  have hlkD : C11.lookupFunByName G.prog "destroy_node" = some (6, destroyNodeFun) := by rw [hprog]; rfl
  iintro Hinv HΦ
  iapply C11.IrisLogic.wp_bindParams_cons_var 7 15 pScene (.ofPtr (C11.initialDeclaredPtr aidS tScene))
    (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) [] [] 1 [] []
    (C11.encodePtr _) rfl (by omega) hencPS (by omega) hrepPS
  iintro !> %slP %⟨hdP, htP, _hroP⟩ HvarP
  iapply wp_bindParams_nil_any 7 [(15, slP.aid)] 1 [] []
  iintro !>
  let a0 : Activation := ⟨some 7, [], [(15, slP.aid)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 1 17 sceneFinishFun sceneFinishFun.blocks[1] sceneFinishFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sceneFinishFun, sceneMemSafetyProg_fn_scene_finish, List.getElem_cons_zero]
  c11_step; c11_step
  let a1 : Activation := ⟨some 7, [⟨17, []⟩], [(15, slP.aid)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := by rw [hprog]; rfl
  have hloadS1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdS 15)
      (.ofPtr (C11.initialDeclaredPtr aidS tScene))
      (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene)))) := by
    simpa only [hdP] using C11.IrisLogic.roEval_load_var_ptr a1 slP qNone tScene
      (C11.initialDeclaredPtr aidS tScene) sceneFinishFun htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
  let I : IProp GF :=
    iprop(C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
          (∃ ys : List NodeEntry, SceneInv aidS amS ys) ∗
          (SceneInv aidS amS [] -∗ Φ .unit))
  have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
  have hstep_inv :
      ▷ (I -∗ WP (ExecExpr.stmt a1 1 []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      I -∗ WP (ExecExpr.stmt a1 1 []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    iintro IH ⟨HvarP, ⟨%ys, Hys⟩, HΦ⟩
    icases SceneInv_elim $$ Hys with ⟨%first, %last, %hallRefs, Hroot, Hseg⟩
    icases NodeFields_elim $$ Hroot with ⟨%⟨hvS, hidS, hrefsS, hstS, hactS⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
    iapply wp_stmt_branch a1 1 2 0 _ [] sceneFinishFun sceneFinishFun.blocks[1] hfn1 rfl rfl; iintro !>
    simp only [qNone_eq]
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 2 0)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 2 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .ne))
      (ExecExpr.unseqInit (.expr a1 (.load pNode (tNf (tRoot (tLdS 15)) "first_child")) []) (.expr a1 (.convPtr tNode tNullN) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append, tNullN, pNode, pScene, tNode, tLdS, tRoot, tNf, Val.ofPtr] at hb ⊢
    iapply hb
    icases wpt_split $$ HR5 with ⟨%hroR5, HpR5⟩
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (.load pNode (tNf (tRoot (tLdS 15)) "first_child")) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr first⌝ ∗
        C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
        Slice aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) ∗
        PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr first))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu; dsimp only [ExecExpr.unseqInit, tNullN, Val.ofPtr, pNode, pScene, tNode, tLdS, tRoot, tNf] at hu
    iapply hu $$ [HvarP HR0 HpR5] [] [IH HR1 HR2 HR3 HR4 HR6 HR7 HR8 Hseg HΦ]
    · rw [show "first_child" = nodeFldName 5 from rfl]
      iapply load_scene_root_fld_ptr_ro hprog (did := 15) hvS 5 (by decide) first 0 (encodeInt tInt 0) hne0 hloadS1
        $$ HvarP HR0 HpR5
      iintro HvarP HR0 HpR5; isplitr; · ipureintro; rfl
      · iframe HvarP HR0 HpR5
    · rw [show Val.loaded (.specified (.ptr .null)) = Val.ofPtr .null from rfl]; iapply wpΔ_convNull_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HvarP, HR0, HpR5⟩ %hv2; subst hv1 hv2
      ihave HR5 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr first)) $$ [HpR5]
      · unfold WritablePointsTo; isplitr; · ipureintro; exact hroR5
        · iexact HpR5
      cases ys with
      | nil =>
        icases DLLSeg_nil_elim $$ Hseg with %⟨hf_eq, hl_eq⟩
        subst hf_eq hl_eq
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
          simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.ptrCmp, finish]; rfl)
        iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
        iapply wp_resume_branch_false a1 2 0 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
        iapply wp_transfer_pop_empty a1 17 [] (.block 0) [] sceneFinishFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
        c11_cfg
        iapply C11.IrisLogic.wp_transfer_ret_var a0 slP [] .unit [] sceneFinishFun
          (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) hfn0 rfl (by simp [a0, hdP]) $$ HvarP; iintro !>
        c11_cfg
        c11_val
        iapply HΦ
        dsimp only [SceneInv, NodeFields, DLLSeg]
        iexists .null, .null
        isplitr; · ipureintro; simp
        · isplitl [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8]
          · isplitr; · ipureintro; exact ⟨hvS, hidS, hrefsS, hstS, hactS⟩
            · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
          · ipureintro; exact ⟨rfl, rfl⟩
      | cons x rest =>
        icases DLLSeg_cons_elim $$ Hseg with ⟨%hf_eq, %nxt, HX, Hrest⟩
        subst hf_eq
        icases HeapNode_elim $$ HX with ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩
        have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
        have hcmp1 := nodePtr_cmp_null hprog (aid := x.aid) hvX .ne (.inr rfl)
        iapply C11.IrisLogic.wpΔ_step_det_slice hneX0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
          have hc' := hcmp1 σ.mem hreq
          change C11.ptrCmp G.prog.tagEnv σ.mem .ne x.ptr .null = .ok 1 at hc'
          simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, hp, hc', finish]; rfl) $$ HX0
        iintro !> HX0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
        iapply wp_resume_branch_true a1 2 0 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
        -- Block 2: destroy_node(s->root.first_child); (inside empty scope 18)
        let a1t : Activation := { a1 with scopes := ⟨18, []⟩ :: a1.scopes }
        have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := hfn1
        have hloadS1t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdS 15)
            (.ofPtr (C11.initialDeclaredPtr aidS tScene))
            (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene)))) := by
          simpa only [hdP] using C11.IrisLogic.roEval_load_var_ptr a1t slP qNone tScene
            (C11.initialDeclaredPtr aidS tScene) sceneFinishFun htP hfn1t (by rw [hdP]; rfl) (by rw [hdP]; rfl)
        iapply wp_transfer_enter_empty a1 2 18 sceneFinishFun sceneFinishFun.blocks[2] sceneFinishFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
        c11_cfg
        icases wpt_split $$ HR5 with ⟨%hroR5', HpR5⟩
        simp only [qNone_eq]
        iapply wp_call1_ro a1t "destroy_node" 6 destroyNodeFun
          (.load pNode (tNf (tRoot (tLdS 15)) "first_child")) (.ofPtr x.ptr)
          iprop(C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
                Slice aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) ∗
                PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr x.ptr)))
          [.stmt a1t (.next 1)] hlkD
          (by iintro ⟨HvarP', HR0', HpR5'⟩
              rw [show "first_child" = nodeFldName 5 from rfl]
              iapply load_scene_root_fld_ptr_ro hprog (did := 15) hvS 5 (by decide) x.ptr 0 (encodeInt tInt 0) hne0 hloadS1t
                $$ HvarP' HR0' HpR5'
              iintro HvarP' HR0' HpR5'; isplitr; · ipureintro; rfl
              · iframe HvarP' HR0' HpR5') rfl
          $$ [HvarP HR0 HpR5] [IH HR1 HR2 HR3 HR4 HR6 HR7 HR8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest HΦ]
        · iframe HvarP HR0 HpR5
        · iintro ⟨HvarP, HR0, HpR5⟩
          ihave HR5 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr x.ptr)) $$ [HpR5]
          · unfold WritablePointsTo; isplitr; · ipureintro; exact hroR5'
            · iexact HpR5
          have hblD := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [C11.Frame.call a1t, .stmt a1t (.next 1)]
            (ExecExpr.bindParams 6 [(14, pNode, .ofPtr x.ptr)] [] 9 [] [])
          rw [C11.IrisLogic.plugList_bindParams] at hblD
          simp only [destroyNodeFun, sceneMemSafetyProg_fn_destroy_node, qNone_eq, List.zip, List.map, List.zipWith] at hblD ⊢
          iapply hblD
          have hx_ref1 : x.refs = 1 := hallRefs x (by simp)
          iapply destroy_node_spec hprog x rest hx_ref1
            $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] [HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest] [IH HvarP HΦ]
          · unfold NodeFields
            isplitr; · ipureintro; exact ⟨hvS, hidS, hrefsS, hstS, hactS⟩
            · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
          · dsimp only [DLLSeg]
            isplitr; · ipureintro; rfl
            · iexists nxt
              isplitl [HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8]
              · unfold HeapNode NodeFields
                isplitl [HmX]; · iexact HmX
                isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
                · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
              · iexact Hrest
          · iintro Hroot' Hrest'
            dsimp only [finish, a1t, a1]; c11_step; c11_step; c11_step; c11_step
            iapply IH
            isplitl [HvarP]; · iexact HvarP
            isplitl [Hroot' Hrest']
            · iexists rest
              unfold SceneInv
              cases rest with
              | nil =>
                iexists .null, .null
                isplitr; · ipureintro; simp
                · isplitl [Hroot']; · iexact Hroot'
                  · iexact Hrest'
              | cons y tail =>
                iexists y.ptr, last
                isplitr; · ipureintro; intro z hz; exact hallRefs z (by simp [hz])
                · isplitl [Hroot']; · iexact Hroot'
                  · iexact Hrest'
            · iexact HΦ
  iapply C11.IrisLogic.wp_header 1 a1 I hstep_inv
  dsimp only [I]
  iframe HvarP HΦ
  iexists xs; iexact Hinv

-- =========================================================================
-- Section 4: Top-Level `main` Weakest Precondition & Adequacy
-- =========================================================================

set_option maxHeartbeats 400000 in
theorem scene_mem_safety_main_wp {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = sceneMemSafetyProg) :
    (emp : IProp GF) ⊢
      WP (Examples.Common.callMain sceneMemSafetyProg) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2⌝ }} := by
  let Φ : Val → IProp GF := fun v => iprop(⌜v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2⌝)
  have hszS56 : C11.sizeof G.prog.tagEnv tScene = 56 := by rw [hprog]; exact scene_sizeof
  have halS8 : C11.alignof G.prog.tagEnv tScene = 8 := by rw [hprog]; exact scene_alignof
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have hlkM : C11.lookupFunByName G.prog "main" = some (8, sceneMainFun) := by rw [hprog]; rfl
  have hlkSI : C11.lookupFunByName G.prog "scene_init" = some (0, sceneInitFun) := by rw [hprog]; rfl
  have hlkNN : C11.lookupFunByName G.prog "node_new" = some (1, nodeNewFun) := by rw [hprog]; rfl
  have hlkNR : C11.lookupFunByName G.prog "node_ref" = some (2, nodeRefFun) := by rw [hprog]; rfl
  have hlkNU : C11.lookupFunByName G.prog "node_unref" = some (3, nodeUnrefFun) := by rw [hprog]; rfl
  have hlkAL : C11.lookupFunByName G.prog "attach_last" = some (4, attachLastFun) := by rw [hprog]; rfl
  have hlkSF : C11.lookupFunByName G.prog "scene_finish" = some (7, sceneFinishFun) := by rw [hprog]; rfl
  iintro _
  unfold Examples.Common.callMain
  iapply wp_call_direct Activation.empty "main" 8 sceneMainFun none [] hlkM rfl rfl; iintro !>
  dsimp only [sceneMainFun, sceneMemSafetyProg_fn_main]
  c11_step
  let a0 : Activation := ⟨some 8, [], []⟩
  let kOut := C11.Frame.call Activation.empty
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 14 19 sceneMainFun sceneMainFun.blocks[14] sceneMainFun.scopes[0] [kOut] hfn0 rfl rfl rfl rfl; iintro !>
  simp only [sceneMainFun, sceneMemSafetyProg_fn_main, List.getElem_cons_zero, qNone_eq, tInt_eq]
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 19 16 tScene [(17, .int tInt), (18, pNode), (19, pNode)] [] (.block 14) [kOut] (by omega)
  iintro !> %slS %⟨hdS, htS, hroS⟩ HvarS
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 19 17 (.int tInt) [(18, pNode), (19, pNode)] [(16, slS.aid)] (.block 14) [kOut] (by omega)
  iintro !> %slC %⟨hdC, htC, hroC⟩ HvarC
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 19 18 pNode [(19, pNode)] [(17, slC.aid), (16, slS.aid)] (.block 14) [kOut] (by omega)
  iintro !> %slA %⟨hdA, htA, hroA⟩ HvarA
  iapply C11.IrisLogic.wp_enterScope_cons_raw a0 19 19 pNode [] [(18, slA.aid), (17, slC.aid), (16, slS.aid)] (.block 14) [kOut] (by omega)
  iintro !> %slB %⟨hdB, htB, hroB⟩ HvarB
  simp only [List.contains_nil] at hroS hroC hroA hroB
  c11_cfg
  let a1 : Activation := ⟨some 8, [⟨19, [(19, slB.aid), (18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩], []⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
  let amS : AllocMeta := slS.meta G.prog.tagEnv
  have horigS : amS.origin = .declared tScene := by simp [amS, C11.IrisLogic.Slot.meta, htS]
  have hdurS : amS.duration = .automatic := rfl
  have hszS56' : amS.size = 56 := by simp [amS, C11.IrisLogic.Slot.meta, htS, hszS56]
  have halS8' : amS.align = 8 := by simp [amS, C11.IrisLogic.Slot.meta, htS, halS8]
  have hroS' : amS.readOnly = false := hroS
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS56', halS8', hroS'⟩
  have hncC : ∀ a' dom idx, C11.initialDeclaredPtr slC.aid (.int tInt) = .obj a' dom idx →
      C11.pathIsConst G.prog.tagEnv (slC.meta G.prog.tagEnv).origin (C11.accessPathOf dom idx) = false := by
    intro a' dom idx heq; dsimp only [C11.initialDeclaredPtr] at heq; cases heq
    rw [show (slC.meta G.prog.tagEnv).origin = .declared (.int tInt) by simp [C11.IrisLogic.Slot.meta, htC],
      show G.prog.tagEnv = sceneTagEnv by rw [hprog]]; decide
  have heffC : ∀ (σ₁ : State) a' dom idx off', C11.initialDeclaredPtr slC.aid (.int tInt) = .obj a' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off' = di.base + idx * di.stride) →
      σ₁.mem.effective.get? a' = some (.declared (.int tInt)) →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem a' (slC.meta G.prog.tagEnv)
        (C11.accessPathOf dom idx) off' (.int tInt) = .ok (.declared (.int tInt)) := by
    intro σ₁ a' dom idx off' heq ⟨di, hdom, hoff⟩ he
    dsimp only [C11.initialDeclaredPtr] at heq; cases heq
    have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]
    rw [htag] at hdom ⊢
    have hd : C11.resolveDomain sceneTagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    rw [hd] at hdom; injection hdom with hdi; subst hdi; simp at hoff; subst hoff
    unfold C11.checkEffectiveWrite; rw [he, show C11.isCharacterType (.int tInt) = false by decide]
    cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, show C11.resolveEffSubobj sceneTagEnv (.int tInt) [] 0 (.int tInt) = true by decide]
  have hloadC1 : ∀ n : Int, ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdI 17) (.ofInt tInt n)
      (C11.IrisLogic.Var slC (.specified (.int tInt n))) := fun n => by
    simpa only [hdC] using C11.IrisLogic.roEval_load_var_int a1 slC tInt n
      sceneMainFun htC hfn1 (by rw [hdC]; rfl) (by rw [hdC]; rfl)
  -- Local helper: `count = count + 1;` inside an activation `ax` extending `a1`.
  have incCount : ∀ (ax : Activation) (pc' : BlockId) (ks' : List Frame) (c : Int)
      (hfnx : ax.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun)
      (hslotCx : C11.lookupSlot ax 17 = some slC.aid)
      (hc_r : C11.inRange tInt c = true) (hcp1_r : C11.inRange tInt (c + 1) = true),
      C11.IrisLogic.Var (GF := GF) slC (.specified (.int tInt c)) -∗
      (C11.IrisLogic.Var slC (.specified (.int tInt (c + 1))) -∗
        WP (ExecExpr.transfer ax (.block pc') ks') @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      WP (ExecExpr.expr ax (.store (.int tInt) (.localAddr 17) (.binOp .add tInt (tLdI 17) (tIntV 1)))
        (.stmt ax (.next pc') :: ks')) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro ax pc' ks' c hfnx hslotCx hc_r hcp1_r
    iintro HvarC Hk
    have hopenC := (C11.IrisLogic.var_open_writable (GF := GF) (sl := slC) (v := .specified (.int tInt c)) hroC).mp
    simp only [C11.IrisLogic.Slot.place, htC] at hopenC
    icases hopenC $$ HvarC with ⟨HlC, HwrC⟩
    icases (show C11.IrisLogic.Writable (GF := GF)
        ⟨C11.initialDeclaredPtr slC.aid (.int tInt), slC.meta G.prog.tagEnv, .declared (.int tInt)⟩
        (.int tInt) (.specified (.int tInt c)) ⊢
          iprop(⌜C11.IrisLogic.StoreOK G.prog.tagEnv G.cfg.strictAliasing
              ⟨C11.initialDeclaredPtr slC.aid (.int tInt), slC.meta G.prog.tagEnv, .declared (.int tInt)⟩ (.int tInt)⌝ ∗
            WritablePointsTo (slC.meta G.prog.tagEnv) (.declared (.int tInt))
              (C11.initialDeclaredPtr slC.aid (.int tInt)) (.int tInt) 1 (.specified (.int tInt c)))
        from by unfold C11.IrisLogic.Writable; exact .rfl) $$ HwrC with ⟨%hsokC, HwC⟩
    have hloadCpt : ∀ n : Int, ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ ax (tLdI 17) (.ofInt tInt n)
        (PointsTo (slC.meta G.prog.tagEnv) (.declared (.int tInt))
          (C11.initialDeclaredPtr slC.aid (.int tInt)) (.int tInt) 1 (.specified (.int tInt n))) := fun n => by
      have h := C11.IrisLogic.roEval_load_local_pt_int (GF := GF) (E := ⊤) ax slC tInt 1 n
        sceneMainFun htC hfnx (by rw [hdC]; exact hslotCx) (by rw [hdC]; rfl)
      simp only [C11.IrisLogic.Slot.place, htC, hdC] at h
      exact h
    iapply wp_store_self_ro ax (slC.meta G.prog.tagEnv) (.declared (.int tInt))
      (C11.initialDeclaredPtr slC.aid (.int tInt)) (.int tInt)
      (.specified (.int tInt c)) (.specified (.int tInt (c + 1))) (encodeInt tInt (c + 1))
      (.localAddr 17) (.binOp .add tInt (tLdI 17) (tIntV 1)) (.stmt ax (.next pc') :: ks') iprop(True)
      hncC (encodeObj_int_ok G.prog.tagEnv (c + 1) hcp1_r)
      (by rw [hprog]; exact (encodeInt_length tInt (c + 1)).trans int_sizeof_s.symm)
      (by rw [hprog]; exact represents_int_ok sceneTagEnv (c + 1) hcp1_r)
      heffC $$ [] HwC [] [] [HlC Hk]
    · itrivial
    · iapply wpΔ_localAddr_ro ax 17 sceneMainFun slC.aid (.int tInt) hfnx hslotCx rfl; ipureintro; rfl
    · iintro _ HwC'
      icases wpt_split $$ HwC' with ⟨_, HpC'⟩
      iapply wpΔ_binOp_ro ax .add tInt _ _ (.ofInt tInt c) (.ofInt tInt 1) (.ofInt tInt (c + 1)) _ iprop(True)
        (evalTermBinOp_add_int c 1 hc_r ir1 hcp1_r) $$ HpC' [] [] [] []
      · itrivial
      · iintro Hp; iapply hloadCpt c $$ Hp
      · iintro _; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
        · itrivial
      · iintro Hp _; isplitr; · ipureintro; rfl
        · isplitr; · itrivial
          · unfold WritablePointsTo; isplitr; · ipureintro; exact hroC
            · iexact Hp
    · iintro _ HwC'
      icases wpt_split $$ HwC' with ⟨_, HpC'⟩
      dsimp only [finish]; c11_cfg
      iapply Hk
      have hcloseC := (C11.IrisLogic.var_open_writable (GF := GF) (sl := slC) (v := .specified (.int tInt (c + 1))) hroC).mpr
      simp only [C11.IrisLogic.Slot.place, htC] at hcloseC
      iapply hcloseC; iframe HlC
      unfold C11.IrisLogic.Writable WritablePointsTo
      isplitr; · ipureintro; exact hsokC
      isplitr; · ipureintro; exact hroC
      · iexact HpC'
  -- Shared epilogue (blocks 2..0): scene_finish(&s); return count;
  have afterB : ∀ (xs2 : List NodeEntry) (c2 : Int) (pA_v pB_v : PtrVal),
      (c2 = 0 ∨ c2 = 1 ∨ c2 = 2) →
      SceneInv (GF := GF) slS.aid amS xs2 -∗
      C11.IrisLogic.SlotLife (GF := GF) slS -∗
      C11.IrisLogic.Var (GF := GF) slC (.specified (.int tInt c2)) -∗
      C11.IrisLogic.Var (GF := GF) slA (.specified (.ptr pA_v)) -∗
      C11.IrisLogic.Var (GF := GF) slB (.specified (.ptr pB_v)) -∗
      WP (ExecExpr.transfer a1 (.block 2) [kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro xs2 c2 pA_v pB_v hc2
    iintro Hinv HlS HvarC HvarA HvarB
    c11_cfg
    iapply wp_call1_ro a1 "scene_finish" 7 sceneFinishFun (.localAddr 16)
      (.ofPtr (C11.initialDeclaredPtr slS.aid tScene)) iprop(True) [.stmt a1 (.next 1), kOut] hlkSF
      (by iintro _; iapply wpΔ_localAddr_ro a1 16 sceneMainFun slS.aid tScene hfn1 rfl rfl; isplitr; · ipureintro; rfl
          · itrivial) rfl
      $$ [] [Hinv HlS HvarC HvarA HvarB]
    · itrivial
    · iintro _
      have hblSF := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.next 1), kOut]
        (ExecExpr.bindParams 7 [(15, pScene, .ofPtr (C11.initialDeclaredPtr slS.aid tScene))] [] 1 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblSF
      simp only [sceneFinishFun, sceneMemSafetyProg_fn_scene_finish, qNone_eq, List.zip, List.map, List.zipWith] at hblSF ⊢
      iapply hblSF
      iapply scene_finish_spec hprog slS.aid amS xs2 $$ Hinv [HlS HvarC HvarA HvarB]
      iintro HinvEmpty
      dsimp only [finish]; c11_cfg
      -- Block 1: return count;
      iapply wp_expr_ro a1 _ [.stmt a1 .ret, kOut]
      iapply C11.IrisLogic.wpΔ_wand $$ [HvarC] [HinvEmpty HlS HvarA HvarB]
      · iapply hloadC1 c2 $$ HvarC
      · iintro %v ⟨%hv, HvarC⟩; subst hv; dsimp only [finish]
        c11_cfg
        iapply C11.IrisLogic.wp_transfer_pop_var a1 19 slB [(18, slA.aid), (17, slC.aid), (16, slS.aid)] []
          (.ret (.ofInt tInt c2)) [kOut] sceneMainFun [] (.specified (.ptr pB_v))
          hfn1 (by simp [a1, hdB]) rfl (by simp [a1, C11.commonPrefixLen]) $$ HvarB; iintro !>
        iapply C11.IrisLogic.wp_transfer_pop_var ⟨some 8, [⟨19, [(18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩], []⟩
          19 slA [(17, slC.aid), (16, slS.aid)] [] (.ret (.ofInt tInt c2)) [kOut] sceneMainFun [] (.specified (.ptr pA_v))
          hfn1 (by simp [hdA]) rfl (by simp [C11.commonPrefixLen]) $$ HvarA; iintro !>
        iapply C11.IrisLogic.wp_transfer_pop_var ⟨some 8, [⟨19, [(17, slC.aid), (16, slS.aid)]⟩], []⟩
          19 slC [(16, slS.aid)] [] (.ret (.ofInt tInt c2)) [kOut] sceneMainFun [] (.specified (.int tInt c2))
          hfn1 (by simp [hdC]) rfl (by simp [C11.commonPrefixLen]) $$ HvarC; iintro !>
        icases SceneInv_elim $$ HinvEmpty with ⟨%f0, %l0, _, Hroot0, _⟩
        have hsaS := C11.IrisLogic.slotLife_to_stackAlloc (GF := GF) (sl := slS)
        simp only [htS] at hsaS
        iapply wp_transfer_pop_slot ⟨some 8, [⟨19, [(16, slS.aid)]⟩], []⟩ 19 16 slS.aid [] []
          (.ret (.ofInt tInt c2)) [kOut] sceneMainFun [] tScene amS (.declared tScene) (by omega)
          hfn1 rfl rfl (by simp [C11.commonPrefixLen]) $$ [HlS] [Hroot0]
        · iapply hsaS $$ HlS
        · iapply nodeFields_to_fullBlock hprog $$ Hroot0
        · iintro !>
          dsimp only [kOut]
          c11_pures
          ipureintro
          rcases hc2 with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
  -- Shared middle (blocks 6..3): b = node_new(2); if (b != NULL) { attach_last(&s.root, b); count++; }
  have afterA : ∀ (xs1 : List NodeEntry) (c1 : Int) (pA_v : PtrVal),
      (c1 = 0 ∨ c1 = 1) →
      SceneInv (GF := GF) slS.aid amS xs1 -∗
      C11.IrisLogic.SlotLife (GF := GF) slS -∗
      C11.IrisLogic.Var (GF := GF) slC (.specified (.int tInt c1)) -∗
      C11.IrisLogic.Var (GF := GF) slA (.specified (.ptr pA_v)) -∗
      C11.IrisLogic.VarRaw (GF := GF) slB -∗
      WP (ExecExpr.transfer a1 (.block 6) [kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro xs1 c1 pA_v hc1
    have hc1_r : C11.inRange tInt c1 = true := by rcases hc1 with rfl | rfl <;> decide
    have hc1p1_r : C11.inRange tInt (c1 + 1) = true := by rcases hc1 with rfl | rfl <;> decide
    iintro Hinv HlS HvarC HvarA HvarB
    c11_cfg
    iapply wp_call1_ro a1 "node_new" 1 nodeNewFun (tIntV 2) (.ofInt tInt 2) iprop(True) [.stmt a1 (.initDecl 19 5), kOut] hlkNN
      (by iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
          · itrivial) rfl
      $$ [] [Hinv HlS HvarC HvarA HvarB]
    · itrivial
    · iintro _
      have hblNN := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.initDecl 19 5), kOut]
        (ExecExpr.bindParams 1 [(2, .int tInt, .ofInt tInt 2)] [] 13 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblNN
      simp only [nodeNewFun, sceneMemSafetyProg_fn_node_new, tInt_eq, List.zip, List.map, List.zipWith] at hblNN ⊢
      iapply hblNN
      iapply node_new_spec hprog 2 ir2
      iintro %vb Hvb
      dsimp only [finish]; c11_cfg
      icases Hvb with (%hnull | ⟨%b, %⟨hvb, hb_id, hb_refs, hb_st, hb_act, hb_f, hb_l⟩, Hb⟩)
      · subst hnull
        dsimp only [Val.ofPtr]
        have hresB := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slB 5 sceneMainFun (.specified (.ptr .null))
          (C11.encodePtr .null) [kOut] hfn1 (by rw [hdB]; rfl) (by rw [hdB, htB]; rfl)
          (by rw [htB]; exact encodeObj_ptr_ok G.prog.tagEnv tNode .null)
          (by rw [htB, C11.encodePtr_length]; omega)
          (by rw [htB]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode .null hszP8)
        rw [hdB] at hresB
        iapply hresB $$ HvarB
        iintro !> HvarB
        have hloadB1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 19) (.ofPtr .null)
            (C11.IrisLogic.Var slB (.specified (.ptr .null))) := by
          simpa only [hdB] using C11.IrisLogic.roEval_load_var_ptr a1 slB qNone tNode .null
            sceneMainFun htB hfn1 (by rw [hdB]; rfl) (by rw [hdB]; rfl)
        c11_cfg
        iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 2), kOut]
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
        have hb5 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
          (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
          (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 19) []) (.expr a1 (.convPtr tNode tNullN) []) [])
        dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb5 ⊢
        simp only [qNone_eq]
        iapply hb5
        have hu5 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
          (e1 := .expr a1 (tLdN 19) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
          (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var slB (.specified (.ptr .null))))
          (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
          (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
            (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
            (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
          boundIndep_readOnly (by simp [C11.hasActiveCall])
        rw [bound_readOnly_union] at hu5; dsimp only [ExecExpr.unseqInit] at hu5
        iapply hu5 $$ [HvarB] [] [Hinv HlS HvarC HvarA]
        · iapply hloadB1 $$ HvarB
        · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
        · iintro %v1 %v2 ⟨%hv1, HvarB⟩ %hv2; subst hv1 hv2
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
            simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.ptrCmp, finish]; rfl)
          iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
          simp only [Bool.true_eq_false, ↓reduceIte]
          iapply wp_resume_branch_false a1 4 2 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
          iapply afterB xs1 c1 pA_v .null (by rcases hc1 with rfl | rfl <;> simp)
            $$ Hinv HlS HvarC HvarA HvarB
      · subst hvb; dsimp only [Val.ofPtr]
        have hresB := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slB 5 sceneMainFun (.specified (.ptr b.ptr))
          (C11.encodePtr b.ptr) [kOut] hfn1 (by rw [hdB]; rfl) (by rw [hdB, htB]; rfl)
          (by rw [htB]; exact encodeObj_ptr_ok G.prog.tagEnv tNode b.ptr)
          (by rw [htB, C11.encodePtr_length]; omega)
          (by rw [htB]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode b.ptr hszP8)
        rw [hdB] at hresB
        iapply hresB $$ HvarB
        iintro !> HvarB
        have hloadB1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 19) (.ofPtr b.ptr)
            (C11.IrisLogic.Var slB (.specified (.ptr b.ptr))) := by
          simpa only [hdB] using C11.IrisLogic.roEval_load_var_ptr a1 slB qNone tNode b.ptr
            sceneMainFun htB hfn1 (by rw [hdB]; rfl) (by rw [hdB]; rfl)
        icases HeapNode_elim $$ Hb with ⟨HmB, %⟨hvB, hidB, hrefsB, hstB, hactB⟩, HB0, HB1, HB2, HB3, HB4, HB5, HB6, HB7, HB8⟩
        have hneB0 : (encodeInt tInt b.id).length > 0 := by rw [encodeInt_length]; decide
        c11_cfg
        iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 2), kOut]
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
        have hb5 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
          (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
          (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 19) []) (.expr a1 (.convPtr tNode tNullN) []) [])
        dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb5 ⊢
        simp only [qNone_eq]
        iapply hb5
        have hu5 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
          (e1 := .expr a1 (tLdN 19) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
          (Φ1 := fun v => iprop(⌜v = .ofPtr b.ptr⌝ ∗ C11.IrisLogic.Var slB (.specified (.ptr b.ptr))))
          (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
          (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
            (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
            (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
          boundIndep_readOnly (by simp [C11.hasActiveCall])
        rw [bound_readOnly_union] at hu5; dsimp only [ExecExpr.unseqInit] at hu5
        iapply hu5 $$ [HvarB] [] [Hinv HlS HvarC HvarA HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8]
        · iapply hloadB1 $$ HvarB
        · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
        · iintro %v1 %v2 ⟨%hv1, HvarB⟩ %hv2; subst hv1 hv2
          have hcmpB1 := nodePtr_cmp_null hprog (aid := b.aid) hvB .ne (.inr rfl)
          iapply C11.IrisLogic.wpΔ_step_det_slice hneB0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
            have hc' := hcmpB1 σ.mem hreq
            change C11.ptrCmp G.prog.tagEnv σ.mem .ne b.ptr .null = .ok 1 at hc'
            simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HB0
          iintro !> HB0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
          iapply wp_resume_branch_true a1 4 2 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
          -- Enter empty scope 21, call attach_last(&s.root, b), count++, exit scope 21
          let a3 : Activation := { a1 with scopes := ⟨21, []⟩ :: a1.scopes }
          have hfn3 : a3.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := hfn1
          have hloadB3 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a3 (tLdN 19) (.ofPtr b.ptr)
              (C11.IrisLogic.Var slB (.specified (.ptr b.ptr))) := by
            simpa only [hdB] using C11.IrisLogic.roEval_load_var_ptr a3 slB qNone tNode b.ptr
              sceneMainFun htB hfn3 (by rw [hdB]; rfl) (by rw [hdB]; rfl)
          iapply wp_transfer_enter_empty a1 4 21 sceneMainFun sceneMainFun.blocks[4] sceneMainFun.scopes[1] [kOut] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
          c11_cfg
          icases SceneInv_elim $$ Hinv with ⟨%f1, %l1, %hrefs1, Hroot1, Hseg1⟩
          icases NodeFields_elim $$ Hroot1 with ⟨%⟨_, _, _, _, _⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
          have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
          simp only [qNone_eq]
          iapply wp_call2_ro a3 "attach_last" 4 attachLastFun (tRoot (.localAddr 16)) (tLdN 19)
            (.ofPtr (nodePtr slS.aid tScene [.field 0])) (.ofPtr b.ptr) _ _ [.stmt a3 (.next 3), kOut] hlkAL
            (by iintro HR0'
                dsimp only [tRoot]
                iapply wpΔ_memberShift_ro_sep a3 (.localAddr 16) "Scene" "root"
                  (C11.initialDeclaredPtr slS.aid tScene) (nodePtr slS.aid tScene [.field 0])
                  slS.aid 0 1 amS (.declared tScene) (encodeInt tInt 0) iprop(True) hne0 (scene_root_memberShift hprog)
                  $$ [] HR0' [] []
                · itrivial
                · iintro _; iapply wpΔ_localAddr_ro a3 16 sceneMainFun slS.aid tScene hfn3 rfl rfl; isplitr; · ipureintro; rfl
                  · itrivial
                · iintro _ HR0''; isplitr; · ipureintro; rfl
                  · iexact HR0'')
            hloadB3 rfl
            $$ HR0 HvarB [Hseg1 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8 HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8 HlS HvarC HvarA]
          iintro HR0 HvarB
          have hblAL := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [C11.Frame.call a3, .stmt a3 (.next 3), kOut]
            (ExecExpr.bindParams 4 [(7, pNode, .ofPtr (nodePtr slS.aid tScene [.field 0])), (8, pNode, .ofPtr b.ptr)] [] 8 [] [])
          rw [C11.IrisLogic.plugList_bindParams] at hblAL
          simp only [attachLastFun, sceneMemSafetyProg_fn_attach_last, qNone_eq, List.zip, List.map, List.zipWith] at hblAL ⊢
          iapply hblAL
          iapply attach_last_spec hprog xs1 b
            $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] Hseg1 [HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8] [HlS HvarC HvarA HvarB]
          · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
            · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
          · unfold HeapNode NodeFields; isplitl [HmB]; · iexact HmB
            isplitr; · ipureintro; exact ⟨hvB, hidB, hrefsB, hstB, hactB⟩
            · rw [hb_f, hb_l]
              iframe HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8
          · iintro Hroot2 Hseg2
            dsimp only [finish]; c11_cfg
            -- Block 3: count = count + 1;
            iapply incCount a3 2 [kOut] c1 hfn3 rfl hc1_r hc1p1_r $$ HvarC
            iintro HvarC'
            iapply wp_transfer_pop_empty a3 21 [⟨19, [(19, slB.aid), (18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩] (.block 2) [kOut] sceneMainFun [19] hfn3 rfl rfl (by simp [a3, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
            iapply afterB (xs1 ++ [b]) (c1 + 1) pA_v b.ptr (by rcases hc1 with rfl | rfl <;> simp)
              $$ [Hroot2 Hseg2] HlS HvarC' HvarA HvarB
            unfold SceneInv
            iexists (if xs1.isEmpty then b.ptr else f1), b.ptr
            isplitr; · ipureintro; intro y hy; rcases List.mem_append.mp hy with hy | hy
                       · exact hrefs1 y hy
                       · simp only [List.mem_singleton] at hy; subst hy; exact hb_refs
            · iframe Hroot2 Hseg2
  -- Block 14: scene_init(&s);
  iapply wp_call1_ro a1 "scene_init" 0 sceneInitFun (.localAddr 16)
    (.ofPtr (C11.initialDeclaredPtr slS.aid tScene)) iprop(True) [.stmt a1 (.next 13), kOut] hlkSI
    (by iintro _; iapply wpΔ_localAddr_ro a1 16 sceneMainFun slS.aid tScene hfn1 rfl rfl; isplitr; · ipureintro; rfl
        · itrivial) rfl
    $$ [] [HvarS HvarC HvarA HvarB]
  · itrivial
  · iintro _
    have hblSI := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
      [C11.Frame.call a1, .stmt a1 (.next 13), kOut]
      (ExecExpr.bindParams 0 [(1, pScene, .ofPtr (C11.initialDeclaredPtr slS.aid tScene))] [] 9 [] [])
    rw [C11.IrisLogic.plugList_bindParams] at hblSI
    simp only [sceneInitFun, sceneMemSafetyProg_fn_scene_init, qNone_eq, List.zip, List.map, List.zipWith] at hblSI ⊢
    iapply hblSI
    icases (show C11.IrisLogic.VarRaw (GF := GF) slS ⊢
        iprop(C11.IrisLogic.SlotLife slS ∗
          Slice slS.aid 0 1 amS (.declared tScene) (List.replicate 56 .unspec))
        from by unfold C11.IrisLogic.VarRaw; simp only [htS, hszS56]; exact .rfl) $$ HvarS with ⟨HlS, HsS⟩
    iapply scene_init_spec hprog slS.aid amS horigS hdurS hszS56' halS8' hroS'
      $$ [HsS] [HlS HvarC HvarA HvarB]
    · iexact HsS
    · iintro Hinv0
      dsimp only [finish]; c11_cfg
      -- Block 13: int count = 0;
      iapply wp_term_val a1 (.ofInt tInt 0) _; iintro !>
      dsimp only [finish, Val.ofInt]
      have hresC := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slC 12 sceneMainFun (.specified (.int tInt 0))
        (encodeInt tInt 0) [kOut] hfn1 (by rw [hdC]; rfl) (by rw [hdC, htC]; rfl)
        (by rw [htC]; exact encodeObj_int_ok G.prog.tagEnv 0 ir0)
        (by rw [htC, encodeInt_length, hszI4]; rfl)
        (by rw [htC]; exact Examples.Common.represents_int_ok G.prog.tagEnv 0 ir0)
      rw [hdC] at hresC
      iapply hresC $$ HvarC
      iintro !> HvarC
      -- Block 12: struct Node *a = node_new(1);
      c11_cfg
      iapply wp_call1_ro a1 "node_new" 1 nodeNewFun (tIntV 1) (.ofInt tInt 1) iprop(True) [.stmt a1 (.initDecl 18 11), kOut] hlkNN
        (by iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial) rfl
        $$ [] [Hinv0 HlS HvarC HvarA HvarB]
      · itrivial
      · iintro _
        have hblNN := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
          [C11.Frame.call a1, .stmt a1 (.initDecl 18 11), kOut]
          (ExecExpr.bindParams 1 [(2, .int tInt, .ofInt tInt 1)] [] 13 [] [])
        rw [C11.IrisLogic.plugList_bindParams] at hblNN
        simp only [nodeNewFun, sceneMemSafetyProg_fn_node_new, tInt_eq, List.zip, List.map, List.zipWith] at hblNN ⊢
        iapply hblNN
        iapply node_new_spec hprog 1 ir1
        iintro %va Hva
        dsimp only [finish]; c11_cfg
        icases Hva with (%hnull | ⟨%a, %⟨hva, ha_id, ha_refs, ha_st, ha_act, ha_f, ha_l⟩, Ha⟩)
        · subst hnull; dsimp only [Val.ofPtr]
          have hresA := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slA 11 sceneMainFun (.specified (.ptr .null))
            (C11.encodePtr .null) [kOut] hfn1 (by rw [hdA]; rfl) (by rw [hdA, htA]; rfl)
            (by rw [htA]; exact encodeObj_ptr_ok G.prog.tagEnv tNode .null)
            (by rw [htA, C11.encodePtr_length]; omega)
            (by rw [htA]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode .null hszP8)
          rw [hdA] at hresA
          iapply hresA $$ HvarA
          iintro !> HvarA
          have hloadA1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 18) (.ofPtr .null)
              (C11.IrisLogic.Var slA (.specified (.ptr .null))) := by
            simpa only [hdA] using C11.IrisLogic.roEval_load_var_ptr a1 slA qNone tNode .null
              sceneMainFun htA hfn1 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
          c11_cfg
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 10 6), kOut]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb11 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 18) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb11 ⊢
          simp only [qNone_eq]
          iapply hb11
          have hu11 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 18) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ C11.IrisLogic.Var slA (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu11; dsimp only [ExecExpr.unseqInit] at hu11
          iapply hu11 $$ [HvarA] [] [Hinv0 HlS HvarC HvarB]
          · iapply hloadA1 $$ HvarA
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HvarA⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            simp only [Bool.true_eq_false, ↓reduceIte]
            iapply wp_resume_branch_false a1 10 6 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
            iapply afterA [] 0 .null (.inl rfl) $$ Hinv0 HlS HvarC HvarA HvarB
        · subst hva; dsimp only [Val.ofPtr]
          have hresA := C11.IrisLogic.wp_resume_initDecl_var (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) a1 slA 11 sceneMainFun (.specified (.ptr a.ptr))
            (C11.encodePtr a.ptr) [kOut] hfn1 (by rw [hdA]; rfl) (by rw [hdA, htA]; rfl)
            (by rw [htA]; exact encodeObj_ptr_ok G.prog.tagEnv tNode a.ptr)
            (by rw [htA, C11.encodePtr_length]; omega)
            (by rw [htA]; exact Examples.Common.represents_ptr_ok G.prog.tagEnv tNode a.ptr hszP8)
          rw [hdA] at hresA
          iapply hresA $$ HvarA
          iintro !> HvarA
          have hloadA1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 18) (.ofPtr a.ptr)
              (C11.IrisLogic.Var slA (.specified (.ptr a.ptr))) := by
            simpa only [hdA] using C11.IrisLogic.roEval_load_var_ptr a1 slA qNone tNode a.ptr
              sceneMainFun htA hfn1 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
          icases HeapNode_elim $$ Ha with ⟨HmA, %⟨hvA, hidA, hrefsA, hstA, hactA⟩, HA0, HA1, HA2, HA3, HA4, HA5, HA6, HA7, HA8⟩
          have hneA0 : (encodeInt tInt a.id).length > 0 := by rw [encodeInt_length]; decide
          c11_cfg
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 10 6), kOut]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb11 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 18) []) (.expr a1 (.convPtr tNode tNullN) []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb11 ⊢
          simp only [qNone_eq]
          iapply hb11
          have hu11 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 18) []) (e2 := .expr a1 (.convPtr tNode tNullN) [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr a.ptr⌝ ∗ C11.IrisLogic.Var slA (.specified (.ptr a.ptr))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu11; dsimp only [ExecExpr.unseqInit] at hu11
          iapply hu11 $$ [HvarA] [] [Hinv0 HlS HvarC HvarB HmA HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8]
          · iapply hloadA1 $$ HvarA
          · dsimp only [tNullN]; iapply wpΔ_convNull_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HvarA⟩ %hv2; subst hv1 hv2
            have hcmpA1 := nodePtr_cmp_null hprog (aid := a.aid) hvA .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneA0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmpA1 σ.mem hreq
              change C11.ptrCmp G.prog.tagEnv σ.mem .ne a.ptr .null = .ok 1 at hc'
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HA0
            iintro !> HA0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 10 6 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
            -- Enter empty scope 20, run node_ref(a), node_unref(a), attach_last(&s.root, a), count++, exit scope 20
            let a2 : Activation := { a1 with scopes := ⟨20, []⟩ :: a1.scopes }
            have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := hfn1
            have hloadA2 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a2 (tLdN 18) (.ofPtr a.ptr)
                (C11.IrisLogic.Var slA (.specified (.ptr a.ptr))) := by
              simpa only [hdA] using C11.IrisLogic.roEval_load_var_ptr a2 slA qNone tNode a.ptr
                sceneMainFun htA hfn2 (by rw [hdA]; rfl) (by rw [hdA]; rfl)
            iapply wp_transfer_enter_empty a1 10 20 sceneMainFun sceneMainFun.blocks[10] sceneMainFun.scopes[2] [kOut] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
            -- Block 10: node_ref(a); (refs 1 -> 2)
            c11_cfg
            simp only [qNone_eq]
            iapply wp_call1_ro a2 "node_ref" 2 nodeRefFun (tLdN 18) (.ofPtr a.ptr) _ [.stmt a2 (.next 9), kOut] hlkNR
              hloadA2 rfl $$ HvarA [Hinv0 HlS HvarC HvarB HmA HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8]
            iintro HvarA
            have hblNR := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
              [C11.Frame.call a2, .stmt a2 (.next 9), kOut]
              (ExecExpr.bindParams 2 [(4, pNode, .ofPtr (nodePtr a.aid tNode []))] [] 1 [] [])
            rw [C11.IrisLogic.plugList_bindParams] at hblNR
            simp only [nodeRefFun, sceneMemSafetyProg_fn_node_ref, qNone_eq, List.zip, List.map, List.zipWith] at hblNR ⊢
            dsimp only [NodeEntry.ptr]
            iapply hblNR
            iapply node_ref_spec hprog (aid := a.aid) (rootTy := tNode) (basePath := []) (Eeff := .planned tNode) (am := a.am)
              (id := a.id) (refs := 1) (st := a.st) (act := a.act)
              (parent := .null) (first := a.first) (last := a.last) (prev := .null) (next := .null) ir2
              $$ [HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8] [Hinv0 HlS HvarC HvarA HvarB HmA]
            · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvA, hidA, ir1, hstA, hactA⟩
              · rw [show (1 : Int) = a.refs from ha_refs.symm, ha_f, ha_l]; iframe HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8
            · iintro HaF2
              dsimp only [finish]; c11_cfg
              -- Block 9: node_unref(a); (refs 2 -> 1, stays live!)
              simp only [qNone_eq]
              dsimp only [NodeEntry.ptr] at hloadA2 ⊢
              iapply wp_call1_ro a2 "node_unref" 3 nodeUnrefFun (tLdN 18) (.ofPtr (nodePtr a.aid tNode [])) _ [.stmt a2 (.next 8), kOut] hlkNU
                hloadA2 rfl $$ HvarA [Hinv0 HlS HvarC HvarB HmA HaF2]
              iintro HvarA
              have hblNU := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
                [C11.Frame.call a2, .stmt a2 (.next 8), kOut]
                (ExecExpr.bindParams 3 [(5, pNode, .ofPtr a.ptr)] [] 4 [] [])
              rw [C11.IrisLogic.plugList_bindParams] at hblNU
              simp only [nodeUnrefFun, sceneMemSafetyProg_fn_node_unref, qNone_eq, List.zip, List.map, List.zipWith] at hblNU ⊢
              dsimp only [NodeEntry.ptr] at hblNU
              iapply hblNU
              let aRef2 : NodeEntry := { a with refs := 2 }
              rw [show nodePtr a.aid tNode [] = aRef2.ptr from rfl]
              iapply node_unref_spec hprog aRef2 (parent := .null) (first := a.first) (last := a.last) (prev := .null) (next := .null)
                (by change (2 : Int) ≥ 1; omega) ir2 ir1
                $$ [HmA HaF2] [Hinv0 HlS HvarC HvarA HvarB]
              · unfold HeapNode; isplitl [HmA]; · dsimp only [NodeEntry.ptr, aRef2]; iexact HmA
                exact .rfl
              · simp only [show ¬(aRef2.refs = 1) by simp [aRef2], ↓reduceIte]
                iintro Ha1
                dsimp only [finish]; c11_step; c11_step; c11_step; c11_step
                -- Block 8: attach_last(&s.root, a);
                icases SceneInv_elim $$ Hinv0 with ⟨%f0, %l0, _, Hroot0, Hseg0⟩
                icases NodeFields_elim $$ Hroot0 with ⟨%⟨_, _, _, _, _⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
                have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
                rw [show C11.qNone = qNone from rfl]
                dsimp only [aRef2, NodeEntry.ptr] at *
                iapply wp_call2_ro a2 "attach_last" 4 attachLastFun (tRoot (.localAddr 16)) (tLdN 18)
                  (.ofPtr (nodePtr slS.aid tScene [.field 0])) (.ofPtr a.ptr) _ _ [.stmt a2 (.next 7), kOut] hlkAL
                  (by iintro HR0'
                      dsimp only [tRoot]
                      iapply wpΔ_memberShift_ro_sep a2 (.localAddr 16) "Scene" "root"
                        (C11.initialDeclaredPtr slS.aid tScene) (nodePtr slS.aid tScene [.field 0])
                        slS.aid 0 1 amS (.declared tScene) (encodeInt tInt 0) iprop(True) hne0 (scene_root_memberShift hprog)
                        $$ [] HR0' [] []
                      · itrivial
                      · iintro _; iapply wpΔ_localAddr_ro a2 16 sceneMainFun slS.aid tScene hfn2 rfl rfl; isplitr; · ipureintro; rfl
                        · itrivial
                      · iintro _ HR0''; isplitr; · ipureintro; rfl
                        · iexact HR0'')
                  hloadA2 rfl
                  $$ HR0 HvarA [Hseg0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8 Ha1 HlS HvarC HvarB]
                iintro HR0 HvarA
                have hblAL := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
                  [C11.Frame.call a2, .stmt a2 (.next 7), kOut]
                  (ExecExpr.bindParams 4 [(7, pNode, .ofPtr (nodePtr slS.aid tScene [.field 0])), (8, pNode, .ofPtr a.ptr)] [] 8 [] [])
                rw [C11.IrisLogic.plugList_bindParams] at hblAL
                simp only [attachLastFun, sceneMemSafetyProg_fn_attach_last, qNone_eq, List.zip, List.map, List.zipWith] at hblAL ⊢
                iapply hblAL
                let aRef1 : NodeEntry := { aRef2 with refs := 2 - 1 }
                rw [show a.ptr = aRef1.ptr from rfl]
                iapply attach_last_spec hprog [] aRef1
                  $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] Hseg0 Ha1 [HlS HvarC HvarA HvarB]
                · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
                  · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
                · iintro Hroot1 Hseg1
                  dsimp only [finish]; c11_cfg
                  -- Block 7: count = count + 1;
                  iapply incCount a2 6 [kOut] 0 hfn2 rfl ir0 ir1 $$ HvarC
                  iintro HvarC'
                  iapply wp_transfer_pop_empty a2 20 [⟨19, [(19, slB.aid), (18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩] (.block 6) [kOut] sceneMainFun [19] hfn2 rfl rfl (by simp [a2, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
                  iapply afterA [aRef1] (0 + 1) (nodePtr a.aid tNode []) (.inr rfl) $$ [Hroot1 Hseg1] HlS HvarC' HvarA HvarB
                  unfold SceneInv
                  iexists aRef1.ptr, aRef1.ptr
                  isplitr; · ipureintro; intro y hy; simp only [List.mem_singleton] at hy; subst hy; rfl
                  · simp only [List.isEmpty_nil, ↓reduceIte]
                    iframe Hroot1 Hseg1

/-- End-to-end adequacy theorem for the Proscenium scene-graph memory-safety port:
    starting from `initState sceneMemSafetyProg cfg = .ok σ0`, every execution under
    ISO C11 strict aliasing and nondeterministic `malloc` is stuck-free and UB-free
    (no use-after-free, invalid free, out-of-bounds, or effective-type fault)
    and returns `0`, `1`, or `2`.
    (All heap allocations are freed during `scene_mem_safety_main_wp`'s Iris proof;
    the adequacy postcondition itself asserts `NotStuck` and the return value.) -/
theorem scene_mem_safety_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState sceneMemSafetyProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (Examples.Common.callMain sceneMemSafetyProg) σ0
        (fun v _ => v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S sceneMemSafetyProg cfg σ0 hinit
  intro G hprog _hcfg
  exact (Iris.BI.Affine.affine (P := C11.IrisLogic.globalsOwn (GF := C11S) sceneMemSafetyProg)).trans
    (scene_mem_safety_main_wp hprog)

#print axioms Examples.SceneMemSafety.scene_finish_spec
#print axioms Examples.SceneMemSafety.scene_mem_safety_adequate

end Specs

end Examples.SceneMemSafety
