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

theorem node_storeOK (hprog : G.prog = sceneMemSafetyProg)
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (off : Nat) (ty : CType)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, ty)) :
    C11.IrisLogic.StoreOK G.prog.tagEnv G.cfg.strictAliasing ⟨nodeFldPtr aid rootTy basePath ord, am, Eeff⟩ ty :=
  ⟨node_valid_notConst hprog hv ord hord,
   node_valid_effWrite hprog hv ord hord off ty hrp⟩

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
  unfold NodeFields
  iintro ⟨%⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  c11_enter_fn [HvarP]
  rename_i aid_4
  let a1 : Activation := ⟨some 2, [⟨4, []⟩], [(4, aid_4)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeRefFun := by rw [hprog]; rfl
  have _hms1 := node_valid_memberShift hprog (aid := aid) hv 1 (by decide)
  rw [show nodeFldName 1 = "references" from rfl] at _hms1
  have _hvta1 := node_valid_vta hprog (aid := aid) hv 1 (by decide) 4 (.int tInt) (by decide)
  have _hok1 := node_storeOK hprog (aid := aid) hv 1 (by decide) 4 (.int tInt) (by decide)
  dsimp only [nodePtr, nodeFldPtr] at _hms1 _hvta1 _hok1
  have _hro := hv.ro_false
  simp only [qNone_eq]
  rcases hv with ⟨rfl, rfl, rfl, horig, hdur, hsz, hal, hro⟩ | ⟨rfl, rfl, rfl, horig, hdur, hsz, hal, hro⟩
  · c11_store H1
    c11_cfg; c11_return; c11_val
    iapply HΦ
    isplitr; · ipureintro; exact ⟨.inl ⟨rfl, rfl, rfl, horig, hdur, hsz, hal, hro⟩, hid, hrefs1, hst, hact⟩
    · iframe H0 H1 H2 H3 H4 H5 H6 H7 H8
  · c11_store H1
    c11_cfg; c11_return; c11_val
    iapply HΦ
    isplitr; · ipureintro; exact ⟨.inr ⟨rfl, rfl, rfl, horig, hdur, hsz, hal, hro⟩, hid, hrefs1, hst, hact⟩
    · iframe H0 H1 H2 H3 H4 H5 H6 H7 H8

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
  unfold HeapNode NodeFields
  iintro ⟨Hm, %⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  c11_enter_fn [HvarP] [HrawR]
  rename_i aid_5 aid_6
  let a1 : Activation := ⟨some 3, [⟨5, [(6, aid_6)]⟩], [(5, aid_5)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := by rw [hprog]; rfl
  have _hms1 := node_valid_memberShift hprog (aid := x.aid) hv 1 (by decide)
  dsimp only [nodeFldName] at _hms1
  have _hvta1 := node_valid_vta hprog (aid := x.aid) hv 1 (by decide) 4 (.int tInt) (by decide)
  have _hok1 := node_storeOK hprog (aid := x.aid) hv 1 (by decide) 4 (.int tInt) (by decide)
  have _hro := hv.ro_false
  -- Block 4: int r = n->references - 1;
  simp only [qNone_eq]
  dsimp only [NodeEntry.ptr] at *
  c11_eval
  c11_init as HvarR
  -- Block 3: n->references = r;
  c11_cfg
  simp only [qNone_eq]
  c11_store H1
  -- Block 2: if (r == 0) free(n);
  c11_cfg
  c11_eval
  c11_branch h1
  · have h1' : x.refs = 1 := by omega
    -- Block 1: free((void *)n); (inside empty scope 6)
    let a1t : Activation := { a1 with scopes := ⟨6, []⟩ :: a1.scopes }
    have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := hfn1
    iapply wp_transfer_enter_empty a1 1 6 nodeUnrefFun nodeUnrefFun.blocks[1] nodeUnrefFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
    iintro !> !>
    c11_cfg
    iapply wp_term_free
    iintro !>
    simp only [qNone_eq]
    c11_eval
    have hsz_x : x.am.size = 56 := hv.size_eq
    have hpx : nodePtr x.aid tNode [] = C11.initialHeapPtr x.aid (some tNode) x.am.size := by
      rw [hsz_x]; rfl
    ihave Hfb : FullBlock x.aid x.am (.planned tNode) $$ [H0 H1 H2 H3 H4 H5 H6 H7 H8]
    · iapply nodeFields_to_fullBlock hprog (rootTy := tNode) (basePath := [])
        (id := x.id) (refs := 0) (st := x.st) (act := x.act)
        (parent := parent) (first := first) (last := last) (prev := prev) (next := next)
      unfold NodeFields
      isplitr; · ipureintro; exact ⟨hv, hid, by decide, hst, hact⟩
      · rw [h1', show (1 - 1 : Int) = 0 from rfl] at *
        iframe H0 H1 H2 H3 H4 H5 H6 H7 H8
    iapply wp_free a1t (nodePtr x.aid tNode []) tNode x.aid x.am (.planned tNode) [.stmt a1t (.next 0)]
      (by omega) (by rw [hprog]; change C11.sizeof sceneTagEnv tNode > 0; rw [node_sizeof]; decide) hpx
      $$ [Hm] Hfb
    · iexact Hm
    · iintro !>
      dsimp only [finish, a1t, a1]
      c11_cfg; c11_pop_scope; c11_cfg; c11_return; c11_val
      iapply HΦ; rw [ite_eq_left h1']; iempintro
  · have h1' : x.refs ≠ 1 := by omega
    c11_pop_scope; c11_cfg; c11_return; c11_val
    iapply HΦ; rw [ite_eq_right h1']
    isplitl [Hm]; · iexact Hm
    · isplitr; · ipureintro; exact ⟨hv, hid, hrm1_range, hst, hact⟩
      · iframe H0 H1 H2 H3 H4 H5 H6 H7 H8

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
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS, halS, hroS⟩
  iintro HsS HΦ
  c11_bind_params [HvarP]
  rename_i aid_1
  c11_step
  c11_alloc_locals
  let slP : C11.IrisLogic.Slot := ⟨1, aid_1, pScene, false⟩
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(1, aid_1)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneInitFun := by rw [hprog]; rfl
  have _hms_root := scene_root_memberShift hprog (aidS := aidS) (amS := amS)
  have _hms0 := node_valid_memberShift hprog (aid := aidS) hvS 0 (by decide)
  have _hms1 := node_valid_memberShift hprog (aid := aidS) hvS 1 (by decide)
  have _hms2 := node_valid_memberShift hprog (aid := aidS) hvS 2 (by decide)
  have _hms3 := node_valid_memberShift hprog (aid := aidS) hvS 3 (by decide)
  have _hms4 := node_valid_memberShift hprog (aid := aidS) hvS 4 (by decide)
  have _hms5 := node_valid_memberShift hprog (aid := aidS) hvS 5 (by decide)
  have _hms6 := node_valid_memberShift hprog (aid := aidS) hvS 6 (by decide)
  have _hms7 := node_valid_memberShift hprog (aid := aidS) hvS 7 (by decide)
  have _hms8 := node_valid_memberShift hprog (aid := aidS) hvS 8 (by decide)
  have _hvta0 := node_valid_vta hprog (aid := aidS) hvS 0 (by decide) 0 (.int tInt) (by decide)
  have _hvta1 := node_valid_vta hprog (aid := aidS) hvS 1 (by decide) 4 (.int tInt) (by decide)
  have _hvta2 := node_valid_vta hprog (aid := aidS) hvS 2 (by decide) 8 (.int tInt) (by decide)
  have _hvta3 := node_valid_vta hprog (aid := aidS) hvS 3 (by decide) 12 (.int tInt) (by decide)
  have _hok0 := node_storeOK hprog (aid := aidS) hvS 0 (by decide) 0 (.int tInt) (by decide)
  have _hok1 := node_storeOK hprog (aid := aidS) hvS 1 (by decide) 4 (.int tInt) (by decide)
  have _hok2 := node_storeOK hprog (aid := aidS) hvS 2 (by decide) 8 (.int tInt) (by decide)
  have _hok3 := node_storeOK hprog (aid := aidS) hvS 3 (by decide) 12 (.int tInt) (by decide)
  have _hok4 := node_storeOK hprog (aid := aidS) hvS 4 (by decide) 16 pNode (by decide)
  have _hok5 := node_storeOK hprog (aid := aidS) hvS 5 (by decide) 24 pNode (by decide)
  have _hok6 := node_storeOK hprog (aid := aidS) hvS 6 (by decide) 32 pNode (by decide)
  have _hok7 := node_storeOK hprog (aid := aidS) hvS 7 (by decide) 40 pNode (by decide)
  have _hok8 := node_storeOK hprog (aid := aidS) hvS 8 (by decide) 48 pNode (by decide)
  icases fullBlock_unspec56_to_slices aidS amS (.declared tScene) $$ HsS
    with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
  ihave H4 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 4) pNode 1 (.unspecified pNode) $$ [H4]
  · iapply node_unspec8_to_wpt_ptr hprog hvS 4 16 (by decide) (by decide) $$ H4
  ihave H5 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.unspecified pNode) $$ [H5]
  · iapply node_unspec8_to_wpt_ptr hprog hvS 5 24 (by decide) (by decide) $$ H5
  ihave H6 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 6) pNode 1 (.unspecified pNode) $$ [H6]
  · iapply node_unspec8_to_wpt_ptr hprog hvS 6 32 (by decide) (by decide) $$ H6
  ihave H7 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 7) pNode 1 (.unspecified pNode) $$ [H7]
  · iapply node_unspec8_to_wpt_ptr hprog hvS 7 40 (by decide) (by decide) $$ H7
  ihave H8 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 8) pNode 1 (.unspecified pNode) $$ [H8]
  · iapply node_unspec8_to_wpt_ptr hprog hvS 8 48 (by decide) (by decide) $$ H8
  c11_cfg; c11_store H0
  c11_cfg; c11_store H1
  c11_cfg; c11_store H2
  c11_cfg; c11_store H3
  c11_cfg; c11_store H4
  c11_cfg; c11_store H5
  c11_cfg; c11_store H6
  c11_cfg; c11_store H7
  c11_cfg; c11_store H8
  c11_cfg; c11_return
  c11_val
  iapply HΦ
  unfold SceneInv NodeFields DLLSeg
  iexists .null, .null
  isplitr; · ipureintro; simp
  · isplitl [H0 H1 H2 H3 H4 H5 H6 H7 H8]
    · isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
      · simp only [nodeFldPtr, List.cons_append, List.nil_append, pNode, Examples.Common.qNone, tNode, tScene] at *
        iframe H0 H1 H2 H3 H4 H5 H6 H7 H8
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
  have hszN56 : C11.sizeof G.prog.tagEnv tNode = 56 := by rw [hprog]; exact node_sizeof
  have halN8 : C11.alignof G.prog.tagEnv tNode = 8 := by rw [hprog]; exact node_alignof
  iintro HΦ
  c11_enter_fn [HvarId] [HrawN]
  rename_i aid_2 aid_3
  let slId : C11.IrisLogic.Slot := ⟨2, aid_2, .int tInt, false⟩
  let slN : C11.IrisLogic.Slot := ⟨3, aid_3, pNode, false⟩
  let a1 : Activation := ⟨some 1, [⟨2, [(3, aid_3)]⟩], [(2, aid_2)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := by rw [hprog]; rfl
  have hloadId1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdI 2) (.ofInt tInt id)
      (C11.IrisLogic.Var slId (.specified (.int tInt id))) :=
    C11.IrisLogic.roEval_load_var_int a1 slId tInt id
      nodeNewFun rfl hfn1 rfl rfl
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
    c11_init as HvarN
    -- Block 12: if (n == NULL) return NULL;
    c11_cfg
    simp only [qNone_eq]
    c11_eval
    iapply wp_resume_branch_true a1 11 10 (.ofInt tInt 1) [] (fun _ => rfl)
    iintro !>
    -- Block 11: return NULL; (inside empty scope 3)
    let a1t : Activation := { a1 with scopes := ⟨3, []⟩ :: a1.scopes }
    iapply wp_transfer_enter_empty a1 11 3 nodeNewFun nodeNewFun.blocks[11] nodeNewFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
    iintro !> !>
    c11_cfg
    iapply wp_term_val a1t (.ofPtr .null) _
    iintro !>
    dsimp only [finish, a1t, a1]
    c11_return; c11_val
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
    c11_init as HvarN
    icases fullBlock_unspec56_to_slices aidH amH (.planned tNode) $$ HsH
      with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
    -- Block 12: if (n == NULL) -> false
    c11_cfg
    simp only [qNone_eq]
    rw [hpH_node] at *
    c11_eval
    iapply wp_resume_branch_false a1 11 10 (.ofInt tInt 0) [] (fun _ => rfl)
    iintro !>
    have _hms0 := node_valid_memberShift hprog (aid := aidH) hvH 0 (by decide)
    have _hms1 := node_valid_memberShift hprog (aid := aidH) hvH 1 (by decide)
    have _hms2 := node_valid_memberShift hprog (aid := aidH) hvH 2 (by decide)
    have _hms3 := node_valid_memberShift hprog (aid := aidH) hvH 3 (by decide)
    have _hms4 := node_valid_memberShift hprog (aid := aidH) hvH 4 (by decide)
    have _hms5 := node_valid_memberShift hprog (aid := aidH) hvH 5 (by decide)
    have _hms6 := node_valid_memberShift hprog (aid := aidH) hvH 6 (by decide)
    have _hms7 := node_valid_memberShift hprog (aid := aidH) hvH 7 (by decide)
    have _hms8 := node_valid_memberShift hprog (aid := aidH) hvH 8 (by decide)
    have _hvta0 := node_valid_vta hprog (aid := aidH) hvH 0 (by decide) 0 (.int tInt) (by decide)
    have _hvta1 := node_valid_vta hprog (aid := aidH) hvH 1 (by decide) 4 (.int tInt) (by decide)
    have _hvta2 := node_valid_vta hprog (aid := aidH) hvH 2 (by decide) 8 (.int tInt) (by decide)
    have _hvta3 := node_valid_vta hprog (aid := aidH) hvH 3 (by decide) 12 (.int tInt) (by decide)
    have _hok0 := node_storeOK hprog (aid := aidH) hvH 0 (by decide) 0 (.int tInt) (by decide)
    have _hok1 := node_storeOK hprog (aid := aidH) hvH 1 (by decide) 4 (.int tInt) (by decide)
    have _hok2 := node_storeOK hprog (aid := aidH) hvH 2 (by decide) 8 (.int tInt) (by decide)
    have _hok3 := node_storeOK hprog (aid := aidH) hvH 3 (by decide) 12 (.int tInt) (by decide)
    have _hok4 := node_storeOK hprog (aid := aidH) hvH 4 (by decide) 16 pNode (by decide)
    have _hok5 := node_storeOK hprog (aid := aidH) hvH 5 (by decide) 24 pNode (by decide)
    have _hok6 := node_storeOK hprog (aid := aidH) hvH 6 (by decide) 32 pNode (by decide)
    have _hok7 := node_storeOK hprog (aid := aidH) hvH 7 (by decide) 40 pNode (by decide)
    have _hok8 := node_storeOK hprog (aid := aidH) hvH 8 (by decide) 48 pNode (by decide)
    ihave H4 : WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] 4) pNode 1 (.unspecified pNode) $$ [H4]
    · iapply node_unspec8_to_wpt_ptr hprog hvH 4 16 (by decide) (by decide) $$ H4
    ihave H5 : WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] 5) pNode 1 (.unspecified pNode) $$ [H5]
    · iapply node_unspec8_to_wpt_ptr hprog hvH 5 24 (by decide) (by decide) $$ H5
    ihave H6 : WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] 6) pNode 1 (.unspecified pNode) $$ [H6]
    · iapply node_unspec8_to_wpt_ptr hprog hvH 6 32 (by decide) (by decide) $$ H6
    ihave H7 : WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] 7) pNode 1 (.unspecified pNode) $$ [H7]
    · iapply node_unspec8_to_wpt_ptr hprog hvH 7 40 (by decide) (by decide) $$ H7
    ihave H8 : WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] 8) pNode 1 (.unspecified pNode) $$ [H8]
    · iapply node_unspec8_to_wpt_ptr hprog hvH 8 48 (by decide) (by decide) $$ H8
    -- Blocks 10..2: initialize all 9 fields
    c11_cfg; c11_store H0
    c11_cfg; c11_store H1
    c11_cfg; c11_store H2
    c11_cfg; c11_store H3
    c11_cfg; c11_store H4
    c11_cfg; c11_store H5
    c11_cfg; c11_store H6
    c11_cfg; c11_store H7
    c11_cfg; c11_store H8
    -- Block 1: return n;
    c11_cfg; c11_eval; dsimp only [a1]; c11_return; c11_val
    let x : NodeEntry := ⟨aidH, amH, id, 1, 0, 0, .null, .null⟩
    iapply HΦ
    iright; iexists x
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold HeapNode NodeFields
      isplitl [HmH]; · dsimp only [x, NodeEntry.ptr]; iexact HmH
      isplitr; · ipureintro; exact ⟨hvH, hid, ir1, ir0, ir0⟩
      · simp only [x, nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
        iframe H0 H1 H2 H3 H4 H5 H6 H7 H8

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
  unfold HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    Hseg ⟨HmZ, %⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩, HZ0, HZ1, HZ2, HZ3, HZ4, HZ5, HZ6, HZ7, HZ8⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneZ0 : (encodeInt tInt z.id).length > 0 := by rw [encodeInt_length]; decide
  c11_enter_fn [Hvar1, Hvar2] [HrawPr]
  rename_i aid_7 aid_8 aid_9
  let sl1 : C11.IrisLogic.Slot := ⟨7, aid_7, pNode, false⟩
  let sl2 : C11.IrisLogic.Slot := ⟨8, aid_8, pNode, false⟩
  let slPr : C11.IrisLogic.Slot := ⟨9, aid_9, pNode, false⟩
  let a1 : Activation := ⟨some 4, [⟨7, [(9, aid_9)]⟩], [(8, aid_8), (7, aid_7)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := by rw [hprog]; rfl
  have _hmsZ4 := node_valid_memberShift hprog (aid := z.aid) hvZ 4 (by decide)
  rw [show nodeFldName 4 = "parent" from rfl] at _hmsZ4
  have _hmsZ7 := node_valid_memberShift hprog (aid := z.aid) hvZ 7 (by decide)
  rw [show nodeFldName 7 = "previous" from rfl] at _hmsZ7
  have _hmsZ8 := node_valid_memberShift hprog (aid := z.aid) hvZ 8 (by decide)
  rw [show nodeFldName 8 = "next" from rfl] at _hmsZ8
  have _hokZ4 := node_storeOK hprog (aid := z.aid) hvZ 4 (by decide) 16 pNode (by decide)
  have _hokZ7 := node_storeOK hprog (aid := z.aid) hvZ 7 (by decide) 40 pNode (by decide)
  have _hokZ8 := node_storeOK hprog (aid := z.aid) hvZ 8 (by decide) 48 pNode (by decide)
  dsimp only [nodePtr, nodeFldPtr] at _hmsZ4 _hmsZ7 _hmsZ8 _hokZ4 _hokZ7 _hokZ8
  have hvP' := hvP
  let Rnil : IProp GF :=
    iprop(Slice aidPar 0 1 amPar Epar (encodeInt tInt idP) ∗
          WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 5) pNode 1 (.specified (.ptr .null)) ∗
          WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr .null)))
  rcases hvP with ⟨rfl, rfl, rfl, horigP, hdurP, hszP, halP, hroP⟩ | ⟨rfl, rfl, rfl, horigP, hdurP, hszP, halP, hroP⟩
  all_goals (
    have _hokP5 := node_storeOK hprog (aid := aidPar) hvP' 5 (by decide) 24 pNode (by decide)
    have _hokP6 := node_storeOK hprog (aid := aidPar) hvP' 6 (by decide) 32 pNode (by decide)
    dsimp only [nodePtr, nodeFldPtr, List.nil_append, List.cons_append] at _hokP5 _hokP6
    dsimp only [NodeEntry.ptr] at *
    -- Block 8: struct Node *prev = parent->last_child;
    simp only [qNone_eq]
    c11_eval
    c11_init as HvarPr
    -- Block 7: n->parent = parent;
    c11_cfg; simp only [qNone_eq]; c11_store HZ4
    -- Block 6: n->next = NULL;
    c11_cfg; simp only [qNone_eq]; c11_store HZ8
    -- Block 5: n->previous = prev;
    c11_cfg; simp only [qNone_eq]; c11_store HZ7
    -- Block 4: if (prev != NULL) prev->next = n; else parent->first_child = n;
    c11_cfg
    rcases List.eq_nil_or_concat xs with rfl | ⟨xs', w, hxs⟩
    · -- Empty list: `first = .null ∧ last = .null`
      simp only [DLLSeg, List.nil_append]
      icases Hseg with %⟨hf_eq, hl_eq⟩
      subst hf_eq hl_eq
      simp only [qNone_eq]
      c11_eval
      iapply wp_resume_branch_false a1 2 3 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
      -- Block 3: parent->first_child = n; (inside empty scope 9)
      iapply wp_transfer_enter_empty a1 3 9 attachLastFun attachLastFun.blocks[3] attachLastFun.scopes[2] [] hfn1 rfl rfl rfl rfl rfl
      iintro !> !>
      c11_cfg; simp only [qNone_eq]; c11_store HP5
      -- Block 1: parent->last_child = n;
      c11_cfg
      iapply wp_transfer_pop_empty ⟨some 4, [⟨9, []⟩, ⟨7, [(9, aid_9)]⟩], [(8, aid_8), (7, aid_7)]⟩ 9 [⟨7, [(9, aid_9)]⟩] (.block 1) [] attachLastFun [7] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
      c11_cfg; simp only [qNone_eq]; c11_store HP6
      c11_cfg; c11_pop_scope; c11_cfg; c11_return; c11_val
      iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8]
      · rw [show first' = nodePtr z.aid tNode [] from rfl]
        isplitr; · ipureintro; exact ⟨hvP', hidP, hrefsP, hstP, hactP⟩
        · simp only [nodeFldPtr, List.append_eq, List.nil_append, List.cons_append, pNode, Examples.Common.qNone, tNode, tScene] at *
          iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
      · rw [show first' = nodePtr z.aid tNode [] from rfl]
        isplitr; · ipureintro; rfl
        · iexists .null
          isplitl [HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8]
          · unfold HeapNode NodeFields
            isplitl [HmZ]; · dsimp only [NodeEntry.ptr]; iexact HmZ
            isplitr; · ipureintro; exact ⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩
            · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
              iframe HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8
          · ipureintro; exact ⟨rfl, rfl⟩
    · -- Nonempty list `xs' ++ [w]`: split tail `w`, update `w->next = n`, update `parent->last_child = n`
      rw [List.concat_eq_append] at hxs
      subst hxs
      icases (DLLSeg_split_last pPar .null first last .null xs' w) $$ Hseg with ⟨%prevW, Hinit, %hlast_eq, HW⟩
      subst hlast_eq
      icases HeapNode_elim $$ HW with ⟨HmW, %⟨hvW, hidW, hrefsW, hstW, hactW⟩, HW0, HW1, HW2, HW3, HW4, HW5, HW6, HW7, HW8⟩
      have hne_empty : (xs' ++ [w]).isEmpty = false := by cases xs' <;> rfl
      have hf_eq' : first' = first := by simp only [first', hne_empty, Bool.false_eq_true, ↓reduceIte]
      rw [hf_eq'] at *
      have _hokW8 := node_storeOK hprog (aid := w.aid) hvW 8 (by decide) 48 pNode (by decide)
      dsimp only [nodePtr, nodeFldPtr] at _hokW8
      dsimp only [NodeEntry.ptr] at *
      simp only [qNone_eq]
      c11_eval
      iapply wp_resume_branch_true a1 2 3 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
      -- Block 2: prev->next = n; (inside empty scope 8)
      iapply wp_transfer_enter_empty a1 2 8 attachLastFun attachLastFun.blocks[2] attachLastFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl
      iintro !> !>
      c11_cfg; simp only [qNone_eq]; c11_store HW8
      -- Block 1: parent->last_child = n;
      c11_cfg
      iapply wp_transfer_pop_empty ⟨some 4, [⟨8, []⟩, ⟨7, [(9, aid_9)]⟩], [(8, aid_8), (7, aid_7)]⟩ 8 [⟨7, [(9, aid_9)]⟩] (.block 1) [] attachLastFun [7] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
      c11_cfg; simp only [qNone_eq]; c11_store HP6
      c11_cfg; c11_pop_scope; c11_cfg; c11_return; c11_val
      iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8]
      · isplitr; · ipureintro; exact ⟨hvP', hidP, hrefsP, hstP, hactP⟩
        · simp only [nodeFldPtr, List.append_eq, List.nil_append, List.cons_append, pNode, Examples.Common.qNone, tNode, tScene] at *
          iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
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
            · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
              iframe HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8
        have hj2 := DLLSeg_join_last (GF := GF) pPar .null first (nodePtr w.aid tNode []) .null (xs' ++ [w]) z
        dsimp only [NodeEntry.ptr] at hj2
        rw [show xs' ++ [w, z] = xs' ++ [w] ++ [z] by simp]
        iapply hj2
        isplitl [Hmid]
        · iexact Hmid
        · unfold HeapNode NodeFields
          dsimp only [NodeEntry.ptr]
          iframe HmZ
          isplitr; · ipureintro; exact ⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩
          · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
            iframe HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8)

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
  unfold DLLSeg HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    ⟨_, %nxt, ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩, Hrest⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  c11_enter_fn [HvarA] [Hraw1, Hraw2, Hraw3]
  rename_i aid_10 aid_11 aid_12 aid_13
  let slA : C11.IrisLogic.Slot := ⟨10, aid_10, pNode, false⟩
  let sl1 : C11.IrisLogic.Slot := ⟨11, aid_11, pNode, false⟩
  let sl2 : C11.IrisLogic.Slot := ⟨12, aid_12, pNode, false⟩
  let sl3 : C11.IrisLogic.Slot := ⟨13, aid_13, pNode, false⟩
  let a1 : Activation := ⟨some 5, [⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩], [(10, aid_10)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some detachFun := by rw [hprog]; rfl
  have _hokX4 := node_storeOK hprog (aid := x.aid) hvX 4 (by decide) 16 pNode (by decide)
  have _hokX7 := node_storeOK hprog (aid := x.aid) hvX 7 (by decide) 40 pNode (by decide)
  have _hokX8 := node_storeOK hprog (aid := x.aid) hvX 8 (by decide) 48 pNode (by decide)
  dsimp only [nodePtr, nodeFldPtr] at _hokX4 _hokX7 _hokX8
  have hvP' := hvP
  let Rnil : IProp GF :=
    iprop(Slice aidPar 0 1 amPar Epar (encodeInt tInt idP) ∗
          WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 5) pNode 1 (.specified (.ptr .null)) ∗
          WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr .null)))
  rcases hvP with ⟨rfl, rfl, rfl, horigP, hdurP, hszP, halP, hroP⟩ | ⟨rfl, rfl, rfl, horigP, hdurP, hszP, halP, hroP⟩
  all_goals (
    have _hokP5 := node_storeOK hprog (aid := aidPar) hvP' 5 (by decide) 24 pNode (by decide)
    have _hokP6 := node_storeOK hprog (aid := aidPar) hvP' 6 (by decide) 32 pNode (by decide)
    dsimp only [nodePtr, nodeFldPtr, List.nil_append, List.cons_append] at _hokP5 _hokP6
    dsimp only [NodeEntry.ptr] at *
    -- Block 14: parent = n->parent;
    simp only [qNone_eq]
    c11_eval; c11_init as Hvar1
    -- Block 13: if (parent == NULL) return; -> false
    c11_cfg; simp only [qNone_eq]; c11_eval
    iapply wp_resume_branch_false a1 12 11 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
    -- Block 11: prev = n->previous; (= NULL)
    c11_cfg; simp only [qNone_eq]; c11_eval; c11_init as Hvar2
    -- Block 10: next = n->next; (= nxt)
    c11_cfg; simp only [qNone_eq]; c11_eval; c11_init as Hvar3
    -- Block 9: if (prev != NULL) ... -> false (since prev = NULL)
    c11_cfg; simp only [qNone_eq]; c11_eval
    iapply wp_resume_branch_false a1 7 8 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
    -- Block 8: parent->first_child = next; (inside empty scope 13)
    iapply wp_transfer_enter_empty a1 8 13 detachFun detachFun.blocks[8] detachFun.scopes[4] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
    c11_cfg; simp only [qNone_eq]; c11_store HP5
    c11_cfg
    iapply wp_transfer_pop_empty ⟨some 5, [⟨13, []⟩, ⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩], [(10, aid_10)]⟩ 13 [⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩] (.block 6) [] detachFun [10] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
    -- Block 6: if (next != NULL) next->previous = prev; else parent->last_child = prev;
    c11_cfg
    -- Shared tail (blocks 3..0): null n->parent, n->previous, n->next, tear down locals & param
    have finishDetach : ∀ (Rtail : IProp GF),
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
      intro Rtail
      iintro HR HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8 Hk
      c11_cfg; simp only [qNone_eq]; c11_store HX4
      c11_cfg; simp only [qNone_eq]; c11_store HX7
      c11_cfg; simp only [qNone_eq]; c11_store HX8
      c11_cfg; dsimp only [a1]; c11_pop_scope; c11_cfg; c11_return; c11_val
      iapply Hk $$ HR HX0 [HX4] [HX7] [HX8]
      · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *; iexact HX4
      · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *; iexact HX7
      · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *; iexact HX8
    cases xs with
    | nil =>
      icases DLLSeg_nil_elim $$ Hrest with %⟨hnxt_eq, hlast_eq⟩
      subst hnxt_eq hlast_eq
      simp only [qNone_eq]
      c11_eval
      iapply wp_resume_branch_false a1 4 5 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
      -- Block 5: parent->last_child = prev; (= NULL, inside empty scope 15)
      iapply wp_transfer_enter_empty a1 5 15 detachFun detachFun.blocks[5] detachFun.scopes[2] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
      c11_cfg; simp only [qNone_eq]; c11_store HP6
      c11_cfg; dsimp only [a1]
      iapply wp_transfer_pop_empty ⟨some 5, [⟨15, []⟩, ⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩], [(10, aid_10)]⟩ 15 [⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩] (.block 3) [] detachFun [10] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
      iapply finishDetach Rnil
        $$ [HP0 HP5 HP6] HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8
        [HP1 HP2 HP3 HP4 HP7 HP8 HmX HX1 HX2 HX3 HX5 HX6 HΦ]
      · dsimp only [Rnil]
        simp only [nodeFldPtr, List.append_eq, List.nil_append, List.cons_append, pNode, Examples.Common.qNone, tNode, tScene] at *
        iframe HP0 HP5 HP6
      · iintro ⟨HP0, HP5, HP6⟩ HX0 HX4 HX7 HX8
        iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8] []
        · isplitr; · ipureintro; exact ⟨hvP', hidP, hrefsP, hstP, hactP⟩
          · simp only [nodeFldPtr, List.nil_append, List.cons_append, pNode, Examples.Common.qNone, tNode, tScene] at *
            iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
        · ipureintro; exact ⟨rfl, rfl⟩
        · iframe HmX
          isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
          · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
    | cons y ys =>
      icases DLLSeg_cons_elim $$ Hrest with ⟨%hnxt_eq, %nxtY, HY, Hys⟩
      icases HeapNode_elim $$ HY with ⟨HmY, %⟨hvY, hidY, hrefsY, hstY, hactY⟩, HY0, HY1, HY2, HY3, HY4, HY5, HY6, HY7, HY8⟩
      subst hnxt_eq
      have _hokY7 := node_storeOK hprog (aid := y.aid) hvY 7 (by decide) 40 pNode (by decide)
      dsimp only [nodePtr, nodeFldPtr] at _hokY7
      dsimp only [NodeEntry.ptr] at *
      simp only [qNone_eq]
      c11_eval
      iapply wp_resume_branch_true a1 4 5 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
      -- Block 4: next->previous = prev; (= NULL, inside empty scope 14)
      iapply wp_transfer_enter_empty a1 4 14 detachFun detachFun.blocks[4] detachFun.scopes[1] [] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
      c11_cfg; simp only [qNone_eq]; c11_store HY7
      c11_cfg; dsimp only [a1]
      iapply wp_transfer_pop_empty ⟨some 5, [⟨14, []⟩, ⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩], [(10, aid_10)]⟩ 14 [⟨10, [(13, aid_13), (12, aid_12), (11, aid_11)]⟩] (.block 3) [] detachFun [10] hfn1 rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
      dsimp only [NodeEntry.ptr] at *
      iapply finishDetach
        iprop(Slice y.aid 0 1 y.am (.planned tNode) (encodeInt tInt y.id) ∗
              WritablePointsTo y.am (.planned tNode) (nodeFldPtr y.aid tNode [] 7) pNode 1 (.specified (.ptr .null)))
        $$ [HY0 HY7] HvarA Hvar1 Hvar2 Hvar3 HX0 HX4 HX7 HX8
        [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX1 HX2 HX3 HX5 HX6 HmY HY1 HY2 HY3 HY4 HY5 HY6 HY8 Hys HΦ]
      · simp only [nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
        iframe HY0 HY7
      · iintro ⟨HY0, HY7⟩ HX0 HX4 HX7 HX8
        iapply HΦ $$ [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8] [HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8 Hys]
        · isplitr; · ipureintro; exact ⟨hvP', hidP, hrefsP, hstP, hactP⟩
          · dsimp only [next', last', NodeEntry.ptr]
            simp only [nodeFldPtr, List.append_eq, List.nil_append, List.cons_append, pNode, Examples.Common.qNone, tNode, tScene] at *
            iframe HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8
        · isplitr; · ipureintro; rfl
          · iexists nxtY
            isplitl [HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8]
            · iframe HmY; isplitr; · ipureintro; exact ⟨hvY, hidY, hrefsY, hstY, hactY⟩
              · iframe HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8
            · iexact Hys
        · iframe HmX
          isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
          · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8)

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
  have hlkD : C11.lookupFunByName G.prog "detach" = some (5, detachFun) := by rw [hprog]; rfl
  have hlkU : C11.lookupFunByName G.prog "node_unref" = some (3, nodeUnrefFun) := by rw [hprog]; rfl
  iintro Hpar Hseg HΦ
  c11_enter_fn [HvarA]
  rename_i aid_14
  let slA : C11.IrisLogic.Slot := ⟨14, aid_14, pNode, false⟩
  let a1 : Activation := ⟨some 6, [⟨16, []⟩], [(14, aid_14)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some destroyNodeFun := by rw [hprog]; rfl
  have hloadA : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdN 14) (.ofPtr x.ptr)
      (C11.IrisLogic.Var slA (.specified (.ptr x.ptr))) :=
    C11.IrisLogic.roEval_load_var_ptr a1 slA qNone tNode x.ptr destroyNodeFun rfl hfn1 rfl rfl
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
  have _hvtaX2 := node_valid_vta hprog (aid := x.aid) hvX 2 (by decide) 8 (.int tInt) (by decide)
  have _hvtaX3 := node_valid_vta hprog (aid := x.aid) hvX 3 (by decide) 12 (.int tInt) (by decide)
  have _hokX2 := node_storeOK hprog (aid := x.aid) hvX 2 (by decide) 8 (.int tInt) (by decide)
  have _hokX3 := node_storeOK hprog (aid := x.aid) hvX 3 (by decide) 12 (.int tInt) (by decide)
  have _hokX4 := node_storeOK hprog (aid := x.aid) hvX 4 (by decide) 16 pNode (by decide)
  have _hokX5 := node_storeOK hprog (aid := x.aid) hvX 5 (by decide) 24 pNode (by decide)
  have _hokX6 := node_storeOK hprog (aid := x.aid) hvX 6 (by decide) 32 pNode (by decide)
  have _hokX7 := node_storeOK hprog (aid := x.aid) hvX 7 (by decide) 40 pNode (by decide)
  have _hokX8 := node_storeOK hprog (aid := x.aid) hvX 8 (by decide) 48 pNode (by decide)
  dsimp only [nodePtr, nodeFldPtr] at _hvtaX2 _hvtaX3 _hokX2 _hokX3 _hokX4 _hokX5 _hokX6 _hokX7 _hokX8
  have _hroX := hvX.ro_false
  dsimp only [NodeEntry.ptr] at *
  -- Blocks 8..2: set state = 3, active = 0, null pointers 4..8
  simp only [qNone_eq]
  c11_store HX2
  c11_cfg; c11_store HX3
  c11_cfg; c11_store HX4
  c11_cfg; c11_store HX5
  c11_cfg; c11_store HX6
  c11_cfg; c11_store HX7
  c11_cfg; c11_store HX8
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
    · simp only [xDead, nodeFldPtr, List.nil_append, pNode, Examples.Common.qNone, tNode] at *
      rw [show (1 : Int) = x.refs from hrefs1.symm]
      iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
  · simp only [show xDead.refs = 1 from rfl, ↓reduceIte]
    iintro _
    dsimp only [finish, a1]
    c11_pop_scope; c11_cfg; c11_return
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
  have hlkD : C11.lookupFunByName G.prog "destroy_node" = some (6, destroyNodeFun) := by rw [hprog]; rfl
  iintro Hinv HΦ
  c11_bind_params [HvarP]
  rename_i aid_15
  c11_step
  c11_alloc_locals
  c11_step
  let slP : C11.IrisLogic.Slot := ⟨15, aid_15, pScene, false⟩
  let a1 : Activation := ⟨some 7, [⟨17, []⟩], [(15, aid_15)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := by rw [hprog]; rfl
  have hloadS1 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1 (tLdS 15)
      (.ofPtr (C11.initialDeclaredPtr aidS tScene))
      (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene)))) :=
    C11.IrisLogic.roEval_load_var_ptr a1 slP qNone tScene
      (C11.initialDeclaredPtr aidS tScene) sceneFinishFun rfl hfn1 rfl rfl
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
    cases ys with
    | nil =>
      icases DLLSeg_nil_elim $$ Hseg with %⟨hf_eq, hl_eq⟩
      subst hf_eq hl_eq
      c11_eval
      iapply wp_resume_branch_false a1 2 0 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
      dsimp only [a1]
      c11_pop_scope; c11_cfg; c11_return; c11_val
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
      dsimp only [NodeEntry.ptr] at *
      c11_eval
      iapply wp_resume_branch_true a1 2 0 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
      -- Block 2: destroy_node(s->root.first_child); (inside empty scope 18)
      let a1t : Activation := { a1 with scopes := ⟨18, []⟩ :: a1.scopes }
      have hfn1t : a1t.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := hfn1
      have hloadS1t : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a1t (tLdS 15)
          (.ofPtr (C11.initialDeclaredPtr aidS tScene))
          (C11.IrisLogic.Var slP (.specified (.ptr (C11.initialDeclaredPtr aidS tScene)))) :=
        C11.IrisLogic.roEval_load_var_ptr a1t slP qNone tScene
          (C11.initialDeclaredPtr aidS tScene) sceneFinishFun rfl hfn1t rfl rfl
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
      · simp only [NodeEntry.ptr, pNode, Examples.Common.qNone, tNode] at *
        iframe HvarP HR0 HpR5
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
              isplitl [HmX]; · simp only [NodeEntry.ptr]; iexact HmX
              isplitr; · ipureintro; exact ⟨hvX, hidX, hrefsX, hstX, hactX⟩
              · iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
            · simp only [NodeEntry.ptr]; iexact Hrest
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
  c11_alloc_locals [HvarS, HvarC, HvarA, HvarB]
  rename_i aid_16 aid_17 aid_18 aid_19
  dsimp only [a0]
  c11_cfg
  let slS : C11.IrisLogic.Slot := ⟨16, aid_16, tScene, false⟩
  let slC : C11.IrisLogic.Slot := ⟨17, aid_17, .int tInt, false⟩
  let slA : C11.IrisLogic.Slot := ⟨18, aid_18, pNode, false⟩
  let slB : C11.IrisLogic.Slot := ⟨19, aid_19, pNode, false⟩
  let a1 : Activation := ⟨some 8, [⟨19, [(19, aid_19), (18, aid_18), (17, aid_17), (16, aid_16)]⟩], []⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
  let amS : AllocMeta := slS.meta G.prog.tagEnv
  have horigS : amS.origin = .declared tScene := by simp [amS, C11.IrisLogic.Slot.meta, slS]
  have hdurS : amS.duration = .automatic := rfl
  have hszS56' : amS.size = 56 := by simp [amS, C11.IrisLogic.Slot.meta, slS, hszS56]
  have halS8' : amS.align = 8 := by simp [amS, C11.IrisLogic.Slot.meta, slS, halS8]
  have hroS' : amS.readOnly = false := rfl
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS56', halS8', hroS'⟩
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
    have hc2_r : C11.inRange tInt c2 = true := by rcases hc2 with rfl | rfl | rfl <;> decide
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
      c11_eval; c11_cfg; dsimp only [a1, kOut]; c11_return
      icases SceneInv_elim $$ HinvEmpty with ⟨%f0, %l0, _, Hroot0, _⟩
      iapply wp_transfer_pop_slot ⟨some 8, [⟨19, [(16, slS.aid)]⟩], []⟩ 19 16 slS.aid [] []
        (.ret (.ofInt tInt c2)) [Frame.call Activation.empty] sceneMainFun [] tScene amS (.declared tScene) (by omega)
        hfn1 rfl rfl (by simp [C11.commonPrefixLen]) $$ [HlS] [Hroot0]
      · iapply C11.IrisLogic.slotLife_to_stackAlloc $$ HlS
      · iapply nodeFields_to_fullBlock hprog $$ Hroot0
      · iintro !>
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
        c11_init as HvarB
        c11_cfg; simp only [qNone_eq]; c11_eval
        iapply wp_resume_branch_false a1 4 2 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
        iapply afterB xs1 c1 pA_v .null (by rcases hc1 with rfl | rfl <;> simp)
          $$ Hinv HlS HvarC HvarA HvarB
      · subst hvb
        c11_init as HvarB
        icases HeapNode_elim $$ Hb with ⟨HmB, %⟨hvB, hidB, hrefsB, hstB, hactB⟩, HB0, HB1, HB2, HB3, HB4, HB5, HB6, HB7, HB8⟩
        c11_cfg; simp only [qNone_eq]; dsimp only [NodeEntry.ptr] at *; c11_eval
        iapply wp_resume_branch_true a1 4 2 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
        -- Enter empty scope 21, call attach_last(&s.root, b), count++, exit scope 21
        let a3 : Activation := { a1 with scopes := ⟨21, []⟩ :: a1.scopes }
        have hfn3 : a3.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := hfn1
        have hloadB3 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a3 (tLdN 19) (.ofPtr b.ptr)
            (C11.IrisLogic.Var slB (.specified (.ptr b.ptr))) :=
          C11.IrisLogic.roEval_load_var_ptr a3 slB qNone tNode b.ptr
            sceneMainFun rfl hfn3 rfl rfl
        dsimp only [NodeEntry.ptr] at hloadB3
        iapply wp_transfer_enter_empty a1 4 21 sceneMainFun sceneMainFun.blocks[4] sceneMainFun.scopes[1] [kOut] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
        c11_cfg
        icases SceneInv_elim $$ Hinv with ⟨%f1, %l1, %hrefs1, Hroot1, Hseg1⟩
        icases NodeFields_elim $$ Hroot1 with ⟨%⟨_, _, _, _, _⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
        have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
        simp only [qNone_eq]
        iapply wp_call2_ro a3 "attach_last" 4 attachLastFun (tRoot (.localAddr 16)) (tLdN 19)
          (.ofPtr (nodePtr slS.aid tScene [.field 0])) (.ofPtr (nodePtr b.aid tNode [])) _ _ [.stmt a3 (.next 3), kOut] hlkAL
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
        rw [show nodePtr b.aid tNode [] = b.ptr from rfl] at *
        iapply hblAL
        iapply attach_last_spec hprog (aidPar := slS.aid) (rootPar := tScene) (pathPar := [.field 0]) xs1 b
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
          c11_store HvarC
          c11_cfg
          iapply wp_transfer_pop_empty a3 21 [⟨19, [(19, slB.aid), (18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩] (.block 2) [kOut] sceneMainFun [19] hfn3 rfl rfl (by simp [a3, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
          iapply afterB (xs1 ++ [b]) (c1 + 1) pA_v b.ptr (by rcases hc1 with rfl | rfl <;> simp)
            $$ [Hroot2 Hseg2] HlS HvarC HvarA HvarB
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
        from by unfold C11.IrisLogic.VarRaw; simp only [slS, hszS56]; exact .rfl) $$ HvarS with ⟨HlS, HsS⟩
    iapply scene_init_spec hprog slS.aid amS horigS hdurS hszS56' halS8' hroS'
      $$ [HsS] [HlS HvarC HvarA HvarB]
    · iexact HsS
    · iintro Hinv0
      dsimp only [finish]; c11_cfg
      -- Block 13: int count = 0;
      c11_eval; c11_init as HvarC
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
        · subst hnull
          c11_init as HvarA
          c11_cfg; simp only [qNone_eq]; c11_eval
          iapply wp_resume_branch_false a1 10 6 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
          iapply afterA [] 0 .null (.inl rfl) $$ Hinv0 HlS HvarC HvarA HvarB
        · subst hva
          c11_init as HvarA
          icases HeapNode_elim $$ Ha with ⟨HmA, %⟨hvA, hidA, hrefsA, hstA, hactA⟩, HA0, HA1, HA2, HA3, HA4, HA5, HA6, HA7, HA8⟩
          c11_cfg; simp only [qNone_eq]; dsimp only [NodeEntry.ptr] at *; c11_eval
          iapply wp_resume_branch_true a1 10 6 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
          -- Enter empty scope 20, run node_ref(a), node_unref(a), attach_last(&s.root, a), count++, exit scope 20
          let a2 : Activation := { a1 with scopes := ⟨20, []⟩ :: a1.scopes }
          have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := hfn1
          have hloadA2 : ⊢ C11.IrisLogic.ROEval (GF := GF) ⊤ a2 (tLdN 18) (.ofPtr a.ptr)
              (C11.IrisLogic.Var slA (.specified (.ptr a.ptr))) :=
            C11.IrisLogic.roEval_load_var_ptr a2 slA qNone tNode a.ptr
              sceneMainFun rfl hfn2 rfl rfl
          dsimp only [NodeEntry.ptr] at hloadA2
          iapply wp_transfer_enter_empty a1 10 20 sceneMainFun sceneMainFun.blocks[10] sceneMainFun.scopes[2] [kOut] hfn1 rfl rfl rfl rfl rfl; iintro !> !>
          -- Block 10: node_ref(a); (refs 1 -> 2)
          c11_cfg
          simp only [qNone_eq]
          iapply wp_call1_ro a2 "node_ref" 2 nodeRefFun (tLdN 18) (.ofPtr (nodePtr a.aid tNode [])) _ [.stmt a2 (.next 9), kOut] hlkNR
            hloadA2 rfl $$ HvarA [Hinv0 HlS HvarC HvarB HmA HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8]
          iintro HvarA
          have hblNR := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [C11.Frame.call a2, .stmt a2 (.next 9), kOut]
            (ExecExpr.bindParams 2 [(4, pNode, .ofPtr (nodePtr a.aid tNode []))] [] 1 [] [])
          rw [C11.IrisLogic.plugList_bindParams] at hblNR
          simp only [nodeRefFun, sceneMemSafetyProg_fn_node_ref, qNone_eq, List.zip, List.map, List.zipWith] at hblNR ⊢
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
                have _hc0_r : C11.inRange tInt (0 : Int) = true := ir0
                have _hc1_r : C11.inRange tInt (0 + 1 : Int) = true := ir1
                c11_store HvarC
                c11_cfg
                iapply wp_transfer_pop_empty a2 20 [⟨19, [(19, slB.aid), (18, slA.aid), (17, slC.aid), (16, slS.aid)]⟩] (.block 6) [kOut] sceneMainFun [19] hfn2 rfl rfl (by simp [a2, a1, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
                iapply afterA [aRef1] (0 + 1) (nodePtr a.aid tNode []) (.inr rfl) $$ [Hroot1 Hseg1] HlS HvarC HvarA HvarB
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
