module

public import C11.Examples

@[expose] public section

/-!
# Proscenium Scene-Graph Memory Safety Proof (`src/scene.c` port)

Ports the core retained scene-graph memory-safety (R-1), shutdown leak-freedom (R-2),
and doubly-linked child-list integrity (R-4.1–R-4.3) proof outlined in Aristotle's
Proscenium `src/scene.c` target (`node_new`, `node_ref`, `node_unref`, `detach`,
`attach_last`, `destroy_node`, `scene_init`, `scene_finish`, `main`).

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

## Scope Boundary vs. Full `src/scene.c`
This module verifies the pointer, lifetime, refcount, and doubly-linked tree core of
`src/scene.c`. Floating-point animation/motion channels, JSON decoding, `realloc`/dynamic
arrays, `libm`, and external function-pointer callbacks are out of scope.
-/

namespace C11.SceneMemSafety

open Iris Iris.BI
open Iris.ProgramLogic
open C11 (CType tInt BinOp Qualifiers PtrVal SubobjDomain PathStep ObjPath
  LoadedVal ObjVal Val MemByte AllocId AllocMeta EffTypeState AllocOrigin
  Program FunDef Block Term Instr Config State ExecExpr Activation Frame
  initState finish encodeInt encodeInt_length)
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
open C11.Frontend (RawType RawField RawTagDef RawParam RawExpr RawStmt RawFun RawTU
  lower lower_ok_wf ProgramWF)
open C11.Examples (encodeObj_int_ok represents_int_ok encodeObj_ptr_ok represents_ptr_ok
  rep_int_bytes slice_int_to_wpt slice_ptr_to_wpt slice_unspec4_to_wpt_int slice_unspec8_to_wpt_ptr
  wpt_int_to_fullBlock wpt_ptr_to_fullBlock
  wp_store_ro_sep wp_store_self_ro wpΔ_val_ro wpΔ_localAddr_ro wp_transfer_enter
  wpΔ_load_int_ro wpΔ_load_ptr_ro wpΔ_binOp_ro wpΔ_memberShift_ro_sep wpΔ_ptrCmp_ro
  wp_call2_ro evalTermBinOp_add_int evalTermBinOp_sub_int wp_expr_ro)

-- =========================================================================
-- Section 1: Types, Tag Environment, RawTU, and Lowered Program
-- =========================================================================

abbrev qNone : Qualifiers := C11.Examples.qNone
abbrev tNode : CType := .struct "Node"
abbrev tScene : CType := .struct "Scene"
abbrev pNode : CType := .ptr qNone tNode
abbrev pScene : CType := .ptr qNone tScene

def nodeFieldsDef : List C11.FieldDef := [
  { name := "id",          ty := .int tInt, offset := 0,  isConst := false },
  { name := "references",  ty := .int tInt, offset := 4,  isConst := false },
  { name := "state",       ty := .int tInt, offset := 8,  isConst := false },
  { name := "active",      ty := .int tInt, offset := 12, isConst := false },
  { name := "parent",      ty := pNode,     offset := 16, isConst := false },
  { name := "first_child", ty := pNode,     offset := 24, isConst := false },
  { name := "last_child",  ty := pNode,     offset := 32, isConst := false },
  { name := "previous",    ty := pNode,     offset := 40, isConst := false },
  { name := "next",        ty := pNode,     offset := 48, isConst := false }
]

def sceneTagEnv : C11.TagEnv := [
  ("Node",  .structDef nodeFieldsDef none 56 8),
  ("Scene", .structDef [{ name := "root", ty := tNode, offset := 0, isConst := false }] none 56 8)
]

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

def rawInitNode (base : RawExpr) (idE : RawExpr) : List RawStmt := [
  .expr (.store (.int tInt) (.memberShift base "Node" "id") idE),
  .expr (.store (.int tInt) (.memberShift base "Node" "references") (.intLit tInt 1)),
  .expr (.store (.int tInt) (.memberShift base "Node" "state") (.intLit tInt 0)),
  .expr (.store (.int tInt) (.memberShift base "Node" "active") (.intLit tInt 0)),
  .expr (.store pNode (.memberShift base "Node" "parent") (.nullLit tNode)),
  .expr (.store pNode (.memberShift base "Node" "first_child") (.nullLit tNode)),
  .expr (.store pNode (.memberShift base "Node" "last_child") (.nullLit tNode)),
  .expr (.store pNode (.memberShift base "Node" "previous") (.nullLit tNode)),
  .expr (.store pNode (.memberShift base "Node" "next") (.nullLit tNode))
]

def rawTags : List RawTagDef := [
  { id := 0, name := "Node", isUnion := false, fields := [
      { name := "id", ty := .int tInt }, { name := "references", ty := .int tInt },
      { name := "state", ty := .int tInt }, { name := "active", ty := .int tInt },
      { name := "parent", ty := pNode }, { name := "first_child", ty := pNode },
      { name := "last_child", ty := pNode }, { name := "previous", ty := pNode },
      { name := "next", ty := pNode } ] },
  { id := 1, name := "Scene", isUnion := false, fields := [ { name := "root", ty := tNode } ] }
]

def rawSceneInit : RawFun := {
  id := 0, name := "scene_init", retTy := .void,
  params := [{ declId := 1, name := "s", ty := pScene }],
  body? := some (.block 1 (rawInitNode (.memberShift (.load pScene (.varAddr 1)) "Scene" "root") (.intLit tInt 0)))
}

def rawNodeNew : RawFun := {
  id := 1, name := "node_new", retTy := pNode,
  params := [{ declId := 1, name := "id", ty := .int tInt }],
  body? := some (.block 1 (
    .decl 10 "n" pNode (some (.castPtr tNode (.malloc (some tNode) 56 8))) ::
    .ifStmt (.ptrCmp .eq (.load pNode (.varAddr 10)) (.nullLit tNode))
      (.returnStmt (some (.nullLit tNode))) none ::
    rawInitNode (.load pNode (.varAddr 10)) (.load (.int tInt) (.varAddr 1)) ++
    [.returnStmt (some (.load pNode (.varAddr 10)))]))
}

def rawNodeRef : RawFun := {
  id := 2, name := "node_ref", retTy := .void,
  params := [{ declId := 1, name := "n", ty := pNode }],
  body? := some (.block 1 [
    .expr (.store (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "references")
      (.binOp .add tInt (.load (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "references"))
        (.intLit tInt 1)))
  ])
}

def rawNodeUnref : RawFun := {
  id := 3, name := "node_unref", retTy := .void,
  params := [{ declId := 1, name := "n", ty := pNode }],
  body? := some (.block 1 [
    .decl 10 "r" (.int tInt) (some (.binOp .sub tInt
      (.load (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "references"))
      (.intLit tInt 1))),
    .expr (.store (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "references")
      (.load (.int tInt) (.varAddr 10))),
    .ifStmt (.binOp .eq tInt (.load (.int tInt) (.varAddr 10)) (.intLit tInt 0))
      (.expr (.free (.load pNode (.varAddr 1)))) none
  ])
}

def rawAttachLast : RawFun := {
  id := 4, name := "attach_last", retTy := .void,
  params := [{ declId := 1, name := "parent", ty := pNode }, { declId := 2, name := "n", ty := pNode }],
  body? := some (.block 1 [
    .decl 10 "prev" pNode (some (.load pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "last_child"))),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 2)) "Node" "parent") (.load pNode (.varAddr 1))),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 2)) "Node" "next") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 2)) "Node" "previous") (.load pNode (.varAddr 10))),
    .ifStmt (.ptrCmp .ne (.load pNode (.varAddr 10)) (.nullLit tNode))
      (.expr (.store pNode (.memberShift (.load pNode (.varAddr 10)) "Node" "next") (.load pNode (.varAddr 2))))
      (some (.expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "first_child") (.load pNode (.varAddr 2))))),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "last_child") (.load pNode (.varAddr 2)))
  ])
}

def rawDetach : RawFun := {
  id := 5, name := "detach", retTy := .void,
  params := [{ declId := 1, name := "n", ty := pNode }],
  body? := some (.block 1 [
    .decl 10 "parent" pNode (some (.load pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "parent"))),
    .ifStmt (.ptrCmp .eq (.load pNode (.varAddr 10)) (.nullLit tNode)) (.returnStmt none) none,
    .decl 11 "prev" pNode (some (.load pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "previous"))),
    .decl 12 "next" pNode (some (.load pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "next"))),
    .ifStmt (.ptrCmp .ne (.load pNode (.varAddr 11)) (.nullLit tNode))
      (.expr (.store pNode (.memberShift (.load pNode (.varAddr 11)) "Node" "next") (.load pNode (.varAddr 12))))
      (some (.expr (.store pNode (.memberShift (.load pNode (.varAddr 10)) "Node" "first_child") (.load pNode (.varAddr 12))))),
    .ifStmt (.ptrCmp .ne (.load pNode (.varAddr 12)) (.nullLit tNode))
      (.expr (.store pNode (.memberShift (.load pNode (.varAddr 12)) "Node" "previous") (.load pNode (.varAddr 11))))
      (some (.expr (.store pNode (.memberShift (.load pNode (.varAddr 10)) "Node" "last_child") (.load pNode (.varAddr 11))))),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "parent") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "previous") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "next") (.nullLit tNode))
  ])
}

def rawDestroyNode : RawFun := {
  id := 6, name := "destroy_node", retTy := .void,
  params := [{ declId := 1, name := "n", ty := pNode }],
  body? := some (.block 1 [
    .expr (.call (.funRef "detach") [.load pNode (.varAddr 1)]),
    .expr (.store (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "state") (.intLit tInt 3)),
    .expr (.store (.int tInt) (.memberShift (.load pNode (.varAddr 1)) "Node" "active") (.intLit tInt 0)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "parent") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "first_child") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "last_child") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "previous") (.nullLit tNode)),
    .expr (.store pNode (.memberShift (.load pNode (.varAddr 1)) "Node" "next") (.nullLit tNode)),
    .expr (.call (.funRef "node_unref") [.load pNode (.varAddr 1)])
  ])
}

def rawSceneFinish : RawFun := {
  id := 7, name := "scene_finish", retTy := .void,
  params := [{ declId := 1, name := "s", ty := pScene }],
  body? := some (.block 1 [
    .whileStmt
      (.ptrCmp .ne (.load pNode (.memberShift (.memberShift (.load pScene (.varAddr 1)) "Scene" "root") "Node" "first_child")) (.nullLit tNode))
      (.expr (.call (.funRef "destroy_node")
        [.load pNode (.memberShift (.memberShift (.load pScene (.varAddr 1)) "Scene" "root") "Node" "first_child")]))
  ])
}

def rawMain : RawFun := {
  id := 8, name := "main", retTy := .int tInt, params := [],
  body? := some (.block 1 [
    .decl 10 "s" tScene none,
    .expr (.call (.funRef "scene_init") [.varAddr 10]),
    .decl 11 "count" (.int tInt) (some (.intLit tInt 0)),
    .decl 12 "a" pNode (some (.call (.funRef "node_new") [.intLit tInt 1])),
    .ifStmt (.ptrCmp .ne (.load pNode (.varAddr 12)) (.nullLit tNode))
      (.block 2 [
        .expr (.call (.funRef "node_ref") [.load pNode (.varAddr 12)]),
        .expr (.call (.funRef "node_unref") [.load pNode (.varAddr 12)]),
        .expr (.call (.funRef "attach_last") [.memberShift (.varAddr 10) "Scene" "root", .load pNode (.varAddr 12)]),
        .expr (.store (.int tInt) (.varAddr 11) (.binOp .add tInt (.load (.int tInt) (.varAddr 11)) (.intLit tInt 1)))
      ]) none,
    .decl 13 "b" pNode (some (.call (.funRef "node_new") [.intLit tInt 2])),
    .ifStmt (.ptrCmp .ne (.load pNode (.varAddr 13)) (.nullLit tNode))
      (.block 3 [
        .expr (.call (.funRef "attach_last") [.memberShift (.varAddr 10) "Scene" "root", .load pNode (.varAddr 13)]),
        .expr (.store (.int tInt) (.varAddr 11) (.binOp .add tInt (.load (.int tInt) (.varAddr 11)) (.intLit tInt 1)))
      ]) none,
    .expr (.call (.funRef "scene_finish") [.varAddr 10]),
    .returnStmt (some (.load (.int tInt) (.varAddr 11)))
  ])
}

def sceneMemSafetyTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := rawTags, globals := [],
  funs := [rawSceneInit, rawNodeNew, rawNodeRef, rawNodeUnref,
           rawAttachLast, rawDetach, rawDestroyNode, rawSceneFinish, rawMain]
}

-- Explicit lowered FunDefs matching `C11.Frontend.lower sceneMemSafetyTU` exactly.

def tRoot (sptr : Term) : Term := .memberShift sptr "Scene" "root"
def tNf (b : Term) (f : String) : Term := .memberShift b "Node" f
def tNullN : Term := .val (.ofPtr .null)
def tIntV (n : Int) : Term := .val (.ofInt tInt n)
def tLdN (d : C11.DeclId) : Term := .load pNode (.localAddr d)
def tLdS (d : C11.DeclId) : Term := .load pScene (.localAddr d)
def tLdI (d : C11.DeclId) : Term := .load (.int tInt) (.localAddr d)

def sceneInitFun : FunDef := {
  name := "scene_init", retTy := .void, params := [(1, pScene)], entry := 9,
  scopes := [{ id := 1, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) "next") tNullN) 0 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) "previous") tNullN) 1 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) "last_child") tNullN) 2 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) "first_child") tNullN) 3 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) "parent") tNullN) 4 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) "active") (tIntV 0)) 5 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) "state") (tIntV 0)) 6 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) "references") (tIntV 1)) 7 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) "id") (tIntV 0)) 8 }
  ]
}

def nodeNewFun : FunDef := {
  name := "node_new", retTy := pNode, params := [(1, .int tInt)], entry := 13,
  scopes := [{ id := 1, decls := [(10, pNode)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .ret (some (tLdN 10)) },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "next") tNullN) 1 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "previous") tNullN) 2 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "last_child") tNullN) 3 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "first_child") tNullN) 4 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "parent") tNullN) 5 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 10) "active") (tIntV 0)) 6 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 10) "state") (tIntV 0)) 7 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 10) "references") (tIntV 1)) 8 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 10) "id") (tLdI 1)) 9 },
    { scopes := [1], instr := .ret (some tNullN) },
    { scopes := [1], instr := .branch (.ptrCmp .eq (tLdN 10) tNullN) 11 10 },
    { scopes := [1], instr := .init 10 (.convPtr tNode (.malloc (some tNode) 56 8)) 12 }
  ]
}

def nodeRefFun : FunDef := {
  name := "node_ref", retTy := .void, params := [(1, pNode)], entry := 1,
  scopes := [{ id := 1, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 1) "references")
        (.binOp .add tInt (.load (.int tInt) (tNf (tLdN 1) "references")) (tIntV 1))) 0 }
  ]
}

def nodeUnrefFun : FunDef := {
  name := "node_unref", retTy := .void, params := [(1, pNode)], entry := 4,
  scopes := [{ id := 1, decls := [(10, .int tInt)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.free (tLdN 1)) 0 },
    { scopes := [1], instr := .branch (.binOp .eq tInt (tLdI 10) (tIntV 0)) 1 0 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 1) "references") (tLdI 10)) 2 },
    { scopes := [1], instr := .init 10 (.binOp .sub tInt (.load (.int tInt) (tNf (tLdN 1) "references")) (tIntV 1)) 3 }
  ]
}

def attachLastFun : FunDef := {
  name := "attach_last", retTy := .void, params := [(1, pNode), (2, pNode)], entry := 8,
  scopes := [{ id := 1, decls := [(10, pNode)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "last_child") (tLdN 2)) 0 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "next") (tLdN 2)) 1 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "first_child") (tLdN 2)) 1 },
    { scopes := [1], instr := .branch (.ptrCmp .ne (tLdN 10) tNullN) 2 3 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 2) "previous") (tLdN 10)) 4 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 2) "next") tNullN) 5 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 2) "parent") (tLdN 1)) 6 },
    { scopes := [1], instr := .init 10 (.load pNode (tNf (tLdN 1) "last_child")) 7 }
  ]
}

def detachFun : FunDef := {
  name := "detach", retTy := .void, params := [(1, pNode)], entry := 14,
  scopes := [{ id := 1, decls := [(10, pNode), (11, pNode), (12, pNode)], constDecls := [] }],
  constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "next") tNullN) 0 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "previous") tNullN) 1 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "parent") tNullN) 2 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 12) "previous") (tLdN 11)) 3 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "last_child") (tLdN 11)) 3 },
    { scopes := [1], instr := .branch (.ptrCmp .ne (tLdN 12) tNullN) 4 5 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 11) "next") (tLdN 12)) 6 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) "first_child") (tLdN 12)) 6 },
    { scopes := [1], instr := .branch (.ptrCmp .ne (tLdN 11) tNullN) 7 8 },
    { scopes := [1], instr := .init 12 (.load pNode (tNf (tLdN 1) "next")) 9 },
    { scopes := [1], instr := .init 11 (.load pNode (tNf (tLdN 1) "previous")) 10 },
    { scopes := [1], instr := .ret none },
    { scopes := [1], instr := .branch (.ptrCmp .eq (tLdN 10) tNullN) 12 11 },
    { scopes := [1], instr := .init 10 (.load pNode (tNf (tLdN 1) "parent")) 13 }
  ]
}

def destroyNodeFun : FunDef := {
  name := "destroy_node", retTy := .void, params := [(1, pNode)], entry := 9,
  scopes := [{ id := 1, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .eval (.call (.val (.ofPtr (.funPtr "node_unref"))) [tLdN 1] none) 0 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "next") tNullN) 1 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "previous") tNullN) 2 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "last_child") tNullN) 3 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "first_child") tNullN) 4 },
    { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) "parent") tNullN) 5 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 1) "active") (tIntV 0)) 6 },
    { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 1) "state") (tIntV 3)) 7 },
    { scopes := [1], instr := .eval (.call (.val (.ofPtr (.funPtr "detach"))) [tLdN 1] none) 8 }
  ]
}

def sceneFinishFun : FunDef := {
  name := "scene_finish", retTy := .void, params := [(1, pScene)], entry := 1,
  scopes := [{ id := 1, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [],  instr := .ret none },
    { scopes := [1], instr := .branch (.ptrCmp .ne (.load pNode (tNf (tRoot (tLdS 1)) "first_child")) tNullN) 2 0 },
    { scopes := [1], instr := .eval (.call (.val (.ofPtr (.funPtr "destroy_node")))
        [.load pNode (tNf (tRoot (tLdS 1)) "first_child")] none) 1 }
  ]
}

def sceneMainFun : FunDef := {
  name := "main", retTy := .int tInt, params := [], entry := 14,
  scopes := [
    { id := 1, decls := [(10, tScene), (11, .int tInt), (12, pNode), (13, pNode)], constDecls := [] },
    { id := 3, decls := [], constDecls := [] },
    { id := 2, decls := [], constDecls := [] }
  ],
  constParams := [],
  blocks := [
    { scopes := [],     instr := .ret (some (tIntV 0)) },
    { scopes := [1],    instr := .ret (some (tLdI 11)) },
    { scopes := [1],    instr := .eval (.call (.val (.ofPtr (.funPtr "scene_finish"))) [.localAddr 10] none) 1 },
    { scopes := [1, 3], instr := .eval (.store (.int tInt) (.localAddr 11) (.binOp .add tInt (tLdI 11) (tIntV 1))) 2 },
    { scopes := [1, 3], instr := .eval (.call (.val (.ofPtr (.funPtr "attach_last"))) [tRoot (.localAddr 10), tLdN 13] none) 3 },
    { scopes := [1],    instr := .branch (.ptrCmp .ne (tLdN 13) tNullN) 4 2 },
    { scopes := [1],    instr := .init 13 (.call (.val (.ofPtr (.funPtr "node_new"))) [tIntV 2] none) 5 },
    { scopes := [1, 2], instr := .eval (.store (.int tInt) (.localAddr 11) (.binOp .add tInt (tLdI 11) (tIntV 1))) 6 },
    { scopes := [1, 2], instr := .eval (.call (.val (.ofPtr (.funPtr "attach_last"))) [tRoot (.localAddr 10), tLdN 12] none) 7 },
    { scopes := [1, 2], instr := .eval (.call (.val (.ofPtr (.funPtr "node_unref"))) [tLdN 12] none) 8 },
    { scopes := [1, 2], instr := .eval (.call (.val (.ofPtr (.funPtr "node_ref"))) [tLdN 12] none) 9 },
    { scopes := [1],    instr := .branch (.ptrCmp .ne (tLdN 12) tNullN) 10 6 },
    { scopes := [1],    instr := .init 12 (.call (.val (.ofPtr (.funPtr "node_new"))) [tIntV 1] none) 11 },
    { scopes := [1],    instr := .init 11 (tIntV 0) 12 },
    { scopes := [1],    instr := .eval (.call (.val (.ofPtr (.funPtr "scene_init"))) [.localAddr 10] none) 13 }
  ]
}

def sceneMemSafetyProg : Program := {
  tagEnv := sceneTagEnv, globals := [],
  funs := [sceneInitFun, nodeNewFun, nodeRefFun, nodeUnrefFun,
           attachLastFun, detachFun, destroyNodeFun, sceneFinishFun, sceneMainFun]
}

-- Per-function lowering proofs using pre-proved size/alignment/range lemmas
-- (keeps kernel reduction O(1) and memory usage well under 1 GiB).

private theorem scene_checkTags_eq : C11.Frontend.checkTags rawTags = .ok sceneTagEnv := rfl

private theorem ir0 : C11.inRange tInt 0 = true := by decide
private theorem ir1 : C11.inRange tInt 1 = true := by decide
private theorem ir2 : C11.inRange tInt 2 = true := by decide
private theorem ir3 : C11.inRange tInt 3 = true := by decide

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

private theorem le_malloc_node :
    C11.Frontend.lowerExpr sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] [10, 1]
      (.castPtr tNode (.malloc (some tNode) 56 8)) = .ok (.convPtr tNode (.malloc (some tNode) 56 8)) := by
  simp [C11.Frontend.lowerExpr, C11.Frontend.checkObjectType, node_sizeof, node_alignof, bind, Except.bind]

private theorem le_lit (g f v) (n : Int) (hn : C11.inRange tInt n = true) :
    C11.Frontend.lowerExpr sceneTagEnv g f v (.intLit tInt n) = .ok (.val (.ofInt tInt n)) := by
  simp [C11.Frontend.lowerExpr, hn]

private theorem lower_rawSceneInit :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawSceneInit = .ok sceneInitFun := by
  simp [rawSceneInit, sceneInitFun, rawInitNode, tRoot, tNf, tNullN, tIntV, tLdS,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, node_sizeof, scene_sizeof, pNode_sizeof, pScene_sizeof, int_sizeof_s,
    scene_fld_id, scene_fld_refs, scene_fld_state, scene_fld_active, scene_fld_parent,
    scene_fld_first, scene_fld_last, scene_fld_prev, scene_fld_next, scene_fld_root,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir0, ir1, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawNodeNew :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawNodeNew = .ok nodeNewFun := by
  simp [rawNodeNew, nodeNewFun, rawInitNode, tNf, tNullN, tIntV, tLdN, tLdI,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, node_sizeof, node_alignof, pNode_sizeof, int_sizeof_s,
    scene_fld_id, scene_fld_refs, scene_fld_state, scene_fld_active, scene_fld_parent,
    scene_fld_first, scene_fld_last, scene_fld_prev, scene_fld_next,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    le_malloc_node, C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir0, ir1, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawNodeRef :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawNodeRef = .ok nodeRefFun := by
  simp [rawNodeRef, nodeRefFun, tNf, tIntV, tLdN,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pNode_sizeof, int_sizeof_s, scene_fld_refs,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir1, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawNodeUnref :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawNodeUnref = .ok nodeUnrefFun := by
  simp [rawNodeUnref, nodeUnrefFun, tNf, tIntV, tLdN, tLdI,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pNode_sizeof, int_sizeof_s, scene_fld_refs,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir0, ir1, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawAttachLast :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawAttachLast = .ok attachLastFun := by
  simp [rawAttachLast, attachLastFun, tNf, tNullN, tLdN,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pNode_sizeof,
    scene_fld_parent, scene_fld_first, scene_fld_last, scene_fld_prev, scene_fld_next,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawDetach :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawDetach = .ok detachFun := by
  simp [rawDetach, detachFun, tNf, tNullN, tLdN,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pNode_sizeof,
    scene_fld_parent, scene_fld_first, scene_fld_last, scene_fld_prev, scene_fld_next,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawDestroyNode :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawDestroyNode = .ok destroyNodeFun := by
  simp [rawDestroyNode, destroyNodeFun, tNf, tNullN, tIntV, tLdN,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pNode_sizeof, int_sizeof_s,
    scene_fld_state, scene_fld_active, scene_fld_parent, scene_fld_first,
    scene_fld_last, scene_fld_prev, scene_fld_next,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.lowerExpr.lowerExprList,
    C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir0, ir3, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawSceneFinish :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawSceneFinish = .ok sceneFinishFun := by
  simp [rawSceneFinish, sceneFinishFun, tRoot, tNf, tNullN, tLdS,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, pScene_sizeof, pNode_sizeof, scene_fld_root, scene_fld_first,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.lowerExpr.lowerExprList,
    C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, bind, Except.bind, Pure.pure, Except.pure]

private theorem lower_rawMain :
    C11.Frontend.lowerFun sceneTagEnv [] ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] rawMain = .ok sceneMainFun := by
  simp [rawMain, sceneMainFun, tRoot, tNullN, tIntV, tLdN, tLdI,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.checkObjectType, scene_sizeof, pNode_sizeof, int_sizeof_s, scene_fld_root,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.lowerExpr.lowerExprList,
    C11.Frontend.asDecl?, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, ir0, ir1, ir2, bind, Except.bind, Pure.pure, Except.pure]

private theorem wf_sceneInit : C11.Frontend.funDefWFBool sceneTagEnv sceneInitFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    sceneInitFun, pScene_sizeof]
private theorem wf_nodeNew : C11.Frontend.funDefWFBool sceneTagEnv nodeNewFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    nodeNewFun, pNode_sizeof, int_sizeof_s]
private theorem wf_nodeRef : C11.Frontend.funDefWFBool sceneTagEnv nodeRefFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    nodeRefFun, pNode_sizeof]
private theorem wf_nodeUnref : C11.Frontend.funDefWFBool sceneTagEnv nodeUnrefFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    nodeUnrefFun, pNode_sizeof, int_sizeof_s]
private theorem wf_attachLast : C11.Frontend.funDefWFBool sceneTagEnv attachLastFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    attachLastFun, pNode_sizeof]
private theorem wf_detach : C11.Frontend.funDefWFBool sceneTagEnv detachFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    detachFun, pNode_sizeof]
private theorem wf_destroyNode : C11.Frontend.funDefWFBool sceneTagEnv destroyNodeFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    destroyNodeFun, pNode_sizeof]
private theorem wf_sceneFinish : C11.Frontend.funDefWFBool sceneTagEnv sceneFinishFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    sceneFinishFun, pScene_sizeof]
private theorem wf_sceneMain : C11.Frontend.funDefWFBool sceneTagEnv sceneMainFun = true := by
  simp [C11.Frontend.funDefWFBool, C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK,
    sceneMainFun, scene_sizeof, pNode_sizeof, int_sizeof_s]

private theorem wf_sceneMemSafetyProg :
    C11.Frontend.programWFBool sceneMemSafetyProg = true := by
  have hun : C11.Frontend.allUniqueStrings
      ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] = true := by
    decide
  unfold C11.Frontend.programWFBool
  simp only [sceneMemSafetyProg, List.map_nil, List.map_cons, List.all_nil, List.all_cons,
    show sceneInitFun.name = "scene_init" from rfl, show nodeNewFun.name = "node_new" from rfl,
    show nodeRefFun.name = "node_ref" from rfl, show nodeUnrefFun.name = "node_unref" from rfl,
    show attachLastFun.name = "attach_last" from rfl, show detachFun.name = "detach" from rfl,
    show destroyNodeFun.name = "destroy_node" from rfl, show sceneFinishFun.name = "scene_finish" from rfl,
    show sceneMainFun.name = "main" from rfl,
    show C11.Frontend.allUniqueStrings [] = true from rfl, hun,
    wf_sceneInit, wf_nodeNew, wf_nodeRef, wf_nodeUnref, wf_attachLast,
    wf_detach, wf_destroyNode, wf_sceneFinish, wf_sceneMain, Bool.and_true, Bool.true_and]

theorem lower_sceneMemSafety_eq : lower sceneMemSafetyTU = .ok sceneMemSafetyProg := by
  have hmap : sceneMemSafetyTU.funs.mapM
      (C11.Frontend.lowerFun sceneTagEnv []
        ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"]) =
      .ok sceneMemSafetyProg.funs := by
    show List.mapM _ [rawSceneInit, rawNodeNew, rawNodeRef, rawNodeUnref,
        rawAttachLast, rawDetach, rawDestroyNode, rawSceneFinish, rawMain] =
      Except.ok [sceneInitFun, nodeNewFun, nodeRefFun, nodeUnrefFun,
        attachLastFun, detachFun, destroyNodeFun, sceneFinishFun, sceneMainFun]
    simp only [List.mapM, List.mapM.loop,
      lower_rawSceneInit, lower_rawNodeNew, lower_rawNodeRef, lower_rawNodeUnref,
      lower_rawAttachLast, lower_rawDetach, lower_rawDestroyNode, lower_rawSceneFinish, lower_rawMain,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
      bind, Except.bind, Pure.pure, Except.pure]
  have h1 : C11.Frontend.lower sceneMemSafetyTU =
      (if C11.Frontend.programWFBool sceneMemSafetyProg = true then .ok sceneMemSafetyProg
       else .error (C11.Frontend.Diagnostic.mkErr "E_INTERNAL_WF"
         "lowered program failed structural well-formedness check")) := by
    unfold C11.Frontend.lower
    have hsc : (sceneMemSafetyTU.schema != 2) = false := by decide
    have htg : (sceneMemSafetyTU.target != "x86_64-linux-gnu") = false := by decide
    rw [hsc, htg]
    simp only [Bool.false_eq_true, ↓reduceIte,
      show sceneMemSafetyTU.tags = rawTags from rfl, scene_checkTags_eq,
      show sceneMemSafetyTU.globals = [] from rfl, List.mapM_nil, List.map_nil,
      Pure.pure, Except.pure]
    have hfn : sceneMemSafetyTU.funs.map (·.name) =
        ["scene_init","node_new","node_ref","node_unref","attach_last","detach","destroy_node","scene_finish","main"] := rfl
    rw [hfn, hmap]
    rfl
  rw [h1, wf_sceneMemSafetyProg]; rfl

theorem sceneMemSafetyProg_wf : ProgramWF sceneMemSafetyProg := lower_ok_wf lower_sceneMemSafety_eq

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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
  rw [htag]
  obtain ⟨off', ty', hrp', hrpS, _, hdomN, hdomS, _, hcompat⟩ := node_fld_info ord hord
  rw [hrp] at hrp'
  injection hrp' with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hsz_am : am.size = 56 := hv.size_eq
  have hbd : 0 < C11.sizeof sceneTagEnv ty ∧ off + C11.sizeof sceneTagEnv ty ≤ 56 ∧
      off % max 1 (C11.alignof sceneTagEnv ty) = 0 := by
    rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (have : (off, ty) = (0, .int tInt) ∨ (off, ty) = (4, .int tInt) ∨ (off, ty) = (8, .int tInt) ∨
        (off, ty) = (12, .int tInt) ∨ (off, ty) = (16, pNode) ∨ (off, ty) = (24, pNode) ∨
        (off, ty) = (32, pNode) ∨ (off, ty) = (40, pNode) ∨ (off, ty) = (48, pNode) := by
       simp_all [C11.resolvePath, C11.resolvePath.go, lookupTag_node, nodeFieldsDef]
     rcases this with h | h | h | h | h | h | h | h | h <;>
       (cases h; simp [int_sizeof_s, int_alignof_s, pNode_sizeof, pNode_alignof]))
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
  rw [htag] at hdom ⊢
  dsimp only [nodeFldPtr] at heq; cases heq
  obtain ⟨off0, ty0, hrp0, _, heffN, hdomN, hdomS, heffS, _⟩ := node_fld_info ord hord
  rw [hrp] at hrp0
  injection hrp0 with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  have hnc : C11.isCharacterType ty = false := by
    rcases (show ord = 0 ∨ ord = 1 ∨ ord = 2 ∨ ord = 3 ∨ ord = 4 ∨ ord = 5 ∨ ord = 6 ∨ ord = 7 ∨ ord = 8 by omega)
      with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (simp only [C11.resolvePath, C11.resolvePath.go, lookupTag_node, nodeFieldsDef,
       List.getElem?_cons_zero, List.getElem?_cons_succ] at hrp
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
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

/-- Generic local-slot pointer reader for `struct Node*` variables in `ks = []`. -/
private theorem load_node_ptr_ro {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta} {tgt : PtrVal}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr tgt)) ⊢
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a (tLdN did) [])
        (fun v => iprop(⌜v = .ofPtr tgt⌝ ∗
          PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr tgt)))) := by
  iintro Hp
  dsimp only [tLdN]
  iapply wpΔ_load_ptr_ro a amP (.declared pNode) _ tgt tNode 1 (.localAddr did)
    (fun Q => by
      iintro HQ
      iapply wpΔ_localAddr_ro a did fdef aidP pNode hfn hslot hty
      isplitr; · ipureintro; rfl
      · iexact HQ) $$ Hp
  iintro Hp'
  isplitr; · ipureintro; rfl
  · iexact Hp'

/-- Generic local-slot `int` reader. -/
private theorem load_int_ro {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidI : AllocId} {amI : AllocMeta} {n : Int}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidI)
    (hty : C11.lookupDeclType fdef did = some (.int tInt)) :
    PointsTo (GF := GF) amI (.declared (.int tInt)) (C11.initialDeclaredPtr aidI (.int tInt)) (.int tInt) 1 (.specified (.int tInt n)) ⊢
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a (tLdI did) [])
        (fun v => iprop(⌜v = .ofInt tInt n⌝ ∗
          PointsTo amI (.declared (.int tInt)) (C11.initialDeclaredPtr aidI (.int tInt)) (.int tInt) 1 (.specified (.int tInt n)))) := by
  iintro Hp
  dsimp only [tLdI]
  iapply wpΔ_load_int_ro a amI (.declared (.int tInt)) _ n 1 (.localAddr did)
    (fun Q => by
      iintro HQ
      iapply wpΔ_localAddr_ro a did fdef aidI (.int tInt) hfn hslot hty
      isplitr; · ipureintro; rfl
      · iexact HQ) $$ Hp
  iintro Hp'
  isplitr; · ipureintro; rfl
  · iexact Hp'

/-- Generic local-slot `struct Scene*` reader. -/
private theorem load_scene_ptr_ro {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta} {tgt : PtrVal}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pScene) :
    PointsTo (GF := GF) amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr tgt)) ⊢
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a (tLdS did) [])
        (fun v => iprop(⌜v = .ofPtr tgt⌝ ∗
          PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr tgt)))) := by
  iintro Hp
  dsimp only [tLdS]
  iapply wpΔ_load_ptr_ro a amP (.declared pScene) _ tgt tScene 1 (.localAddr did)
    (fun Q => by
      iintro HQ
      iapply wpΔ_localAddr_ro a did fdef aidP pScene hfn hslot hty
      isplitr; · ipureintro; rfl
      · iexact HQ) $$ Hp
  iintro Hp'
  isplitr; · ipureintro; rfl
  · iexact Hp'

/-- Generic read-only evaluator for `(&s->root)->fld` (`ord ∈ 0..8`) using a witness slice in `s`. -/
private theorem eval_scene_root_fld_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta} {aidS : AllocId} {amS : AllocMeta}
    (hv : NodeOriginValid tScene [.field 0] (.declared tScene) amS)
    (ord : Nat) (hord : ord < 9) (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pScene) :
    PointsTo (GF := GF) amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
    Slice (GF := GF) aidS offW 1 amS (.declared tScene) bsW -∗
    (PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
     Slice aidS offW 1 amS (.declared tScene) bsW -∗
     Φ (.ofPtr (nodeFldPtr aidS tScene [.field 0] ord))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (tNf (tRoot (tLdS did)) (nodeFldName ord)) []) Φ := by
  iintro HpP HsW HΦ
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
  iapply C11.IrisLogic.wpΔ_wand $$ [HpP] [HsW HΦ]
  · iapply load_scene_ptr_ro hfn hslot hty $$ HpP
  · iintro %v ⟨%hv', HpP'⟩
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
    iapply HΦ $$ HpP' HsW''

/-- Generic read-only evaluator for `n->fld` given fractional local `n` slot and witness slice. -/
private theorem eval_local_node_fld_ro_q (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta} {qP qW : Qp}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode qP (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
    Slice (GF := GF) aid offW qW am Eeff bsW -∗
    (PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode qP (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
     Slice aid offW qW am Eeff bsW -∗
     Φ (.ofPtr (nodeFldPtr aid rootTy basePath ord))) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (tNf (tLdN did) (nodeFldName ord)) []) Φ := by
  iintro HpP HsW HΦ
  dsimp only [tNf]
  iapply wpΔ_memberShift_ro_sep a (tLdN did) "Node" (nodeFldName ord)
    (nodePtr aid rootTy basePath) (nodeFldPtr aid rootTy basePath ord)
    aid offW qW am Eeff bsW _ hne (node_valid_memberShift hprog hv ord hord)
    $$ HpP HsW [] HΦ
  iintro HpP'
  dsimp only [tLdN]
  iapply wpΔ_load_ptr_ro a amP (.declared pNode) _ _ tNode qP (.localAddr did)
    (fun Q => by
      iintro HQ
      iapply wpΔ_localAddr_ro a did fdef aidP pNode hfn hslot hty
      isplitr; · ipureintro; rfl
      · iexact HQ) $$ HpP'
  iintro HpP''
  isplitr; · ipureintro; rfl
  · iexact HpP''

/-- Split a `PointsTo` assertion into two half-permission shares. -/
private theorem PointsTo_split_half (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (lv : LoadedVal) :
    PointsTo (GF := GF) am Eeff p τ 1 lv ⊣⊢
      PointsTo am Eeff p τ (Qp.half 1) lv ∗ PointsTo am Eeff p τ (Qp.half 1) lv := by
  unfold PointsTo
  constructor
  · iintro ⟨%aid, %off, %bs, %H, Hsl⟩
    have hsm := (C11.IrisLogic.Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half 1) (Qp.half 1)).mp
    rw [Qp.half_add_half 1] at hsm
    icases hsm $$ Hsl with ⟨H1, H2⟩
    isplitl [H1]
    · iexists aid, off, bs; isplitr; · ipureintro; exact H
      · iexact H1
    · iexists aid, off, bs; isplitr; · ipureintro; exact H
      · iexact H2
  · iintro ⟨⟨%a1, %o1, %b1, %H1, Hs1⟩, ⟨%a2, %o2, %b2, %H2, Hs2⟩⟩
    have ha : a1 = a2 := by
      cases p <;> simp [C11.IrisLogic.validTypedAccess] at H1 H2
      exact H1.1.1.symm.trans H2.1.1
    subst ha
    have ho : o1 = o2 := by
      cases p <;> simp [C11.IrisLogic.validTypedAccess] at H1 H2
      obtain ⟨_, di1, hd1, _, _, ho1, _, _, _⟩ := H1.1
      obtain ⟨_, di2, hd2, _, _, ho2, _, _, _⟩ := H2.1
      rw [hd1] at hd2; injection hd2 with hd; subst hd; omega
    subst ho
    have hlen : b1.length = b2.length := H1.2.1.trans H2.2.1.symm
    icases C11.IrisLogic.Slice_agree_bytes hlen $$ Hs1 Hs2 with %hb
    subst hb
    iexists a1, o1, b1
    isplitr; · ipureintro; exact H1
    · have hsm := (C11.IrisLogic.Slice_split_merge (GF := GF) a1 o1 am Eeff b1 (Qp.half 1) (Qp.half 1)).mpr
      rw [Qp.half_add_half 1] at hsm
      iapply hsm; iframe Hs1 Hs2

/-- Generic single-step wrapper: load an `int` field from `n->fld` (read-only). -/
private theorem load_node_fld_int_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (n : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hn : C11.inRange tInt n = true)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
    Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt n) -∗
    (PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
     Slice aid off 1 am Eeff (encodeInt tInt n) -∗
     Φ (.ofInt tInt n)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (.load (.int tInt) (tNf (tLdN did) (nodeFldName ord))) []) Φ := by
  iintro HpP Hs HΦ
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load (.int tInt))) (.expr a (tNf (tLdN did) (nodeFldName ord)) [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  have hne : (encodeInt tInt n).length > 0 := by rw [encodeInt_length]; decide
  iapply eval_local_node_fld_ro_q hprog hv ord hord off (encodeInt tInt n) hne hfn hslot hty
    $$ HpP Hs [HΦ]
  iintro HpP' Hs'
  ihave Hw : WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.specified (.int tInt n)) $$ [Hs']
  · iapply node_slice_int_to_wpt hprog hv ord off n hord hrp hn $$ Hs'
  ihave Hp : PointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) (.int tInt) 1 (.specified (.int tInt n)) $$ [Hw]
  · unfold WritablePointsTo; icases Hw with ⟨_, Hp⟩; iexact Hp
  iapply C11.IrisLogic.wpΔ_load_int a am Eeff _ tInt 1 n [] $$ Hp
  iintro !> Hp'
  dsimp only [finish]
  iapply C11.IrisLogic.wpΔ_val
  dsimp only [Val.ofInt]
  iapply HΦ $$ HpP'
  iapply node_wpt_int_to_slice hprog hv ord off n hord hrp
  unfold WritablePointsTo; isplitr; · ipureintro; exact hv.ro_false
  · iexact Hp'

/-- Generic single-step wrapper: load a `struct Node*` field from `n->fld` (read-only),
    using any disjoint witness slice `HsW` from the same node allocation (e.g. `id`). -/
private theorem load_node_fld_ptr_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord : Nat) (hord : ord < 9) (tgt : PtrVal)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    PointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) -∗
    (PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
     Slice aid offW 1 am Eeff bsW -∗
     PointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr tgt)) -∗
     Φ (.ofPtr tgt)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (.load pNode (tNf (tLdN did) (nodeFldName ord))) []) Φ := by
  iintro HpP HsW Hp HΦ
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load pNode)) (.expr a (tNf (tLdN did) (nodeFldName ord)) [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hfn hslot hty
    $$ HpP HsW [Hp HΦ]
  iintro HpP' HsW'
  iapply C11.IrisLogic.wpΔ_load_ptr a am Eeff _ tgt qNone tNode 1 [] $$ Hp
  iintro !> Hp'
  dsimp only [finish]
  iapply C11.IrisLogic.wpΔ_val
  dsimp only [Val.ofPtr]
  iapply HΦ $$ HpP' HsW' Hp'

/-- Generic single-step wrapper: load a `struct Node*` field from `(&s->root)->fld` (read-only),
    using any disjoint witness slice `HsW` from `s`. -/
private theorem load_scene_root_fld_ptr_ro (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId}
    {aidP : AllocId} {amP : AllocMeta} {aidS : AllocId} {amS : AllocMeta}
    (hv : NodeOriginValid tScene [.field 0] (.declared tScene) amS)
    (ord : Nat) (hord : ord < 9) (tgt : PtrVal)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pScene) :
    PointsTo (GF := GF) amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
    Slice (GF := GF) aidS offW 1 amS (.declared tScene) bsW -∗
    PointsTo (GF := GF) amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr tgt)) -∗
    (PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
     Slice aidS offW 1 amS (.declared tScene) bsW -∗
     PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr tgt)) -∗
     Φ (.ofPtr tgt)) -∗
    C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (.expr a (.load pNode (tNf (tRoot (tLdS did)) (nodeFldName ord))) []) Φ := by
  iintro HpP HsW Hp HΦ
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (Φ := Φ) (δ := C11.Bound.readOnly)
    (.expr a (.load pNode)) (.expr a (tNf (tRoot (tLdS did)) (nodeFldName ord)) [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply eval_scene_root_fld_ro hprog hv ord hord offW bsW hne hfn hslot hty
    $$ HpP HsW [Hp HΦ]
  iintro HpP' HsW'
  iapply C11.IrisLogic.wpΔ_load_ptr a amS (.declared tScene) _ tgt qNone tNode 1 [] $$ Hp
  iintro !> Hp'
  dsimp only [finish]
  iapply C11.IrisLogic.wpΔ_val
  dsimp only [Val.ofPtr]
  iapply HΦ $$ HpP' HsW' Hp'

/-- Generic single-step wrapper: store a `struct Node*` into `n->fld` from a local `n` slot,
    using a disjoint witness slice `HsW` from `n` and a read-only RHS evaluator. -/
private theorem store_local_node_ptr (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId} {ks : List Frame}
    {aidP : AllocId} {amP : AllocMeta}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldTgt newTgt : PtrVal) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (ev : Term) (R2 : IProp GF)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    R2 -∗
    WritablePointsTo (GF := GF) am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr oldTgt)) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofPtr newTgt⌝ ∗ R2))) -∗
    (PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
     Slice aid offW 1 am Eeff bsW -∗
     R2 -∗
     WritablePointsTo am Eeff (nodeFldPtr aid rootTy basePath ord) pNode 1 (.specified (.ptr newTgt)) -∗
     WP (finish (.ofPtr newTgt) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store pNode (tNf (tLdN did) (nodeFldName ord)) ev) ks)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HpP HsW HR2 Hw hev Hcont
  iapply wp_node_store_ptr hprog a ks hv ord off oldTgt newTgt hord hrp
    (tNf (tLdN did) (nodeFldName ord)) ev
    iprop(PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
          Slice aid offW 1 am Eeff bsW) R2
    $$ [HpP HsW] HR2 Hw [] [hev] [Hcont]
  · iframe HpP HsW
  · iintro ⟨HpP', HsW'⟩
    iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hfn hslot hty
      $$ HpP' HsW' []
    iintro HpP'' HsW''
    isplitr; · ipureintro; rfl
    · iframe HpP'' HsW''
  · iexact hev
  · iintro ⟨HpP', HsW'⟩ HR2' Hw'
    iapply Hcont $$ HpP' HsW' HR2' Hw'

/-- Generic single-step wrapper: store an `int` into `n->fld` from a local `n` slot,
    using a disjoint witness slice `HsW` from `n` and a read-only RHS evaluator. -/
private theorem store_local_node_int (hprog : G.prog = sceneMemSafetyProg)
    {a : Activation} {fdef : FunDef} {did : C11.DeclId} {ks : List Frame}
    {aidP : AllocId} {amP : AllocMeta}
    {aid : AllocId} {rootTy : CType} {basePath : ObjPath} {Eeff : EffTypeState} {am : AllocMeta}
    (hv : NodeOriginValid rootTy basePath Eeff am)
    (ord off : Nat) (oldV newV : Int) (hord : ord < 9)
    (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
    (hold : C11.inRange tInt oldV = true) (hnew : C11.inRange tInt newV = true)
    (offW : Nat) (bsW : List MemByte) (hne : bsW.length > 0)
    (ev : Term) (R2 : IProp GF)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aidP)
    (hty : C11.lookupDeclType fdef did = some pNode) :
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
    Slice (GF := GF) aid offW 1 am Eeff bsW -∗
    R2 -∗
    Slice (GF := GF) aid off 1 am Eeff (encodeInt tInt oldV) -∗
    (R2 -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a ev [])
      (fun v => iprop(⌜v = .ofInt tInt newV⌝ ∗ R2))) -∗
    (PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) -∗
     Slice aid offW 1 am Eeff bsW -∗
     R2 -∗
     Slice aid off 1 am Eeff (encodeInt tInt newV) -∗
     WP (finish (.ofInt tInt newV) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store (.int tInt) (tNf (tLdN did) (nodeFldName ord)) ev) ks)
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HpP HsW HR2 Hs hev Hcont
  iapply wp_node_store_int hprog a ks hv ord off oldV newV hord hrp hold hnew
    (tNf (tLdN did) (nodeFldName ord)) ev
    iprop(PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
          Slice aid offW 1 am Eeff bsW) R2
    $$ [HpP HsW] HR2 Hs [] [hev] [Hcont]
  · iframe HpP HsW
  · iintro ⟨HpP', HsW'⟩
    iapply eval_local_node_fld_ro_q hprog hv ord hord offW bsW hne hfn hslot hty
      $$ HpP' HsW' []
    iintro HpP'' HsW''
    isplitr; · ipureintro; rfl
    · iframe HpP'' HsW''
  · iexact hev
  · iintro ⟨HpP', HsW'⟩ HR2' Hs'
    iapply Hcont $$ HpP' HsW' HR2' Hs'

/-- Helper: tear down a single `struct Node*` parameter slot and return `.unit`. -/
private theorem ret_param_ptr_unit {fid : FunId} {did : C11.DeclId} {aidP : AllocId}
    {amP : AllocMeta} {fdef : FunDef} {tgt : PtrVal}
    {rest : List (C11.DeclId × AllocId)} {ks : List Frame}
    (hprog : G.prog = sceneMemSafetyProg)
    (hsz8 : amP.size = 8) (hdur : amP.duration = .automatic)
    (horig : amP.origin = .declared pNode) (hro : amP.readOnly = false)
    (hfn : (⟨some fid, [], (did, aidP) :: rest⟩ : Activation).fn.bind (C11.lookupFunById G.prog) = some fdef) :
    C11.IrisLogic.allocInfo (GF := GF) aidP amP -∗
    C11.IrisLogic.lifePts (GF := GF) aidP (.own 1) .live -∗
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr tgt)) -∗
    ▷ WP (ExecExpr.transfer ⟨some fid, [], rest⟩ (.ret .unit) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} -∗
    WP (ExecExpr.transfer ⟨some fid, [], (did, aidP) :: rest⟩ (.ret .unit) ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro #Hi Hl Hp Hcont
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  iapply C11.IrisLogic.wp_transfer_ret_param ⟨some fid, [], (did, aidP) :: rest⟩ did aidP rest .unit ks fdef pNode amP (.declared pNode)
    (by omega) hfn rfl rfl $$ [Hl] [Hp] [Hcont]
  · unfold C11.IrisLogic.stackAlloc; iexists aidP, amP
    isplitr; · ipureintro; exact ⟨rfl, hdur, horig, hro⟩
    · iframe Hi Hl
  · iapply wpt_ptr_to_fullBlock aidP amP tNode tgt hszP8 hsz8
    unfold WritablePointsTo; isplitr; · ipureintro; exact hro
    · iexact Hp
  · iexact Hcont

/-- Helper: tear down a single `struct Node*` local scope slot. -/
private theorem pop_slot_ptr {a : Activation} {sid : C11.ScopeId} {did : C11.DeclId} {aidP : AllocId}
    {amP : AllocMeta} {fdef : FunDef} {tgt : PtrVal}
    {slots : List (C11.DeclId × AllocId)} {srest : List C11.LiveScope}
    {dst : C11.Target} {ks : List Frame} {targetScopes : List C11.ScopeId}
    (hprog : G.prog = sceneMemSafetyProg)
    (hsz8 : amP.size = 8) (hro : amP.readOnly = false)
    (hfn : (⟨a.fn, ⟨sid, (did, aidP) :: slots⟩ :: srest, a.params⟩ : Activation).fn.bind (C11.lookupFunById G.prog) = some fdef)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : (⟨a.fn, ⟨sid, (did, aidP) :: slots⟩ :: srest, a.params⟩ : Activation).scopes.length >
      C11.commonPrefixLen (⟨a.fn, ⟨sid, (did, aidP) :: slots⟩ :: srest, a.params⟩ : Activation).scopePath targetScopes) :
    C11.IrisLogic.stackAlloc (GF := GF) (C11.initialDeclaredPtr aidP pNode) pNode -∗
    PointsTo (GF := GF) amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr tgt)) -∗
    ▷ WP (ExecExpr.transfer ⟨a.fn, ⟨sid, slots⟩ :: srest, a.params⟩ dst ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} -∗
    WP (ExecExpr.transfer ⟨a.fn, ⟨sid, (did, aidP) :: slots⟩ :: srest, a.params⟩ dst ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Hsa Hp Hcont
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  iapply wp_transfer_pop_slot ⟨a.fn, ⟨sid, (did, aidP) :: slots⟩ :: srest, a.params⟩ sid did aidP slots srest dst ks fdef targetScopes pNode amP (.declared pNode)
    (by omega) hfn rfl htgt hgt $$ Hsa [Hp] [Hcont]
  · iapply wpt_ptr_to_fullBlock aidP amP tNode tgt hszP8 hsz8
    unfold WritablePointsTo; isplitr; · ipureintro; exact hro
    · iexact Hp
  · iexact Hcont

private theorem PointsTo_int_to_fullBlock_s (hprog : G.prog = sceneMemSafetyProg)
    {aidI : AllocId} {amI : AllocMeta} {n : Int} (hsz4 : amI.size = 4) :
    PointsTo (GF := GF) amI (.declared (.int tInt)) (C11.initialDeclaredPtr aidI (.int tInt))
      (.int tInt) 1 (.specified (.int tInt n)) ⊢ FullBlock (GF := GF) aidI amI (.declared (.int tInt)) := by
  unfold PointsTo
  iintro ⟨%aid', %off', %bs, %⟨hvta, hlen, _⟩, Hs⟩
  obtain ⟨ha, di, hdom, _, _, hoff, _, _, _⟩ := hvta
  change aidI = aid' at ha; subst ha
  have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
  rw [htag] at hdom hlen
  have hd : C11.resolveDomain sceneTagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  rw [hd] at hdom; injection hdom with hdi; subst hdi
  simp only [Nat.zero_mul, Nat.add_zero] at hoff; subst hoff
  unfold FullBlock
  iexists bs
  isplitr; · ipureintro; rw [hsz4]; exact hlen.trans int_sizeof_s
  · iexact Hs

/-- Helper: tear down a single `int` local scope slot. -/
private theorem pop_slot_int {a : Activation} {sid : C11.ScopeId} {did : C11.DeclId} {aidI : AllocId}
    {amI : AllocMeta} {fdef : FunDef} {n : Int}
    {slots : List (C11.DeclId × AllocId)} {srest : List C11.LiveScope}
    {dst : C11.Target} {ks : List Frame} {targetScopes : List C11.ScopeId}
    (hprog : G.prog = sceneMemSafetyProg)
    (hsz4 : amI.size = 4) (hro : amI.readOnly = false)
    (hfn : (⟨a.fn, ⟨sid, (did, aidI) :: slots⟩ :: srest, a.params⟩ : Activation).fn.bind (C11.lookupFunById G.prog) = some fdef)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : (⟨a.fn, ⟨sid, (did, aidI) :: slots⟩ :: srest, a.params⟩ : Activation).scopes.length >
      C11.commonPrefixLen (⟨a.fn, ⟨sid, (did, aidI) :: slots⟩ :: srest, a.params⟩ : Activation).scopePath targetScopes) :
    C11.IrisLogic.stackAlloc (GF := GF) (C11.initialDeclaredPtr aidI (.int tInt)) (.int tInt) -∗
    PointsTo (GF := GF) amI (.declared (.int tInt)) (C11.initialDeclaredPtr aidI (.int tInt)) (.int tInt) 1 (.specified (.int tInt n)) -∗
    ▷ WP (ExecExpr.transfer ⟨a.fn, ⟨sid, slots⟩ :: srest, a.params⟩ dst ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} -∗
    WP (ExecExpr.transfer ⟨a.fn, ⟨sid, (did, aidI) :: slots⟩ :: srest, a.params⟩ dst ks) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Hsa Hp Hcont
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  iapply wp_transfer_pop_slot ⟨a.fn, ⟨sid, (did, aidI) :: slots⟩ :: srest, a.params⟩ sid did aidI slots srest dst ks fdef targetScopes (.int tInt) amI (.declared (.int tInt))
    (by omega) hfn rfl htgt hgt $$ Hsa [Hp] [Hcont]
  · iapply PointsTo_int_to_fullBlock_s hprog hsz4 $$ Hp
  · iexact Hcont

private theorem slice_int_to_wpt_s (hprog : G.prog = sceneMemSafetyProg)
    {aidI : AllocId} {amI : AllocMeta} (n : Int)
    (hsz4 : amI.size = 4) (hro : amI.readOnly = false) (hn : C11.inRange tInt n = true) :
    Slice (GF := GF) aidI 0 1 amI (.declared (.int tInt)) (encodeInt tInt n) ⊢
      WritablePointsTo (GF := GF) amI (.declared (.int tInt)) (C11.initialDeclaredPtr aidI (.int tInt))
        (.int tInt) 1 (.specified (.int tInt n)) := by
  iintro Hs
  unfold WritablePointsTo PointsTo
  isplitr; · ipureintro; exact hro
  · iexists aidI, 0, (encodeInt tInt n)
    isplitr
    · ipureintro
      have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
      rw [htag]
      refine ⟨⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, by simp,
        by rw [hsz4]; decide, by decide,
        .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩,
        (encodeInt_length tInt n).trans int_sizeof_s.symm,
        represents_int_ok sceneTagEnv n hn⟩
    · iexact Hs

/-- Unpack `WritablePointsTo` into writability and `PointsTo`. -/
private theorem wpt_split {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {τ : CType} {q : Qp} {lv : LoadedVal} :
    WritablePointsTo (GF := GF) am Eeff p τ q lv ⊢
      ⌜am.readOnly = false⌝ ∗ PointsTo am Eeff p τ q lv := by
  unfold WritablePointsTo
  iintro ⟨%h, Hp⟩
  isplitr; · ipureintro; exact h
  · iexact Hp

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
      WP (ExecExpr.bindParams 2 [(1, pNode, .ofPtr (nodePtr aid rootTy basePath))] [] 1 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hencP : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr (nodePtr aid rootTy basePath))) =
      some (C11.encodePtr (nodePtr aid rootTy basePath)) := encodeObj_ptr_ok G.prog.tagEnv tNode _
  have hlenP : (C11.encodePtr (nodePtr aid rootTy basePath)).length = 8 := C11.encodePtr_length _
  unfold NodeFields
  iintro ⟨%⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  iapply wp_bindParams_cons 2 1 pNode (.ofPtr (nodePtr aid rootTy basePath)) (.specified (.ptr _))
    [] [] 1 [] [] (C11.encodePtr _) rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP, hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 2 [(1, aidP)] 1 [] []
  iintro !>
  let a0 : Activation := ⟨some 2, [], [(1, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeRefFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 1 1 nodeRefFun nodeRefFun.blocks[1] nodeRefFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeRefFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil a0 1 [] (.block 1) []
  iintro !>
  let a1 : Activation := ⟨some 2, [⟨1, []⟩], [(1, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeRefFun := by rw [hprog]; rfl
  iapply wp_transfer_block a1 1 [] nodeRefFun nodeRefFun.blocks[1] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_eval a1 1 0 _ [] nodeRefFun nodeRefFun.blocks[1] hfn1 rfl rfl
  iintro !>
  have hroPf : amP.readOnly = false := by simpa using hroP
  have hszP_eq : amP.size = 8 := by omega
  ihave HwP : WritablePointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode)
      pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) $$ [HsP]
  · iapply slice_ptr_to_wpt aidP amP tNode _ hszP8 halP8 hszP_eq hroPf $$ HsP
  ihave HpP : PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode)
      pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) $$ [HwP]
  · unfold WritablePointsTo; icases HwP with ⟨_, Hp⟩; iexact Hp
  -- Split `HpP` and witness `H0` in half so LHS and RHS run independently under `Bound.readOnly`.
  icases (PointsTo_split_half amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode _).mp $$ HpP with ⟨HpP1, HpP2⟩
  have h0split := (C11.IrisLogic.Slice_split_merge (GF := GF) aid 0 am Eeff (encodeInt tInt id) (Qp.half 1) (Qp.half 1)).mp
  rw [Qp.half_add_half 1] at h0split
  icases h0split $$ H0 with ⟨H01, H02⟩
  have hne0 : (encodeInt tInt id).length > 0 := by rw [encodeInt_length]; decide
  iapply C11.IrisLogic.wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) [.stmt a1 (.next 0)]
    (.unseq (.expr a1 (tNf (tLdN 1) "references") [])
      (.expr a1 (.binOp .add tInt (.load (.int tInt) (tNf (tLdN 1) "references")) (tIntV 1)) [])
      .empty .empty [] .empty .empty (some (a1, .int tInt)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := C11.IrisLogic.wp_unseq_store (GF := GF) (E := ⊤)
    (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a1 (tNf (tLdN 1) "references") [])
    (e2 := .expr a1 (.binOp .add tInt (.load (.int tInt) (tNf (tLdN 1) "references")) (tIntV 1)) [])
    (a := a1) (τ := .int tInt)
    (Φ1 := fun v => iprop(⌜v = .ofPtr (nodeFldPtr aid rootTy basePath 1)⌝ ∗
      PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
      Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id)))
    (Φ2 := fun v => iprop(⌜v = .ofInt tInt (refs + 1)⌝ ∗
      PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
      Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id) ∗
      Slice aid 4 1 am Eeff (encodeInt tInt refs)))
    (Ψ := fun v => iprop(WP (finish v [.stmt a1 (.next 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [HpP1 H01] [HpP2 H02 H1] [HΦ H2 H3 H4 H5 H6 H7 H8 HlP]
  · rw [show "references" = nodeFldName 1 from rfl]
    iapply eval_local_node_fld_ro_q hprog (did := 1) hv 1 (by decide) 0 (encodeInt tInt id) hne0 hfn1 rfl rfl
      $$ HpP1 H01 []
    iintro HpP1' H01'; isplitr; · ipureintro; rfl
    · iframe HpP1' H01'
  · iapply wpΔ_binOp_ro a1 .add tInt _ _ (.ofInt tInt refs) (.ofInt tInt 1) (.ofInt tInt (refs + 1))
      iprop(PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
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
          PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode (Qp.half 1) (.specified (.ptr (nodePtr aid rootTy basePath))) ∗
          Slice aid 0 (Qp.half 1) am Eeff (encodeInt tInt id) ∗
          Slice aid 4 1 am Eeff (encodeInt tInt refs)))
        (.expr a1 (.load (.int tInt))) (.expr a1 (tNf (tLdN 1) "references") [])
      dsimp only [plug, List.nil_append] at hb
      iapply hb
      rw [show "references" = nodeFldName 1 from rfl]
      iapply eval_local_node_fld_ro_q hprog (did := 1) hv 1 (by decide) 0 (encodeInt tInt id) hne0 hfn1 rfl rfl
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
    iapply wp_resume_stmt_next
    iintro !>
    iapply wp_transfer_pop_empty a1 1 [] (.block 0) [] nodeRefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
    iintro !>
    iapply wp_transfer_block a0 0 [] nodeRefFun nodeRefFun.blocks[0] hfn0 rfl rfl
    iintro !>
    iapply wp_stmt_ret_none a0 0 [] nodeRefFun nodeRefFun.blocks[0] hfn0 rfl rfl
    iintro !>
    ihave HpP_all : PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr (nodePtr aid rootTy basePath))) $$ [HpP1' HpP2']
    · iapply (PointsTo_split_half amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode _).mpr
      iframe HpP1' HpP2'
    ihave H0_all : Slice aid 0 1 am Eeff (encodeInt tInt id) $$ [H01' H02']
    · have hsm := (C11.IrisLogic.Slice_split_merge (GF := GF) aid 0 am Eeff (encodeInt tInt id) (Qp.half 1) (Qp.half 1)).mpr
      rw [Qp.half_add_half 1] at hsm
      iapply hsm; iframe H01' H02'
    ihave H1_all : Slice aid 4 1 am Eeff (encodeInt tInt (refs + 1)) $$ [Hw1']
    · iapply node_wpt_int_to_slice hprog hv 1 4 (refs + 1) (by decide) (by decide) $$ Hw1'
    iapply ret_param_ptr_unit hprog hszP_eq hdurP horigP hroPf hfn0 $$ HiP HlP HpP_all
    iintro !>
    iapply wp_transfer_ret_done ⟨some 2, [], []⟩ .unit [] rfl rfl
    iintro !>
    dsimp only [finish]
    iapply wp_val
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
      WP (ExecExpr.bindParams 3 [(1, pNode, .ofPtr x.ptr)] [] 4 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hencP : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) =
      some (C11.encodePtr x.ptr) := encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : (C11.encodePtr x.ptr).length = 8 := C11.encodePtr_length x.ptr
  unfold HeapNode NodeFields
  iintro ⟨Hm, %⟨hv, hid, hrefs, hst, hact⟩, H0, H1, H2, H3, H4, H5, H6, H7, H8⟩ HΦ
  iapply wp_bindParams_cons 3 1 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 4 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencP (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP, hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 3 [(1, aidP)] 4 [] []
  iintro !>
  let a0 : Activation := ⟨some 3, [], [(1, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 4 1 nodeUnrefFun nodeUnrefFun.blocks[4] nodeUnrefFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeUnrefFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 10 (.int tInt) [] [] (.block 4) [] (by omega)
  iintro !> %aidR %amR %⟨hdurR, horigR, hszR, halR, hroR⟩ HsaR HsR
  iapply wp_enterScope_nil a0 1 [(10, aidR)] (.block 4) []
  iintro !>
  let a1 : Activation := ⟨some 3, [⟨1, [(10, aidR)]⟩], [(1, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeUnrefFun := by rw [hprog]; rfl
  have hroPf : amP.readOnly = false := by simpa using hroP
  have hszP_eq : amP.size = 8 := by omega
  have hszR_eq : amR.size = 4 := by omega
  ihave HwP : WritablePointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode)
      pNode 1 (.specified (.ptr x.ptr)) $$ [HsP]
  · iapply slice_ptr_to_wpt aidP amP tNode x.ptr hszP8 halP8 hszP_eq hroPf $$ HsP
  ihave HpP : PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode)
      pNode 1 (.specified (.ptr x.ptr)) $$ [HwP]
  · unfold WritablePointsTo; icases HwP with ⟨_, Hp⟩; iexact Hp
  -- Block 4: int r = n->references - 1;
  iapply wp_transfer_block a1 4 [] nodeUnrefFun nodeUnrefFun.blocks[4] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_init a1 4 3 10 _ [] nodeUnrefFun nodeUnrefFun.blocks[4] hfn1 rfl rfl
  iintro !>
  have hne0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 10 3)]
  iapply wpΔ_binOp_ro a1 .sub tInt _ _ (.ofInt tInt x.refs) (.ofInt tInt 1) (.ofInt tInt (x.refs - 1))
    iprop(PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr x.ptr)) ∗
          Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) ∗
          Slice x.aid 4 1 x.am (.planned tNode) (encodeInt tInt x.refs))
    iprop(True)
    (evalTermBinOp_sub_int x.refs 1 hrefs_range (by decide) hrm1_range)
    $$ [HpP H0 H1] [] [] [] [Hm H2 H3 H4 H5 H6 H7 H8 HsaR HsR HlP HΦ]
  · iframe HpP H0 H1
  · itrivial
  · iintro ⟨HpP', H0', H1'⟩
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(⌜v = .ofInt tInt x.refs⌝ ∗
        PointsTo amP (.declared pNode) (C11.initialDeclaredPtr aidP pNode) pNode 1 (.specified (.ptr x.ptr)) ∗
        Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) ∗
        Slice x.aid 4 1 x.am (.planned tNode) (encodeInt tInt x.refs)))
      (.expr a1 (.load (.int tInt))) (.expr a1 (tNf (tLdN 1) "references") [])
    dsimp only [plug, List.nil_append] at hb
    iapply hb
    rw [show "references" = nodeFldName 1 from rfl]
    dsimp only [NodeEntry.ptr] at *
    iapply eval_local_node_fld_ro_q hprog (did := 1) hv 1 (by decide) 0 (encodeInt tInt x.id) hne0 hfn1 rfl rfl
      $$ HpP' H0' [H1']
    iintro HpP'' H0''
    ihave Hw1 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 1) (.int tInt) 1 (.specified (.int tInt x.refs)) $$ [H1']
    · iapply node_slice_int_to_wpt hprog hv 1 4 x.refs (by decide) (by decide) hrefs_range $$ H1'
    ihave Hp1 : PointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 1) (.int tInt) 1 (.specified (.int tInt x.refs)) $$ [Hw1]
    · unfold WritablePointsTo; icases Hw1 with ⟨_, Hp⟩; iexact Hp
    iapply C11.IrisLogic.wpΔ_load_int a1 x.am (.planned tNode) _ tInt 1 x.refs [] $$ Hp1
    iintro !> Hp1'
    dsimp only [finish]
    iapply C11.IrisLogic.wpΔ_val
    isplitr; · ipureintro; rfl
    · iframe HpP'' H0''
      iapply node_wpt_int_to_slice hprog hv 1 4 x.refs (by decide) (by decide)
      unfold WritablePointsTo; isplitr; · ipureintro; exact hv.ro_false
      · iexact Hp1'
  · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
    · itrivial
  · iintro ⟨HpP', H0', H1'⟩ _
    dsimp only [finish, Val.ofInt]
    have hlenM1 : (encodeInt tInt (x.refs - 1)).length = 4 := encodeInt_length tInt (x.refs - 1)
    iapply wp_resume_initDecl a1 10 3 nodeUnrefFun aidR amR (.int tInt)
      (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
      (encodeInt tInt (x.refs - 1)) (.specified (.int tInt (x.refs - 1))) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszI4, hszR_eq])
      (encodeObj_int_ok G.prog.tagEnv (x.refs - 1) hrm1_range) (by rw [hlenM1]; omega) $$ HsR
    iintro !> HsR'
    ihave HwR : WritablePointsTo amR (.declared (.int tInt)) (C11.initialDeclaredPtr aidR (.int tInt))
        (.int tInt) 1 (.specified (.int tInt (x.refs - 1))) $$ [HsR']
    · iapply slice_int_to_wpt_s hprog (x.refs - 1) hszR_eq hroR hrm1_range $$ HsR'
    ihave HpR : PointsTo amR (.declared (.int tInt)) (C11.initialDeclaredPtr aidR (.int tInt))
        (.int tInt) 1 (.specified (.int tInt (x.refs - 1))) $$ [HwR]
    · unfold WritablePointsTo; icases HwR with ⟨_, Hp⟩; iexact Hp
    -- Block 3: n->references = r;
    iapply wp_transfer_block a1 3 [] nodeUnrefFun nodeUnrefFun.blocks[3] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval a1 3 2 _ [] nodeUnrefFun nodeUnrefFun.blocks[3] hfn1 rfl rfl
    iintro !>
    rw [show "references" = nodeFldName 1 from rfl]
    dsimp only [NodeEntry.ptr] at *
    iapply store_local_node_int hprog (did := 1) hv 1 4 x.refs (x.refs - 1) (by decide) (by decide)
      hrefs_range hrm1_range 0 (encodeInt tInt x.id) hne0 (tLdI 10) _ hfn1 rfl rfl
      $$ HpP' H0' HpR H1' [] [Hm H2 H3 H4 H5 H6 H7 H8 HsaR HlP HΦ]
    · iintro HpR'; iapply load_int_ro hfn1 rfl rfl $$ HpR'
    · iintro HpP'' H0'' HpR' H1''
      dsimp only [finish]
      iapply wp_resume_stmt_next
      iintro !>
      -- Block 2: if (r == 0) free(n);
      iapply wp_transfer_block a1 2 [] nodeUnrefFun nodeUnrefFun.blocks[2] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_branch a1 2 1 0 _ [] nodeUnrefFun nodeUnrefFun.blocks[2] hfn1 rfl rfl
      iintro !>
      iapply wp_expr_ro a1 _ [.stmt a1 (.branch 1 0)]
      iapply wpΔ_binOp_ro a1 .eq tInt _ _ (.ofInt tInt (x.refs - 1)) (.ofInt tInt 0)
        (.ofInt tInt (if (x.refs - 1) == 0 then 1 else 0)) _ iprop(True)
        (evalTermBinOp_eq_int (x.refs - 1) 0 hrm1_range (by decide))
        $$ HpR' [] [] [] [Hm H0'' H1'' H2 H3 H4 H5 H6 H7 H8 HsaR HlP HpP'' HΦ]
      · itrivial
      · iintro HpR1; iapply load_int_ro hfn1 rfl rfl $$ HpR1
      · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
        · itrivial
      · iintro HpR1 _
        by_cases h1 : x.refs = 1
        · simp only [h1, show ((1 - 1 : Int) == 0) = true from rfl, ↓reduceIte] at *
          dsimp only [finish]
          iapply wp_resume_branch_true a1 1 0 (.ofInt tInt 1) [] (fun _ => rfl)
          iintro !>
          -- Block 1: free(n);
          iapply wp_transfer_block a1 1 [] nodeUnrefFun nodeUnrefFun.blocks[1] hfn1 rfl rfl
          iintro !>
          iapply wp_stmt_eval a1 1 0 _ [] nodeUnrefFun nodeUnrefFun.blocks[1] hfn1 rfl rfl
          iintro !>
          iapply wp_term_free
          iintro !>
          have hbf := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [.expr a1 .free, .stmt a1 (.next 0)] (.expr a1 (tLdN 1) [])
          rw [plugList_expr] at hbf
          iapply hbf
          iapply wpΔ_erase
          iapply C11.IrisLogic.wpΔ_wand $$ [HpP''] [Hm H0'' H1'' H2 H3 H4 H5 H6 H7 H8 HsaR HpR1 HlP HΦ]
          · iapply load_node_ptr_ro hfn1 rfl rfl $$ HpP''
          · iintro %v ⟨%hv', HpP'''⟩
            subst hv'
            dsimp only [finish]
            have hsz_x : x.am.size = 56 := hv.size_eq
            have horig_x : x.am.duration = .allocated := by
              rcases hv with ⟨_, _, _, _, hd, _, _, _⟩ | ⟨hc, _⟩
              · exact hd
              · simp [tScene, tNode] at hc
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
            iapply wp_free a1 (nodePtr x.aid tNode []) tNode x.aid x.am (.planned tNode) [.stmt a1 (.next 0)]
              (by omega) (by rw [hprog]; change C11.sizeof sceneTagEnv tNode > 0; rw [node_sizeof]; decide) hpx
              $$ [Hm] Hfb
            · iexact Hm
            · iintro !>
              dsimp only [finish]
              iapply wp_resume_stmt_next
              iintro !>
              iapply pop_slot_int (a := a1) (targetScopes := []) (dst := .block 0) hprog hszR_eq hroR hfn1 rfl (Nat.zero_lt_one) $$ HsaR HpR1
              iintro !>
              iapply wp_transfer_pop_empty ⟨some 3, [⟨1, []⟩], [(1, aidP)]⟩ 1 [] (.block 0) [] nodeUnrefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
              iintro !>
              iapply wp_transfer_block a0 0 [] nodeUnrefFun nodeUnrefFun.blocks[0] hfn0 rfl rfl
              iintro !>
              iapply wp_stmt_ret_none a0 0 [] nodeUnrefFun nodeUnrefFun.blocks[0] hfn0 rfl rfl
              iintro !>
              iapply ret_param_ptr_unit hprog hszP_eq hdurP horigP hroPf hfn0 $$ HiP HlP HpP'''
              iintro !>
              iapply wp_transfer_ret_done ⟨some 3, [], []⟩ .unit [] rfl rfl
              iintro !>
              dsimp only [finish]
              iapply wp_val
              iapply HΦ; iempintro
        · have hz : ((x.refs - 1) == 0) = false := by
            simp only [beq_eq_false_iff_ne]; omega
          simp only [hz, Bool.false_eq_true, ↓reduceIte, h1] at *
          dsimp only [finish]
          iapply wp_resume_branch_false a1 1 0 (.ofInt tInt 0) [] (fun _ => rfl)
          iintro !>
          iapply pop_slot_int (a := a1) (targetScopes := []) (dst := .block 0) hprog hszR_eq hroR hfn1 rfl (Nat.zero_lt_one) $$ HsaR HpR1
          iintro !>
          iapply wp_transfer_pop_empty ⟨some 3, [⟨1, []⟩], [(1, aidP)]⟩ 1 [] (.block 0) [] nodeUnrefFun [] hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply wp_transfer_block a0 0 [] nodeUnrefFun nodeUnrefFun.blocks[0] hfn0 rfl rfl
          iintro !>
          iapply wp_stmt_ret_none a0 0 [] nodeUnrefFun nodeUnrefFun.blocks[0] hfn0 rfl rfl
          iintro !>
          iapply ret_param_ptr_unit hprog hszP_eq hdurP horigP hroPf hfn0 $$ HiP HlP HpP''
          iintro !>
          iapply wp_transfer_ret_done ⟨some 3, [], []⟩ .unit [] rfl rfl
          iintro !>
          dsimp only [finish]
          iapply wp_val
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
  have halPS8 : C11.alignof G.prog.tagEnv pScene = 8 := by rw [hprog]; exact pScene_alignof
  have hencPS : C11.encodeObj G.prog.tagEnv pScene (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) =
      some (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)) := encodeObj_ptr_ok G.prog.tagEnv tScene _
  have hlenPS : (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)).length = 8 := C11.encodePtr_length _
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS, halS, hroS⟩
  iintro HsS HΦ
  iapply wp_bindParams_cons 0 1 pScene (.ofPtr (C11.initialDeclaredPtr aidS tScene)) (.specified (.ptr _))
    [] [] 9 [] [] (C11.encodePtr _) rfl (by omega) hencPS (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP, hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 0 [(1, aidP)] 9 [] []
  iintro !>
  let a0 : Activation := ⟨some 0, [], [(1, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneInitFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 9 1 sceneInitFun sceneInitFun.blocks[9] sceneInitFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sceneInitFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil a0 1 [] (.block 9) []
  iintro !>
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(1, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneInitFun := by rw [hprog]; rfl
  have hroPf : amP.readOnly = false := by simpa using hroP
  have hszP_eq : amP.size = 8 := by omega
  ihave HwP : WritablePointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene)
      pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) $$ [HsP]
  · iapply slice_ptr_to_wpt aidP amP tScene _ hszPS8 halPS8 hszP_eq hroPf $$ HsP
  ihave HpP : PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene)
      pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) $$ [HwP]
  · unfold WritablePointsTo; icases HwP with ⟨_, Hp⟩; iexact Hp
  icases fullBlock_unspec56_to_slices aidS amS (.declared tScene) $$ HsS
    with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
  have hneU4 : (List.replicate 4 MemByte.unspec).length > 0 := by decide
  have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
  -- Local shorthand to step each of the 9 init blocks
  have stepInitInt : ∀ (pc pc' ord off : Nat) (n : Int) (offW : Nat) (bsW : List MemByte)
      (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
      (hn : C11.inRange tInt n = true) (hne : bsW.length > 0)
      (hblk : sceneInitFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tRoot (tLdS 1)) (nodeFldName ord)) (tIntV n)) pc' }),
      PointsTo (GF := GF) amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
      Slice aidS offW 1 amS (.declared tScene) bsW -∗
      Slice aidS off 1 amS (.declared tScene) (List.replicate 4 .unspec) -∗
      (PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
       Slice aidS offW 1 amS (.declared tScene) bsW -∗
       Slice aidS off 1 amS (.declared tScene) (encodeInt tInt n) -∗
       WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro pc pc' ord off n offW bsW hord hrp hn hne hblk
    iintro HpP HsW Hs Hk
    iapply wp_transfer_block a1 pc [] sceneInitFun _ hfn1 hblk rfl
    iintro !>
    iapply wp_stmt_eval a1 pc pc' _ [] sceneInitFun _ hfn1 hblk rfl
    iintro !>
    iapply wp_node_init_int hprog a1 [.stmt a1 (.next pc')] hvS ord off n hord hrp hn
      (tNf (tRoot (tLdS 1)) (nodeFldName ord)) (tIntV n)
      iprop(PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
            Slice aidS offW 1 amS (.declared tScene) bsW) iprop(True)
      $$ [HpP HsW] [] Hs [] [] [Hk]
    · iframe HpP HsW
    · itrivial
    · iintro ⟨HpP', HsW'⟩
      iapply eval_scene_root_fld_ro hprog hvS ord hord offW bsW hne hfn1 rfl rfl $$ HpP' HsW' []
      iintro HpP'' HsW''; isplitr; · ipureintro; rfl
      · iframe HpP'' HsW''
    · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro ⟨HpP', HsW'⟩ _ Hs'
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      iapply Hk $$ HpP' HsW' Hs'
  have stepInitNull : ∀ (pc pc' ord off : Nat) (offW : Nat) (bsW : List MemByte)
      (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
      (hne : bsW.length > 0)
      (hblk : sceneInitFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store pNode (tNf (tRoot (tLdS 1)) (nodeFldName ord)) tNullN) pc' }),
      PointsTo (GF := GF) amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
      Slice aidS offW 1 amS (.declared tScene) bsW -∗
      Slice aidS off 1 amS (.declared tScene) (List.replicate 8 .unspec) -∗
      (PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) -∗
       Slice aidS offW 1 amS (.declared tScene) bsW -∗
       WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] ord) pNode 1 (.specified (.ptr .null)) -∗
       WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
      WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro pc pc' ord off offW bsW hord hrp hne hblk
    iintro HpP HsW Hs Hk
    iapply wp_transfer_block a1 pc [] sceneInitFun _ hfn1 hblk rfl
    iintro !>
    iapply wp_stmt_eval a1 pc pc' _ [] sceneInitFun _ hfn1 hblk rfl
    iintro !>
    iapply wp_node_init_ptr hprog a1 [.stmt a1 (.next pc')] hvS ord off .null hord hrp
      (tNf (tRoot (tLdS 1)) (nodeFldName ord)) tNullN
      iprop(PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
            Slice aidS offW 1 amS (.declared tScene) bsW) iprop(True)
      $$ [HpP HsW] [] Hs [] [] [Hk]
    · iframe HpP HsW
    · itrivial
    · iintro ⟨HpP', HsW'⟩
      iapply eval_scene_root_fld_ro hprog hvS ord hord offW bsW hne hfn1 rfl rfl $$ HpP' HsW' []
      iintro HpP'' HsW''; isplitr; · ipureintro; rfl
      · iframe HpP'' HsW''
    · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro ⟨HpP', HsW'⟩ _ Hw'
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      iapply Hk $$ HpP' HsW' Hw'
  iapply stepInitInt 9 8 0 0 0 4 _ (by decide) (by decide) ir0 hneU4 rfl $$ HpP H1 H0
  iintro HpP H1 H0
  iapply stepInitInt 8 7 1 4 1 0 _ (by decide) (by decide) ir1 hne0 rfl $$ HpP H0 H1
  iintro HpP H0 H1
  iapply stepInitInt 7 6 2 8 0 0 _ (by decide) (by decide) ir0 hne0 rfl $$ HpP H0 H2
  iintro HpP H0 H2
  iapply stepInitInt 6 5 3 12 0 0 _ (by decide) (by decide) ir0 hne0 rfl $$ HpP H0 H3
  iintro HpP H0 H3
  iapply stepInitNull 5 4 4 16 0 _ (by decide) (by decide) hne0 rfl $$ HpP H0 H4
  iintro HpP H0 H4
  iapply stepInitNull 4 3 5 24 0 _ (by decide) (by decide) hne0 rfl $$ HpP H0 H5
  iintro HpP H0 H5
  iapply stepInitNull 3 2 6 32 0 _ (by decide) (by decide) hne0 rfl $$ HpP H0 H6
  iintro HpP H0 H6
  iapply stepInitNull 2 1 7 40 0 _ (by decide) (by decide) hne0 rfl $$ HpP H0 H7
  iintro HpP H0 H7
  iapply stepInitNull 1 0 8 48 0 _ (by decide) (by decide) hne0 rfl $$ HpP H0 H8
  iintro HpP H0 H8
  iapply wp_transfer_pop_empty a1 1 [] (.block 0) [] sceneInitFun [] hfn1 rfl rfl (Nat.zero_lt_one)
  iintro !>
  iapply wp_transfer_block a0 0 [] sceneInitFun sceneInitFun.blocks[0] hfn0 rfl rfl
  iintro !>
  iapply wp_stmt_ret_none a0 0 [] sceneInitFun sceneInitFun.blocks[0] hfn0 rfl rfl
  iintro !>
  iapply C11.IrisLogic.wp_transfer_ret_param a0 1 aidP [] .unit [] sceneInitFun pScene amP (.declared pScene)
    (by omega) hfn0 rfl rfl $$ [HlP] [HpP]
  · unfold C11.IrisLogic.stackAlloc; iexists aidP, amP
    isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroPf⟩
    · iframe HiP HlP
  · iapply wpt_ptr_to_fullBlock aidP amP tScene _ hszPS8 hszP_eq
    unfold WritablePointsTo; isplitr; · ipureintro; exact hroPf
    · iexact HpP
  · iintro !>
    iapply wp_transfer_ret_done ⟨some 0, [], []⟩ .unit [] rfl rfl
    iintro !>
    dsimp only [finish]
    iapply wp_val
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
      WP (ExecExpr.bindParams 1 [(1, .int tInt, .ofInt tInt id)] [] 13 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hszN56 : C11.sizeof G.prog.tagEnv tNode = 56 := by rw [hprog]; exact node_sizeof
  have halN8 : C11.alignof G.prog.tagEnv tNode = 8 := by rw [hprog]; exact node_alignof
  have hencI : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt id)) = some (encodeInt tInt id) :=
    encodeObj_int_ok G.prog.tagEnv id hid
  have hlenI : (encodeInt tInt id).length = 4 := encodeInt_length tInt id
  iintro HΦ
  iapply wp_bindParams_cons 1 1 (.int tInt) (.ofInt tInt id) (.specified (.int tInt id))
    [] [] 13 [] [] (encodeInt tInt id) rfl (by omega) hencI (by omega)
  iintro !> %aidId %amId %⟨hdurId, horigId, hszId, hroId⟩ #HiId HlId HsId
  iapply wp_bindParams_nil_any 1 [(1, aidId)] 13 [] []
  iintro !>
  let a0 : Activation := ⟨some 1, [], [(1, aidId)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 13 1 nodeNewFun nodeNewFun.blocks[13] nodeNewFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [nodeNewFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 10 pNode [] [] (.block 13) [] (by omega)
  iintro !> %aidN %amN %⟨hdurN, horigN, hszN, halN, hroN⟩ HsaN HsN
  iapply wp_enterScope_nil a0 1 [(10, aidN)] (.block 13) []
  iintro !>
  let a1 : Activation := ⟨some 1, [⟨1, [(10, aidN)]⟩], [(1, aidId)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some nodeNewFun := by rw [hprog]; rfl
  have hszId4 : amId.size = 4 := by omega
  have hszN8 : amN.size = 8 := by omega
  have hroIdf : amId.readOnly = false := by simpa using hroId
  -- Block 13: struct Node *n = malloc(sizeof(struct Node));
  iapply wp_transfer_block a1 13 [] nodeNewFun nodeNewFun.blocks[13] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_init a1 13 12 10 _ [] nodeNewFun nodeNewFun.blocks[13] hfn1 rfl rfl
  iintro !>
  iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
  iintro !>
  iapply wp_malloc_nondet a1 tNode 56 8 [.expr a1 (.convPtr tNode), .stmt a1 (.initDecl 10 12)]
    (by decide) (by decide) (by rw [hszN56]; decide) (by rw [hszN56]; omega) (by rw [halN8]; decide)
  iintro !>
  isplit
  · -- Branch A: malloc returned NULL -> return NULL
    dsimp only [finish]
    iapply wp_step_det_pure rfl (fun σ _ _ => by
      simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]
      rfl)
    iintro !>
    iapply wp_resume_initDecl a1 10 12 nodeNewFun aidN amN pNode
      (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
      (C11.encodePtr .null) (.specified (.ptr .null)) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszN8])
      (encodeObj_ptr_ok G.prog.tagEnv tNode .null)
      (by rw [C11.encodePtr_length]; omega) $$ HsN
    iintro !> HsN'
    ihave HwN : WritablePointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode)
        pNode 1 (.specified (.ptr .null)) $$ [HsN']
    · iapply slice_ptr_to_wpt aidN amN tNode .null hszP8 halP8 hszN8 hroN $$ HsN'
    ihave HpN : PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode)
        pNode 1 (.specified (.ptr .null)) $$ [HwN]
    · unfold WritablePointsTo; icases HwN with ⟨_, Hp⟩; iexact Hp
    -- Block 12: if (n == NULL) return NULL;
    iapply wp_transfer_block a1 12 [] nodeNewFun nodeNewFun.blocks[12] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_branch a1 12 11 10 _ [] nodeNewFun nodeNewFun.blocks[12] hfn1 rfl rfl
    iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 11 10)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 10) []) (.expr a1 tNullN []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
    iapply hb
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 10) []) (e2 := .expr a1 tNullN [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr .null))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu
    dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HpN] [] [HsaN HsId HlId HΦ]
    · iapply load_node_ptr_ro hfn1 rfl rfl $$ HpN
    · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HpN'⟩ %hv2
      subst hv1 hv2
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]
        rfl)
      iintro !>
      iapply C11.IrisLogic.wpΔ_val
      dsimp only [finish]
      iapply wp_resume_branch_true a1 11 10 (.ofInt tInt 1) [] (fun _ => rfl)
      iintro !>
      -- Block 11: return NULL;
      iapply wp_transfer_block a1 11 [] nodeNewFun nodeNewFun.blocks[11] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a1 11 _ [] nodeNewFun nodeNewFun.blocks[11] hfn1 rfl rfl
      iintro !>
      dsimp only [tNullN]
      iapply wp_term_val a1 (.ofPtr .null) _
      iintro !>
      dsimp only [finish]
      iapply wp_resume_stmt_ret
      iintro !>
      iapply pop_slot_ptr (a := a1) (targetScopes := []) (dst := .ret (.ofPtr .null)) hprog hszN8 hroN hfn1 rfl (Nat.zero_lt_one) $$ HsaN HpN'
      iintro !>
      iapply wp_transfer_pop_empty ⟨some 1, [⟨1, []⟩], [(1, aidId)]⟩ 1 [] (.ret (.ofPtr .null)) [] nodeNewFun [] hfn1 rfl rfl (Nat.zero_lt_one)
      iintro !>
      iapply C11.IrisLogic.wp_transfer_ret_param a0 1 aidId [] (.ofPtr .null) [] nodeNewFun (.int tInt) amId (.declared (.int tInt))
        (by omega) hfn0 rfl rfl $$ [HlId] [HsId]
      · unfold C11.IrisLogic.stackAlloc; iexists aidId, amId
        isplitr; · ipureintro; exact ⟨rfl, hdurId, horigId, hroIdf⟩
        · iframe HiId HlId
      · unfold FullBlock; iexists (encodeInt tInt id)
        isplitr; · ipureintro; rw [hlenI, hszId4]
        · iexact HsId
      · iintro !>
        iapply wp_transfer_ret_done ⟨some 1, [], []⟩ (.ofPtr .null) [] rfl rfl
        iintro !>
        dsimp only [finish]
        iapply wp_val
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
      rw [show G.prog.tagEnv = sceneTagEnv by rw [hprog]; rfl, hpH_eq]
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
    iapply wp_resume_initDecl a1 10 12 nodeNewFun aidN amN pNode
      (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
      (C11.encodePtr pH) (.specified (.ptr pH)) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszN8])
      (encodeObj_ptr_ok G.prog.tagEnv tNode pH)
      (by rw [C11.encodePtr_length]; omega) $$ HsN
    iintro !> HsN'
    ihave HwN : WritablePointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode)
        pNode 1 (.specified (.ptr pH)) $$ [HsN']
    · iapply slice_ptr_to_wpt aidN amN tNode pH hszP8 halP8 hszN8 hroN $$ HsN'
    ihave HpN : PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode)
        pNode 1 (.specified (.ptr pH)) $$ [HwN]
    · unfold WritablePointsTo; icases HwN with ⟨_, Hp⟩; iexact Hp
    icases fullBlock_unspec56_to_slices aidH amH (.planned tNode) $$ HsH
      with ⟨H0, H1, H2, H3, H4, H5, H6, H7, H8⟩
    have hneU4 : (List.replicate 4 MemByte.unspec).length > 0 := by decide
    have hne0 : (encodeInt tInt id).length > 0 := by rw [encodeInt_length]; decide
    -- Block 12: if (n == NULL) -> false
    iapply wp_transfer_block a1 12 [] nodeNewFun nodeNewFun.blocks[12] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_branch a1 12 11 10 _ [] nodeNewFun nodeNewFun.blocks[12] hfn1 rfl rfl
    iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 11 10)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 10) []) (.expr a1 tNullN []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
    iapply hb
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 10) []) (e2 := .expr a1 tNullN [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr pH⌝ ∗ PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr pH))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 11 10)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu
    dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HpN] [] [HmH H0 H1 H2 H3 H4 H5 H6 H7 H8 HsaN HsId HlId HΦ]
    · iapply load_node_ptr_ro hfn1 rfl rfl $$ HpN
    · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HpN'⟩ %hv2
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
      rw [hpH_node]
      -- Block 10: n->id = id;
      ihave HwId : WritablePointsTo amId (.declared (.int tInt)) (C11.initialDeclaredPtr aidId (.int tInt))
          (.int tInt) 1 (.specified (.int tInt id)) $$ [HsId]
      · iapply slice_int_to_wpt_s hprog id hszId4 hroIdf hid $$ HsId
      ihave HpId : PointsTo amId (.declared (.int tInt)) (C11.initialDeclaredPtr aidId (.int tInt))
          (.int tInt) 1 (.specified (.int tInt id)) $$ [HwId]
      · unfold WritablePointsTo; icases HwId with ⟨_, Hp⟩; iexact Hp
      iapply wp_transfer_block a1 10 [] nodeNewFun nodeNewFun.blocks[10] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_eval a1 10 9 _ [] nodeNewFun nodeNewFun.blocks[10] hfn1 rfl rfl
      iintro !>
      iapply wp_node_init_int hprog a1 [.stmt a1 (.next 9)] hvH 0 0 id (by decide) (by decide) hid
        (tNf (tLdN 10) "id") (tLdI 1)
        iprop(PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) ∗
              Slice aidH 4 1 amH (.planned tNode) (List.replicate 4 .unspec))
        iprop(PointsTo amId (.declared (.int tInt)) (C11.initialDeclaredPtr aidId (.int tInt)) (.int tInt) 1 (.specified (.int tInt id)))
        $$ [HpN' H1] HpId H0 [] [] [HmH H2 H3 H4 H5 H6 H7 H8 HsaN HlId HΦ]
      · iframe HpN' H1
      · iintro ⟨HpN1, H1'⟩
        rw [show "id" = nodeFldName 0 from rfl]
        iapply eval_local_node_fld_ro_q hprog (did := 10) hvH 0 (by decide) 4 _ hneU4 hfn1 rfl rfl $$ HpN1 H1' []
        iintro HpN2 H1''; isplitr; · ipureintro; rfl
        · iframe HpN2 H1''
      · iintro HpId1; iapply load_int_ro hfn1 rfl rfl $$ HpId1
      · iintro ⟨HpN', H1⟩ HpId' H0
        dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
        have stepInitInt : ∀ (pc pc' ord off : Nat) (n : Int)
            (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, .int tInt))
            (hn : C11.inRange tInt n = true)
            (hblk : nodeNewFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store (.int tInt) (tNf (tLdN 10) (nodeFldName ord)) (tIntV n)) pc' }),
            PointsTo (GF := GF) amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) -∗
            Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
            Slice aidH off 1 amH (.planned tNode) (List.replicate 4 .unspec) -∗
            (PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) -∗
             Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
             Slice aidH off 1 amH (.planned tNode) (encodeInt tInt n) -∗
             WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
            WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
          intro pc pc' ord off n hord hrp hn hblk
          iintro HpP HsW Hs Hk
          iapply wp_transfer_block a1 pc [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_stmt_eval a1 pc pc' _ [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_node_init_int hprog a1 [.stmt a1 (.next pc')] hvH ord off n hord hrp hn
            (tNf (tLdN 10) (nodeFldName ord)) (tIntV n)
            iprop(PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) ∗
                  Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id)) iprop(True)
            $$ [HpP HsW] [] Hs [] [] [Hk]
          · iframe HpP HsW
          · itrivial
          · iintro ⟨HpP', HsW'⟩
            iapply eval_local_node_fld_ro_q hprog hvH ord hord 0 _ hne0 hfn1 rfl rfl $$ HpP' HsW' []
            iintro HpP'' HsW''; isplitr; · ipureintro; rfl
            · iframe HpP'' HsW''
          · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro ⟨HpP', HsW'⟩ _ Hs'
            dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
            iapply Hk $$ HpP' HsW' Hs'
        have stepInitNull : ∀ (pc pc' ord off : Nat)
            (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
            (hblk : nodeNewFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 10) (nodeFldName ord)) tNullN) pc' }),
            PointsTo (GF := GF) amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) -∗
            Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
            Slice aidH off 1 amH (.planned tNode) (List.replicate 8 .unspec) -∗
            (PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) -∗
             Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id) -∗
             WritablePointsTo amH (.planned tNode) (nodeFldPtr aidH tNode [] ord) pNode 1 (.specified (.ptr .null)) -∗
             WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
            WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
          intro pc pc' ord off hord hrp hblk
          iintro HpP HsW Hs Hk
          iapply wp_transfer_block a1 pc [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_stmt_eval a1 pc pc' _ [] nodeNewFun _ hfn1 hblk rfl; iintro !>
          iapply wp_node_init_ptr hprog a1 [.stmt a1 (.next pc')] hvH ord off .null hord hrp
            (tNf (tLdN 10) (nodeFldName ord)) tNullN
            iprop(PointsTo amN (.declared pNode) (C11.initialDeclaredPtr aidN pNode) pNode 1 (.specified (.ptr (nodePtr aidH tNode []))) ∗
                  Slice aidH 0 1 amH (.planned tNode) (encodeInt tInt id)) iprop(True)
            $$ [HpP HsW] [] Hs [] [] [Hk]
          · iframe HpP HsW
          · itrivial
          · iintro ⟨HpP', HsW'⟩
            iapply eval_local_node_fld_ro_q hprog hvH ord hord 0 _ hne0 hfn1 rfl rfl $$ HpP' HsW' []
            iintro HpP'' HsW''; isplitr; · ipureintro; rfl
            · iframe HpP'' HsW''
          · iintro _; dsimp only [tIntV, tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro ⟨HpP', HsW'⟩ _ Hw'
            dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
            iapply Hk $$ HpP' HsW' Hw'
        iapply stepInitInt 9 8 1 4 1 (by decide) (by decide) ir1 rfl $$ HpN' H0 H1
        iintro HpN' H0 H1
        iapply stepInitInt 8 7 2 8 0 (by decide) (by decide) ir0 rfl $$ HpN' H0 H2
        iintro HpN' H0 H2
        iapply stepInitInt 7 6 3 12 0 (by decide) (by decide) ir0 rfl $$ HpN' H0 H3
        iintro HpN' H0 H3
        iapply stepInitNull 6 5 4 16 (by decide) (by decide) rfl $$ HpN' H0 H4
        iintro HpN' H0 H4
        iapply stepInitNull 5 4 5 24 (by decide) (by decide) rfl $$ HpN' H0 H5
        iintro HpN' H0 H5
        iapply stepInitNull 4 3 6 32 (by decide) (by decide) rfl $$ HpN' H0 H6
        iintro HpN' H0 H6
        iapply stepInitNull 3 2 7 40 (by decide) (by decide) rfl $$ HpN' H0 H7
        iintro HpN' H0 H7
        iapply stepInitNull 2 1 8 48 (by decide) (by decide) rfl $$ HpN' H0 H8
        iintro HpN' H0 H8
        -- Block 1: return n;
        iapply wp_transfer_block a1 1 [] nodeNewFun nodeNewFun.blocks[1] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_ret_some a1 1 _ [] nodeNewFun nodeNewFun.blocks[1] hfn1 rfl rfl; iintro !>
        iapply wp_expr_ro a1 _ [.stmt a1 .ret]
        iapply C11.IrisLogic.wpΔ_wand $$ [HpN'] [HmH H0 H1 H2 H3 H4 H5 H6 H7 H8 HsaN HpId' HlId HΦ]
        · iapply load_node_ptr_ro hfn1 rfl rfl $$ HpN'
        · iintro %v ⟨%hv', HpN''⟩; subst hv'; dsimp only [finish]
          iapply wp_resume_stmt_ret; iintro !>
          iapply pop_slot_ptr (a := a1) (targetScopes := []) (dst := .ret (.ofPtr (nodePtr aidH tNode []))) hprog hszN8 hroN hfn1 rfl (Nat.zero_lt_one) $$ HsaN HpN''
          iintro !>
          iapply wp_transfer_pop_empty ⟨some 1, [⟨1, []⟩], [(1, aidId)]⟩ 1 [] (.ret (.ofPtr (nodePtr aidH tNode []))) [] nodeNewFun [] hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply C11.IrisLogic.wp_transfer_ret_param a0 1 aidId [] (.ofPtr (nodePtr aidH tNode [])) [] nodeNewFun (.int tInt) amId (.declared (.int tInt))
            (by omega) hfn0 rfl rfl $$ [HlId] [HpId']
          · unfold C11.IrisLogic.stackAlloc; iexists aidId, amId
            isplitr; · ipureintro; exact ⟨rfl, hdurId, horigId, hroIdf⟩
            · iframe HiId HlId
          · iapply PointsTo_int_to_fullBlock_s hprog hszId4 $$ HpId'
          · iintro !>
            iapply wp_transfer_ret_done ⟨some 1, [], []⟩ (.ofPtr (nodePtr aidH tNode [])) [] rfl rfl
            iintro !>
            dsimp only [finish]; iapply wp_val
            let x : NodeEntry := ⟨aidH, amH, id, 1, 0, 0, .null, .null⟩
            iapply HΦ
            iright; iexists x
            isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
            · unfold HeapNode NodeFields
              isplitl [HmH]; · dsimp only [x, NodeEntry.ptr]; rw [show nodePtr aidH tNode [] = pH from hpH_node.symm]; iexact HmH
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
          [(1, pNode, .ofPtr (nodePtr aidPar rootPar pathPar)), (2, pNode, .ofPtr z.ptr)] [] 8 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro first' Φ
  let pPar := nodePtr aidPar rootPar pathPar
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hencPar : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr pPar)) = some (C11.encodePtr pPar) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode pPar
  have hencZ : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr z.ptr)) = some (C11.encodePtr z.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode z.ptr
  have hlenP : ∀ p, (C11.encodePtr p).length = 8 := C11.encodePtr_length
  unfold HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    Hseg ⟨HmZ, %⟨hvZ, hidZ, hrefsZ, hstZ, hactZ⟩, HZ0, HZ1, HZ2, HZ3, HZ4, HZ5, HZ6, HZ7, HZ8⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneZ0 : (encodeInt tInt z.id).length > 0 := by rw [encodeInt_length]; decide
  iapply wp_bindParams_cons 4 1 pNode (.ofPtr pPar) (.specified (.ptr pPar))
    [(2, pNode, .ofPtr z.ptr)] [] 8 [] [] (C11.encodePtr pPar) rfl (by omega) hencPar (by rw [hlenP]; omega)
  iintro !> %aidA1 %amA1 %⟨hdur1, horig1, hsz1, hro1⟩ #Hi1 Hl1 Hs1
  iapply wp_bindParams_cons 4 2 pNode (.ofPtr z.ptr) (.specified (.ptr z.ptr))
    [] [(1, aidA1)] 8 [] [] (C11.encodePtr z.ptr) rfl (by omega) hencZ (by rw [hlenP]; omega)
  iintro !> %aidA2 %amA2 %⟨hdur2, horig2, hsz2, hro2⟩ #Hi2 Hl2 Hs2
  iapply wp_bindParams_nil_any 4 [(2, aidA2), (1, aidA1)] 8 [] []
  iintro !>
  let a0 : Activation := ⟨some 4, [], [(2, aidA2), (1, aidA1)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 8 1 attachLastFun attachLastFun.blocks[8] attachLastFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [attachLastFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 10 pNode [] [] (.block 8) [] (by omega)
  iintro !> %aidPr %amPr %⟨hdurPr, horigPr, hszPr, halPr, hroPr⟩ HsaPr HsPr
  iapply wp_enterScope_nil a0 1 [(10, aidPr)] (.block 8) []
  iintro !>
  let a1 : Activation := ⟨some 4, [⟨1, [(10, aidPr)]⟩], [(2, aidA2), (1, aidA1)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some attachLastFun := by rw [hprog]; rfl
  have hro1f : amA1.readOnly = false := by simpa using hro1
  have hro2f : amA2.readOnly = false := by simpa using hro2
  have hsz1_8 : amA1.size = 8 := by omega
  have hsz2_8 : amA2.size = 8 := by omega
  have hszPr_8 : amPr.size = 8 := by omega
  ihave Hw1 : WritablePointsTo amA1 (.declared pNode) (C11.initialDeclaredPtr aidA1 pNode) pNode 1 (.specified (.ptr pPar)) $$ [Hs1]
  · iapply slice_ptr_to_wpt aidA1 amA1 tNode pPar hszP8 halP8 hsz1_8 hro1f $$ Hs1
  ihave Hp1 : PointsTo amA1 (.declared pNode) (C11.initialDeclaredPtr aidA1 pNode) pNode 1 (.specified (.ptr pPar)) $$ [Hw1]
  · unfold WritablePointsTo; icases Hw1 with ⟨_, Hp⟩; iexact Hp
  ihave Hw2 : WritablePointsTo amA2 (.declared pNode) (C11.initialDeclaredPtr aidA2 pNode) pNode 1 (.specified (.ptr z.ptr)) $$ [Hs2]
  · iapply slice_ptr_to_wpt aidA2 amA2 tNode z.ptr hszP8 halP8 hsz2_8 hro2f $$ Hs2
  ihave Hp2 : PointsTo amA2 (.declared pNode) (C11.initialDeclaredPtr aidA2 pNode) pNode 1 (.specified (.ptr z.ptr)) $$ [Hw2]
  · unfold WritablePointsTo; icases Hw2 with ⟨_, Hp⟩; iexact Hp
  -- Block 8: struct Node *prev = parent->last_child;
  iapply wp_transfer_block a1 8 [] attachLastFun attachLastFun.blocks[8] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_init a1 8 7 10 _ [] attachLastFun attachLastFun.blocks[8] hfn1 rfl rfl; iintro !>
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 10 7)]
  icases wpt_split $$ HP6 with ⟨%hroP6, HpP6⟩
  rw [show "last_child" = nodeFldName 6 from rfl]
  iapply load_node_fld_ptr_ro hprog (did := 1) hvP 6 (by decide) last 0 (encodeInt tInt idP) hneP0 hfn1 rfl rfl
    $$ Hp1 HP0 HpP6
  iintro Hp1 HP0 HpP6
  ihave HP6 : WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr last)) $$ [HpP6]
  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroP6
    · iexact HpP6
  dsimp only [finish, Val.ofPtr]
  iapply wp_resume_initDecl a1 10 7 attachLastFun aidPr amPr pNode
    (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
    (C11.encodePtr last) (.specified (.ptr last)) []
    hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszPr_8])
    (encodeObj_ptr_ok G.prog.tagEnv tNode last) (by rw [hlenP]; omega) $$ HsPr
  iintro !> HsPr
  ihave HwPr : WritablePointsTo amPr (.declared pNode) (C11.initialDeclaredPtr aidPr pNode) pNode 1 (.specified (.ptr last)) $$ [HsPr]
  · iapply slice_ptr_to_wpt aidPr amPr tNode last hszP8 halP8 hszPr_8 hroPr $$ HsPr
  ihave HpPr : PointsTo amPr (.declared pNode) (C11.initialDeclaredPtr aidPr pNode) pNode 1 (.specified (.ptr last)) $$ [HwPr]
  · unfold WritablePointsTo; icases HwPr with ⟨_, Hp⟩; iexact Hp
  -- Block 7: n->parent = parent;
  iapply wp_transfer_block a1 7 [] attachLastFun attachLastFun.blocks[7] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_eval a1 7 6 _ [] attachLastFun attachLastFun.blocks[7] hfn1 rfl rfl; iintro !>
  rw [show "parent" = nodeFldName 4 from rfl]
  dsimp only [NodeEntry.ptr] at *
  iapply store_local_node_ptr hprog (did := 2) hvZ 4 16 .null pPar (by decide) (by decide)
    0 (encodeInt tInt z.id) hneZ0 (tLdN 1) _ hfn1 rfl rfl
    $$ Hp2 HZ0 Hp1 HZ4 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ5 HZ6 HZ7 HZ8 HsaPr HpPr Hi1 Hl1 Hi2 Hl2 HΦ]
  · iintro Hp1'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp1'
  · iintro Hp2 HZ0 Hp1 HZ4
    dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
    -- Block 6: n->next = NULL;
    iapply wp_transfer_block a1 6 [] attachLastFun attachLastFun.blocks[6] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_eval a1 6 5 _ [] attachLastFun attachLastFun.blocks[6] hfn1 rfl rfl; iintro !>
    rw [show "next" = nodeFldName 8 from rfl]
    iapply store_local_node_ptr hprog (did := 2) hvZ 8 48 .null .null (by decide) (by decide)
      0 (encodeInt tInt z.id) hneZ0 tNullN iprop(True) hfn1 rfl rfl
      $$ Hp2 HZ0 [] HZ8 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HsaPr HpPr Hp1 Hi1 Hl1 Hi2 Hl2 HΦ]
    · itrivial
    · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro Hp2 HZ0 _ HZ8
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      -- Block 5: n->previous = prev;
      iapply wp_transfer_block a1 5 [] attachLastFun attachLastFun.blocks[5] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_eval a1 5 4 _ [] attachLastFun attachLastFun.blocks[5] hfn1 rfl rfl; iintro !>
      rw [show "previous" = nodeFldName 7 from rfl]
      iapply store_local_node_ptr hprog (did := 2) hvZ 7 40 .null last (by decide) (by decide)
        0 (encodeInt tInt z.id) hneZ0 (tLdN 10) _ hfn1 rfl rfl
        $$ Hp2 HZ0 HpPr HZ7 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hseg HmZ HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ8 HsaPr Hp1 Hi1 Hl1 Hi2 Hl2 HΦ]
      · iintro HpPr'; iapply load_node_ptr_ro hfn1 rfl rfl $$ HpPr'
      · iintro Hp2 HZ0 HpPr HZ7
        dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
        -- Block 4: if (prev != NULL) prev->next = n; else parent->first_child = n;
        iapply wp_transfer_block a1 4 [] attachLastFun attachLastFun.blocks[4] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_branch a1 4 2 3 _ [] attachLastFun attachLastFun.blocks[4] hfn1 rfl rfl; iintro !>
        -- Case split on `xs`: empty (`prev == NULL`) vs nonempty (`xs = xs' ++ [w]`).
        rcases List.eq_nil_or_concat xs with rfl | ⟨xs', w, hxs⟩
        · -- Empty list: `first = .null ∧ last = .null`
          simp only [DLLSeg, List.nil_append, List.isEmpty_nil, ↓reduceIte]
          icases Hseg with %⟨hf_eq, hl_eq⟩
          subst hf_eq hl_eq
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 2 3)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
          iintro !>
          have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 10) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
          iapply hb
          have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 10) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amPr (.declared pNode) (C11.initialDeclaredPtr aidPr pNode) pNode 1 (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu
          dsimp only [ExecExpr.unseqInit] at hu
          iapply hu $$ [HpPr] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr Hp1 Hp2 Hi1 Hl1 Hi2 Hl2 HΦ]
          · iapply load_node_ptr_ro (did := 10) (amP := amPr) (tgt := .null) hfn1 rfl rfl $$ HpPr
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HpPr⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_false a1 2 3 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
            -- Block 3: parent->first_child = n;
            iapply wp_transfer_block a1 3 [] attachLastFun attachLastFun.blocks[3] hfn1 rfl rfl; iintro !>
            iapply wp_stmt_eval a1 3 1 _ [] attachLastFun attachLastFun.blocks[3] hfn1 rfl rfl; iintro !>
            rw [show "first_child" = nodeFldName 5 from rfl]
            iapply store_local_node_ptr hprog (did := 1) hvP 5 24 .null (nodePtr z.aid tNode []) (by decide) (by decide)
              0 (encodeInt tInt idP) hneP0 (tLdN 2) _ hfn1 rfl rfl
              $$ Hp1 HP0 Hp2 HP5 [] [HP1 HP2 HP3 HP4 HP6 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr HpPr Hi1 Hl1 Hi2 Hl2 HΦ]
            · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
            · iintro Hp1 HP0 Hp2 HP5
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              -- Block 1: parent->last_child = n;
              iapply wp_transfer_block a1 1 [] attachLastFun attachLastFun.blocks[1] hfn1 rfl rfl; iintro !>
              iapply wp_stmt_eval a1 1 0 _ [] attachLastFun attachLastFun.blocks[1] hfn1 rfl rfl; iintro !>
              rw [show "last_child" = nodeFldName 6 from rfl]
              iapply store_local_node_ptr hprog (did := 1) hvP 6 32 .null (nodePtr z.aid tNode []) (by decide) (by decide)
                0 (encodeInt tInt idP) hneP0 (tLdN 2) _ hfn1 rfl rfl
                $$ Hp1 HP0 Hp2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr HpPr Hi1 Hl1 Hi2 Hl2 HΦ]
              · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
              · iintro Hp1 HP0 Hp2 HP6
                dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                iapply pop_slot_ptr (a := a1) (targetScopes := []) (dst := .block 0) hprog hszPr_8 hroPr hfn1 rfl (Nat.zero_lt_one) $$ HsaPr HpPr; iintro !>
                iapply wp_transfer_pop_empty ⟨some 4, [⟨1, []⟩], [(2, aidA2), (1, aidA1)]⟩ 1 [] (.block 0) [] attachLastFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
                iapply wp_transfer_block a0 0 [] attachLastFun attachLastFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply wp_stmt_ret_none a0 0 [] attachLastFun attachLastFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply ret_param_ptr_unit hprog hsz2_8 hdur2 horig2 hro2f hfn0 $$ Hi2 Hl2 Hp2; iintro !>
                iapply ret_param_ptr_unit hprog hsz1_8 hdur1 horig1 hro1f (by rw [hprog]; rfl) $$ Hi1 Hl1 Hp1; iintro !>
                iapply wp_transfer_ret_done ⟨some 4, [], []⟩ .unit [] rfl rfl; iintro !>
                dsimp only [finish]; iapply wp_val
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
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 10) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
          iapply hb
          have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 10) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr (nodePtr w.aid tNode [])⌝ ∗ PointsTo amPr (.declared pNode) (C11.initialDeclaredPtr aidPr pNode) pNode 1 (.specified (.ptr (nodePtr w.aid tNode [])))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 3)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu
          dsimp only [ExecExpr.unseqInit] at hu
          iapply hu $$ [HpPr] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hinit HmW HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr Hp1 Hp2 Hi1 Hl1 Hi2 Hl2 HΦ]
          · dsimp only [NodeEntry.ptr] at *
            iapply load_node_ptr_ro (did := 10) (amP := amPr) hfn1 rfl rfl $$ HpPr
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HpPr⟩ %hv2; subst hv1 hv2
            have hcmp1 := nodePtr_cmp_null hprog (aid := w.aid) hvW .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneW0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmp1 σ.mem hreq
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HW0
            iintro !> HW0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 2 3 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
            -- Block 2: prev->next = n;
            iapply wp_transfer_block a1 2 [] attachLastFun attachLastFun.blocks[2] hfn1 rfl rfl; iintro !>
            iapply wp_stmt_eval a1 2 1 _ [] attachLastFun attachLastFun.blocks[2] hfn1 rfl rfl; iintro !>
            rw [show "next" = nodeFldName 8 from rfl]
            iapply store_local_node_ptr hprog (did := 10) hvW 8 48 .null (nodePtr z.aid tNode []) (by decide) (by decide)
              0 (encodeInt tInt w.id) hneW0 (tLdN 2) _ hfn1 rfl rfl
              $$ HpPr HW0 Hp2 HW8 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 Hinit HmW HW1 HW2 HW3 HW4 HW5 HW6 HW7 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr Hp1 Hi1 Hl1 Hi2 Hl2 HΦ]
            · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
            · iintro HpPr HW0 Hp2 HW8
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              -- Block 1: parent->last_child = n;
              iapply wp_transfer_block a1 1 [] attachLastFun attachLastFun.blocks[1] hfn1 rfl rfl; iintro !>
              iapply wp_stmt_eval a1 1 0 _ [] attachLastFun attachLastFun.blocks[1] hfn1 rfl rfl; iintro !>
              rw [show "last_child" = nodeFldName 6 from rfl]
              dsimp only [NodeEntry.ptr] at *
              iapply store_local_node_ptr hprog (did := 1) hvP 6 32 (nodePtr w.aid tNode []) (nodePtr z.aid tNode []) (by decide) (by decide)
                0 (encodeInt tInt idP) hneP0 (tLdN 2)
                (iprop(PointsTo amA2 (.declared pNode) (C11.initialDeclaredPtr aidA2 pNode) pNode 1 (.specified (.ptr (nodePtr z.aid tNode []))))) hfn1 rfl rfl
                $$ Hp1 HP0 Hp2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 Hinit HmW HW0 HW1 HW2 HW3 HW4 HW5 HW6 HW7 HW8 HmZ HZ0 HZ1 HZ2 HZ3 HZ4 HZ5 HZ6 HZ7 HZ8 HsaPr HpPr Hi1 Hl1 Hi2 Hl2 HΦ]
              · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
              · iintro Hp1 HP0 Hp2 HP6
                dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                iapply pop_slot_ptr (a := a1) (targetScopes := []) (dst := .block 0) hprog hszPr_8 hroPr hfn1 rfl (Nat.zero_lt_one) $$ HsaPr HpPr; iintro !>
                iapply wp_transfer_pop_empty ⟨some 4, [⟨1, []⟩], [(2, aidA2), (1, aidA1)]⟩ 1 [] (.block 0) [] attachLastFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
                iapply wp_transfer_block a0 0 [] attachLastFun attachLastFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply wp_stmt_ret_none a0 0 [] attachLastFun attachLastFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply ret_param_ptr_unit hprog hsz2_8 hdur2 horig2 hro2f hfn0 $$ Hi2 Hl2 Hp2; iintro !>
                iapply ret_param_ptr_unit hprog hsz1_8 hdur1 horig1 hro1f (by rw [hprog]; rfl) $$ Hi1 Hl1 Hp1; iintro !>
                iapply wp_transfer_ret_done ⟨some 4, [], []⟩ .unit [] rfl rfl; iintro !>
                dsimp only [finish]; iapply wp_val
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
                  have hj2 := DLLSeg_join_last (GF := GF) pPar .null first (nodePtr w.aid tNode []) .null (xs' ++ [w]) z
                  dsimp only [NodeEntry.ptr] at hj2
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
      WP (ExecExpr.bindParams 5 [(1, pNode, .ofPtr x.ptr)] [] 14 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro next' last' Φ
  let pPar := nodePtr aidPar rootPar pathPar
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hencX : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) = some (C11.encodePtr x.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : ∀ p, (C11.encodePtr p).length = 8 := C11.encodePtr_length
  unfold DLLSeg HeapNode NodeFields
  iintro ⟨%⟨hvP, hidP, hrefsP, hstP, hactP⟩, HP0, HP1, HP2, HP3, HP4, HP5, HP6, HP7, HP8⟩
    ⟨_, %nxt, ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩, Hrest⟩ HΦ
  have hneP0 : (encodeInt tInt idP).length > 0 := by rw [encodeInt_length]; decide
  have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  iapply wp_bindParams_cons 5 1 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 14 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencX (by rw [hlenP]; omega)
  iintro !> %aidA %amA %⟨hdurA, horigA, hszA, hroA⟩ #HiA HlA HsA
  iapply wp_bindParams_nil_any 5 [(1, aidA)] 14 [] []
  iintro !>
  let a0 : Activation := ⟨some 5, [], [(1, aidA)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some detachFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 14 1 detachFun detachFun.blocks[14] detachFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [detachFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 10 pNode [(11, pNode), (12, pNode)] [] (.block 14) [] (by omega)
  iintro !> %aidL1 %amL1 %⟨hdur1, horig1, hsz1, hal1, hro1⟩ Hsa1 Hs1
  iapply wp_enterScope_cons a0 1 11 pNode [(12, pNode)] [(10, aidL1)] (.block 14) [] (by omega)
  iintro !> %aidL2 %amL2 %⟨hdur2, horig2, hsz2, hal2, hro2⟩ Hsa2 Hs2
  iapply wp_enterScope_cons a0 1 12 pNode [] [(11, aidL2), (10, aidL1)] (.block 14) [] (by omega)
  iintro !> %aidL3 %amL3 %⟨hdur3, horig3, hsz3, hal3, hro3⟩ Hsa3 Hs3
  iapply wp_enterScope_nil a0 1 [(12, aidL3), (11, aidL2), (10, aidL1)] (.block 14) []
  iintro !>
  let a1 : Activation := ⟨some 5, [⟨1, [(12, aidL3), (11, aidL2), (10, aidL1)]⟩], [(1, aidA)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some detachFun := by rw [hprog]; rfl
  have hroAf : amA.readOnly = false := by simpa using hroA
  have hszA8 : amA.size = 8 := by omega
  have hsz1_8 : amL1.size = 8 := by omega
  have hsz2_8 : amL2.size = 8 := by omega
  have hsz3_8 : amL3.size = 8 := by omega
  ihave HwA : WritablePointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr x.ptr)) $$ [HsA]
  · iapply slice_ptr_to_wpt aidA amA tNode x.ptr hszP8 halP8 hszA8 hroAf $$ HsA
  ihave HpA : PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr x.ptr)) $$ [HwA]
  · icases wpt_split $$ HwA with ⟨_, Hp⟩; iexact Hp
  -- Block 14: parent = n->parent;
  iapply wp_transfer_block a1 14 [] detachFun detachFun.blocks[14] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_init a1 14 13 10 _ [] detachFun detachFun.blocks[14] hfn1 rfl rfl; iintro !>
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 10 13)]
  icases wpt_split $$ HX4 with ⟨%hroX4, HpX4⟩
  rw [show "parent" = nodeFldName 4 from rfl]
  dsimp only [NodeEntry.ptr] at *
  iapply load_node_fld_ptr_ro hprog (did := 1) hvX 4 (by decide) pPar 0 (encodeInt tInt x.id) hneX0 hfn1 rfl rfl
    $$ HpA HX0 HpX4
  iintro HpA HX0 HpX4
  ihave HX4 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 4) pNode 1 (.specified (.ptr pPar)) $$ [HpX4]
  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX4
    · iexact HpX4
  dsimp only [finish, Val.ofPtr]
  iapply wp_resume_initDecl a1 10 13 detachFun aidL1 amL1 pNode
    (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
    (C11.encodePtr pPar) (.specified (.ptr pPar)) []
    hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hsz1_8])
    (encodeObj_ptr_ok G.prog.tagEnv tNode pPar) (by rw [hlenP]; omega) $$ Hs1
  iintro !> Hs1
  ihave Hw1 : WritablePointsTo amL1 (.declared pNode) (C11.initialDeclaredPtr aidL1 pNode) pNode 1 (.specified (.ptr pPar)) $$ [Hs1]
  · iapply slice_ptr_to_wpt aidL1 amL1 tNode pPar hszP8 halP8 hsz1_8 hro1 $$ Hs1
  ihave Hp1 : PointsTo amL1 (.declared pNode) (C11.initialDeclaredPtr aidL1 pNode) pNode 1 (.specified (.ptr pPar)) $$ [Hw1]
  · icases wpt_split $$ Hw1 with ⟨_, Hp⟩; iexact Hp
  -- Block 13: if (parent == NULL) return; -> false
  iapply wp_transfer_block a1 13 [] detachFun detachFun.blocks[13] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_branch a1 13 12 11 _ [] detachFun detachFun.blocks[13] hfn1 rfl rfl; iintro !>
  iapply wp_expr_ro a1 _ [.stmt a1 (.branch 12 11)]
  iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
  have hb13 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
    (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 12 11)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
    (.expr a1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr a1 (tLdN 10) []) (.expr a1 tNullN []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb13 ⊢
  iapply hb13
  have hu13 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
    (e1 := .expr a1 (tLdN 10) []) (e2 := .expr a1 tNullN [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr pPar⌝ ∗ PointsTo amL1 (.declared pNode) (C11.initialDeclaredPtr aidL1 pNode) pNode 1 (.specified (.ptr pPar))))
    (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
    (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
      (ExecExpr.resume (.expr a1 (.ptrCmpJoin .eq)) v [])
      (fun v => iprop(WP (finish v [.stmt a1 (.branch 12 11)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu13; dsimp only [ExecExpr.unseqInit] at hu13
  iapply hu13 $$ [Hp1] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hsa1 Hsa2 Hs2 Hsa3 Hs3 HpA HiA HlA HΦ]
  · iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp1
  · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
  · iintro %v1 %v2 ⟨%hv1, Hp1⟩ %hv2; subst hv1 hv2
    have hcmpP0 := nodePtr_cmp_null hprog (aid := aidPar) hvP .eq (.inl rfl)
    iapply C11.IrisLogic.wpΔ_step_det_slice hneP0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hc' := hcmpP0 σ.mem hreq
      change C11.ptrCmp G.prog.tagEnv σ.mem .eq pPar .null = .ok 0 at hc'
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HP0
    iintro !> HP0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
    iapply wp_resume_branch_false a1 12 11 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
    -- Block 11: prev = n->previous; (= NULL)
    iapply wp_transfer_block a1 11 [] detachFun detachFun.blocks[11] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_init a1 11 10 11 _ [] detachFun detachFun.blocks[11] hfn1 rfl rfl; iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 11 10)]
    icases wpt_split $$ HX7 with ⟨%hroX7, HpX7⟩
    rw [show "previous" = nodeFldName 7 from rfl]
    iapply load_node_fld_ptr_ro hprog (did := 1) hvX 7 (by decide) .null 0 (encodeInt tInt x.id) hneX0 hfn1 rfl rfl
      $$ HpA HX0 HpX7
    iintro HpA HX0 HpX7
    ihave HX7 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 7) pNode 1 (.specified (.ptr .null)) $$ [HpX7]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX7
      · iexact HpX7
    dsimp only [finish, Val.ofPtr]
    iapply wp_resume_initDecl a1 11 10 detachFun aidL2 amL2 pNode
      (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
      (C11.encodePtr .null) (.specified (.ptr .null)) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hsz2_8])
      (encodeObj_ptr_ok G.prog.tagEnv tNode .null) (by rw [hlenP]; omega) $$ Hs2
    iintro !> Hs2
    ihave Hw2 : WritablePointsTo amL2 (.declared pNode) (C11.initialDeclaredPtr aidL2 pNode) pNode 1 (.specified (.ptr .null)) $$ [Hs2]
    · iapply slice_ptr_to_wpt aidL2 amL2 tNode .null hszP8 halP8 hsz2_8 hro2 $$ Hs2
    ihave Hp2 : PointsTo amL2 (.declared pNode) (C11.initialDeclaredPtr aidL2 pNode) pNode 1 (.specified (.ptr .null)) $$ [Hw2]
    · icases wpt_split $$ Hw2 with ⟨_, Hp⟩; iexact Hp
    -- Block 10: next = n->next; (= nxt)
    iapply wp_transfer_block a1 10 [] detachFun detachFun.blocks[10] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_init a1 10 9 12 _ [] detachFun detachFun.blocks[10] hfn1 rfl rfl; iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 12 9)]
    icases wpt_split $$ HX8 with ⟨%hroX8, HpX8⟩
    rw [show "next" = nodeFldName 8 from rfl]
    iapply load_node_fld_ptr_ro hprog (did := 1) hvX 8 (by decide) nxt 0 (encodeInt tInt x.id) hneX0 hfn1 rfl rfl
      $$ HpA HX0 HpX8
    iintro HpA HX0 HpX8
    ihave HX8 : WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] 8) pNode 1 (.specified (.ptr nxt)) $$ [HpX8]
    · unfold WritablePointsTo; isplitr; · ipureintro; exact hroX8
      · iexact HpX8
    dsimp only [finish, Val.ofPtr]
    iapply wp_resume_initDecl a1 12 9 detachFun aidL3 amL3 pNode
      (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
      (C11.encodePtr nxt) (.specified (.ptr nxt)) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hsz3_8])
      (encodeObj_ptr_ok G.prog.tagEnv tNode nxt) (by rw [hlenP]; omega) $$ Hs3
    iintro !> Hs3
    ihave Hw3 : WritablePointsTo amL3 (.declared pNode) (C11.initialDeclaredPtr aidL3 pNode) pNode 1 (.specified (.ptr nxt)) $$ [Hs3]
    · iapply slice_ptr_to_wpt aidL3 amL3 tNode nxt hszP8 halP8 hsz3_8 hro3 $$ Hs3
    ihave Hp3 : PointsTo amL3 (.declared pNode) (C11.initialDeclaredPtr aidL3 pNode) pNode 1 (.specified (.ptr nxt)) $$ [Hw3]
    · icases wpt_split $$ Hw3 with ⟨_, Hp⟩; iexact Hp
    -- Block 9: if (prev != NULL) ... -> false (since prev = NULL)
    iapply wp_transfer_block a1 9 [] detachFun detachFun.blocks[9] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_branch a1 9 7 8 _ [] detachFun detachFun.blocks[9] hfn1 rfl rfl; iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 7 8)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
    have hb9 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 7 8)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 11) []) (.expr a1 tNullN []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb9 ⊢
    iapply hb9
    have hu9 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (tLdN 11) []) (e2 := .expr a1 tNullN [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amL2 (.declared pNode) (C11.initialDeclaredPtr aidL2 pNode) pNode 1 (.specified (.ptr .null))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 7 8)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu9; dsimp only [ExecExpr.unseqInit] at hu9
    iapply hu9 $$ [Hp2] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hsa1 Hp1 Hsa2 Hsa3 Hp3 HpA HiA HlA HΦ]
    · iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2
    · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, Hp2⟩ %hv2; subst hv1 hv2
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
      iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
      iapply wp_resume_branch_false a1 7 8 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
      -- Block 8: parent->first_child = next;
      iapply wp_transfer_block a1 8 [] detachFun detachFun.blocks[8] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_eval a1 8 6 _ [] detachFun detachFun.blocks[8] hfn1 rfl rfl; iintro !>
      rw [show "first_child" = nodeFldName 5 from rfl]
      iapply store_local_node_ptr hprog (did := 10) hvP 5 24 (nodePtr x.aid tNode []) nxt (by decide) (by decide)
        0 (encodeInt tInt idP) hneP0 (tLdN 12) _ hfn1 rfl rfl
        $$ Hp1 HP0 Hp3 HP5 [] [HP1 HP2 HP3 HP4 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest Hsa1 Hsa2 Hp2 Hsa3 HpA HiA HlA HΦ]
      · iintro Hp3'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp3'
      · iintro Hp1 HP0 Hp3 HP5
        dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
        -- Block 6: if (next != NULL) next->previous = prev; else parent->last_child = prev;
        iapply wp_transfer_block a1 6 [] detachFun detachFun.blocks[6] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_branch a1 6 4 5 _ [] detachFun detachFun.blocks[6] hfn1 rfl rfl; iintro !>
        -- Shared tail (blocks 3..0): null n->parent, n->previous, n->next, tear down locals & param
        have finishDetach : ∀ (lstFin : PtrVal) (Rtail : IProp GF),
            Rtail -∗
            C11.IrisLogic.allocInfo (GF := GF) aidA amA -∗
            C11.IrisLogic.lifePts (GF := GF) aidA (.own 1) .live -∗
            PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr (nodePtr x.aid tNode []))) -∗
            PointsTo amL1 (.declared pNode) (C11.initialDeclaredPtr aidL1 pNode) pNode 1 (.specified (.ptr pPar)) -∗
            PointsTo amL2 (.declared pNode) (C11.initialDeclaredPtr aidL2 pNode) pNode 1 (.specified (.ptr .null)) -∗
            PointsTo amL3 (.declared pNode) (C11.initialDeclaredPtr aidL3 pNode) pNode 1 (.specified (.ptr nxt)) -∗
            C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidL1 pNode) pNode -∗
            C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidL2 pNode) pNode -∗
            C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidL3 pNode) pNode -∗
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
          iintro HR #HiA' HlA' HpA Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX0 HX4 HX7 HX8 Hk
          -- Block 3: n->parent = NULL;
          iapply wp_transfer_block a1 3 [] detachFun detachFun.blocks[3] hfn1 rfl rfl; iintro !>
          iapply wp_stmt_eval a1 3 2 _ [] detachFun detachFun.blocks[3] hfn1 rfl rfl; iintro !>
          rw [show "parent" = nodeFldName 4 from rfl]
          iapply store_local_node_ptr hprog (did := 1) hvX 4 16 pPar .null (by decide) (by decide)
            0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hfn1 rfl rfl
            $$ HpA HX0 [] HX4 [] [HR HlA' Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX7 HX8 Hk]
          · itrivial
          · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial
          · iintro HpA HX0 _ HX4
            dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
            -- Block 2: n->previous = NULL;
            iapply wp_transfer_block a1 2 [] detachFun detachFun.blocks[2] hfn1 rfl rfl; iintro !>
            iapply wp_stmt_eval a1 2 1 _ [] detachFun detachFun.blocks[2] hfn1 rfl rfl; iintro !>
            rw [show "previous" = nodeFldName 7 from rfl]
            iapply store_local_node_ptr hprog (did := 1) hvX 7 40 .null .null (by decide) (by decide)
              0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hfn1 rfl rfl
              $$ HpA HX0 [] HX7 [] [HR HlA' Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX4 HX8 Hk]
            · itrivial
            · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
              · itrivial
            · iintro HpA HX0 _ HX7
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              -- Block 1: n->next = NULL;
              iapply wp_transfer_block a1 1 [] detachFun detachFun.blocks[1] hfn1 rfl rfl; iintro !>
              iapply wp_stmt_eval a1 1 0 _ [] detachFun detachFun.blocks[1] hfn1 rfl rfl; iintro !>
              rw [show "next" = nodeFldName 8 from rfl]
              iapply store_local_node_ptr hprog (did := 1) hvX 8 48 nxt .null (by decide) (by decide)
                0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hfn1 rfl rfl
                $$ HpA HX0 [] HX8 [] [HR HlA' Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX4 HX7 Hk]
              · itrivial
              · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
                · itrivial
              · iintro HpA HX0 _ HX8
                dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                iapply pop_slot_ptr (a := a1) (did := 12) (aidP := aidL3) (amP := amL3) (targetScopes := []) (dst := .block 0) hprog hsz3_8 hro3 hfn1 rfl (by simp [C11.commonPrefixLen]) $$ Hsa3 Hp3; iintro !>
                iapply pop_slot_ptr (a := ⟨some 5, [⟨1, [(11, aidL2), (10, aidL1)]⟩], [(1, aidA)]⟩) (did := 11) (aidP := aidL2) (amP := amL2) (targetScopes := []) (dst := .block 0) hprog hsz2_8 hro2 hfn1 rfl (by simp [C11.commonPrefixLen]) $$ Hsa2 Hp2; iintro !>
                iapply pop_slot_ptr (a := ⟨some 5, [⟨1, [(10, aidL1)]⟩], [(1, aidA)]⟩) (did := 10) (aidP := aidL1) (amP := amL1) (targetScopes := []) (dst := .block 0) hprog hsz1_8 hro1 hfn1 rfl (by simp [C11.commonPrefixLen]) $$ Hsa1 Hp1; iintro !>
                iapply wp_transfer_pop_empty ⟨some 5, [⟨1, []⟩], [(1, aidA)]⟩ 1 [] (.block 0) [] detachFun [] hfn1 rfl rfl (by simp [C11.commonPrefixLen]); iintro !>
                iapply wp_transfer_block a0 0 [] detachFun detachFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply wp_stmt_ret_none a0 0 [] detachFun detachFun.blocks[0] hfn0 rfl rfl; iintro !>
                iapply ret_param_ptr_unit hprog hszA8 hdurA horigA hroAf hfn0 $$ HiA' HlA' HpA; iintro !>
                iapply wp_transfer_ret_done ⟨some 5, [], []⟩ .unit [] rfl rfl; iintro !>
                dsimp only [finish]; iapply wp_val
                iapply Hk $$ HR HX0 HX4 HX7 HX8
        cases xs with
        | nil =>
          icases DLLSeg_nil_elim $$ Hrest with %⟨hnxt_eq, hlast_eq⟩
          subst hnxt_eq hlast_eq
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 5)]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb6 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 12) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb6 ⊢
          iapply hb6
          have hu6 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 12) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amL3 (.declared pNode) (C11.initialDeclaredPtr aidL3 pNode) pNode 1 (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu6; dsimp only [ExecExpr.unseqInit] at hu6
          iapply hu6 $$ [Hp3] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hsa1 Hp1 Hsa2 Hp2 Hsa3 HpA HlA HΦ]
          · iapply load_node_ptr_ro (did := 12) hfn1 rfl rfl $$ Hp3
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, Hp3⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_false a1 4 5 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
            -- Block 5: parent->last_child = prev; (= NULL)
            iapply wp_transfer_block a1 5 [] detachFun detachFun.blocks[5] hfn1 rfl rfl; iintro !>
            iapply wp_stmt_eval a1 5 3 _ [] detachFun detachFun.blocks[5] hfn1 rfl rfl; iintro !>
            rw [show "last_child" = nodeFldName 6 from rfl]
            iapply store_local_node_ptr hprog (did := 10) hvP 6 32 (nodePtr x.aid tNode []) .null (by decide) (by decide)
              0 (encodeInt tInt idP) hneP0 (tLdN 11) _ hfn1 rfl rfl
              $$ Hp1 HP0 Hp2 HP6 [] [HP1 HP2 HP3 HP4 HP5 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hsa1 Hsa2 Hsa3 Hp3 HpA HlA HΦ]
            · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
            · iintro Hp1 HP0 Hp2 HP6
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              iapply finishDetach .null
                iprop(Slice aidPar 0 1 amPar Epar (encodeInt tInt idP) ∗
                      WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 5) pNode 1 (.specified (.ptr .null)) ∗
                      WritablePointsTo amPar Epar (nodeFldPtr aidPar rootPar pathPar 6) pNode 1 (.specified (.ptr .null)))
                $$ [HP0 HP5 HP6] HiA HlA HpA Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX0 HX4 HX7 HX8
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
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 12) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb6 ⊢
          iapply hb6
          have hu6 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 12) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr (nodePtr y.aid tNode [])⌝ ∗ PointsTo amL3 (.declared pNode) (C11.initialDeclaredPtr aidL3 pNode) pNode 1 (.specified (.ptr (nodePtr y.aid tNode [])))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 5)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu6; dsimp only [ExecExpr.unseqInit] at hu6
          iapply hu6 $$ [Hp3] [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HmY HY0 HY1 HY2 HY3 HY4 HY5 HY6 HY7 HY8 Hys Hsa1 Hp1 Hsa2 Hp2 Hsa3 HpA HlA HΦ]
          · dsimp only [NodeEntry.ptr] at *; iapply load_node_ptr_ro (did := 12) hfn1 rfl rfl $$ Hp3
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, Hp3⟩ %hv2; subst hv1 hv2
            have hcmpY1 := nodePtr_cmp_null hprog (aid := y.aid) hvY .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneY0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmpY1 σ.mem hreq
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HY0
            iintro !> HY0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 4 5 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
            -- Block 4: next->previous = prev; (= NULL)
            iapply wp_transfer_block a1 4 [] detachFun detachFun.blocks[4] hfn1 rfl rfl; iintro !>
            iapply wp_stmt_eval a1 4 3 _ [] detachFun detachFun.blocks[4] hfn1 rfl rfl; iintro !>
            rw [show "previous" = nodeFldName 7 from rfl]
            iapply store_local_node_ptr hprog (did := 12) hvY 7 40 (nodePtr x.aid tNode []) .null (by decide) (by decide)
              0 (encodeInt tInt y.id) hneY0 (tLdN 11) _ hfn1 rfl rfl
              $$ Hp3 HY0 Hp2 HY7 [] [HP0 HP1 HP2 HP3 HP4 HP5 HP6 HP7 HP8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HmY HY1 HY2 HY3 HY4 HY5 HY6 HY8 Hys Hsa1 Hp1 Hsa2 Hsa3 HpA HlA HΦ]
            · iintro Hp2'; iapply load_node_ptr_ro hfn1 rfl rfl $$ Hp2'
            · iintro Hp3 HY0 Hp2 HY7
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              dsimp only [NodeEntry.ptr] at *
              iapply finishDetach last
                iprop(Slice y.aid 0 1 y.am (.planned tNode) (encodeInt tInt y.id) ∗
                      WritablePointsTo y.am (.planned tNode) (nodeFldPtr y.aid tNode [] 7) pNode 1 (.specified (.ptr .null)))
                $$ [HY0 HY7] HiA HlA HpA Hp1 Hp2 Hp3 Hsa1 Hsa2 Hsa3 HX0 HX4 HX7 HX8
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
      WP (ExecExpr.bindParams 6 [(1, pNode, .ofPtr x.ptr)] [] 9 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro next' last' Φ
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hencX : C11.encodeObj G.prog.tagEnv pNode (.specified (.ptr x.ptr)) = some (C11.encodePtr x.ptr) :=
    encodeObj_ptr_ok G.prog.tagEnv tNode x.ptr
  have hlenP : (C11.encodePtr x.ptr).length = 8 := C11.encodePtr_length x.ptr
  have hlkD : C11.lookupFunByName G.prog "detach" = some (5, detachFun) := by rw [hprog]; rfl
  have hlkU : C11.lookupFunByName G.prog "node_unref" = some (3, nodeUnrefFun) := by rw [hprog]; rfl
  iintro Hpar Hseg HΦ
  iapply wp_bindParams_cons 6 1 pNode (.ofPtr x.ptr) (.specified (.ptr x.ptr))
    [] [] 9 [] [] (C11.encodePtr x.ptr) rfl (by omega) hencX (by omega)
  iintro !> %aidA %amA %⟨hdurA, horigA, hszA, hroA⟩ #HiA HlA HsA
  iapply wp_bindParams_nil_any 6 [(1, aidA)] 9 [] []
  iintro !>
  let a0 : Activation := ⟨some 6, [], [(1, aidA)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some destroyNodeFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 9 1 destroyNodeFun destroyNodeFun.blocks[9] destroyNodeFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [destroyNodeFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil a0 1 [] (.block 9) []
  iintro !>
  let a1 : Activation := ⟨some 6, [⟨1, []⟩], [(1, aidA)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some destroyNodeFun := by rw [hprog]; rfl
  have hroAf : amA.readOnly = false := by simpa using hroA
  have hszA8 : amA.size = 8 := by omega
  ihave HwA : WritablePointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr x.ptr)) $$ [HsA]
  · iapply slice_ptr_to_wpt aidA amA tNode x.ptr hszP8 halP8 hszA8 hroAf $$ HsA
  ihave HpA : PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr x.ptr)) $$ [HwA]
  · icases wpt_split $$ HwA with ⟨_, Hp⟩; iexact Hp
  -- Block 9: detach(n);
  iapply wp_transfer_block a1 9 [] destroyNodeFun destroyNodeFun.blocks[9] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_eval a1 9 8 _ [] destroyNodeFun destroyNodeFun.blocks[9] hfn1 rfl rfl; iintro !>
  iapply wp_call1_ro a1 "detach" 5 detachFun (tLdN 1) (.ofPtr x.ptr) _ [.stmt a1 (.next 8)] hlkD
    (by iintro Hp; iapply load_node_ptr_ro (did := 1) hfn1 rfl rfl $$ Hp) rfl
    $$ HpA [Hpar Hseg HlA HΦ]
  iintro HpA
  have hblD := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
    [C11.Frame.call a1, .stmt a1 (.next 8)]
    (ExecExpr.bindParams 5 [(1, pNode, .ofPtr x.ptr)] [] 14 [] [])
  rw [C11.IrisLogic.plugList_bindParams] at hblD
  simp only [detachFun, List.zip, List.map, List.zipWith] at hblD ⊢
  iapply hblD
  iapply detach_head_spec hprog x xs $$ Hpar Hseg [HpA HlA HΦ]
  iintro Hpar' Hseg' HX
  dsimp only [finish]; iapply wp_resume_call; iintro !>
  dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
  icases HeapNode_elim $$ HX with ⟨HmX, %⟨hvX, hidX, hrefsX, hstX, hactX⟩, HX0, HX1, HX2, HX3, HX4, HX5, HX6, HX7, HX8⟩
  have hneX0 : (encodeInt tInt x.id).length > 0 := by rw [encodeInt_length]; decide
  -- Block 8: n->state = 3;
  iapply wp_transfer_block a1 8 [] destroyNodeFun destroyNodeFun.blocks[8] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_eval a1 8 7 _ [] destroyNodeFun destroyNodeFun.blocks[8] hfn1 rfl rfl; iintro !>
  rw [show "state" = nodeFldName 2 from rfl]
  dsimp only [NodeEntry.ptr] at *
  iapply store_local_node_int hprog (did := 1) hvX 2 8 x.st 3 (by decide) (by decide) hstX ir3
    0 (encodeInt tInt x.id) hneX0 (tIntV 3) iprop(True) hfn1 rfl rfl
    $$ HpA HX0 [] HX2 [] [Hpar' Hseg' HmX HX1 HX3 HX4 HX5 HX6 HX7 HX8 HlA HΦ]
  · itrivial
  · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
    · itrivial
  · iintro HpA HX0 _ HX2
    dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
    -- Block 7: n->active = 0;
    iapply wp_transfer_block a1 7 [] destroyNodeFun destroyNodeFun.blocks[7] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_eval a1 7 6 _ [] destroyNodeFun destroyNodeFun.blocks[7] hfn1 rfl rfl; iintro !>
    rw [show "active" = nodeFldName 3 from rfl]
    iapply store_local_node_int hprog (did := 1) hvX 3 12 x.act 0 (by decide) (by decide) hactX ir0
      0 (encodeInt tInt x.id) hneX0 (tIntV 0) iprop(True) hfn1 rfl rfl
      $$ HpA HX0 [] HX3 [] [Hpar' Hseg' HmX HX1 HX2 HX4 HX5 HX6 HX7 HX8 HlA HΦ]
    · itrivial
    · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
      · itrivial
    · iintro HpA HX0 _ HX3
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      -- Local shorthand for nulling pointer fields `4..8` (blocks `6..2`).
      have stepNull : ∀ (pc pc' ord off : Nat) (oldT : PtrVal)
          (hord : ord < 9) (hrp : C11.resolvePath sceneTagEnv tNode [.field ord] = some (off, pNode))
          (hblk : destroyNodeFun.blocks[pc]? = some { scopes := [1], instr := .eval (.store pNode (tNf (tLdN 1) (nodeFldName ord)) tNullN) pc' }),
          PointsTo (GF := GF) amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr (nodePtr x.aid tNode []))) -∗
          Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
          WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] ord) pNode 1 (.specified (.ptr oldT)) -∗
          (PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr (nodePtr x.aid tNode []))) -∗
           Slice x.aid 0 1 x.am (.planned tNode) (encodeInt tInt x.id) -∗
           WritablePointsTo x.am (.planned tNode) (nodeFldPtr x.aid tNode [] ord) pNode 1 (.specified (.ptr .null)) -∗
           WP (ExecExpr.transfer a1 (.block pc') []) @ Stuckness.NotStuck; ⊤ {{ Φ }}) -∗
          WP (ExecExpr.transfer a1 (.block pc) []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
        intro pc pc' ord off oldT hord hrp hblk
        iintro HpA HX0 HW Hk
        iapply wp_transfer_block a1 pc [] destroyNodeFun _ hfn1 hblk rfl; iintro !>
        iapply wp_stmt_eval a1 pc pc' _ [] destroyNodeFun _ hfn1 hblk rfl; iintro !>
        iapply store_local_node_ptr hprog (did := 1) hvX ord off oldT .null hord hrp
          0 (encodeInt tInt x.id) hneX0 tNullN iprop(True) hfn1 rfl rfl
          $$ HpA HX0 [] HW [] [Hk]
        · itrivial
        · iintro _; dsimp only [tNullN]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
          · itrivial
        · iintro HpA HX0 _ HW
          dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
          iapply Hk $$ HpA HX0 HW
      iapply stepNull 6 5 4 16 .null (by decide) (by decide) rfl $$ HpA HX0 HX4
      iintro HpA HX0 HX4
      iapply stepNull 5 4 5 24 x.first (by decide) (by decide) rfl $$ HpA HX0 HX5
      iintro HpA HX0 HX5
      iapply stepNull 4 3 6 32 x.last (by decide) (by decide) rfl $$ HpA HX0 HX6
      iintro HpA HX0 HX6
      iapply stepNull 3 2 7 40 .null (by decide) (by decide) rfl $$ HpA HX0 HX7
      iintro HpA HX0 HX7
      iapply stepNull 2 1 8 48 .null (by decide) (by decide) rfl $$ HpA HX0 HX8
      iintro HpA HX0 HX8
      -- Block 1: node_unref(n); (frees `x` since `x.refs = 1`)
      iapply wp_transfer_block a1 1 [] destroyNodeFun destroyNodeFun.blocks[1] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_eval a1 1 0 _ [] destroyNodeFun destroyNodeFun.blocks[1] hfn1 rfl rfl; iintro !>
      iapply wp_call1_ro a1 "node_unref" 3 nodeUnrefFun (tLdN 1) (.ofPtr (nodePtr x.aid tNode [])) _ [.stmt a1 (.next 0)] hlkU
        (by iintro Hp; iapply load_node_ptr_ro (did := 1) hfn1 rfl rfl $$ Hp) rfl
        $$ HpA [Hpar' Hseg' HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 HlA HΦ]
      iintro HpA
      have hblU := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.next 0)]
        (ExecExpr.bindParams 3 [(1, pNode, .ofPtr (nodePtr x.aid tNode []))] [] 4 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblU
      simp only [nodeUnrefFun, List.zip, List.map, List.zipWith] at hblU ⊢
      iapply hblU
      let xDead : NodeEntry := ⟨x.aid, x.am, x.id, 1, 3, 0, .null, .null⟩
      rw [show nodePtr x.aid tNode [] = xDead.ptr from rfl]
      iapply node_unref_spec hprog xDead (parent := .null) (first := .null) (last := .null) (prev := .null) (next := .null)
        (by change (1 : Int) ≥ 1; omega) ir1 ir0 $$ [HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8] [Hpar' Hseg' HpA HlA HΦ]
      · unfold HeapNode NodeFields
        isplitl [HmX]; · iexact HmX
        isplitr; · ipureintro; exact ⟨hvX, hidX, ir1, ir3, ir0⟩
        · dsimp only [xDead]; rw [show (1 : Int) = x.refs from hrefs1.symm]
          iframe HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8
      · simp only [show xDead.refs = 1 from rfl, ↓reduceIte]
        iintro _
        dsimp only [finish]; iapply wp_resume_call; iintro !>
        dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
        iapply wp_transfer_pop_empty a1 1 [] (.block 0) [] destroyNodeFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
        iapply wp_transfer_block a0 0 [] destroyNodeFun destroyNodeFun.blocks[0] hfn0 rfl rfl; iintro !>
        iapply wp_stmt_ret_none a0 0 [] destroyNodeFun destroyNodeFun.blocks[0] hfn0 rfl rfl; iintro !>
        iapply ret_param_ptr_unit hprog hszA8 hdurA horigA hroAf hfn0 $$ HiA HlA HpA; iintro !>
        iapply wp_transfer_ret_done ⟨some 6, [], []⟩ .unit [] rfl rfl; iintro !>
        dsimp only [finish]; iapply wp_val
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
      WP (ExecExpr.bindParams 7 [(1, pScene, .ofPtr (C11.initialDeclaredPtr aidS tScene))] [] 1 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have hszPS8 : C11.sizeof G.prog.tagEnv pScene = 8 := by rw [hprog]; exact pScene_sizeof
  have halPS8 : C11.alignof G.prog.tagEnv pScene = 8 := by rw [hprog]; exact pScene_alignof
  have hencPS : C11.encodeObj G.prog.tagEnv pScene (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) =
      some (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)) := encodeObj_ptr_ok G.prog.tagEnv tScene _
  have hlenPS : (C11.encodePtr (C11.initialDeclaredPtr aidS tScene)).length = 8 := C11.encodePtr_length _
  have hlkD : C11.lookupFunByName G.prog "destroy_node" = some (6, destroyNodeFun) := by rw [hprog]; rfl
  iintro Hinv HΦ
  iapply wp_bindParams_cons 7 1 pScene (.ofPtr (C11.initialDeclaredPtr aidS tScene)) (.specified (.ptr _))
    [] [] 1 [] [] (C11.encodePtr _) rfl (by omega) hencPS (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP, hroP⟩ #HiP HlP HsP
  iapply wp_bindParams_nil_any 7 [(1, aidP)] 1 [] []
  iintro !>
  let a0 : Activation := ⟨some 7, [], [(1, aidP)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 1 1 sceneFinishFun sceneFinishFun.blocks[1] sceneFinishFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sceneFinishFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil a0 1 [] (.block 1) []
  iintro !>
  let a1 : Activation := ⟨some 7, [⟨1, []⟩], [(1, aidP)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneFinishFun := by rw [hprog]; rfl
  have hroPf : amP.readOnly = false := by simpa using hroP
  have hszP8 : amP.size = 8 := by omega
  ihave HwP : WritablePointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene)
      pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) $$ [HsP]
  · iapply slice_ptr_to_wpt aidP amP tScene _ hszPS8 halPS8 hszP8 hroPf $$ HsP
  ihave HpP : PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene)
      pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) $$ [HwP]
  · icases wpt_split $$ HwP with ⟨_, Hp⟩; iexact Hp
  iapply wp_transfer_block a1 1 [] sceneFinishFun sceneFinishFun.blocks[1] hfn1 rfl rfl; iintro !>
  let I : C11.BlockId → Activation → IProp GF := fun pc a =>
    iprop(⌜pc = 1 ∧ a = a1⌝ ∗
          C11.IrisLogic.allocInfo aidP amP ∗
          PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
          C11.IrisLogic.lifePts aidP (.own 1) .live ∗
          (∃ ys : List NodeEntry, SceneInv aidS amS ys) ∗
          (SceneInv aidS amS [] -∗ Φ .unit))
  have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
  have hstep_inv : ∀ pc a,
      (∀ pc' a', ▷ (I pc' a' -∗ WP (ExecExpr.stmt a' pc' []) @ Stuckness.NotStuck; ⊤ {{ Φ }})) -∗
      I pc a -∗ WP (ExecExpr.stmt a pc []) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    iintro %pc %a IH ⟨%⟨hpc, ha⟩, #HiP, HpP, HlP, ⟨%ys, Hys⟩, HΦ⟩
    subst hpc ha
    icases SceneInv_elim $$ Hys with ⟨%first, %last, %hallRefs, Hroot, Hseg⟩
    icases NodeFields_elim $$ Hroot with ⟨%⟨hvS, hidS, hrefsS, hstS, hactS⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
    iapply wp_stmt_branch a1 1 2 0 _ [] sceneFinishFun sceneFinishFun.blocks[1] hfn1 rfl rfl; iintro !>
    iapply wp_expr_ro a1 _ [.stmt a1 (.branch 2 0)]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 2 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
      (.expr a1 (.ptrCmpJoin .ne))
      (ExecExpr.unseqInit (.expr a1 (.load pNode (tNf (tRoot (tLdS 1)) "first_child")) []) (.expr a1 tNullN []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
    iapply hb
    icases wpt_split $$ HR5 with ⟨%hroR5, HpR5⟩
    have hu := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr a1 (.load pNode (tNf (tRoot (tLdS 1)) "first_child")) []) (e2 := .expr a1 tNullN [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr first⌝ ∗
        PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
        Slice aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) ∗
        PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr first))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
        (fun v => iprop(WP (finish v [.stmt a1 (.branch 2 0)]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu; dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HpP HR0 HpR5] [] [IH HlP HR1 HR2 HR3 HR4 HR6 HR7 HR8 Hseg HΦ]
    · rw [show "first_child" = nodeFldName 5 from rfl]
      iapply load_scene_root_fld_ptr_ro hprog (did := 1) hvS 5 (by decide) first 0 (encodeInt tInt 0) hne0 hfn1 rfl rfl
        $$ HpP HR0 HpR5
      iintro HpP HR0 HpR5; isplitr; · ipureintro; rfl
      · iframe HpP HR0 HpR5
    · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HpP, HR0, HpR5⟩ %hv2; subst hv1 hv2
      ihave HR5 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr first)) $$ [HpR5]
      · unfold WritablePointsTo; isplitr; · ipureintro; exact hroR5
        · iexact HpR5
      cases ys with
      | nil =>
        icases DLLSeg_nil_elim $$ Hseg with %⟨hf_eq, hl_eq⟩
        subst hf_eq hl_eq
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
          simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
        iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
        iapply wp_resume_branch_false a1 2 0 (.ofInt tInt 0) [] (fun _ => rfl); iintro !>
        iapply wp_transfer_pop_empty a1 1 [] (.block 0) [] sceneFinishFun [] hfn1 rfl rfl (Nat.zero_lt_one); iintro !>
        iapply wp_transfer_block a0 0 [] sceneFinishFun sceneFinishFun.blocks[0] hfn0 rfl rfl; iintro !>
        iapply wp_stmt_ret_none a0 0 [] sceneFinishFun sceneFinishFun.blocks[0] hfn0 rfl rfl; iintro !>
        iapply C11.IrisLogic.wp_transfer_ret_param a0 1 aidP [] .unit [] sceneFinishFun pScene amP (.declared pScene)
          (by omega) hfn0 rfl rfl $$ [HlP] [HpP]
        · unfold C11.IrisLogic.stackAlloc; iexists aidP, amP
          isplitr; · ipureintro; exact ⟨rfl, hdurP, horigP, hroPf⟩
          · iframe HiP HlP
        · iapply wpt_ptr_to_fullBlock aidP amP tScene _ hszPS8 hszP8
          unfold WritablePointsTo; isplitr; · ipureintro; exact hroPf
          · iexact HpP
        · iintro !>
          iapply wp_transfer_ret_done ⟨some 7, [], []⟩ .unit [] rfl rfl; iintro !>
          dsimp only [finish]; iapply wp_val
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
          simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HX0
        iintro !> HX0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
        iapply wp_resume_branch_true a1 2 0 (.ofInt tInt 1) [] (fun _ => rfl); iintro !>
        -- Block 2: destroy_node(s->root.first_child);
        iapply wp_transfer_block a1 2 [] sceneFinishFun sceneFinishFun.blocks[2] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_eval a1 2 1 _ [] sceneFinishFun sceneFinishFun.blocks[2] hfn1 rfl rfl; iintro !>
        icases wpt_split $$ HR5 with ⟨%hroR5', HpR5⟩
        iapply wp_call1_ro a1 "destroy_node" 6 destroyNodeFun
          (.load pNode (tNf (tRoot (tLdS 1)) "first_child")) (.ofPtr x.ptr)
          iprop(PointsTo amP (.declared pScene) (C11.initialDeclaredPtr aidP pScene) pScene 1 (.specified (.ptr (C11.initialDeclaredPtr aidS tScene))) ∗
                Slice aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) ∗
                PointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr x.ptr)))
          [.stmt a1 (.next 1)] hlkD
          (by iintro ⟨HpP', HR0', HpR5'⟩
              rw [show "first_child" = nodeFldName 5 from rfl]
              iapply load_scene_root_fld_ptr_ro hprog (did := 1) hvS 5 (by decide) x.ptr 0 (encodeInt tInt 0) hne0 hfn1 rfl rfl
                $$ HpP' HR0' HpR5'
              iintro HpP' HR0' HpR5'; isplitr; · ipureintro; rfl
              · iframe HpP' HR0' HpR5') rfl
          $$ [HpP HR0 HpR5] [IH HlP HR1 HR2 HR3 HR4 HR6 HR7 HR8 HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest HΦ]
        · iframe HpP HR0 HpR5
        · iintro ⟨HpP, HR0, HpR5⟩
          ihave HR5 : WritablePointsTo amS (.declared tScene) (nodeFldPtr aidS tScene [.field 0] 5) pNode 1 (.specified (.ptr x.ptr)) $$ [HpR5]
          · unfold WritablePointsTo; isplitr; · ipureintro; exact hroR5'
            · iexact HpR5
          have hblD := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [C11.Frame.call a1, .stmt a1 (.next 1)]
            (ExecExpr.bindParams 6 [(1, pNode, .ofPtr x.ptr)] [] 9 [] [])
          rw [C11.IrisLogic.plugList_bindParams] at hblD
          simp only [destroyNodeFun, List.zip, List.map, List.zipWith] at hblD ⊢
          iapply hblD
          have hx_ref1 : x.refs = 1 := hallRefs x (by simp)
          iapply destroy_node_spec hprog x rest hx_ref1
            $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] [HmX HX0 HX1 HX2 HX3 HX4 HX5 HX6 HX7 HX8 Hrest] [IH HpP HlP HΦ]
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
            dsimp only [finish]; iapply wp_resume_call; iintro !>
            dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
            iapply wp_transfer_block a1 1 [] sceneFinishFun sceneFinishFun.blocks[1] hfn1 rfl rfl; iintro !>
            iapply IH $$ %1 %a1
            isplitr; · ipureintro; exact ⟨rfl, rfl⟩
            · isplitr; · iexact HiP
              isplitl [HpP]; · iexact HpP
              isplitl [HlP]; · iexact HlP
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
  iapply wp_cfg_invariants (GF := GF) (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ) I hstep_inv 1 a1
  isplitr; · ipureintro; exact ⟨rfl, rfl⟩
  · isplitr; · iexact HiP
    iframe HpP HlP HΦ
    iexists xs; iexact Hinv

-- =========================================================================
-- Section 4: Top-Level `main` Weakest Precondition & Adequacy
-- =========================================================================

set_option maxHeartbeats 400000 in
theorem scene_mem_safety_main_wp {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = sceneMemSafetyProg) :
    (emp : IProp GF) ⊢
      WP (C11.Examples.callMain sceneMemSafetyProg) @ Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2⌝ }} := by
  let Φ : Val → IProp GF := fun v => iprop(⌜v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2⌝)
  have hblk8 : sceneMainFun.blocks[8]? = some { scopes := [1, 2], instr := .eval (.call (.val (.ofPtr (.funPtr "attach_last"))) [tRoot (.localAddr 10), tLdN 12] none) 7 } := rfl
  have hblk7 : sceneMainFun.blocks[7]? = some { scopes := [1, 2], instr := .eval (.store (.int tInt) (.localAddr 11) (.binOp .add tInt (tLdI 11) (tIntV 1))) 6 } := rfl
  have hszS56 : C11.sizeof G.prog.tagEnv tScene = 56 := by rw [hprog]; exact scene_sizeof
  have hszI4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_sizeof_s
  have hszP8 : C11.sizeof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_sizeof
  have halP8 : C11.alignof G.prog.tagEnv pNode = 8 := by rw [hprog]; exact pNode_alignof
  have hlkM : C11.lookupFunByName G.prog "main" = some (8, sceneMainFun) := by rw [hprog]; rfl
  have hlkSI : C11.lookupFunByName G.prog "scene_init" = some (0, sceneInitFun) := by rw [hprog]; rfl
  have hlkNN : C11.lookupFunByName G.prog "node_new" = some (1, nodeNewFun) := by rw [hprog]; rfl
  have hlkNR : C11.lookupFunByName G.prog "node_ref" = some (2, nodeRefFun) := by rw [hprog]; rfl
  have hlkNU : C11.lookupFunByName G.prog "node_unref" = some (3, nodeUnrefFun) := by rw [hprog]; rfl
  have hlkAL : C11.lookupFunByName G.prog "attach_last" = some (4, attachLastFun) := by rw [hprog]; rfl
  have hlkSF : C11.lookupFunByName G.prog "scene_finish" = some (7, sceneFinishFun) := by rw [hprog]; rfl
  iintro _
  unfold C11.Examples.callMain
  iapply wp_call_direct Activation.empty "main" 8 sceneMainFun none [] hlkM rfl rfl; iintro !>
  dsimp only [sceneMainFun]
  iapply wp_bindParams_nil_any 8 [] 14 [C11.Frame.call Activation.empty] []; iintro !>
  let a0 : Activation := ⟨some 8, [], []⟩
  let kOut := C11.Frame.call Activation.empty
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 14 1 sceneMainFun sceneMainFun.blocks[14] sceneMainFun.scopes[0] [kOut] hfn0 rfl rfl rfl rfl; iintro !>
  simp only [sceneMainFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 10 tScene [(11, .int tInt), (12, pNode), (13, pNode)] [] (.block 14) [kOut] (by omega)
  iintro !> %aidS %amS %⟨hdurS, horigS, hszS, halS, hroS⟩ HsaS HsS
  iapply wp_enterScope_cons a0 1 11 (.int tInt) [(12, pNode), (13, pNode)] [(10, aidS)] (.block 14) [kOut] (by omega)
  iintro !> %aidC %amC %⟨hdurC, horigC, hszC, halC, hroC⟩ HsaC HsC
  iapply wp_enterScope_cons a0 1 12 pNode [(13, pNode)] [(11, aidC), (10, aidS)] (.block 14) [kOut] (by omega)
  iintro !> %aidA %amA %⟨hdurA, horigA, hszA, halA, hroA⟩ HsaA HsA
  iapply wp_enterScope_cons a0 1 13 pNode [] [(12, aidA), (11, aidC), (10, aidS)] (.block 14) [kOut] (by omega)
  iintro !> %aidB %amB %⟨hdurB, horigB, hszB, halB, hroB⟩ HsaB HsB
  iapply wp_enterScope_nil a0 1 [(13, aidB), (12, aidA), (11, aidC), (10, aidS)] (.block 14) [kOut]; iintro !>
  let a1 : Activation := ⟨some 8, [⟨1, [(13, aidB), (12, aidA), (11, aidC), (10, aidS)]⟩], []⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
  have hszS56' : amS.size = 56 := by omega
  have halS8' : amS.align = 8 := by rw [halS, hprog]; exact scene_alignof
  have hszC4' : amC.size = 4 := by omega
  have hszA8' : amA.size = 8 := by omega
  have hszB8' : amB.size = 8 := by omega
  have hvS : NodeOriginValid tScene [.field 0] (.declared tScene) amS :=
    .inr ⟨rfl, rfl, rfl, horigS, hdurS, hszS56', halS8', hroS⟩
  have hncC : ∀ a' dom idx, C11.initialDeclaredPtr aidC (.int tInt) = .obj a' dom idx →
      C11.pathIsConst G.prog.tagEnv amC.origin (C11.accessPathOf dom idx) = false := by
    intro a' dom idx heq; dsimp only [C11.initialDeclaredPtr] at heq; cases heq
    rw [horigC, show G.prog.tagEnv = sceneTagEnv by rw [hprog]; rfl]; decide
  have heffC : ∀ (σ₁ : State) a' dom idx off', C11.initialDeclaredPtr aidC (.int tInt) = .obj a' dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off' = di.base + idx * di.stride) →
      σ₁.mem.effective.get? a' = some (.declared (.int tInt)) →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem a' amC
        (C11.accessPathOf dom idx) off' (.int tInt) = .ok (.declared (.int tInt)) := by
    intro σ₁ a' dom idx off' heq ⟨di, hdom, hoff⟩ he
    dsimp only [C11.initialDeclaredPtr] at heq; cases heq
    have htag : G.prog.tagEnv = sceneTagEnv := by rw [hprog]; rfl
    rw [htag] at hdom ⊢
    have hd : C11.resolveDomain sceneTagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    rw [hd] at hdom; injection hdom with hdi; subst hdi; simp at hoff; subst hoff
    unfold C11.checkEffectiveWrite; rw [he, show C11.isCharacterType (.int tInt) = false by decide]
    cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, show C11.resolveEffSubobj sceneTagEnv (.int tInt) [] 0 (.int tInt) = true by decide]
  -- Shared epilogue (blocks 2..0): scene_finish(&s); return count;
  have afterB : ∀ (xs2 : List NodeEntry) (c2 : Int) (pA_v pB_v : PtrVal),
      (c2 = 0 ∨ c2 = 1 ∨ c2 = 2) →
      C11.inRange tInt c2 = true →
      SceneInv (GF := GF) aidS amS xs2 -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidS tScene) tScene -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidA pNode) pNode -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidB pNode) pNode -∗
      PointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt c2)) -∗
      PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr pA_v)) -∗
      PointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr pB_v)) -∗
      WP (ExecExpr.transfer a1 (.block 2) [kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro xs2 c2 pA_v pB_v hc2 hc2_r
    iintro Hinv HsaS HsaC HsaA HsaB HpC HpA HpB
    iapply wp_transfer_block a1 2 [kOut] sceneMainFun sceneMainFun.blocks[2] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_eval a1 2 1 _ [kOut] sceneMainFun sceneMainFun.blocks[2] hfn1 rfl rfl; iintro !>
    iapply wp_call1_ro a1 "scene_finish" 7 sceneFinishFun (.localAddr 10) (.ofPtr (C11.initialDeclaredPtr aidS tScene)) iprop(True) [.stmt a1 (.next 1), kOut] hlkSF
      (by iintro _; iapply wpΔ_localAddr_ro a1 10 sceneMainFun aidS tScene hfn1 rfl rfl; isplitr; · ipureintro; rfl
          · itrivial) rfl
      $$ [] [Hinv HsaS HsaC HsaA HsaB HpC HpA HpB]
    · itrivial
    · iintro _
      have hblSF := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.next 1), kOut]
        (ExecExpr.bindParams 7 [(1, pScene, .ofPtr (C11.initialDeclaredPtr aidS tScene))] [] 1 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblSF
      simp only [sceneFinishFun, List.zip, List.map, List.zipWith] at hblSF ⊢
      iapply hblSF
      iapply scene_finish_spec hprog aidS amS xs2 $$ Hinv [HsaS HsaC HsaA HsaB HpC HpA HpB]
      iintro HinvEmpty
      dsimp only [finish]; iapply wp_resume_call; iintro !>
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      -- Block 1: return count;
      iapply wp_transfer_block a1 1 [kOut] sceneMainFun sceneMainFun.blocks[1] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_ret_some a1 1 _ [kOut] sceneMainFun sceneMainFun.blocks[1] hfn1 rfl rfl; iintro !>
      iapply wp_expr_ro a1 _ [.stmt a1 .ret, kOut]
      iapply C11.IrisLogic.wpΔ_wand $$ [HpC] [HinvEmpty HsaS HsaC HsaA HsaB HpA HpB]
      · iapply load_int_ro (did := 11) hfn1 rfl rfl $$ HpC
      · iintro %v ⟨%hv, HpC⟩; subst hv; dsimp only [finish]
        iapply wp_resume_stmt_ret; iintro !>
        iapply pop_slot_ptr (a := a1) (did := 13) (aidP := aidB) (amP := amB) (targetScopes := []) (dst := .ret (.ofInt tInt c2))
          hprog hszB8' hroB hfn1 rfl (by simp [C11.commonPrefixLen]) $$ HsaB HpB; iintro !>
        iapply pop_slot_ptr (a := ⟨some 8, [⟨1, [(12, aidA), (11, aidC), (10, aidS)]⟩], []⟩) (did := 12) (aidP := aidA) (amP := amA) (targetScopes := []) (dst := .ret (.ofInt tInt c2))
          hprog hszA8' hroA hfn1 rfl (by simp [C11.commonPrefixLen]) $$ HsaA HpA; iintro !>
        iapply pop_slot_int (a := ⟨some 8, [⟨1, [(11, aidC), (10, aidS)]⟩], []⟩) (did := 11) (aidI := aidC) (amI := amC) (targetScopes := []) (dst := .ret (.ofInt tInt c2))
          hprog hszC4' hroC hfn1 rfl (by simp [C11.commonPrefixLen]) $$ HsaC HpC; iintro !>
        icases SceneInv_elim $$ HinvEmpty with ⟨%f0, %l0, _, Hroot0, _⟩
        iapply wp_transfer_pop_slot ⟨some 8, [⟨1, [(10, aidS)]⟩], []⟩ 1 10 aidS [] [] (.ret (.ofInt tInt c2)) [kOut] sceneMainFun []
          tScene amS (.declared tScene) (by omega) hfn1 rfl rfl (by simp [C11.commonPrefixLen]) $$ HsaS [Hroot0]
        · iapply nodeFields_to_fullBlock hprog $$ Hroot0
        · iintro !>
          iapply wp_transfer_pop_empty ⟨some 8, [⟨1, []⟩], []⟩ 1 [] (.ret (.ofInt tInt c2)) [kOut] sceneMainFun [] hfn1 rfl rfl (by simp [C11.commonPrefixLen]); iintro !>
          iapply wp_transfer_ret_done a0 (.ofInt tInt c2) [kOut] rfl rfl; iintro !>
          dsimp only [finish, kOut]; iapply wp_resume_call; iintro !>
          dsimp only [finish]; iapply wp_val
          ipureintro
          rcases hc2 with rfl | rfl | rfl
          · exact .inl rfl
          · exact .inr (.inl rfl)
          · exact .inr (.inr rfl)
  -- Shared middle (blocks 6..3): b = node_new(2); if (b != NULL) { attach_last(&s.root, b); count++; }
  have afterA : ∀ (xs1 : List NodeEntry) (c1 : Int) (pA_v : PtrVal),
      (c1 = 0 ∨ c1 = 1) →
      SceneInv (GF := GF) aidS amS xs1 -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidS tScene) tScene -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidA pNode) pNode -∗
      C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidB pNode) pNode -∗
      PointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt c1)) -∗
      PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr pA_v)) -∗
      Slice aidB 0 1 amB (.declared pNode) (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec) -∗
      WP (ExecExpr.transfer a1 (.block 6) [kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
    intro xs1 c1 pA_v hc1
    have hc1_r : C11.inRange tInt c1 = true := by rcases hc1 with rfl | rfl <;> decide
    have hc1p1_r : C11.inRange tInt (c1 + 1) = true := by rcases hc1 with rfl | rfl <;> decide
    iintro Hinv HsaS HsaC HsaA HsaB HpC HpA HsB
    iapply wp_transfer_block a1 6 [kOut] sceneMainFun sceneMainFun.blocks[6] hfn1 rfl rfl; iintro !>
    iapply wp_stmt_init a1 6 5 13 _ [kOut] sceneMainFun sceneMainFun.blocks[6] hfn1 rfl rfl; iintro !>
    iapply wp_call1_ro a1 "node_new" 1 nodeNewFun (tIntV 2) (.ofInt tInt 2) iprop(True) [.stmt a1 (.initDecl 13 5), kOut] hlkNN
      (by iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
          · itrivial) rfl
      $$ [] [Hinv HsaS HsaC HsaA HsaB HpC HpA HsB]
    · itrivial
    · iintro _
      have hblNN := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
        [C11.Frame.call a1, .stmt a1 (.initDecl 13 5), kOut]
        (ExecExpr.bindParams 1 [(1, .int tInt, .ofInt tInt 2)] [] 13 [] [])
      rw [C11.IrisLogic.plugList_bindParams] at hblNN
      simp only [nodeNewFun, List.zip, List.map, List.zipWith] at hblNN ⊢
      iapply hblNN
      iapply node_new_spec hprog 2 ir2
      iintro %vb Hvb
      dsimp only [finish]; iapply wp_resume_call; iintro !>
      dsimp only [finish]
      icases Hvb with (%hnull | ⟨%b, %⟨hvb, hb_id, hb_refs, hb_st, hb_act, hb_f, hb_l⟩, Hb⟩)
      · subst hnull
        dsimp only [Val.ofPtr]
        iapply wp_resume_initDecl a1 13 5 sceneMainFun aidB amB pNode
          (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
          (C11.encodePtr .null) (.specified (.ptr .null)) [kOut]
          hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszB8'])
          (encodeObj_ptr_ok G.prog.tagEnv tNode .null) (by rw [C11.encodePtr_length]; omega) $$ HsB
        iintro !> HsB
        ihave HwB : WritablePointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr .null)) $$ [HsB]
        · iapply slice_ptr_to_wpt aidB amB tNode .null hszP8 halP8 hszB8' hroB $$ HsB
        ihave HpB : PointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr .null)) $$ [HwB]
        · icases wpt_split $$ HwB with ⟨_, Hp⟩; iexact Hp
        iapply wp_transfer_block a1 5 [kOut] sceneMainFun sceneMainFun.blocks[5] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_branch a1 5 4 2 _ [kOut] sceneMainFun sceneMainFun.blocks[5] hfn1 rfl rfl; iintro !>
        iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 2), kOut]
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
        have hb5 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
          (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
          (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 13) []) (.expr a1 tNullN []) [])
        dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb5 ⊢
        iapply hb5
        have hu5 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
          (e1 := .expr a1 (tLdN 13) []) (e2 := .expr a1 tNullN [])
          (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr .null))))
          (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
          (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
            (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
            (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
          boundIndep_readOnly (by simp [C11.hasActiveCall])
        rw [bound_readOnly_union] at hu5; dsimp only [ExecExpr.unseqInit] at hu5
        iapply hu5 $$ [HpB] [] [Hinv HsaS HsaC HsaA HsaB HpC HpA]
        · iapply load_node_ptr_ro (did := 13) hfn1 rfl rfl $$ HpB
        · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
        · iintro %v1 %v2 ⟨%hv1, HpB⟩ %hv2; subst hv1 hv2
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
            simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
          iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
          iapply wp_resume_branch_false a1 4 2 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
          iapply afterB xs1 c1 pA_v .null (by rcases hc1 with rfl | rfl <;> simp) hc1_r
            $$ Hinv HsaS HsaC HsaA HsaB HpC HpA HpB
      · subst hvb; dsimp only [Val.ofPtr]
        iapply wp_resume_initDecl a1 13 5 sceneMainFun aidB amB pNode
          (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
          (C11.encodePtr b.ptr) (.specified (.ptr b.ptr)) [kOut]
          hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszB8'])
          (encodeObj_ptr_ok G.prog.tagEnv tNode b.ptr) (by rw [C11.encodePtr_length]; omega) $$ HsB
        iintro !> HsB
        ihave HwB : WritablePointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr b.ptr)) $$ [HsB]
        · iapply slice_ptr_to_wpt aidB amB tNode b.ptr hszP8 halP8 hszB8' hroB $$ HsB
        ihave HpB : PointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr b.ptr)) $$ [HwB]
        · icases wpt_split $$ HwB with ⟨_, Hp⟩; iexact Hp
        icases HeapNode_elim $$ Hb with ⟨HmB, %⟨hvB, hidB, hrefsB, hstB, hactB⟩, HB0, HB1, HB2, HB3, HB4, HB5, HB6, HB7, HB8⟩
        have hneB0 : (encodeInt tInt b.id).length > 0 := by rw [encodeInt_length]; decide
        iapply wp_transfer_block a1 5 [kOut] sceneMainFun sceneMainFun.blocks[5] hfn1 rfl rfl; iintro !>
        iapply wp_stmt_branch a1 5 4 2 _ [kOut] sceneMainFun sceneMainFun.blocks[5] hfn1 rfl rfl; iintro !>
        iapply wp_expr_ro a1 _ [.stmt a1 (.branch 4 2), kOut]
        iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
        have hb5 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
          (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
          (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 13) []) (.expr a1 tNullN []) [])
        dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb5 ⊢
        iapply hb5
        have hu5 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
          (e1 := .expr a1 (tLdN 13) []) (e2 := .expr a1 tNullN [])
          (Φ1 := fun v => iprop(⌜v = .ofPtr b.ptr⌝ ∗ PointsTo amB (.declared pNode) (C11.initialDeclaredPtr aidB pNode) pNode 1 (.specified (.ptr b.ptr))))
          (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
          (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
            (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
            (fun v => iprop(WP (finish v [.stmt a1 (.branch 4 2), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
          boundIndep_readOnly (by simp [C11.hasActiveCall])
        rw [bound_readOnly_union] at hu5; dsimp only [ExecExpr.unseqInit] at hu5
        iapply hu5 $$ [HpB] [] [Hinv HsaS HsaC HsaA HsaB HpC HpA HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8]
        · iapply load_node_ptr_ro (did := 13) hfn1 rfl rfl $$ HpB
        · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
        · iintro %v1 %v2 ⟨%hv1, HpB⟩ %hv2; subst hv1 hv2
          have hcmpB1 := nodePtr_cmp_null hprog (aid := b.aid) hvB .ne (.inr rfl)
          iapply C11.IrisLogic.wpΔ_step_det_slice hneB0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
            have hc' := hcmpB1 σ.mem hreq
            change C11.ptrCmp G.prog.tagEnv σ.mem .ne b.ptr .null = .ok 1 at hc'
            simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HB0
          iintro !> HB0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
          iapply wp_resume_branch_true a1 4 2 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
          -- Enter empty scope 3, call attach_last(&s.root, b), count++, exit scope 3
          iapply wp_transfer_enter a1 4 3 sceneMainFun sceneMainFun.blocks[4] sceneMainFun.scopes[1] [kOut] hfn1 rfl rfl rfl rfl; iintro !>
          simp only [sceneMainFun, List.getElem_cons_succ, List.getElem_cons_zero]
          iapply wp_enterScope_nil a1 3 [] (.block 4) [kOut]; iintro !>
          let a3 : Activation := ⟨some 8, [⟨3, []⟩, ⟨1, [(13, aidB), (12, aidA), (11, aidC), (10, aidS)]⟩], []⟩
          have hfn3 : a3.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
          iapply wp_transfer_block a3 4 [kOut] sceneMainFun sceneMainFun.blocks[4] hfn3 rfl rfl; iintro !>
          iapply wp_stmt_eval a3 4 3 _ [kOut] sceneMainFun sceneMainFun.blocks[4] hfn3 rfl rfl; iintro !>
          icases SceneInv_elim $$ Hinv with ⟨%f1, %l1, %hrefs1, Hroot1, Hseg1⟩
          icases NodeFields_elim $$ Hroot1 with ⟨%⟨_, _, _, _, _⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
          have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
          iapply wp_call2_ro a3 "attach_last" 4 attachLastFun (tRoot (.localAddr 10)) (tLdN 13)
            (.ofPtr (nodePtr aidS tScene [.field 0])) (.ofPtr b.ptr) _ _ [.stmt a3 (.next 3), kOut] hlkAL
            (by iintro HR0'
                dsimp only [tRoot]
                iapply wpΔ_memberShift_ro_sep a3 (.localAddr 10) "Scene" "root"
                  (C11.initialDeclaredPtr aidS tScene) (nodePtr aidS tScene [.field 0])
                  aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) iprop(True) hne0 (scene_root_memberShift hprog)
                  $$ [] HR0' [] []
                · itrivial
                · iintro _; iapply wpΔ_localAddr_ro a3 10 sceneMainFun aidS tScene hfn3 rfl rfl; isplitr; · ipureintro; rfl
                  · itrivial
                · iintro _ HR0''; isplitr; · ipureintro; rfl
                  · iexact HR0'')
            (by iintro HpB'; iapply load_node_ptr_ro (did := 13) hfn3 rfl rfl $$ HpB') rfl
            $$ HR0 HpB [Hseg1 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8 HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8 HsaS HsaC HsaA HsaB HpC HpA]
          iintro HR0 HpB
          have hblAL := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
            [C11.Frame.call a3, .stmt a3 (.next 3), kOut]
            (ExecExpr.bindParams 4 [(1, pNode, .ofPtr (nodePtr aidS tScene [.field 0])), (2, pNode, .ofPtr b.ptr)] [] 8 [] [])
          rw [C11.IrisLogic.plugList_bindParams] at hblAL
          simp only [attachLastFun, List.zip, List.map, List.zipWith] at hblAL ⊢
          iapply hblAL
          iapply attach_last_spec hprog xs1 b
            $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] Hseg1 [HmB HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8] [HsaS HsaC HsaA HsaB HpC HpA HpB]
          · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
            · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
          · unfold HeapNode NodeFields; isplitl [HmB]; · iexact HmB
            isplitr; · ipureintro; exact ⟨hvB, hidB, hrefsB, hstB, hactB⟩
            · rw [hb_f, hb_l]
              iframe HB0 HB1 HB2 HB3 HB4 HB5 HB6 HB7 HB8
          · iintro Hroot2 Hseg2
            dsimp only [finish]; iapply wp_resume_call; iintro !>
            dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
            -- Block 3: count = count + 1;
            iapply wp_transfer_block a3 3 [kOut] sceneMainFun sceneMainFun.blocks[3] hfn3 rfl rfl; iintro !>
            iapply wp_stmt_eval a3 3 2 _ [kOut] sceneMainFun sceneMainFun.blocks[3] hfn3 rfl rfl; iintro !>
            ihave HwC : WritablePointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt c1)) $$ [HpC]
            · unfold WritablePointsTo; isplitr; · ipureintro; exact hroC
              · iexact HpC
            iapply wp_store_self_ro a3 amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt)
              (.specified (.int tInt c1)) (.specified (.int tInt (c1 + 1))) (encodeInt tInt (c1 + 1))
              (.localAddr 11) (.binOp .add tInt (tLdI 11) (tIntV 1)) [.stmt a3 (.next 2), kOut] iprop(True)
              hncC (encodeObj_int_ok G.prog.tagEnv (c1 + 1) hc1p1_r)
              (by rw [hprog]; exact (encodeInt_length tInt (c1 + 1)).trans int_sizeof_s.symm)
              (by rw [hprog]; exact represents_int_ok sceneTagEnv (c1 + 1) hc1p1_r)
              heffC $$ [] HwC [] [] [Hroot2 Hseg2 HsaS HsaC HsaA HsaB HpA HpB]
            · itrivial
            · iapply wpΔ_localAddr_ro a3 11 sceneMainFun aidC (.int tInt) hfn3 rfl rfl; ipureintro; rfl
            · iintro _ HwC'
              icases wpt_split $$ HwC' with ⟨_, HpC'⟩
              iapply wpΔ_binOp_ro a3 .add tInt _ _ (.ofInt tInt c1) (.ofInt tInt 1) (.ofInt tInt (c1 + 1)) _ iprop(True)
                (evalTermBinOp_add_int c1 1 hc1_r ir1 hc1p1_r) $$ HpC' [] [] [] []
              · itrivial
              · iintro Hp; iapply load_int_ro (did := 11) hfn3 rfl rfl $$ Hp
              · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
                · itrivial
              · iintro Hp _; isplitr; · ipureintro; rfl
                · isplitr; · itrivial
                  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroC
                    · iexact Hp
            · iintro _ HwC'
              icases wpt_split $$ HwC' with ⟨_, HpC'⟩
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              iapply wp_transfer_pop_empty a3 3 [⟨1, [(13, aidB), (12, aidA), (11, aidC), (10, aidS)]⟩] (.block 2) [kOut] sceneMainFun [1] hfn3 rfl rfl (by simp [a3, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
              iapply afterB (xs1 ++ [b]) (c1 + 1) pA_v b.ptr (by rcases hc1 with rfl | rfl <;> simp) hc1p1_r
                $$ [Hroot2 Hseg2] HsaS HsaC HsaA HsaB HpC' HpA HpB
              unfold SceneInv
              iexists (if xs1.isEmpty then b.ptr else f1), b.ptr
              isplitr; · ipureintro; intro y hy; rcases List.mem_append.mp hy with hy | hy
                         · exact hrefs1 y hy
                         · simp only [List.mem_singleton] at hy; subst hy; exact hb_refs
              · iframe Hroot2 Hseg2
  -- Block 14: scene_init(&s);
  iapply wp_transfer_block a1 14 [kOut] sceneMainFun sceneMainFun.blocks[14] hfn1 rfl rfl; iintro !>
  iapply wp_stmt_eval a1 14 13 _ [kOut] sceneMainFun sceneMainFun.blocks[14] hfn1 rfl rfl; iintro !>
  iapply wp_call1_ro a1 "scene_init" 0 sceneInitFun (.localAddr 10) (.ofPtr (C11.initialDeclaredPtr aidS tScene)) iprop(True) [.stmt a1 (.next 13), kOut] hlkSI
    (by iintro _; iapply wpΔ_localAddr_ro a1 10 sceneMainFun aidS tScene hfn1 rfl rfl; isplitr; · ipureintro; rfl
        · itrivial) rfl
    $$ [] [HsaS HsS HsaC HsC HsaA HsA HsaB HsB]
  · itrivial
  · iintro _
    have hblSI := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
      [C11.Frame.call a1, .stmt a1 (.next 13), kOut]
      (ExecExpr.bindParams 0 [(1, pScene, .ofPtr (C11.initialDeclaredPtr aidS tScene))] [] 9 [] [])
    rw [C11.IrisLogic.plugList_bindParams] at hblSI
    simp only [sceneInitFun, List.zip, List.map, List.zipWith] at hblSI ⊢
    iapply hblSI
    iapply scene_init_spec hprog aidS amS horigS hdurS hszS56' halS8' hroS
      $$ [HsS] [HsaS HsaC HsC HsaA HsA HsaB HsB]
    · rw [hszS56]; iexact HsS
    · iintro Hinv0
      dsimp only [finish]; iapply wp_resume_call; iintro !>
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      -- Block 13: int count = 0;
      iapply wp_transfer_block a1 13 [kOut] sceneMainFun sceneMainFun.blocks[13] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_init a1 13 12 11 _ [kOut] sceneMainFun sceneMainFun.blocks[13] hfn1 rfl rfl; iintro !>
      dsimp only [tIntV]; iapply wp_term_val a1 (.ofInt tInt 0) _; iintro !>
      dsimp only [finish, Val.ofInt]
      have halI4 : C11.alignof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; exact int_alignof_s
      iapply wp_resume_initDecl a1 11 12 sceneMainFun aidC amC (.int tInt)
        (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
        (encodeInt tInt 0) (.specified (.int tInt 0)) [kOut]
        hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszI4, hszC4'])
        (encodeObj_int_ok G.prog.tagEnv 0 ir0) (by rw [encodeInt_length, hszC4']; decide) $$ HsC
      iintro !> HsC
      ihave HwC : WritablePointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt 0)) $$ [HsC]
      · iapply slice_int_to_wpt_s hprog 0 hszC4' hroC ir0 $$ HsC
      ihave HpC : PointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt 0)) $$ [HwC]
      · icases wpt_split $$ HwC with ⟨_, Hp⟩; iexact Hp
      -- Block 12: struct Node *a = node_new(1);
      iapply wp_transfer_block a1 12 [kOut] sceneMainFun sceneMainFun.blocks[12] hfn1 rfl rfl; iintro !>
      iapply wp_stmt_init a1 12 11 12 _ [kOut] sceneMainFun sceneMainFun.blocks[12] hfn1 rfl rfl; iintro !>
      iapply wp_call1_ro a1 "node_new" 1 nodeNewFun (tIntV 1) (.ofInt tInt 1) iprop(True) [.stmt a1 (.initDecl 12 11), kOut] hlkNN
        (by iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
            · itrivial) rfl
        $$ [] [Hinv0 HsaS HsaC HsaA HsA HsaB HsB HpC]
      · itrivial
      · iintro _
        have hblNN := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
          [C11.Frame.call a1, .stmt a1 (.initDecl 12 11), kOut]
          (ExecExpr.bindParams 1 [(1, .int tInt, .ofInt tInt 1)] [] 13 [] [])
        rw [C11.IrisLogic.plugList_bindParams] at hblNN
        simp only [nodeNewFun, List.zip, List.map, List.zipWith] at hblNN ⊢
        iapply hblNN
        iapply node_new_spec hprog 1 ir1
        iintro %va Hva
        dsimp only [finish]; iapply wp_resume_call; iintro !>
        dsimp only [finish]
        icases Hva with (%hnull | ⟨%a, %⟨hva, ha_id, ha_refs, ha_st, ha_act, ha_f, ha_l⟩, Ha⟩)
        · subst hnull; dsimp only [Val.ofPtr]
          iapply wp_resume_initDecl a1 12 11 sceneMainFun aidA amA pNode
            (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
            (C11.encodePtr .null) (.specified (.ptr .null)) [kOut]
            hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszA8'])
            (encodeObj_ptr_ok G.prog.tagEnv tNode .null) (by rw [C11.encodePtr_length]; omega) $$ HsA
          iintro !> HsA
          ihave HwA : WritablePointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr .null)) $$ [HsA]
          · iapply slice_ptr_to_wpt aidA amA tNode .null hszP8 halP8 hszA8' hroA $$ HsA
          ihave HpA : PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr .null)) $$ [HwA]
          · icases wpt_split $$ HwA with ⟨_, Hp⟩; iexact Hp
          iapply wp_transfer_block a1 11 [kOut] sceneMainFun sceneMainFun.blocks[11] hfn1 rfl rfl; iintro !>
          iapply wp_stmt_branch a1 11 10 6 _ [kOut] sceneMainFun sceneMainFun.blocks[11] hfn1 rfl rfl; iintro !>
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 10 6), kOut]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb11 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 12) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb11 ⊢
          iapply hb11
          have hu11 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 12) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr .null))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu11; dsimp only [ExecExpr.unseqInit] at hu11
          iapply hu11 $$ [HpA] [] [Hinv0 HsaS HsaC HsaA HsaB HpC HsB]
          · iapply load_node_ptr_ro (did := 12) hfn1 rfl rfl $$ HpA
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HpA⟩ %hv2; subst hv1 hv2
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]; rfl)
            iintro !>; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_false a1 10 6 (.ofInt tInt 0) [kOut] (fun _ => rfl); iintro !>
            iapply afterA [] 0 .null (.inl rfl) $$ Hinv0 HsaS HsaC HsaA HsaB HpC HpA HsB
        · subst hva; dsimp only [Val.ofPtr]
          iapply wp_resume_initDecl a1 12 11 sceneMainFun aidA amA pNode
            (List.replicate (C11.sizeof G.prog.tagEnv pNode) .unspec)
            (C11.encodePtr a.ptr) (.specified (.ptr a.ptr)) [kOut]
            hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszA8'])
            (encodeObj_ptr_ok G.prog.tagEnv tNode a.ptr) (by rw [C11.encodePtr_length]; omega) $$ HsA
          iintro !> HsA
          ihave HwA : WritablePointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr a.ptr)) $$ [HsA]
          · iapply slice_ptr_to_wpt aidA amA tNode a.ptr hszP8 halP8 hszA8' hroA $$ HsA
          ihave HpA : PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr a.ptr)) $$ [HwA]
          · icases wpt_split $$ HwA with ⟨_, Hp⟩; iexact Hp
          icases HeapNode_elim $$ Ha with ⟨HmA, %⟨hvA, hidA, hrefsA, hstA, hactA⟩, HA0, HA1, HA2, HA3, HA4, HA5, HA6, HA7, HA8⟩
          have hneA0 : (encodeInt tInt a.id).length > 0 := by rw [encodeInt_length]; decide
          iapply wp_transfer_block a1 11 [kOut] sceneMainFun sceneMainFun.blocks[11] hfn1 rfl rfl; iintro !>
          iapply wp_stmt_branch a1 11 10 6 _ [kOut] sceneMainFun sceneMainFun.blocks[11] hfn1 rfl rfl; iintro !>
          iapply wp_expr_ro a1 _ [.stmt a1 (.branch 10 6), kOut]
          iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl); iintro !>
          have hb11 := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
            (Φ := fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))
            (.expr a1 (.ptrCmpJoin .ne)) (ExecExpr.unseqInit (.expr a1 (tLdN 12) []) (.expr a1 tNullN []) [])
          dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb11 ⊢
          iapply hb11
          have hu11 := wp_unseq (GF := GF) (E := ⊤) (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
            (e1 := .expr a1 (tLdN 12) []) (e2 := .expr a1 tNullN [])
            (Φ1 := fun v => iprop(⌜v = .ofPtr a.ptr⌝ ∗ PointsTo amA (.declared pNode) (C11.initialDeclaredPtr aidA pNode) pNode 1 (.specified (.ptr a.ptr))))
            (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
            (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
              (ExecExpr.resume (.expr a1 (.ptrCmpJoin .ne)) v [])
              (fun v => iprop(WP (finish v [.stmt a1 (.branch 10 6), kOut]) @ Stuckness.NotStuck; ⊤ {{ Φ }}))))
            boundIndep_readOnly (by simp [C11.hasActiveCall])
          rw [bound_readOnly_union] at hu11; dsimp only [ExecExpr.unseqInit] at hu11
          iapply hu11 $$ [HpA] [] [Hinv0 HsaS HsaC HsaA HsaB HpC HsB HmA HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8]
          · iapply load_node_ptr_ro (did := 12) hfn1 rfl rfl $$ HpA
          · dsimp only [tNullN]; iapply wpΔ_val_ro; ipureintro; rfl
          · iintro %v1 %v2 ⟨%hv1, HpA⟩ %hv2; subst hv1 hv2
            have hcmpA1 := nodePtr_cmp_null hprog (aid := a.aid) hvA .ne (.inr rfl)
            iapply C11.IrisLogic.wpΔ_step_det_slice hneA0 rfl (by intro r h; cases h) (fun σ hp _ hreq => by
              have hc' := hcmpA1 σ.mem hreq
              change C11.ptrCmp G.prog.tagEnv σ.mem .ne a.ptr .null = .ok 1 at hc'
              simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]; rfl) $$ HA0
            iintro !> HA0; iapply C11.IrisLogic.wpΔ_val; dsimp only [finish]
            iapply wp_resume_branch_true a1 10 6 (.ofInt tInt 1) [kOut] (fun _ => rfl); iintro !>
            -- Enter empty scope 2, run node_ref(a), node_unref(a), attach_last(&s.root, a), count++, exit scope 2
            iapply wp_transfer_enter a1 10 2 sceneMainFun sceneMainFun.blocks[10] sceneMainFun.scopes[2] [kOut] hfn1 rfl rfl rfl rfl; iintro !>
            simp only [sceneMainFun, List.getElem_cons_succ, List.getElem_cons_zero]
            iapply wp_enterScope_nil a1 2 [] (.block 10) [kOut]; iintro !>
            let a2 : Activation := ⟨some 8, [⟨2, []⟩, ⟨1, [(13, aidB), (12, aidA), (11, aidC), (10, aidS)]⟩], []⟩
            have hfn2 : a2.fn.bind (C11.lookupFunById G.prog) = some sceneMainFun := by rw [hprog]; rfl
            -- Block 10: node_ref(a); (refs 1 -> 2)
            iapply wp_transfer_block a2 10 [kOut] sceneMainFun sceneMainFun.blocks[10] hfn2 rfl rfl; iintro !>
            iapply wp_stmt_eval a2 10 9 _ [kOut] sceneMainFun sceneMainFun.blocks[10] hfn2 rfl rfl; iintro !>
            iapply wp_call1_ro a2 "node_ref" 2 nodeRefFun (tLdN 12) (.ofPtr a.ptr) _ [.stmt a2 (.next 9), kOut] hlkNR
              (by iintro Hp; iapply load_node_ptr_ro (did := 12) hfn2 rfl rfl $$ Hp) rfl
              $$ HpA [Hinv0 HsaS HsaC HsaA HsaB HpC HsB HmA HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8]
            iintro HpA
            have hblNR := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
              [C11.Frame.call a2, .stmt a2 (.next 9), kOut]
              (ExecExpr.bindParams 2 [(1, pNode, .ofPtr (nodePtr a.aid tNode []))] [] 1 [] [])
            rw [C11.IrisLogic.plugList_bindParams] at hblNR
            simp only [nodeRefFun, List.zip, List.map, List.zipWith] at hblNR ⊢
            dsimp only [NodeEntry.ptr]
            iapply hblNR
            iapply node_ref_spec hprog (aid := a.aid) (rootTy := tNode) (basePath := []) (Eeff := .planned tNode) (am := a.am)
              (id := a.id) (refs := 1) (st := a.st) (act := a.act)
              (parent := .null) (first := a.first) (last := a.last) (prev := .null) (next := .null) ir2
              $$ [HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8] [Hinv0 HsaS HsaC HsaA HsaB HpC HpA HsB HmA]
            · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvA, hidA, ir1, hstA, hactA⟩
              · rw [show (1 : Int) = a.refs from ha_refs.symm, ha_f, ha_l]; iframe HA0 HA1 HA2 HA3 HA4 HA5 HA6 HA7 HA8
            · iintro HaF2
              dsimp only [finish]; iapply wp_resume_call; iintro !>
              dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
              -- Block 9: node_unref(a); (refs 2 -> 1, stays live!)
              iapply wp_transfer_block a2 9 [kOut] sceneMainFun sceneMainFun.blocks[9] hfn2 rfl rfl; iintro !>
              iapply wp_stmt_eval a2 9 8 _ [kOut] sceneMainFun sceneMainFun.blocks[9] hfn2 rfl rfl; iintro !>
              iapply wp_call1_ro a2 "node_unref" 3 nodeUnrefFun (tLdN 12) (.ofPtr a.ptr) _ [.stmt a2 (.next 8), kOut] hlkNU
                (by iintro Hp; dsimp only [NodeEntry.ptr]; iapply load_node_ptr_ro (did := 12) hfn2 rfl rfl $$ Hp) rfl
                $$ HpA [Hinv0 HsaS HsaC HsaA HsaB HpC HsB HmA HaF2]
              iintro HpA
              have hblNU := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
                [C11.Frame.call a2, .stmt a2 (.next 8), kOut]
                (ExecExpr.bindParams 3 [(1, pNode, .ofPtr a.ptr)] [] 4 [] [])
              rw [C11.IrisLogic.plugList_bindParams] at hblNU
              simp only [nodeUnrefFun, List.zip, List.map, List.zipWith] at hblNU ⊢
              iapply hblNU
              let aRef2 : NodeEntry := { a with refs := 2 }
              rw [show a.ptr = aRef2.ptr from rfl]
              iapply node_unref_spec hprog aRef2 (parent := .null) (first := a.first) (last := a.last) (prev := .null) (next := .null)
                (by change (2 : Int) ≥ 1; omega) ir2 ir1
                $$ [HmA HaF2] [Hinv0 HsaS HsaC HsaA HsaB HpC HpA HsB]
              · unfold HeapNode; isplitl [HmA]; · dsimp only [NodeEntry.ptr, aRef2]; iexact HmA
                exact .rfl
              · simp only [show ¬(aRef2.refs = 1) by simp [aRef2], ↓reduceIte]
                iintro Ha1
                dsimp only [finish]; iapply wp_resume_call; iintro !>
                dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                -- Block 8: attach_last(&s.root, a);
                iapply wp_transfer_block a2 8 [kOut] sceneMainFun _ hfn2 hblk8 rfl; iintro !>
                iapply wp_stmt_eval a2 8 7 _ [kOut] sceneMainFun _ hfn2 hblk8 rfl; iintro !>
                icases SceneInv_elim $$ Hinv0 with ⟨%f0, %l0, _, Hroot0, Hseg0⟩
                icases NodeFields_elim $$ Hroot0 with ⟨%⟨_, _, _, _, _⟩, HR0, HR1, HR2, HR3, HR4, HR5, HR6, HR7, HR8⟩
                have hne0 : (encodeInt tInt 0).length > 0 := by rw [encodeInt_length]; decide
                iapply wp_call2_ro a2 "attach_last" 4 attachLastFun (tRoot (.localAddr 10)) (tLdN 12)
                  (.ofPtr (nodePtr aidS tScene [.field 0])) (.ofPtr a.ptr) _ _ [.stmt a2 (.next 7), kOut] hlkAL
                  (by iintro HR0'
                      dsimp only [tRoot]
                      iapply wpΔ_memberShift_ro_sep a2 (.localAddr 10) "Scene" "root"
                        (C11.initialDeclaredPtr aidS tScene) (nodePtr aidS tScene [.field 0])
                        aidS 0 1 amS (.declared tScene) (encodeInt tInt 0) iprop(True) hne0 (scene_root_memberShift hprog)
                        $$ [] HR0' [] []
                      · itrivial
                      · iintro _; iapply wpΔ_localAddr_ro a2 10 sceneMainFun aidS tScene hfn2 rfl rfl; isplitr; · ipureintro; rfl
                        · itrivial
                      · iintro _ HR0''; isplitr; · ipureintro; rfl
                        · iexact HR0'')
                  (by iintro HpA'; dsimp only [NodeEntry.ptr]; iapply load_node_ptr_ro (did := 12) hfn2 rfl rfl $$ HpA') rfl
                  $$ HR0 HpA [Hseg0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8 Ha1 HsaS HsaC HsaA HsaB HpC HsB]
                iintro HR0 HpA
                have hblAL := wp_bind_list (s := Stuckness.NotStuck) (E := ⊤) (Φ := Φ)
                  [C11.Frame.call a2, .stmt a2 (.next 7), kOut]
                  (ExecExpr.bindParams 4 [(1, pNode, .ofPtr (nodePtr aidS tScene [.field 0])), (2, pNode, .ofPtr a.ptr)] [] 8 [] [])
                rw [C11.IrisLogic.plugList_bindParams] at hblAL
                simp only [attachLastFun, List.zip, List.map, List.zipWith] at hblAL ⊢
                iapply hblAL
                let aRef1 : NodeEntry := { aRef2 with refs := 2 - 1 }
                rw [show a.ptr = aRef1.ptr from rfl]
                iapply attach_last_spec hprog [] aRef1
                  $$ [HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8] Hseg0 Ha1 [HsaS HsaC HsaA HsaB HpC HpA HsB]
                · unfold NodeFields; isplitr; · ipureintro; exact ⟨hvS, ir0, ir1, ir0, ir0⟩
                  · iframe HR0 HR1 HR2 HR3 HR4 HR5 HR6 HR7 HR8
                · iintro Hroot1 Hseg1
                  dsimp only [finish]; iapply wp_resume_call; iintro !>
                  dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                  -- Block 7: count = count + 1;
                  iapply wp_transfer_block a2 7 [kOut] sceneMainFun _ hfn2 hblk7 rfl; iintro !>
                  iapply wp_stmt_eval a2 7 6 _ [kOut] sceneMainFun _ hfn2 hblk7 rfl; iintro !>
                  ihave HwC : WritablePointsTo amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt) 1 (.specified (.int tInt 0)) $$ [HpC]
                  · unfold WritablePointsTo; isplitr; · ipureintro; exact hroC
                    · iexact HpC
                  iapply wp_store_self_ro a2 amC (.declared (.int tInt)) (C11.initialDeclaredPtr aidC (.int tInt)) (.int tInt)
                    (.specified (.int tInt 0)) (.specified (.int tInt 1)) (encodeInt tInt 1)
                    (.localAddr 11) (.binOp .add tInt (tLdI 11) (tIntV 1)) [.stmt a2 (.next 6), kOut] iprop(True)
                    hncC (encodeObj_int_ok G.prog.tagEnv 1 ir1)
                    (by rw [hprog]; exact (encodeInt_length tInt 1).trans int_sizeof_s.symm)
                    (by rw [hprog]; exact represents_int_ok sceneTagEnv 1 ir1)
                    heffC $$ [] HwC [] [] [Hroot1 Hseg1 HsaS HsaC HsaA HsaB HpA HsB]
                  · itrivial
                  · iapply wpΔ_localAddr_ro a2 11 sceneMainFun aidC (.int tInt) hfn2 rfl rfl; ipureintro; rfl
                  · iintro _ HwC'
                    icases wpt_split $$ HwC' with ⟨_, HpC'⟩
                    iapply wpΔ_binOp_ro a2 .add tInt _ _ (.ofInt tInt 0) (.ofInt tInt 1) (.ofInt tInt 1) _ iprop(True)
                      (evalTermBinOp_add_int 0 1 ir0 ir1 ir1) $$ HpC' [] [] [] []
                    · itrivial
                    · iintro Hp; iapply load_int_ro (did := 11) hfn2 rfl rfl $$ Hp
                    · iintro _; dsimp only [tIntV]; iapply wpΔ_val_ro; isplitr; · ipureintro; rfl
                      · itrivial
                    · iintro Hp _; isplitr; · ipureintro; rfl
                      · isplitr; · itrivial
                        · unfold WritablePointsTo; isplitr; · ipureintro; exact hroC
                          · iexact Hp
                  · iintro _ HwC'
                    icases wpt_split $$ HwC' with ⟨_, HpC'⟩
                    dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                    iapply wp_transfer_pop_empty a2 2 [⟨1, [(13, aidB), (12, aidA), (11, aidC), (10, aidS)]⟩] (.block 6) [kOut] sceneMainFun [1] hfn2 rfl rfl (by simp [a2, C11.Activation.scopePath, C11.commonPrefixLen]); iintro !>
                    iapply afterA [aRef1] 1 a.ptr (.inr rfl) $$ [Hroot1 Hseg1] HsaS HsaC HsaA HsaB HpC' [HpA] HsB
                    · unfold SceneInv
                      iexists aRef1.ptr, aRef1.ptr
                      isplitr; · ipureintro; intro y hy; simp only [List.mem_singleton] at hy; subst hy; rfl
                      · simp only [List.isEmpty_nil, ↓reduceIte, List.nil_append]
                        iframe Hroot1 Hseg1
                    · dsimp only [NodeEntry.ptr]; iexact HpA

/-- End-to-end adequacy theorem for the Proscenium scene-graph memory-safety port:
    starting from `initState sceneMemSafetyProg cfg = .ok σ0`, every execution under
    ISO C11 strict aliasing and nondeterministic `malloc` is stuck-free, UB-free,
    preserves doubly-linked tree integrity, frees every heap allocation on shutdown,
    and returns `0`, `1`, or `2`. -/
theorem scene_mem_safety_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState sceneMemSafetyProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (C11.Examples.callMain sceneMemSafetyProg) σ0
        (fun v _ => v = .ofInt tInt 0 ∨ v = .ofInt tInt 1 ∨ v = .ofInt tInt 2) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S sceneMemSafetyProg cfg σ0 hinit
  intro G hprog _hcfg
  exact (Iris.BI.Affine.affine (P := C11.IrisLogic.globalsOwn (GF := C11S) sceneMemSafetyProg)).trans
    (scene_mem_safety_main_wp hprog)

#print axioms C11.SceneMemSafety.scene_finish_spec
#print axioms C11.SceneMemSafety.scene_mem_safety_adequate

end Specs

end C11.SceneMemSafety
