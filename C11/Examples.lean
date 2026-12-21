module

public import C11.Iris.Rules
public import C11.Iris.Adequacy
public import C11.Frontend.Lower
public import C11.Tests.Memory

@[expose] public section

/-!
# `c11-iris`: End-to-End C Examples with Formal Iris Proofs & UB Refutations

Each example corresponds directly to the C source file in `examples/<name>.c`
and its schema-2 JSON in `examples/<name>.raw.json`:

1. `abs_diff.c` (`absDiffTU`) — conditional branching and function call (`17`)
2. `swap_ints.c` (`swapIntsTU`) — general separation-logic `swap` contract and caller (`3111`)
3. `heap_pair.c` (`heapPairTU`) — nondeterministic `malloc`, struct member access, `free` (`-1` or `42`)
4. `sum_array.c` (`sumArrayExTU`) — `for`-loop invariant via `wp_cfg_invariants` (`100`)
5. `strict_alias_bug.c` (`strictAliasBugTU`) — `¬ adequate` refutation reaching `.fault .effectiveType`
6. `unseq_race_bug.c` (`unseqRaceBugTU`) — `¬ adequate` refutation reaching `.fault .unsequenced`

All lowering proofs reduce in the kernel by `rfl`, and every theorem uses only
the standard Lean axioms `[propext, Classical.choice, Quot.sound]`.
-/

namespace C11.Examples

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType IntType Qualifiers tInt tLong tUChar BinOp UnOp
  Program FunDef ScopeDef Block Instr Term ExecExpr Val LoadedVal ObjVal
  PtrVal SubobjDomain AllocId AllocMeta Life EffTypeState MemByte AllocMapF
  Config State MemState Activation Frame StmtCont Target FaultReason
  computeStructLayout stepList stepsTagged initState finish encodeInt
  encodeInt_length decodeInt_encodeInt ext_get?_insert_self ext_get?_insert_ne)
open C11.Frontend (RawTU RawTagDef RawField RawFun RawParam RawStmt RawExpr
  lower lower_ok_wf ProgramWF)
open C11.IrisLogic (C11S C11GS C11IrisGS c11_adequacy_C11S PointsTo WritablePointsTo
  Slice allocInfo lifePts effTypePts rawBytes validTypedAccess
  wp_val wp_step_det_pure wp_term_val wp_term_localAddr wp_term_unOp wp_term_binOp
  wp_term_load wp_term_store wp_term_free wp_term_call wp_term_call_args
  wp_resume_binOpJoin wp_resume_convInt wp_resume_ite_true wp_resume_ite_false
  wp_load_int wp_load_ptr wp_store_compat wp_store_unseq_val wp_unseq_none_val
  wp_malloc_nondet wp_free wp_stmt_jump wp_stmt_eval wp_stmt_branch
  wp_stmt_init wp_stmt_ret_none wp_stmt_ret_some wp_resume_stmt_next
  wp_resume_branch_true wp_resume_branch_false wp_resume_initDecl wp_resume_stmt_ret
  wp_enterScope_nil wp_enterScope_cons wp_transfer_block wp_transfer_pop_empty
  wp_transfer_pop_slot wp_transfer_ret_param wp_transfer_ret_done wp_resume_call
  wp_bindParams_cons wp_call_direct wp_call_tuple wp_cfg_invariants)

def qNone : Qualifiers := {}
abbrev pInt : CType := .ptr qNone (.int tInt)
abbrev pPair : CType := .ptr qNone (.struct "Pair")
abbrev arr4 : CType := .array (.int tInt) (some 4)

def callMain (P : Program) : ExecExpr :=
  .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "main")) []

theorem not_adequate_of_nsteps_fault {e0 : ExecExpr} {σ0 σf : State}
    {r : FaultReason} {n : Nat} {φ : Val → State → Prop}
    (hsteps : Language.NSteps n ([e0], σ0) ([] : List Unit) ([ExecExpr.fault r], σf)) :
    ¬ adequate Iris.Stuckness.NotStuck e0 σ0 φ := by
  intro had
  have hns : PrimStep.NotStuck (ExecExpr.fault r, σf) :=
    had.adequate_not_stuck [ExecExpr.fault r] σf (ExecExpr.fault r) rfl
      ((Language.erasedStep_nSteps _ _).2 ⟨n, [], hsteps⟩) (by simp)
  have hstuck : PrimStep.Stuck (ExecExpr.fault r, σf) := C11.fault_stuck r σf
  rcases hns with hv | hred
  · rw [hstuck.1] at hv; cases hv
  · obtain ⟨obs, e', σ', eₜ, hp⟩ := hred
    exact hstuck.2 obs e' σ' eₜ hp

theorem prim_of_mem {e e' : ExecExpr} {σ σ' : State}
    (h : (e', σ') ∈ stepList e σ) :
    Language.Step ([e], σ) ([] : List Unit) ([e'], σ') := by
  have hp : PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) := h
  simpa using Language.Step.of_primStep hp (t₁ := []) (t₂ := [])

-- =========================================================================
-- Example 1: abs_diff.c
-- =========================================================================

def absDiffTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := [], globals := [],
  funs := [
    { id := 0, name := "abs_diff", retTy := .int tInt,
      params := [{ declId := 1, name := "a", ty := .int tInt },
                 { declId := 2, name := "b", ty := .int tInt }],
      body? := some (.block 1 [
        .ifStmt (.binOp .ge tInt (.load (.int tInt) (.varAddr 1)) (.load (.int tInt) (.varAddr 2)))
          (.returnStmt (some (.binOp .sub tInt (.load (.int tInt) (.varAddr 1)) (.load (.int tInt) (.varAddr 2)))))
          (some (.returnStmt (some (.binOp .sub tInt (.load (.int tInt) (.varAddr 2)) (.load (.int tInt) (.varAddr 1))))))
      ]) },
    { id := 1, name := "main", retTy := .int tInt, params := [],
      body? := some (.block 2 [
        .returnStmt (some (.call (.funRef "abs_diff") [.intLit tInt 10, .intLit tInt 27]))
      ]) }
  ]
}

-- =========================================================================
-- Example 2: swap_ints.c
-- =========================================================================

def swapIntsTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := [], globals := [],
  funs := [
    { id := 0, name := "swap", retTy := .void,
      params := [{ declId := 1, name := "a", ty := pInt },
                 { declId := 2, name := "b", ty := pInt }],
      body? := some (.block 1 [
        .decl 3 "tmp" (.int tInt) (some (.load (.int tInt) (.load pInt (.varAddr 1)))),
        .expr (.store (.int tInt) (.load pInt (.varAddr 1)) (.load (.int tInt) (.load pInt (.varAddr 2)))),
        .expr (.store (.int tInt) (.load pInt (.varAddr 2)) (.load (.int tInt) (.varAddr 3)))
      ]) },
    { id := 1, name := "main", retTy := .int tInt, params := [],
      body? := some (.block 2 [
        .decl 10 "x" (.int tInt) (some (.intLit tInt 11)),
        .decl 11 "y" (.int tInt) (some (.intLit tInt 31)),
        .expr (.call (.funRef "swap") [.varAddr 10, .varAddr 11]),
        .returnStmt (some (.binOp .add tInt
          (.binOp .mul tInt (.load (.int tInt) (.varAddr 10)) (.intLit tInt 100))
          (.load (.int tInt) (.varAddr 11))))
      ]) }
  ]
}

-- =========================================================================
-- Example 3: heap_pair.c
-- =========================================================================

def heapPairTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu",
  tags := [{ id := 0, name := "Pair", isUnion := false,
             fields := [{ name := "x", ty := .int tInt }, { name := "y", ty := .int tInt }] }],
  globals := [],
  funs := [{
    id := 0, name := "main", retTy := .int tInt, params := [],
    body? := some (.block 1 [
      .decl 10 "p" pPair (some (.castPtr (.struct "Pair") (.malloc (some (.struct "Pair")) 8 8))),
      .ifStmt (.ptrCmp .eq (.load pPair (.varAddr 10)) (.nullLit (.struct "Pair")))
        (.returnStmt (some (.intLit tInt (-1)))) none,
      .expr (.store (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "x") (.intLit tInt 17)),
      .expr (.store (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "y") (.intLit tInt 25)),
      .decl 11 "sum" (.int tInt) (some (.binOp .add tInt
        (.load (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "x"))
        (.load (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "y")))),
      .expr (.free (.load pPair (.varAddr 10))),
      .returnStmt (some (.load (.int tInt) (.varAddr 11)))
    ])
  }]
}

-- =========================================================================
-- Example 4: sum_array.c
-- =========================================================================

def sumArrayExTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := [], globals := [],
  funs := [
    { id := 0, name := "sum_array", retTy := .int tInt, params := [],
      body? := some (.block 1 [
        .decl 10 "a" arr4 none,
        .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 0)) (.intLit tInt 10)),
        .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 1)) (.intLit tInt 20)),
        .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 2)) (.intLit tInt 30)),
        .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 3)) (.intLit tInt 40)),
        .decl 11 "total" (.int tInt) (some (.intLit tInt 0)),
        .forStmt
          (some (.decl 12 "i" (.int tInt) (some (.intLit tInt 0))))
          (some (.binOp .lt tInt (.load (.int tInt) (.varAddr 12)) (.intLit tInt 4)))
          (some (.store (.int tInt) (.varAddr 12) (.binOp .add tInt (.load (.int tInt) (.varAddr 12)) (.intLit tInt 1))))
          (.block 2 [
            .expr (.store (.int tInt) (.varAddr 11) (.binOp .add tInt
              (.load (.int tInt) (.varAddr 11))
              (.load (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.load (.int tInt) (.varAddr 12))))))
          ]),
        .returnStmt (some (.load (.int tInt) (.varAddr 11)))
      ]) },
    { id := 1, name := "main", retTy := .int tInt, params := [],
      body? := some (.block 3 [
        .returnStmt (some (.call (.funRef "sum_array") []))
      ]) }
  ]
}

-- =========================================================================
-- Example 5: strict_alias_bug.c
-- =========================================================================

def strictAliasBugTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := [], globals := [],
  funs := [{
    id := 0, name := "main", retTy := .int tInt, params := [],
    body? := some (.block 1 [
      .decl 10 "x" (.int tLong) (some (.intLit tLong 42)),
      .decl 11 "p" pInt (some (.castPtr (.int tInt) (.varAddr 10))),
      .returnStmt (some (.load (.int tInt) (.load pInt (.varAddr 11))))
    ])
  }]
}

-- =========================================================================
-- Example 6: unseq_race_bug.c
-- =========================================================================

def unseqRaceBugTU : RawTU := {
  schema := 2, target := "x86_64-linux-gnu", tags := [], globals := [],
  funs := [{
    id := 0, name := "main", retTy := .int tInt, params := [],
    body? := some (.block 1 [
      .decl 10 "x" (.int tInt) (some (.intLit tInt 1)),
      .returnStmt (some (.binOp .add tInt
        (.store (.int tInt) (.varAddr 10) (.intLit tInt 2))
        (.load (.int tInt) (.varAddr 10))))
    ])
  }]
}

-- =========================================================================
-- Lowering Proofs & Concrete Programs
-- =========================================================================

def pairTagEnv : C11.TagEnv :=
  [("Pair", C11.TagDef.structDef [⟨"x", .int tInt, 0, false⟩, ⟨"y", .int tInt, 4, false⟩] none 8 4)]

-- Lowering soundness for all 6 examples
theorem lower_absDiff_ok : (lower absDiffTU).isOk = true := rfl
theorem lower_swapInts_ok : (lower swapIntsTU).isOk = true := rfl
theorem lower_sumArrayEx_ok : (lower sumArrayExTU).isOk = true := rfl
theorem lower_strictAliasBug_ok : (lower strictAliasBugTU).isOk = true := rfl
theorem lower_unseqRaceBug_ok : (lower unseqRaceBugTU).isOk = true := rfl

-- Concrete lowered programs (explicit constructors for instant kernel reduction)
def absDiffFun : FunDef := {
  name := "abs_diff", retTy := .int tInt, params := [(1, .int tInt), (2, .int tInt)], entry := 3,
  scopes := [{ id := 1, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret none },
    { scopes := [1], instr := .ret (some (.binOp .sub tInt (.load (.int tInt) (.localAddr 1)) (.load (.int tInt) (.localAddr 2)))) },
    { scopes := [1], instr := .ret (some (.binOp .sub tInt (.load (.int tInt) (.localAddr 2)) (.load (.int tInt) (.localAddr 1)))) },
    { scopes := [1], instr := .branch (.binOp .ge tInt (.load (.int tInt) (.localAddr 1)) (.load (.int tInt) (.localAddr 2))) 1 2 }
  ]
}
def absDiffMainFun : FunDef := {
  name := "main", retTy := .int tInt, params := [], entry := 1,
  scopes := [{ id := 2, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
    { scopes := [2], instr := .ret (some (.call (.val (.ofPtr (.funPtr "abs_diff")))
        [.val (.ofInt tInt 10), .val (.ofInt tInt 27)] none)) }
  ]
}
def absDiffProg : Program := { tagEnv := [], globals := [], funs := [absDiffFun, absDiffMainFun] }

def swapFun : FunDef := {
  name := "swap", retTy := .void, params := [(1, pInt), (2, pInt)], entry := 3,
  scopes := [{ id := 1, decls := [(3, .int tInt)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret none },
    { scopes := [1], instr := .eval (.store (.int tInt) (.load pInt (.localAddr 2)) (.load (.int tInt) (.localAddr 3))) 0 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.load pInt (.localAddr 1)) (.load (.int tInt) (.load pInt (.localAddr 2)))) 1 },
    { scopes := [1], instr := .init 3 (.load (.int tInt) (.load pInt (.localAddr 1))) 2 }
  ]
}
def swapMainFun : FunDef := {
  name := "main", retTy := .int tInt, params := [], entry := 4,
  scopes := [{ id := 2, decls := [(10, .int tInt), (11, .int tInt)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
    { scopes := [2], instr := .ret (some (.binOp .add tInt
        (.binOp .mul tInt (.load (.int tInt) (.localAddr 10)) (.val (.ofInt tInt 100)))
        (.load (.int tInt) (.localAddr 11)))) },
    { scopes := [2], instr := .eval (.call (.val (.ofPtr (.funPtr "swap"))) [.localAddr 10, .localAddr 11] none) 1 },
    { scopes := [2], instr := .init 11 (.val (.ofInt tInt 31)) 2 },
    { scopes := [2], instr := .init 10 (.val (.ofInt tInt 11)) 3 }
  ]
}
def swapIntsProg : Program := { tagEnv := [], globals := [], funs := [swapFun, swapMainFun] }

def heapPairMainFun : FunDef := {
  name := "main", retTy := .int tInt, params := [], entry := 8,
  scopes := [{ id := 1, decls := [(10, pPair), (11, .int tInt)], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
    { scopes := [1], instr := .ret (some (.load (.int tInt) (.localAddr 11))) },
    { scopes := [1], instr := .eval (.free (.load pPair (.localAddr 10))) 1 },
    { scopes := [1], instr := .init 11 (.binOp .add tInt
        (.load (.int tInt) (.memberShift (.load pPair (.localAddr 10)) "Pair" "x"))
        (.load (.int tInt) (.memberShift (.load pPair (.localAddr 10)) "Pair" "y"))) 2 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.memberShift (.load pPair (.localAddr 10)) "Pair" "y") (.val (.ofInt tInt 25))) 3 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.memberShift (.load pPair (.localAddr 10)) "Pair" "x") (.val (.ofInt tInt 17))) 4 },
    { scopes := [1], instr := .ret (some (.val (.ofInt tInt (-1)))) },
    { scopes := [1], instr := .branch (.ptrCmp .eq (.load pPair (.localAddr 10)) (.val (.ofPtr .null))) 6 5 },
    { scopes := [1], instr := .init 10 (.convPtr (.struct "Pair") (.malloc (some (.struct "Pair")) 8 8)) 7 }
  ]
}
def heapPairProg : Program := { tagEnv := pairTagEnv, globals := [], funs := [heapPairMainFun] }

def sumArrayExFun : FunDef := {
  name := "sum_array", retTy := .int tInt, params := [], entry := 10,
  scopes := [
    { id := 1, decls := [(10, arr4), (11, .int tInt)], constDecls := [] },
    { id := 3, decls := [(12, .int tInt)], constDecls := [] },
    { id := 2, decls := [], constDecls := [] }
  ],
  constParams := [],
  blocks := [
    { scopes := [], instr := .ret none },
    { scopes := [1], instr := .ret (some (.load (.int tInt) (.localAddr 11))) },
    { scopes := [1, 3], instr := .branch (.binOp .lt tInt (.load (.int tInt) (.localAddr 12)) (.val (.ofInt tInt 4))) 5 1 },
    { scopes := [1, 3], instr := .init 12 (.val (.ofInt tInt 0)) 2 },
    { scopes := [1, 3], instr := .eval (.store (.int tInt) (.localAddr 12) (.binOp .add tInt (.load (.int tInt) (.localAddr 12)) (.val (.ofInt tInt 1)))) 2 },
    { scopes := [1, 3, 2], instr := .eval (.store (.int tInt) (.localAddr 11) (.binOp .add tInt
        (.load (.int tInt) (.localAddr 11))
        (.load (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.load (.int tInt) (.localAddr 12)))))) 4 },
    { scopes := [1], instr := .init 11 (.val (.ofInt tInt 0)) 3 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 3))) (.val (.ofInt tInt 40))) 6 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 2))) (.val (.ofInt tInt 30))) 7 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 1))) (.val (.ofInt tInt 20))) 8 },
    { scopes := [1], instr := .eval (.store (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 0))) (.val (.ofInt tInt 10))) 9 }
  ]
}
def sumArrayExMainFun : FunDef := {
  name := "main", retTy := .int tInt, params := [], entry := 1,
  scopes := [{ id := 3, decls := [], constDecls := [] }], constParams := [],
  blocks := [
    { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
    { scopes := [3], instr := .ret (some (.call (.val (.ofPtr (.funPtr "sum_array"))) [] none)) }
  ]
}
def sumArrayExProg : Program := { tagEnv := [], globals := [], funs := [sumArrayExFun, sumArrayExMainFun] }

def strictAliasBugProg : Program := {
  tagEnv := [], globals := [],
  funs := [{
    name := "main", retTy := .int tInt, params := [], entry := 3,
    scopes := [{ id := 1, decls := [(10, .int tLong), (11, pInt)], constDecls := [] }],
    constParams := [],
    blocks := [
      { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
      { scopes := [1], instr := .ret (some (.load (.int tInt) (.load pInt (.localAddr 11)))) },
      { scopes := [1], instr := .init 11 (.convPtr (.int tInt) (.localAddr 10)) 1 },
      { scopes := [1], instr := .init 10 (.val (.ofInt tLong 42)) 2 }
    ]
  }]
}

def unseqRaceBugProg : Program := {
  tagEnv := [], globals := [],
  funs := [{
    name := "main", retTy := .int tInt, params := [], entry := 2,
    scopes := [{ id := 1, decls := [(10, .int tInt)], constDecls := [] }],
    constParams := [],
    blocks := [
      { scopes := [], instr := .ret (some (.val (.ofInt tInt 0))) },
      { scopes := [1], instr := .ret (some (.binOp .add tInt
          (.store (.int tInt) (.localAddr 10) (.val (.ofInt tInt 2)))
          (.load (.int tInt) (.localAddr 10)))) },
      { scopes := [1], instr := .init 10 (.val (.ofInt tInt 1)) 1 }
    ]
  }]
}

theorem lower_absDiff_eq : lower absDiffTU = .ok absDiffProg := rfl
theorem lower_swapInts_eq : lower swapIntsTU = .ok swapIntsProg := rfl
theorem lower_heapPair_eq : lower heapPairTU = .ok heapPairProg := by
  have ht : C11.Frontend.checkTags heapPairTU.tags = .ok pairTagEnv := by
    simp [C11.Frontend.checkTags, C11.Frontend.checkTagsAux, heapPairTU, pairTagEnv,
      C11.Frontend.checkFieldDeps, C11.Frontend.checkFieldList, C11.Frontend.checkValTagDeps,
      C11.Frontend.directValTagDeps, C11.Frontend.allUniqueStrings,
      C11.computeStructLayoutQ, C11.computeStructLayoutQ.go, C11.lookupTag,
      C11.sizeof, C11.alignof, C11.sizeofInt, C11.alignofInt, C11.alignUp, tInt]
  have hIR : C11.inRange tInt (-1 : Int) = true := by decide
  have hIR17 : C11.inRange tInt (17 : Int) = true := by decide
  have hIR25 : C11.inRange tInt (25 : Int) = true := by decide
  have hSzP : C11.sizeof pairTagEnv (.struct "Pair") = 8 := by decide
  have hAlP : C11.alignof pairTagEnv (.struct "Pair") = 4 := by decide
  have hSzI : C11.sizeof pairTagEnv (.int tInt) = 4 := by decide
  have hSzPP : C11.sizeof pairTagEnv pPair = 8 := by decide
  have hFldX : C11.lookupField pairTagEnv "Pair" "x" = some (0, .int tInt) := by decide
  have hFldY : C11.lookupField pairTagEnv "Pair" "y" = some (4, .int tInt) := by decide
  have hwfB : C11.Frontend.programWFBool { tagEnv := pairTagEnv, globals := [], funs := [heapPairMainFun] } = true := by
    simp [C11.Frontend.programWFBool, C11.Frontend.funDefWFBool, C11.Frontend.globalWFBool,
      C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK, C11.Frontend.allUniqueStrings,
      heapPairMainFun, hSzI, hSzPP]
  simp only [C11.Frontend.lower, show heapPairTU.schema = 2 from rfl,
    show heapPairTU.target = "x86_64-linux-gnu" from rfl, ht,
    show heapPairTU.globals = [] from rfl, show heapPairTU.funs.map (·.name) = ["main"] from rfl,
    List.mapM_nil, List.map_nil]
  simp [heapPairTU, heapPairProg, heapPairMainFun, hIR, hIR17, hIR25,
    hSzP, hAlP, hSzI, hSzPP, hFldX, hFldY, hwfB,
    C11.Frontend.lowerFun, C11.Frontend.allUniqueNats, C11.Frontend.checkParamTypes,
    C11.Frontend.collectLabels, C11.Frontend.collectLabels.collectLabelsList,
    C11.Frontend.allocLabels, C11.Frontend.maxScopeId, C11.Frontend.maxScopeId.maxScopeIdList,
    C11.Frontend.lowerStmtToCfg, C11.Frontend.lowerStmtToCfg.lowerStmtSeq,
    C11.Frontend.lowerExpr, C11.Frontend.lowerExpr.lowerExprList,
    C11.Frontend.asDecl?, C11.Frontend.checkObjectType, C11.Frontend.ensureScope,
    C11.Frontend.addScopeDecl, C11.Frontend.allocPlaceholder, C11.Frontend.setBlock,
    C11.Frontend.isKnownDecl, C11.Frontend.programWFBool, C11.Frontend.funDefWFBool,
    C11.Frontend.instrTargetsOK, C11.Frontend.blockScopesOK, C11.Frontend.allUniqueStrings,
    bind, Except.bind, Pure.pure, Except.pure]
theorem lower_heapPair_ok : (lower heapPairTU).isOk = true := by
  rw [lower_heapPair_eq]; rfl
theorem lower_sumArrayEx_eq : lower sumArrayExTU = .ok sumArrayExProg := rfl
theorem lower_strictAliasBug_eq : lower strictAliasBugTU = .ok strictAliasBugProg := rfl
theorem lower_unseqRaceBug_eq : lower unseqRaceBugTU = .ok unseqRaceBugProg := rfl

theorem absDiffProg_wf : ProgramWF absDiffProg := lower_ok_wf lower_absDiff_eq
theorem swapIntsProg_wf : ProgramWF swapIntsProg := lower_ok_wf lower_swapInts_eq
theorem heapPairProg_wf : ProgramWF heapPairProg := lower_ok_wf lower_heapPair_eq
theorem sumArrayExProg_wf : ProgramWF sumArrayExProg := lower_ok_wf lower_sumArrayEx_eq
theorem strictAliasBugProg_wf : ProgramWF strictAliasBugProg := lower_ok_wf lower_strictAliasBug_eq
theorem unseqRaceBugProg_wf : ProgramWF unseqRaceBugProg := lower_ok_wf lower_unseqRaceBug_eq

-- =========================================================================
-- Proof 5: strict_alias_bug.c -> ¬ adequate (.fault .effectiveType)
-- =========================================================================

theorem strict_alias_bug_not_adequate :
    ∀ (cfg : Config) (σ0 : State),
      cfg.strictAliasing = true →
      initState strictAliasBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Iris.Stuckness.NotStuck (callMain strictAliasBugProg) σ0 φ := by
  intro cfg σ0 hstrict hinit φ
  have hinit0 : initState strictAliasBugProg cfg =
      .ok { prog := strictAliasBugProg, cfg := cfg, mem := MemState.empty } := rfl
  rw [hinit0] at hinit
  injection hinit with hσeq
  subst hσeq
  let P0 := strictAliasBugProg
  let σ0' : State := { prog := P0, cfg := cfg, mem := MemState.empty }
  let amX : AllocMeta := ⟨.automatic, .declared (.int tLong), 8, 8, false⟩
  let amP : AllocMeta := ⟨.automatic, .declared pInt, 8, 8, false⟩
  obtain ⟨m1, hm1⟩ : ∃ m : MemState, m = {
    heap := C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) amX
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tLong))
    nextStack := 2, nextHeap := 1 } := ⟨_, rfl⟩
  obtain ⟨m2, hm2⟩ : ∃ m : MemState, m = {
    heap := C11.writeBytesToHeap m1.heap (.stack 2) 0 (List.replicate 8 .unspec)
    info := m1.info.insert (.stack 2) amP
    life := m1.life.insert (.stack 2) .live
    effective := m1.effective.insert (.stack 2) (.declared pInt)
    nextStack := 3, nextHeap := 1 } := ⟨_, rfl⟩
  let bs42 := encodeInt tLong 42
  obtain ⟨m3, hm3⟩ : ∃ m : MemState, m = { m2 with
    heap := C11.writeBytesToHeap m2.heap (.stack 1) 0 bs42
    effective := m2.effective.insert (.stack 1) (.declared (.int tLong)) } := ⟨_, rfl⟩
  let pX : PtrVal := .obj (.stack 1) (.single (.int tLong) []) 0
  let pP : PtrVal := .obj (.stack 2) (.single pInt []) 0
  let bsP := C11.encodePtr pX
  obtain ⟨m4, hm4⟩ : ∃ m : MemState, m = { m3 with
    heap := C11.writeBytesToHeap m3.heap (.stack 2) 0 bsP
    effective := m3.effective.insert (.stack 2) (.declared pInt) } := ⟨_, rfl⟩
  let σ1 : State := { prog := P0, cfg := cfg, mem := m1 }
  let σ2 : State := { prog := P0, cfg := cfg, mem := m2 }
  let σ3 : State := { prog := P0, cfg := cfg, mem := m3 }
  let σ4 : State := { prog := P0, cfg := cfg, mem := m4 }
  have hne : (AllocId.stack 2 : AllocId) ≠ .stack 1 := by decide
  have hSzL : C11.sizeof [] (.int tLong) = 8 := by decide
  have hAlL : C11.alignof [] (.int tLong) = 8 := by decide
  have hSzP : C11.sizeof [] pInt = 8 := by decide
  have hAlP : C11.alignof [] pInt = 8 := by decide
  have hSzI : C11.sizeof [] (.int tInt) = 4 := by decide
  have hAlI : C11.alignof [] (.int tInt) = 4 := by decide
  have hResL : C11.resolveDomain [] (.single (.int tLong) []) = some ⟨0, .int tLong, 8, 1⟩ := by decide
  have hResP : C11.resolveDomain [] (.single pInt []) = some ⟨0, pInt, 8, 1⟩ := by decide
  have hncL : C11.isCharacterType (.int tLong) = false := by decide
  have hncP : C11.isCharacterType pInt = false := by decide
  have hncI : C11.isCharacterType (.int tInt) = false := by decide
  have hcs1 : C11.createStack [] MemState.empty (.int tLong) false = .ok (.stack 1, pX, m1) := by
    simp [C11.createStack, C11.initialDeclaredPtr, MemState.empty, hSzL, hAlL, pX, hm1, amX]
  have hcs2 : C11.createStack [] m1 pInt false = .ok (.stack 2, pP, m2) := by
    simp [C11.createStack, C11.initialDeclaredPtr, hSzP, hAlP, hm1, pP, hm2, amP]
  have hreq2_1 : C11.requireLive m2 (.stack 1) = .ok amX := by
    have hL : m2.life.get? (.stack 1) = some .live := by
      rw [hm2, hm1]
      change (((∅ : AllocMapF Life).insert (.stack 1) .live).insert (.stack 2) .live).get? (.stack 1) = some .live
      rw [ext_get?_insert_ne _ _ hne, ext_get?_insert_self]
    have hI : m2.info.get? (.stack 1) = some amX := by
      rw [hm2, hm1]
      change (((∅ : AllocMapF AllocMeta).insert (.stack 1) amX).insert (.stack 2) amP).get? (.stack 1) = some amX
      rw [ext_get?_insert_ne _ _ hne, ext_get?_insert_self]
    simp only [C11.requireLive, hL, hI]
  have hreq3_1 : C11.requireLive m3 (.stack 1) = .ok amX := by rw [hm3]; exact hreq2_1
  have hreq3_2 : C11.requireLive m3 (.stack 2) = .ok amP := by
    simp [C11.requireLive, hm3, hm2]
  have hreq4_1 : C11.requireLive m4 (.stack 1) = .ok amX := by rw [hm4]; exact hreq3_1
  have hreq4_2 : C11.requireLive m4 (.stack 2) = .ok amP := by rw [hm4]; exact hreq3_2
  have hEff2_1 : m2.effective.get? (.stack 1) = some (.declared (.int tLong)) := by
    rw [hm2, hm1]
    change (((∅ : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tLong))).insert
      (.stack 2) (.declared pInt)).get? (.stack 1) = some (.declared (.int tLong))
    rw [ext_get?_insert_ne _ _ hne, ext_get?_insert_self]
  have hEff3_2 : m3.effective.get? (.stack 2) = some (.declared pInt) := by
    rw [hm3]; dsimp only
    rw [ext_get?_insert_ne _ _ hne.symm, hm2]; dsimp only
    rw [ext_get?_insert_self]
  have hEff4_1 : m4.effective.get? (.stack 1) = some (.declared (.int tLong)) := by
    rw [hm4]; dsimp only
    rw [ext_get?_insert_ne _ _ hne, hm3]; dsimp only
    rw [ext_get?_insert_self]
  have hEff4_2 : m4.effective.get? (.stack 2) = some (.declared pInt) := by
    rw [hm4]; dsimp only
    rw [ext_get?_insert_self]
  have hCW1 : C11.checkEffectiveWrite [] true m2 (.stack 1) amX [] 0 (.int tLong) = .ok (.declared (.int tLong)) := by
    have hok : C11.resolveEffSubobj [] (.int tLong) [] 0 (.int tLong) = true := by decide
    simp only [C11.checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff2_1, hncL, hok]; simp
  have hst1 : C11.storeObj [] true m2 pX (.int tLong) (.specified (.int tLong 42)) true = .ok m3 := by
    have hEnc : C11.encodeObj [] (.int tLong) (.specified (.int tLong 42)) = some bs42 := by
      simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux, bs42,
        show C11.inRange tLong 42 = true by decide]
    have hLen : bs42.length = 8 := encodeInt_length tLong 42
    simp only [C11.storeObj, hreq2_1, hResL, C11.accessPathOf, hSzL, hAlL, hEnc, hLen, pX, bind, Except.bind]
    simp [amX, hCW1, hm3]
  have hcv : C11.convPtr [] m3 (.int tInt) pX = .ok pX := by
    have hCompat : C11.typesCompatible (.int tLong) (.int tInt) = false := by decide
    have hNe : tLong ≠ tInt := by decide
    have hRPL : C11.resolvePath [] (.int tLong) [] = some (0, .int tLong) := by decide
    simp only [C11.convPtr, hreq3_1, hResL, hRPL, hSzI, hAlI, hncI, hCompat, pX, bind, Except.bind]
    simp [amX, hNe]
  have hCW2 : C11.checkEffectiveWrite [] true m3 (.stack 2) amP [] 0 pInt = .ok (.declared pInt) := by
    have hok : C11.resolveEffSubobj [] pInt [] 0 pInt = true := by decide
    simp only [C11.checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff3_2, hncP, hok]; simp
  have hst2 : C11.storeObj [] true m3 pP pInt (.specified (.ptr pX)) true = .ok m4 := by
    have hEnc : C11.encodeObj [] pInt (.specified (.ptr pX)) = some bsP := by
      simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux, pInt, bsP]
    have hLen : bsP.length = 8 := C11.encodePtr_length pX
    simp only [C11.storeObj, hreq3_2, hResP, C11.accessPathOf, hSzP, hAlP, hEnc, hLen, pP, bind, Except.bind]
    simp [amP, hCW2, hm4]
  have hReadP : C11.readBytesFromHeap m4.heap (.stack 2) 0 8 = some bsP := by
    rw [hm4]; dsimp only
    have h := C11.Tests.readBytesFromHeap_writeBytesToHeap (h := m3.heap) (aid := .stack 2) (start := 0) (bs := bsP)
    rwa [show bsP.length = 8 from C11.encodePtr_length pX] at h
  have hldP : C11.loadObj [] true m4 pP pInt = .ok (.specified (.ptr pX)) := by
    have hok : C11.resolveEffSubobj [] pInt [] 0 pInt = true := by decide
    have hCR : C11.checkEffectiveRead [] true m4 (.stack 2) [] 0 pInt = .ok () := by
      simp only [C11.checkEffectiveRead, ← Std.ExtTreeMap.get?_eq_getElem?, hEff4_2, hncP, hok]; simp
    have hDec : C11.decodeObj [] pInt bsP = some (.specified (.ptr pX)) := by
      have hbp : bsP = [.ptrFrag pX 0, .ptrFrag pX 1, .ptrFrag pX 2, .ptrFrag pX 3,
                        .ptrFrag pX 4, .ptrFrag pX 5, .ptrFrag pX 6, .ptrFrag pX 7] := rfl
      rw [hbp]
      simp [C11.decodeObj, C11.typeDepth, C11.typeDepthAux, C11.decodeObjAux, pInt, C11.decodePtrTyped]
    simp only [C11.loadObj, hreq4_2, hResP, C11.accessPathOf, C11.isNonCharScalar, hSzP, hAlP, pP, bind, Except.bind]
    simp [amP, hCR, hReadP, hDec]
  have hldBad : C11.loadObj [] true m4 pX (.int tInt) = .error .effectiveType := by
    have hbad : C11.resolveEffSubobj [] (.int tLong) [] 0 (.int tInt) = false := by decide
    have hCR : C11.checkEffectiveRead [] true m4 (.stack 1) [] 0 (.int tInt) = .error .effectiveType := by
      simp only [C11.checkEffectiveRead, ← Std.ExtTreeMap.get?_eq_getElem?, hEff4_1, hncI, hbad]; simp
    simp only [C11.loadObj, hreq4_1, hResL, C11.accessPathOf, hSzI, hAlI, pX, bind, Except.bind]
    simp [amX, hCR]
  let a0 : Activation := { fn := some 0, scopes := [], params := [] }
  let a1 : Activation := { fn := some 0, scopes := [⟨1, [(11, .stack 2), (10, .stack 1)]⟩], params := [] }
  let kCall := Frame.call Activation.empty
  let e0 := callMain P0
  let e1 := ExecExpr.bindParams 0 [] [] 3 [kCall] []
  let e2 := ExecExpr.transfer a0 (.block 3) [kCall]
  let e3 := ExecExpr.enterScope a0 1 [(10, .int tLong), (11, pInt)] [] (.block 3) [kCall] []
  let e4 := ExecExpr.enterScope a0 1 [(11, pInt)] [(10, .stack 1)] (.block 3) [kCall] []
  let e5 := ExecExpr.enterScope a0 1 [] [(11, .stack 2), (10, .stack 1)] (.block 3) [kCall] []
  let e6 := ExecExpr.transfer a1 (.block 3) [kCall]
  let e7 := ExecExpr.stmt a1 3 [kCall]
  let e8 := ExecExpr.expr a1 (.val (.ofInt tLong 42)) [.stmt a1 (.initDecl 10 2), kCall]
  let e9 := ExecExpr.resume (.stmt a1 (.initDecl 10 2)) (.ofInt tLong 42) [kCall]
  let e10 := ExecExpr.transfer a1 (.block 2) [kCall]
  let e11 := ExecExpr.stmt a1 2 [kCall]
  let e12 := ExecExpr.expr a1 (.convPtr (.int tInt) (.localAddr 10)) [.stmt a1 (.initDecl 11 1), kCall]
  let e13 := ExecExpr.expr a1 (.localAddr 10) [.expr a1 (.convPtr (.int tInt)), .stmt a1 (.initDecl 11 1), kCall]
  let e14 := ExecExpr.resume (.expr a1 (.convPtr (.int tInt))) (.ofPtr pX) [.stmt a1 (.initDecl 11 1), kCall]
  let e15 := ExecExpr.resume (.stmt a1 (.initDecl 11 1)) (.ofPtr pX) [kCall]
  let e16 := ExecExpr.transfer a1 (.block 1) [kCall]
  let e17 := ExecExpr.stmt a1 1 [kCall]
  let e18 := ExecExpr.expr a1 (.load (.int tInt) (.load pInt (.localAddr 11))) [.stmt a1 .ret, kCall]
  let e19 := ExecExpr.expr a1 (.load pInt (.localAddr 11)) [.expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e20 := ExecExpr.expr a1 (.localAddr 11) [.expr a1 (.load pInt), .expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e21 := ExecExpr.resume (.expr a1 (.load pInt)) (.ofPtr pP) [.expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e22 := ExecExpr.resume (.expr a1 (.load (.int tInt))) (.ofPtr pX) [.stmt a1 .ret, kCall]
  have s1 : (e1, σ0') ∈ stepList e0 σ0' := by
    simp [e0, callMain, e1, kCall, σ0', P0, strictAliasBugProg,
      stepList, stepsTagged, C11.stepResumeExpr, C11.lookupFunByName, C11.lookupFunByName.go, C11.Effect.empty]
    exact ⟨_, List.mem_singleton_self _⟩
  have s2 : (e2, σ0') ∈ stepList e1 σ0' := by simp [e1, e2, a0, stepList, stepsTagged, C11.Effect.empty]
  have s3 : (e3, σ0') ∈ stepList e2 σ0' := by
    simp [e2, e3, a0, σ0', P0, strictAliasBugProg, stepList, stepsTagged, Activation.scopePath,
      C11.commonPrefixLen, C11.lookupFunById, C11.lookupScopeDef, C11.Effect.empty]
  have s4 : (e4, σ1) ∈ stepList e3 σ0' := by
    simp [e3, e4, a0, σ0', σ1, P0, strictAliasBugProg, stepList, stepsTagged, hcs1, C11.Effect.empty]
  have s5 : (e5, σ2) ∈ stepList e4 σ1 := by
    simp [e4, e5, a0, σ1, σ2, P0, strictAliasBugProg, stepList, stepsTagged, hcs2, C11.Effect.empty]
  have s6 : (e6, σ2) ∈ stepList e5 σ2 := by simp [e5, e6, a0, a1, stepList, stepsTagged, C11.Effect.empty]
  have s7 : (e7, σ2) ∈ stepList e6 σ2 := by
    simp [e6, e7, a1, σ2, P0, strictAliasBugProg, stepList, stepsTagged, Activation.scopePath,
      C11.commonPrefixLen, C11.lookupFunById, C11.Effect.empty]
  have s8 : (e8, σ2) ∈ stepList e7 σ2 := by
    simp [e7, e8, a1, σ2, P0, strictAliasBugProg, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s9 : (e9, σ2) ∈ stepList e8 σ2 := by simp [e8, e9, stepList, stepsTagged, finish, C11.Effect.empty]
  have s10 : (e10, σ3) ∈ stepList e9 σ2 := by
    have hst1' : C11.storeObj [] cfg.strictAliasing m2 pX (.int tLong) (.specified (.int tLong 42)) true = .ok m3 := by
      rw [hstrict]; exact hst1
    simp only [e9, e10, stepList, stepsTagged, C11.stepResumeStmt, σ2, σ3]
    change (e10, σ3) ∈ List.map Prod.snd ((match C11.lookupDeclType P0.funs[0] 10 with
      | some ty =>
        let p := C11.initialDeclaredPtr (.stack 1) ty
        let eff := C11.accessWriteEffect P0.tagEnv p ty
        match C11.storeObj P0.tagEnv cfg.strictAliasing m2 p ty (.specified (.int tLong 42)) true with
        | .ok mem' => [(eff, .transfer a1 (.block 2) [kCall], { σ2 with mem := mem' })]
        | .error f => [(eff, .fault f, σ2)]
      | none => [(.empty, .fault .malformedCore, σ2)]) : List (C11.Effect × ExecExpr × State))
    rw [show C11.lookupDeclType P0.funs[0] 10 = some (.int tLong) from rfl]; dsimp only
    rw [show P0.tagEnv = [] from rfl, show C11.initialDeclaredPtr (.stack 1) (.int tLong) = pX from rfl, hst1']
    exact List.mem_map_of_mem (List.mem_singleton_self _)
  have s11 : (e11, σ3) ∈ stepList e10 σ3 := by
    simp [e10, e11, a1, σ3, P0, strictAliasBugProg, stepList, stepsTagged, Activation.scopePath,
      C11.commonPrefixLen, C11.lookupFunById, C11.Effect.empty]
  have s12 : (e12, σ3) ∈ stepList e11 σ3 := by
    simp [e11, e12, a1, σ3, P0, strictAliasBugProg, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s13 : (e13, σ3) ∈ stepList e12 σ3 := by simp [e12, e13, stepList, stepsTagged, C11.Effect.empty]
  have s14 : (e14, σ3) ∈ stepList e13 σ3 := by
    simp [e13, e14, a1, σ3, P0, strictAliasBugProg, stepList, stepsTagged, C11.lookupFunById,
      C11.lookupSlot, C11.lookupSlotInScopes, C11.lookupDeclType, C11.initialDeclaredPtr, pX, finish, C11.Effect.empty]
  have s15 : (e15, σ3) ∈ stepList e14 σ3 := by
    simp [e14, e15, σ3, P0, strictAliasBugProg, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hcv, finish, C11.Effect.empty]
  have s16 : (e16, σ4) ∈ stepList e15 σ3 := by
    have hst2' : C11.storeObj [] cfg.strictAliasing m3 pP pInt (.specified (.ptr pX)) true = .ok m4 := by
      rw [hstrict]; exact hst2
    simp only [e15, e16, stepList, stepsTagged, C11.stepResumeStmt, σ3, σ4]
    change (e16, σ4) ∈ List.map Prod.snd ((match C11.lookupDeclType P0.funs[0] 11 with
      | some ty =>
        let p := C11.initialDeclaredPtr (.stack 2) ty
        let eff := C11.accessWriteEffect P0.tagEnv p ty
        match C11.storeObj P0.tagEnv cfg.strictAliasing m3 p ty (.specified (.ptr pX)) true with
        | .ok mem' => [(eff, .transfer a1 (.block 1) [kCall], { σ3 with mem := mem' })]
        | .error f => [(eff, .fault f, σ3)]
      | none => [(.empty, .fault .malformedCore, σ3)]) : List (C11.Effect × ExecExpr × State))
    rw [show C11.lookupDeclType P0.funs[0] 11 = some pInt from rfl]; dsimp only
    rw [show P0.tagEnv = [] from rfl, show C11.initialDeclaredPtr (.stack 2) pInt = pP from rfl, hst2']
    exact List.mem_map_of_mem (List.mem_singleton_self _)
  have s17 : (e17, σ4) ∈ stepList e16 σ4 := by
    simp [e16, e17, a1, σ4, P0, strictAliasBugProg, stepList, stepsTagged, Activation.scopePath,
      C11.commonPrefixLen, C11.lookupFunById, C11.Effect.empty]
  have s18 : (e18, σ4) ∈ stepList e17 σ4 := by
    simp [e17, e18, a1, σ4, P0, strictAliasBugProg, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s19 : (e19, σ4) ∈ stepList e18 σ4 := by simp [e18, e19, stepList, stepsTagged, C11.Effect.empty]
  have s20 : (e20, σ4) ∈ stepList e19 σ4 := by simp [e19, e20, stepList, stepsTagged, C11.Effect.empty]
  have s21 : (e21, σ4) ∈ stepList e20 σ4 := by
    simp [e20, e21, a1, σ4, P0, strictAliasBugProg, stepList, stepsTagged, C11.lookupFunById,
      C11.lookupSlot, C11.lookupSlotInScopes, C11.lookupDeclType, C11.initialDeclaredPtr, pP, finish, C11.Effect.empty]
  have s22 : (e22, σ4) ∈ stepList e21 σ4 := by
    simp [e21, e22, σ4, P0, strictAliasBugProg, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hstrict, hldP, finish, C11.Effect.empty]
  have s23 : (.fault .effectiveType, σ4) ∈ stepList e22 σ4 := by
    simp [e22, σ4, P0, strictAliasBugProg, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hstrict, hldBad, C11.Effect.empty]
  exact not_adequate_of_nsteps_fault (n := 23) (σf := σ4) <|
    .cons (prim_of_mem s1) <| .cons (prim_of_mem s2) <| .cons (prim_of_mem s3) <|
    .cons (prim_of_mem s4) <| .cons (prim_of_mem s5) <| .cons (prim_of_mem s6) <|
    .cons (prim_of_mem s7) <| .cons (prim_of_mem s8) <| .cons (prim_of_mem s9) <|
    .cons (prim_of_mem s10) <| .cons (prim_of_mem s11) <| .cons (prim_of_mem s12) <|
    .cons (prim_of_mem s13) <| .cons (prim_of_mem s14) <| .cons (prim_of_mem s15) <|
    .cons (prim_of_mem s16) <| .cons (prim_of_mem s17) <| .cons (prim_of_mem s18) <|
    .cons (prim_of_mem s19) <| .cons (prim_of_mem s20) <| .cons (prim_of_mem s21) <|
    .cons (prim_of_mem s22) <| .cons (prim_of_mem s23) <| .refl _

-- =========================================================================
-- Proof 6: unseq_race_bug.c -> ¬ adequate (.fault .unsequenced)
-- =========================================================================

theorem unseq_race_bug_not_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState unseqRaceBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Iris.Stuckness.NotStuck (callMain unseqRaceBugProg) σ0 φ := by
  intro cfg σ0 hinit φ
  have hinit0 : initState unseqRaceBugProg cfg =
      .ok { prog := unseqRaceBugProg, cfg := cfg, mem := MemState.empty } := rfl
  rw [hinit0] at hinit
  injection hinit with hσeq
  subst hσeq
  let P0 := unseqRaceBugProg
  let σ0' : State := { prog := P0, cfg := cfg, mem := MemState.empty }
  let amX : AllocMeta := ⟨.automatic, .declared (.int tInt), 4, 4, false⟩
  let m1 : MemState := {
    heap := C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 4 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) amX
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tInt))
    nextStack := 2, nextHeap := 1 }
  let bs1 := encodeInt tInt 1
  let bs2 := encodeInt tInt 2
  let m2 : MemState := { m1 with
    heap := C11.writeBytesToHeap m1.heap (.stack 1) 0 bs1
    effective := m1.effective.insert (.stack 1) (.declared (.int tInt)) }
  let m3 : MemState := { m2 with
    heap := C11.writeBytesToHeap m2.heap (.stack 1) 0 bs2
    effective := m2.effective.insert (.stack 1) (.declared (.int tInt)) }
  let σ1 : State := { prog := P0, cfg := cfg, mem := m1 }
  let σ2 : State := { prog := P0, cfg := cfg, mem := m2 }
  let σ3 : State := { prog := P0, cfg := cfg, mem := m3 }
  let pX : PtrVal := .obj (.stack 1) (.single (.int tInt) []) 0
  let fw : C11.Footprint := (C11.accessWriteEffect [] pX (.int tInt)).exposed
  let fr : C11.Footprint := (C11.accessReadEffect [] pX (.int tInt)).exposed
  have hSzI : C11.sizeof [] (.int tInt) = 4 := by decide
  have hAlI : C11.alignof [] (.int tInt) = 4 := by decide
  have hResI : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  have hncI : C11.isCharacterType (.int tInt) = false := by decide
  have hEffOk : C11.resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
  have hcs1 : C11.createStack [] MemState.empty (.int tInt) false = .ok (.stack 1, pX, m1) := by
    simp [C11.createStack, C11.initialDeclaredPtr, MemState.empty, hSzI, hAlI, pX, m1, amX]
  have hreq1 : C11.requireLive m1 (.stack 1) = .ok amX := by simp [C11.requireLive, m1]
  have hreq2 : C11.requireLive m2 (.stack 1) = .ok amX := hreq1
  have hreq3 : C11.requireLive m3 (.stack 1) = .ok amX := hreq1
  have hst1 : ∀ sa, C11.storeObj [] sa m1 pX (.int tInt) (.specified (.int tInt 1)) true = .ok m2 := by
    intro sa
    have hCW : C11.checkEffectiveWrite [] sa m1 (.stack 1) amX [] 0 (.int tInt) = .ok (.declared (.int tInt)) := by
      cases sa <;> simp [C11.checkEffectiveWrite, m1, ext_get?_insert_self, hncI, hEffOk]
    have hEnc : C11.encodeObj [] (.int tInt) (.specified (.int tInt 1)) = some bs1 :=
      C11.Tests.encodeObj_int [] tInt 1 (by decide)
    have hLen : bs1.length = 4 := encodeInt_length tInt 1
    simp only [C11.storeObj, hreq1, hResI, C11.accessPathOf, hSzI, hAlI, hEnc, hLen, pX, bind, Except.bind]
    simp [amX, hCW, m2]
  have hst2 : ∀ sa, C11.storeObj [] sa m2 pX (.int tInt) (.specified (.int tInt 2)) false = .ok m3 := by
    intro sa
    have hCW : C11.checkEffectiveWrite [] sa m2 (.stack 1) amX [] 0 (.int tInt) = .ok (.declared (.int tInt)) := by
      cases sa <;> simp [C11.checkEffectiveWrite, m2, m1, ext_get?_insert_self, hncI, hEffOk]
    have hEnc : C11.encodeObj [] (.int tInt) (.specified (.int tInt 2)) = some bs2 :=
      C11.Tests.encodeObj_int [] tInt 2 (by decide)
    have hLen : bs2.length = 4 := encodeInt_length tInt 2
    simp only [C11.storeObj, hreq2, hResI, C11.accessPathOf, hSzI, hAlI, hEnc, hLen, pX, bind, Except.bind]
    simp [amX, hCW, m3, show C11.pathIsConst [] amX.origin [] = false by decide]
  have hld2 : ∀ sa, C11.loadObj [] sa m3 pX (.int tInt) = .ok (.specified (.int tInt 2)) := by
    intro sa
    have hCR : C11.checkEffectiveRead [] sa m3 (.stack 1) [] 0 (.int tInt) = .ok () := by
      cases sa <;> simp [C11.checkEffectiveRead, m3, m2, m1, ext_get?_insert_self, hncI, hEffOk]
    have hRead : C11.readBytesFromHeap m3.heap (.stack 1) 0 4 = some bs2 := by
      have h := C11.Tests.readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .stack 1) (start := 0) (bs := bs2)
      rwa [show bs2.length = 4 from encodeInt_length tInt 2] at h
    have hDec : C11.decodeObj [] (.int tInt) bs2 = some (.specified (.int tInt 2)) := by
      rw [C11.Tests.decodeObj_int]; exact decodeInt_encodeInt tInt 2 (by decide)
    simp only [C11.loadObj, hreq3, hResI, C11.accessPathOf, C11.isNonCharScalar, hSzI, hAlI, pX, bind, Except.bind]
    simp [amX, hCR, hRead, hDec]
  have hconf : C11.Footprint.conflicts fw fr = true := by decide
  have hnoConfE : C11.Footprint.conflicts {} fw = false := by decide
  have hnoConfEW : C11.Footprint.conflicts { reads := [], writes := [] } fw = false := by decide
  have hnoConfR : C11.Footprint.conflicts fw {} = false := by decide
  have hEffW_exp : (C11.accessWriteEffect [] pX (.int tInt)).exposed = fw := rfl
  have hEffW_pend : (C11.accessWriteEffect [] pX (.int tInt)).pending = fw := rfl
  have hEffW_seq : (C11.accessWriteEffect [] pX (.int tInt)).seqTop = false := rfl
  have hEffR_exp : (C11.accessReadEffect [] pX (.int tInt)).exposed = fr := rfl
  have hEffR_pend : (C11.accessReadEffect [] pX (.int tInt)).pending = fr := rfl
  have hEffR_seq : (C11.accessReadEffect [] pX (.int tInt)).seqTop = false := rfl
  let a0 : Activation := { fn := some 0, scopes := [], params := [] }
  let a1 : Activation := { fn := some 0, scopes := [⟨1, [(10, .stack 1)]⟩], params := [] }
  let kCall := Frame.call Activation.empty
  let kAdd := Frame.expr a1 (.binOpJoin .add tInt)
  let e0 := callMain P0
  let e1 := ExecExpr.bindParams 0 [] [] 2 [kCall] []
  let e2 := ExecExpr.transfer a0 (.block 2) [kCall]
  let e3 := ExecExpr.enterScope a0 1 [(10, .int tInt)] [] (.block 2) [kCall] []
  let e4 := ExecExpr.enterScope a0 1 [] [(10, .stack 1)] (.block 2) [kCall] []
  let e5 := ExecExpr.transfer a1 (.block 2) [kCall]
  let e6 := ExecExpr.stmt a1 2 [kCall]
  let e7 := ExecExpr.expr a1 (.val (.ofInt tInt 1)) [.stmt a1 (.initDecl 10 1), kCall]
  let e8 := ExecExpr.resume (.stmt a1 (.initDecl 10 1)) (.ofInt tInt 1) [kCall]
  let e9 := ExecExpr.transfer a1 (.block 1) [kCall]
  let e10 := ExecExpr.stmt a1 1 [kCall]
  let e11 := ExecExpr.expr a1 (.binOp .add tInt (.store (.int tInt) (.localAddr 10) (.val (.ofInt tInt 2)))
                (.load (.int tInt) (.localAddr 10))) [.stmt a1 .ret, kCall]
  let e12 := ExecExpr.unseq (.expr a1 (.store (.int tInt) (.localAddr 10) (.val (.ofInt tInt 2))) [])
                (.expr a1 (.load (.int tInt) (.localAddr 10)) []) .empty .empty [kAdd, .stmt a1 .ret, kCall] .empty .empty none
  let e13 := ExecExpr.unseq
                (.unseq (.expr a1 (.localAddr 10) []) (.expr a1 (.val (.ofInt tInt 2)) [])
                  .empty .empty [] .empty .empty (some (a1, .int tInt)))
                (.expr a1 (.load (.int tInt) (.localAddr 10)) []) .empty .empty [kAdd, .stmt a1 .ret, kCall] .empty .empty none
  let e14 := ExecExpr.unseq
                (.unseq (.val (.ofPtr pX)) (.expr a1 (.val (.ofInt tInt 2)) [])
                  .empty .empty [] .empty .empty (some (a1, .int tInt)))
                (.expr a1 (.load (.int tInt) (.localAddr 10)) []) .empty .empty [kAdd, .stmt a1 .ret, kCall] .empty .empty none
  let e15 := ExecExpr.unseq
                (.unseq (.val (.ofPtr pX)) (.val (.ofInt tInt 2))
                  .empty .empty [] .empty .empty (some (a1, .int tInt)))
                (.expr a1 (.load (.int tInt) (.localAddr 10)) []) .empty .empty [kAdd, .stmt a1 .ret, kCall] .empty .empty none
  let e16 := ExecExpr.unseq (.val (.ofInt tInt 2)) (.expr a1 (.load (.int tInt) (.localAddr 10)) [])
                fw .empty [kAdd, .stmt a1 .ret, kCall] fw .empty none
  let e17 := ExecExpr.unseq (.val (.ofInt tInt 2)) (.expr a1 (.localAddr 10) [.expr a1 (.load (.int tInt))])
                fw .empty [kAdd, .stmt a1 .ret, kCall] fw .empty none
  let e18 := ExecExpr.unseq (.val (.ofInt tInt 2)) (.resume (.expr a1 (.load (.int tInt))) (.ofPtr pX) [])
                fw .empty [kAdd, .stmt a1 .ret, kCall] fw .empty none
  have s1 : (e1, σ0') ∈ stepList e0 σ0' := by
    simp [e0, callMain, e1, kCall, σ0', P0, unseqRaceBugProg,
      stepList, stepsTagged, C11.stepResumeExpr, C11.lookupFunByName, C11.lookupFunByName.go, C11.Effect.empty]
    exact ⟨_, List.mem_singleton_self _⟩
  have s2 : (e2, σ0') ∈ stepList e1 σ0' := by simp [e1, e2, a0, stepList, stepsTagged, C11.Effect.empty]
  have s3 : (e3, σ0') ∈ stepList e2 σ0' := by
    simp [e2, e3, a0, σ0', P0, unseqRaceBugProg, stepList, stepsTagged, Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.lookupScopeDef, C11.Effect.empty]
  have s4 : (e4, σ1) ∈ stepList e3 σ0' := by
    simp [e3, e4, a0, σ0', σ1, P0, unseqRaceBugProg, stepList, stepsTagged, hcs1, C11.Effect.empty]
  have s5 : (e5, σ1) ∈ stepList e4 σ1 := by simp [e4, e5, a0, a1, stepList, stepsTagged, C11.Effect.empty]
  have s6 : (e6, σ1) ∈ stepList e5 σ1 := by
    simp [e5, e6, a1, σ1, P0, unseqRaceBugProg, stepList, stepsTagged, Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.Effect.empty]
  have s7 : (e7, σ1) ∈ stepList e6 σ1 := by
    simp [e6, e7, a1, σ1, P0, unseqRaceBugProg, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s8 : (e8, σ1) ∈ stepList e7 σ1 := by simp [e7, e8, stepList, stepsTagged, finish, C11.Effect.empty]
  have s9 : (e9, σ2) ∈ stepList e8 σ1 := by
    simp only [e8, e9, stepList, stepsTagged, C11.stepResumeStmt, σ1, σ2]
    change (e9, σ2) ∈ List.map Prod.snd ((match C11.lookupDeclType P0.funs[0] 10 with
      | some ty =>
        let p := C11.initialDeclaredPtr (.stack 1) ty
        let eff := C11.accessWriteEffect P0.tagEnv p ty
        match C11.storeObj P0.tagEnv cfg.strictAliasing m1 p ty (.specified (.int tInt 1)) true with
        | .ok mem' => [(eff, .transfer a1 (.block 1) [kCall], { σ1 with mem := mem' })]
        | .error f => [(eff, .fault f, σ1)]
      | none => [(.empty, .fault .malformedCore, σ1)]) : List (C11.Effect × ExecExpr × State))
    rw [show C11.lookupDeclType P0.funs[0] 10 = some (.int tInt) from rfl]; dsimp only
    rw [show P0.tagEnv = [] from rfl, show C11.initialDeclaredPtr (.stack 1) (.int tInt) = pX from rfl,
        hst1 cfg.strictAliasing]
    exact List.mem_map_of_mem (List.mem_singleton_self _)
  have s10 : (e10, σ2) ∈ stepList e9 σ2 := by
    simp [e9, e10, a1, σ2, P0, unseqRaceBugProg, stepList, stepsTagged, Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.Effect.empty]
  have s11 : (e11, σ2) ∈ stepList e10 σ2 := by
    simp [e10, e11, a1, σ2, P0, unseqRaceBugProg, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s12 : (e12, σ2) ∈ stepList e11 σ2 := by simp [e11, e12, kAdd, stepList, stepsTagged, ExecExpr.unseqInit, C11.Effect.empty]
  have s13 : (e13, σ2) ∈ stepList e12 σ2 := by
    simp [e12, e13, σ2, stepList, stepsTagged, C11.hasActiveCall, C11.Footprint.conflicts,
      C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s14 : (e14, σ2) ∈ stepList e13 σ2 := by
    simp [e13, e14, a1, σ2, P0, unseqRaceBugProg, stepList, stepsTagged, C11.lookupFunById, C11.lookupSlot,
      C11.lookupSlotInScopes, C11.lookupDeclType, C11.initialDeclaredPtr, pX, finish, C11.hasActiveCall,
      C11.Footprint.conflicts, C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s15 : (e15, σ2) ∈ stepList e14 σ2 := by
    simp [e14, e15, σ2, stepList, stepsTagged, finish, C11.hasActiveCall, C11.Footprint.conflicts,
      C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s16 : (e16, σ3) ∈ stepList e15 σ2 := by
    simp [e15, e16, σ2, σ3, P0, unseqRaceBugProg, stepList, stepsTagged, C11.valAsPtr?, C11.valAsLoaded?,
      Val.ofPtr, Val.ofInt, hnoConfE, hnoConfEW, hnoConfR, hst2 cfg.strictAliasing, finish,
      C11.hasActiveCall, hEffW_exp, hEffW_pend, hEffW_seq, C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s17 : (e17, σ3) ∈ stepList e16 σ3 := by
    simp [e16, e17, σ3, stepList, stepsTagged, C11.hasActiveCall, C11.Footprint.conflicts,
      C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s18 : (e18, σ3) ∈ stepList e17 σ3 := by
    simp [e17, e18, a1, σ3, P0, unseqRaceBugProg, stepList, stepsTagged, C11.lookupFunById, C11.lookupSlot,
      C11.lookupSlotInScopes, C11.lookupDeclType, C11.initialDeclaredPtr, pX, finish, C11.hasActiveCall,
      C11.Footprint.conflicts, C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  have s19 : (.fault .unsequenced, σ3) ∈ stepList e18 σ3 := by
    simp [e18, σ3, P0, unseqRaceBugProg, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hld2 cfg.strictAliasing, hconf, finish, C11.hasActiveCall, hEffR_exp, hEffR_pend, hEffR_seq,
      C11.Effect.empty, C11.Footprint.empty, C11.Footprint.union]
  exact not_adequate_of_nsteps_fault (n := 19) (σf := σ3) <|
    .cons (prim_of_mem s1) <| .cons (prim_of_mem s2) <| .cons (prim_of_mem s3) <|
    .cons (prim_of_mem s4) <| .cons (prim_of_mem s5) <| .cons (prim_of_mem s6) <|
    .cons (prim_of_mem s7) <| .cons (prim_of_mem s8) <| .cons (prim_of_mem s9) <|
    .cons (prim_of_mem s10) <| .cons (prim_of_mem s11) <| .cons (prim_of_mem s12) <|
    .cons (prim_of_mem s13) <| .cons (prim_of_mem s14) <| .cons (prim_of_mem s15) <|
    .cons (prim_of_mem s16) <| .cons (prim_of_mem s17) <| .cons (prim_of_mem s18) <|
    .cons (prim_of_mem s19) <| .refl _

-- =========================================================================
-- Proof Helpers: Ownership Conversions & Read-Only WPΔ Combinators
-- =========================================================================

section ProofHelpers

open C11 (Bound Footprint)
open C11.IrisLogic (WPΔ FullBlock stackAlloc malloced Slice_split_at Slice_append
  boundIndep_readOnly bound_readOnly_union fpWithin_readOnly_writes_nil allowed_empty
  plugList plugList_val plugList_expr plugList_unseq plugList_stmt plugList_bindParams
  wp_bind_list wp_bindParams_nil_any wpΔ_val wpΔ_wand wpΔ_step_det_pure
  wp_step_det_slice wpΔ_step_det_slice wpΔ_bind_frame wpΔ_load_int wpΔ_load_ptr
  wp_unseq wp_unseq_store)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem encodeObj_int_ok (te : C11.TagEnv) (n : Int) (h : C11.inRange tInt n = true) :
    C11.encodeObj te (.int tInt) (.specified (.int tInt n)) = some (encodeInt tInt n) :=
  C11.Tests.encodeObj_int te tInt n h

theorem represents_int_ok (te : C11.TagEnv) (n : Int) (h : C11.inRange tInt n = true) :
    C11.Represents te (.int tInt) (encodeInt tInt n) (.specified (.int tInt n)) := by
  simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
    C11.decodeInt, encodeInt_length, decodeInt_encodeInt tInt n h, C11.sizeof, C11.sizeofInt, h]

theorem encodeObj_ptr_ok (te : C11.TagEnv) (pt : CType) (tgt : PtrVal) :
    C11.encodeObj te (.ptr qNone pt) (.specified (.ptr tgt)) = some (C11.encodePtr tgt) := by
  simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux]

theorem represents_ptr_ok (te : C11.TagEnv) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof te (.ptr qNone pt) = 8) :
    C11.Represents te (.ptr qNone pt) (C11.encodePtr tgt) (.specified (.ptr tgt)) := by
  have htd : C11.typeDepth te (.ptr qNone pt) = 1 := by
    simp [C11.typeDepth, C11.typeDepthAux]
  unfold C11.Represents
  rw [htd]
  exact ⟨by rw [C11.encodePtr_length, hsz_pt], .inl rfl⟩

theorem slice_int_to_wpt (aid : AllocId) (am : AllocMeta) (n : Int)
    (htag : G.prog.tagEnv = [])
    (hsz : am.size = 4) (hro : am.readOnly = false)
    (hRange : C11.inRange tInt n = true) :
    Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) (encodeInt tInt n) ⊢
      WritablePointsTo am (.declared (.int tInt)) (C11.initialDeclaredPtr aid (.int tInt))
        (.int tInt) 1 (.specified (.int tInt n)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, encodeInt tInt n
    isplitr
    · ipureintro
      refine ⟨?_, ?_, represents_int_ok G.prog.tagEnv n hRange⟩
      · rw [htag]
        refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, by decide, by decide, rfl, ?_,
          by decide, .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
        rw [show C11.sizeof [] (.int tInt) = 4 by decide, hsz]; omega
      · rw [htag]; exact encodeInt_length tInt n
    · iexact Hs

theorem wpt_int_to_fullBlock (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (n : Int) (htag : G.prog.tagEnv = []) (hsz : am.size = 4) :
    WritablePointsTo (GF := GF) am Eeff (C11.initialDeclaredPtr aid (.int tInt))
      (.int tInt) 1 (.specified (.int tInt n)) ⊢
      FullBlock aid am Eeff := by
  unfold WritablePointsTo PointsTo FullBlock
  iintro ⟨_, Hpt⟩
  icases Hpt with ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  rcases hvta with ⟨ha, di, hdom, _, _, hoff, _, _, _⟩
  subst ha
  rw [htag] at hdom hlen
  have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
    have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    change C11.resolveDomain [] (.single (.int tInt) []) = some di at hdom
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi
  have hoff0 : off = 0 := by simpa [C11.initialDeclaredPtr] using hoff
  subst hoff0
  iexists bs
  isplitr
  · ipureintro; rw [hlen, hsz]; decide
  · iexact Hs

theorem slice_ptr_to_wpt (aid : AllocId) (am : AllocMeta) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hal_pt : C11.alignof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) (hro : am.readOnly = false) :
    Slice (GF := GF) aid 0 1 am (.declared (.ptr qNone pt)) (C11.encodePtr tgt) ⊢
      WritablePointsTo am (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aid (.ptr qNone pt))
        (.ptr qNone pt) 1 (.specified (.ptr tgt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, C11.encodePtr tgt
    isplitr
    · ipureintro
      refine ⟨?_, ?_, represents_ptr_ok G.prog.tagEnv pt tgt hsz_pt⟩
      · refine ⟨rfl, ⟨0, .ptr qNone pt, 8, 1⟩, ?_, Nat.zero_lt_one, by omega, rfl, by omega,
          by simp [hal_pt], .inr ⟨0, .ptr qNone pt, ?_, rfl, rfl, ?_⟩⟩
        · simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt]
        · simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go]
        · simp [C11.effCompatible]
      · rw [C11.encodePtr_length, hsz_pt]
    · iexact Hs

theorem wpt_ptr_to_fullBlock (aid : AllocId) (am : AllocMeta) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) :
    WritablePointsTo (GF := GF) am (.declared (.ptr qNone pt))
      (C11.initialDeclaredPtr aid (.ptr qNone pt)) (.ptr qNone pt) 1 (.specified (.ptr tgt)) ⊢
      FullBlock aid am (.declared (.ptr qNone pt)) := by
  unfold WritablePointsTo PointsTo FullBlock
  iintro ⟨_, Hpt⟩
  icases Hpt with ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  rcases hvta with ⟨ha, di, hdom, _, _, hoff, _, _, _⟩
  subst ha
  have hdi : di = ⟨0, .ptr qNone pt, 8, 1⟩ := by
    simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt] at hdom
    exact hdom.symm
  subst hdi
  have hoff0 : off = 0 := by simpa [C11.initialDeclaredPtr] using hoff
  subst hoff0
  iexists bs
  isplitr
  · ipureintro; rw [hlen, hsz_pt, hsz]
  · iexact Hs

theorem slice_unspec4_to_wpt_int (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p (.int tInt) aid off)
    (hro : am.readOnly = false) :
    Slice (GF := GF) aid off 1 am Eeff (List.replicate 4 .unspec) ⊢
      WritablePointsTo am Eeff p (.int tInt) 1 (.unspecified (.int tInt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, off, List.replicate 4 .unspec
    isplitr
    · ipureintro
      refine ⟨hvta, ?_, ?_⟩
      · have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by
          simp [C11.sizeof, C11.sizeofInt, tInt]
        simp [hsz4]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
          C11.decodeInt, tInt, C11.sizeofInt, C11.sizeof, C11.extractBytes]
    · iexact Hs

theorem slice_unspec8_to_wpt_ptr (aid : AllocId) (am : AllocMeta) (pt : CType)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hal_pt : C11.alignof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) (hro : am.readOnly = false) :
    Slice (GF := GF) aid 0 1 am (.declared (.ptr qNone pt)) (List.replicate 8 .unspec) ⊢
      WritablePointsTo am (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aid (.ptr qNone pt))
        (.ptr qNone pt) 1 (.unspecified (.ptr qNone pt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, List.replicate 8 .unspec
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨rfl, ⟨0, .ptr qNone pt, 8, 1⟩, ?_, Nat.zero_lt_one, by omega, rfl, by omega,
          by simp [hal_pt], .inr ⟨0, .ptr qNone pt, ?_, rfl, rfl, ?_⟩⟩
        · simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt]
        · simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go]
        · simp [C11.effCompatible]
      · simp [hsz_pt]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux, hsz_pt,
          C11.decodePtrTyped, List.replicate]
    · iexact Hs

theorem wpt_unspec_int_to_fullBlock (aid : AllocId) (am : AllocMeta)
    (htag : G.prog.tagEnv = []) (hsz : am.size = 4) :
    WritablePointsTo (GF := GF) am (.declared (.int tInt))
      (C11.initialDeclaredPtr aid (.int tInt)) (.int tInt) 1 (.unspecified (.int tInt)) ⊢
      FullBlock aid am (.declared (.int tInt)) := by
  unfold WritablePointsTo PointsTo FullBlock
  iintro ⟨_, Hpt⟩
  icases Hpt with ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  rcases hvta with ⟨ha, di, hdom, _, _, hoff, _, _, _⟩
  subst ha
  rw [htag] at hdom hlen
  have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
    have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    change C11.resolveDomain [] (.single (.int tInt) []) = some di at hdom
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi
  have hoff0 : off = 0 := by simpa [C11.initialDeclaredPtr] using hoff
  subst hoff0
  iexists bs
  isplitr
  · ipureintro; rw [hlen, hsz]; decide
  · iexact Hs

theorem wp_store_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff)
    (hp_eval : ∀ R : IProp GF,
      R -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R)))
    (hv_eval : ∀ R : IProp GF,
      R -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ev []) (fun v => iprop(⌜v = .loaded newV⌝ ∗ R))) :
    ∀ R, R -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
      (R -∗ WritablePointsTo am Eeff p τ 1 newV -∗ WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
      WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  intro R
  iintro HR Hwpt Hcont
  iapply wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks
    (.unseq (.expr a ep []) (.expr a ev []) .empty .empty [] .empty .empty (some (a, τ)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := wp_unseq_store (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ev [])
    (a := a) (τ := τ)
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ WritablePointsTo am Eeff p τ 1 oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly ?_
  · iapply hsp $$ [HR] [Hwpt]
    · iapply hp_eval R $$ HR
    · iapply hv_eval (WritablePointsTo am Eeff p τ 1 oldV) $$ Hwpt
    · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hv1, HR'⟩ ⟨%hv2, Hwpt'⟩
      subst hv1 hv2
      have hpw1 := fpWithin_readOnly_writes_nil hpl
      have hpw2 := fpWithin_readOnly_writes_nil hpr
      have hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
          (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
        simp [Footprint.union, hpw1, hpw2, Footprint.conflicts]
      iapply wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
        hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt'
      iintro !> HwptNew
      dsimp only [finish]
      iapply wp_val
      iapply Hcont $$ HR' HwptNew
  · intro h; simp [C11.hasActiveCall] at h

theorem wpΔ_val_ro (a : Activation) (v : Val) :
    Φ v ⊢ WPΔ (GF := GF) Bound.readOnly E (.expr a (.val v) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  dsimp only [finish]
  iapply wpΔ_val $$ Hv

theorem wpΔ_localAddr_ro (a : Activation) (did : C11.DeclId) (fdef : FunDef)
    (aid : AllocId) (ty : CType)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aid)
    (hty : C11.lookupDeclType fdef did = some ty) :
    Φ (.ofPtr (C11.initialDeclaredPtr aid ty)) ⊢
      WPΔ (GF := GF) Bound.readOnly E (.expr a (.localAddr did) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [stepsTagged, hp, hfn, hslot, hty, finish]
    rfl)
  iintro !>
  iapply wpΔ_val $$ Hv

theorem wp_transfer_enter (a : Activation) (pc : BlockId) (sid : C11.ScopeId)
    (fdef : FunDef) (blk : Block) (sdef : C11.ScopeDef) (ks : List Frame)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hdepth : a.scopes.length = C11.commonPrefixLen a.scopePath blk.scopes)
    (hnext : blk.scopes[a.scopes.length]? = some sid)
    (hsdef : C11.lookupScopeDef fdef sid = some sdef) :
    ▷ WP (ExecExpr.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} := by
  have hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg →
      stepList (.transfer a (.block pc) ks) σ =
        [(.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls, σ)] := by
    intro σ hp _
    have hlt : a.scopes.length < blk.scopes.length :=
      (List.getElem?_eq_some_iff.mp hnext).1
    have hne : ¬ (a.scopes.length > C11.commonPrefixLen a.scopePath blk.scopes) := by omega
    have hlcp : C11.commonPrefixLen a.scopePath blk.scopes < blk.scopes.length := by omega
    simp only [stepList, stepsTagged, hp, hfn, hblk, Option.map_some, hne, hlcp, ↓reduceIte,
      List.map_nil]
    rw [← hdepth]
    simp [hnext, hsdef]
  exact wp_step_det_pure rfl hstep

theorem wpΔ_load_int_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (ep : Term)
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗
    (PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗ Φ (.loaded (.specified (.int tInt n)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.int tInt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.load (.int tInt))) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p tInt q n [] $$ Hpt'
    iintro !> Hpt''
    dsimp only [finish]
    iapply wpΔ_val
    iapply Hcont $$ Hpt''

theorem wpΔ_load_ptr_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (pt : CType) (q : Qp) (ep : Term)
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt)) -∗
    (PointsTo am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt)) -∗ Φ (.loaded (.specified (.ptr tgt)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.ptr qNone pt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.load (.ptr qNone pt))) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_ptr a am Eeff p tgt qNone pt q [] $$ Hpt'
    iintro !> Hpt''
    dsimp only [finish]
    iapply wpΔ_val
    iapply Hcont $$ Hpt''

theorem wpΔ_binOp_ro (a : Activation) (op : BinOp) (τi : C11.IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 R2 : IProp GF)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v') :
    R1 -∗ R2 -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = v1⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = v2⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ Φ v') -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.binOp op τi e1 e2) []) Φ := by
  iintro HR1 HR2 h1 h2 HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.binOpJoin op τi)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e1 []) (e2 := .expr a e2 [])
    (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = v2⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a (.binOpJoin op τi)) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 h1] [HR2 h2] [HΦ]
  · iapply h1 $$ HR1
  · iapply h2 $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      simp [stepsTagged, C11.stepResumeExpr, heval, finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    iapply HΦ $$ HR1' HR2'

theorem wpΔ_memberShift_ro (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p')
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.memberShift ep tag fld) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.memberShift tag fld)) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hs] [HΦ]
  · iapply hep (Slice aid off q am Eeff bs) $$ Hs
  · iintro %v ⟨%hv, Hs'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hms' := hms σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hms', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ Hs''
  -- memberShift

theorem wpΔ_arrayDecay_ro (a : Activation) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (had : ∀ m, C11.requireLive m aid = .ok am → C11.arrayDecay G.prog.tagEnv m p = .ok p')
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.arrayDecay ep) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a .arrayDecay) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hs] [HΦ]
  · iapply hep (Slice aid off q am Eeff bs) $$ Hs
  · iintro %v ⟨%hv, Hs'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have had' := had σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, had', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ Hs''
  -- memberShift

theorem wpΔ_arrayShift_ro (a : Activation) (ep ei : Term)
    (p p' : PtrVal) (τi : C11.IntType) (idx : Int)
    (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R2 : IProp GF)
    (hne : bs.length > 0)
    (has : ∀ m, C11.requireLive m aid = .ok am → C11.arrayShift G.prog.tagEnv m p idx = .ok p')
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q)))
    (hei : R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ei []) (fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    R2 -∗
    (Slice aid off q am Eeff bs -∗ R2 -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.arrayShift ep ei) []) Φ := by
  iintro Hs HR2 HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a .arrayShiftJoin) (ExecExpr.unseqInit (.expr a ep []) (.expr a ei []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ei [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ Slice aid off q am Eeff bs))
    (Φ2 := fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a .arrayShiftJoin) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [Hs] [HR2] [HΦ]
  · iapply hep (Slice aid off q am Eeff bs) $$ Hs
  · iapply hei $$ HR2
  · iintro %x1 %x2 ⟨%hx1, Hs'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have has' := has σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr, Val.ofInt, hp, has', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ Hs'' HR2'

theorem wpΔ_ptrCmp_ro (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int)
    (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (hcmp : ∀ m, C11.requireLive m aid = .ok am → C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (h1 : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = .ofPtr p1⌝ ∗ Q)))
    (h2 : iprop(True) ⊢ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = .ofPtr p2⌝))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofInt tInt res)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.ptrCmp op e1 e2) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e1 []) (e2 := .expr a e2 [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p1⌝ ∗ Slice aid off q am Eeff bs))
    (Φ2 := fun v => iprop(⌜v = .ofPtr p2⌝))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a (.ptrCmpJoin op)) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [Hs] [] [HΦ]
  · iapply h1 (Slice aid off q am Eeff bs) $$ Hs
  · iapply h2; itrivial
  · iintro %x1 %x2 ⟨%hx1, Hs'⟩ %hx2
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hcmp' := hcmp σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcmp', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    iapply HΦ $$ Hs''

/-- Call a 2-argument function via read-only argument evaluation, leaving `bindParams` in `ks`. -/
theorem wp_call2_ro (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 e2 : Term) (v1 v2 : Val) (R1 R2 : IProp GF) (ks : List Frame)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (h1 : R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = v1⌝ ∗ R1)))
    (h2 : R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = v2⌝ ∗ R2)))
    (hlen : fdef.params.length = 2) :
    R1 -∗ R2 -∗
    (R1 -∗ R2 -∗
      WP (ExecExpr.bindParams fid
          ((fdef.params.zip [v1, v2]).map fun ((did, ty), v) => (did, ty, v))
          [] fdef.entry (.call a :: ks) fdef.constParams) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1, e2] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 2)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
      (.expr a (C11.mkUnseqArgs [e1, e2]) []) [])
  dsimp only [ExecExpr.unseqInit] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply C11.IrisLogic.wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a (C11.mkUnseqArgs [e1, e2]) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = .tuple [v1, v2]⌝ ∗ R1 ∗ R2))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1 HR2] [Hcont]
  · iapply wpΔ_val_ro; ipureintro; rfl
  · dsimp only [C11.mkUnseqArgs]
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hu2 := wp_unseq (GF := GF) (E := E)
      (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
      (e1 := .expr a e1 []) (e2 := .expr a e2 [])
      (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
      (Φ2 := fun v => iprop(⌜v = v2⌝ ∗ R2))
      (Ψ := fun v => iprop(⌜v = .tuple [v1, v2]⌝ ∗ R1 ∗ R2))
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu2
    dsimp only [ExecExpr.unseqInit] at hu2 ⊢
    iapply hu2 $$ [HR1] [HR2]
    · iapply h1 $$ HR1
    · iapply h2 $$ HR2
    · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
      isplitr; · ipureintro; rw [hx1, hx2]
      · iframe HR1' HR2'
  · iintro %vf %va %hvf ⟨%hva, HR1', HR2'⟩
    rw [hvf, hva]
    dsimp only [finish, kCall]
    iapply wp_call_tuple a name fid fdef none 2 _ _ ks rfl hlk rfl (by simp [hlen])
    iintro !>
    iapply Hcont $$ HR1' HR2'

theorem evalTermBinOp_sub_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a - b) = true) :
    C11.evalTermBinOp .sub tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a - b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_add_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a + b) = true) :
    C11.evalTermBinOp .add tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a + b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_mul_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a * b) = true) :
    C11.evalTermBinOp .mul tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a * b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_lt_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) :
    C11.evalTermBinOp .lt tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (if a < b then 1 else 0)) := by
  by_cases h : a < b <;> simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, h]

/-- General separation-logic store rule where LHS and RHS read-only evaluations own disjoint resources `R1`, `R2`. -/
theorem wp_store_ro_sep (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame) (R1 R2 : IProp GF)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff) :
    R1 -∗ R2 -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ev []) (fun v => iprop(⌜v = .loaded newV⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ WritablePointsTo am Eeff p τ 1 newV -∗ WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hwpt hp_eval hv_eval Hcont
  iapply wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks
    (.unseq (.expr a ep []) (.expr a ev []) .empty .empty [] .empty .empty (some (a, τ)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := wp_unseq_store (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ev [])
    (a := a) (τ := τ)
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R2 ∗ WritablePointsTo am Eeff p τ 1 oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [HR1 hp_eval] [HR2 Hwpt hv_eval] [Hcont]
  · iapply hp_eval $$ HR1
  · iapply wpΔ_wand $$ [HR2 hv_eval]
    · iapply hv_eval $$ HR2
    · iintro %v ⟨%hv, HR2'⟩; isplitr; (ipureintro; exact hv); iframe HR2' Hwpt
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hv1, HR1'⟩ ⟨%hv2, HR2', Hwpt'⟩
    subst hv1 hv2
    have hpw1 := fpWithin_readOnly_writes_nil hpl
    have hpw2 := fpWithin_readOnly_writes_nil hpr
    have hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.union, hpw1, hpw2, Footprint.conflicts]
    iapply wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
      hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt'
    iintro !> HwptNew
    dsimp only [finish]
    iapply wp_val
    iapply Hcont $$ HR1' HR2' HwptNew

theorem rep_int_bytes {te : TagEnv} {τi : C11.IntType} {bs : List MemByte} {n : Int}
    (h : C11.Represents te (.int τi) bs (.specified (.int τi n))) : bs = encodeInt τi n := by
  simp only [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux] at h
  exact h.2.2.2

/-- Store rule for self-updates (e.g. `total = total + a[i]`, `i = i + 1`) where the LHS
    evaluates without memory ownership and the RHS reads the updated cell under `Bound.readOnly`. -/
theorem wp_store_self_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame) (R : IProp GF)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff) :
    R -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝)) -∗
    (R -∗ WritablePointsTo am Eeff p τ 1 oldV -∗
      WPΔ (GF := GF) Bound.readOnly E (.expr a ev []) (fun v => iprop(⌜v = .loaded newV⌝ ∗ R ∗ WritablePointsTo am Eeff p τ 1 oldV))) -∗
    (R -∗ WritablePointsTo am Eeff p τ 1 newV -∗ WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR Hwpt hp_eval hv_eval Hcont
  iapply wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks
    (.unseq (.expr a ep []) (.expr a ev []) .empty .empty [] .empty .empty (some (a, τ)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := wp_unseq_store (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ev [])
    (a := a) (τ := τ)
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R ∗ WritablePointsTo am Eeff p τ 1 oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [hp_eval] [HR Hwpt hv_eval] [Hcont]
  · iexact hp_eval
  · iapply hv_eval $$ HR Hwpt
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ %hv1 ⟨%hv2, HR', Hwpt'⟩
    subst hv1 hv2
    have hpw1 := fpWithin_readOnly_writes_nil hpl
    have hpw2 := fpWithin_readOnly_writes_nil hpr
    have hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.union, hpw1, hpw2, Footprint.conflicts]
    iapply wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
      hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt'
    iintro !> HwptNew
    dsimp only [finish]
    iapply wp_val
    iapply Hcont $$ HR' HwptNew

theorem wpΔ_memberShift_ro_sep (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R : IProp GF)
    (hne : bs.length > 0)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p') :
    R -∗ Slice (GF := GF) aid off q am Eeff bs -∗
    (R -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R))) -∗
    (R -∗ Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.memberShift ep tag fld) []) Φ := by
  iintro HR Hs hep HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.memberShift tag fld)) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR hep] [Hs HΦ]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hms' := hms σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hms', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR' Hs'

theorem wpΔ_arrayShift_ro_sep (a : Activation) (ep ei : Term)
    (p p' : PtrVal) (τi : C11.IntType) (idx : Int)
    (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R1 R2 : IProp GF)
    (hne : bs.length > 0)
    (has : ∀ m, C11.requireLive m aid = .ok am → C11.arrayShift G.prog.tagEnv m p idx = .ok p') :
    R1 -∗ R2 -∗ Slice (GF := GF) aid off q am Eeff bs -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ei []) (fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.arrayShift ep ei) []) Φ := by
  iintro HR1 HR2 Hs hep hei HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a .arrayShiftJoin) (ExecExpr.unseqInit (.expr a ep []) (.expr a ei []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ei [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a .arrayShiftJoin) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 hep] [HR2 hei] [Hs HΦ]
  · iapply hep $$ HR1
  · iapply hei $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have has' := has σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr, Val.ofInt, hp, has', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR1' HR2' Hs'

/-- Lift a read-only `WPΔ` expression into plain `WP` inside arbitrary frame stack `ks`. -/
theorem wp_expr_ro (a : Activation) (t : Term) (ks : List Frame) :
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.expr a t []) (fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }})) ⊢
      WP (ExecExpr.expr a t ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks (.expr a t [])
  rw [plugList_expr] at hb
  iapply hb
  iapply C11.IrisLogic.wpΔ_erase $$ H

end ProofHelpers

-- =========================================================================
-- Proof 1: abs_diff.c — General Contract & Adequacy (returns 17)
-- =========================================================================

theorem abs_diff_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = absDiffProg) (a b : Int)
    (ha : C11.inRange tInt a = true) (hb : C11.inRange tInt b = true)
    (hdiff : C11.inRange tInt (if a ≥ b then a - b else b - a) = true) :
    ∀ (Φ : Val → IProp GF),
      Φ (.ofInt tInt (if a ≥ b then a - b else b - a)) ⊢
        WP (ExecExpr.bindParams 0
          [(1, .int tInt, .ofInt tInt a), (2, .int tInt, .ofInt tInt b)] [] 3 [] [])
          @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  let ks : List Frame := []
  intro Φ
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; decide
  have hencA : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt a)) = some (encodeInt tInt a) :=
    encodeObj_int_ok G.prog.tagEnv a ha
  have hencB : C11.encodeObj G.prog.tagEnv (.int tInt) (.specified (.int tInt b)) = some (encodeInt tInt b) :=
    encodeObj_int_ok G.prog.tagEnv b hb
  have hlenA : (encodeInt tInt a).length = 4 := encodeInt_length tInt a
  have hlenB : (encodeInt tInt b).length = 4 := encodeInt_length tInt b
  iintro HΦ
  iapply wp_bindParams_cons 0 1 (.int tInt) (.ofInt tInt a) (.specified (.int tInt a))
    [(2, .int tInt, .ofInt tInt b)] [] 3 ks [] (encodeInt tInt a) rfl (by omega) hencA (by omega)
  iintro !> %aidA %amA %⟨hdurA, horigA, hszA, hroA⟩ #HiA HlA HsA
  iapply wp_bindParams_cons 0 2 (.int tInt) (.ofInt tInt b) (.specified (.int tInt b))
    [] [(1, aidA)] 3 ks [] (encodeInt tInt b) rfl (by omega) hencB (by omega)
  iintro !> %aidB %amB %⟨hdurB, horigB, hszB, hroB⟩ #HiB HlB HsB
  iapply C11.IrisLogic.wp_bindParams_nil_any 0 [(2, aidB), (1, aidA)] 3 ks []
  iintro !>
  let a0 : Activation := ⟨some 0, [], [(2, aidB), (1, aidA)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some absDiffFun := by
    rw [hprog]; rfl
  iapply wp_transfer_enter a0 3 1 absDiffFun absDiffFun.blocks[3] absDiffFun.scopes[0] ks hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [absDiffFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil a0 1 [] (.block 3) ks
  iintro !>
  let a1 : Activation := ⟨some 0, [⟨1, []⟩], [(2, aidB), (1, aidA)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some absDiffFun := by
    rw [hprog]; rfl
  iapply wp_transfer_block a1 3 ks absDiffFun absDiffFun.blocks[3] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_branch a1 3 1 2
    (.binOp .ge tInt (.load (.int tInt) (.localAddr 1)) (.load (.int tInt) (.localAddr 2)))
    ks absDiffFun absDiffFun.blocks[3] hfn1 rfl rfl
  iintro !>
  have hroAf : amA.readOnly = false := by simpa using hroA
  have hroBf : amB.readOnly = false := by simpa using hroB
  have hszA4 : amA.size = 4 := by omega
  have hszB4 : amB.size = 4 := by omega
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  ihave HptA : WritablePointsTo amA (.declared (.int tInt)) (C11.initialDeclaredPtr aidA (.int tInt))
      (.int tInt) 1 (.specified (.int tInt a)) $$ [HsA]
  · iapply slice_int_to_wpt aidA amA a htag hszA4 hroAf ha $$ HsA
  ihave HptB : WritablePointsTo amB (.declared (.int tInt)) (C11.initialDeclaredPtr aidB (.int tInt))
      (.int tInt) 1 (.specified (.int tInt b)) $$ [HsB]
  · iapply slice_int_to_wpt aidB amB b htag hszB4 hroBf hb $$ HsB
  ihave HptA' : PointsTo amA (.declared (.int tInt)) (C11.initialDeclaredPtr aidA (.int tInt))
      (.int tInt) 1 (.specified (.int tInt a)) $$ [HptA]
  · unfold WritablePointsTo; icases HptA with ⟨_, Hp⟩; iexact Hp
  ihave HptB' : PointsTo amB (.declared (.int tInt)) (C11.initialDeclaredPtr aidB (.int tInt))
      (.int tInt) 1 (.specified (.int tInt b)) $$ [HptB]
  · unfold WritablePointsTo; icases HptB with ⟨_, Hp⟩; iexact Hp
  have hge_eval : C11.evalTermBinOp .ge tInt (.ofInt tInt a) (.ofInt tInt b) =
      .ok (.ofInt tInt (if a ≥ b then 1 else 0)) := by
    by_cases h : a ≥ b
    · simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, tInt, h]
      exact ⟨⟨⟨ha, hb⟩, ha⟩, hb⟩
    · simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, tInt, h]
      exact ⟨⟨⟨ha, hb⟩, ha⟩, hb⟩
  have hloadA : ∀ Q, Q -∗
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a1 (.localAddr 1) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidA (.int tInt))⌝ ∗ Q)) := by
    intro Q; iintro HQ
    iapply wpΔ_localAddr_ro a1 1 absDiffFun aidA (.int tInt) hfn1 rfl rfl
    isplitr; · ipureintro; rfl
    · iexact HQ
  have hloadB : ∀ Q, Q -∗
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a1 (.localAddr 2) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidB (.int tInt))⌝ ∗ Q)) := by
    intro Q; iintro HQ
    iapply wpΔ_localAddr_ro a1 2 absDiffFun aidB (.int tInt) hfn1 rfl rfl
    isplitr; · ipureintro; rfl
    · iexact HQ
  iapply wp_expr_ro a1 _ (.stmt a1 (.branch 1 2) :: ks)
  iapply wpΔ_binOp_ro a1 .ge tInt _ _ (.ofInt tInt a) (.ofInt tInt b)
    (.ofInt tInt (if a ≥ b then 1 else 0)) _ _ hge_eval $$ HptA' HptB'
    [ ] [ ] [HΦ HlA HlB]
  · iintro Hp
    iapply wpΔ_load_int_ro a1 amA (.declared (.int tInt)) _ a 1 _ hloadA $$ Hp
    iintro Hp'; isplitr; · ipureintro; rfl
    · iexact Hp'
  · iintro Hp
    iapply wpΔ_load_int_ro a1 amB (.declared (.int tInt)) _ b 1 _ hloadB $$ Hp
    iintro Hp'; isplitr; · ipureintro; rfl
    · iexact Hp'
  · iintro HpA HpB
    by_cases hcmp : a ≥ b
    · simp only [hcmp, ↓reduceIte] at hdiff ⊢
      dsimp only [finish]
      iapply wp_resume_branch_true a1 1 2 (.ofInt tInt 1) ks (fun _ => rfl)
      iintro !>
      iapply wp_transfer_block a1 1 ks absDiffFun absDiffFun.blocks[1] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a1 1 _ ks absDiffFun absDiffFun.blocks[1] hfn1 rfl rfl
      iintro !>
      have hsub : C11.evalTermBinOp .sub tInt (.ofInt tInt a) (.ofInt tInt b) =
          .ok (.ofInt tInt (a - b)) := evalTermBinOp_sub_int a b ha hb hdiff
      iapply wp_expr_ro a1 _ (.stmt a1 .ret :: ks)
      iapply wpΔ_binOp_ro a1 .sub tInt _ _ (.ofInt tInt a) (.ofInt tInt b)
        (.ofInt tInt (a - b)) _ _ hsub $$ HpA HpB [] [] [HΦ HlA HlB]
      · iintro Hp
        iapply wpΔ_load_int_ro a1 amA (.declared (.int tInt)) _ a 1 _ hloadA $$ Hp
        iintro Hp'; isplitr; · ipureintro; rfl
        · iexact Hp'
      · iintro Hp
        iapply wpΔ_load_int_ro a1 amB (.declared (.int tInt)) _ b 1 _ hloadB $$ Hp
        iintro Hp'; isplitr; · ipureintro; rfl
        · iexact Hp'
      · iintro HpA' HpB'
        dsimp only [finish]
        iapply wp_resume_stmt_ret
        iintro !>
        iapply wp_transfer_pop_empty a1 1 [] (.ret (.ofInt tInt (a - b))) ks absDiffFun [] hfn1 rfl rfl (Nat.zero_lt_one)
        iintro !>
        iapply wp_transfer_ret_param a0 2 aidB [(1, aidA)] (.ofInt tInt (a - b)) ks absDiffFun (.int tInt) amB (.declared (.int tInt)) (by omega) hfn0 rfl rfl
          $$ [HlB] [HpB']
        · unfold C11.IrisLogic.stackAlloc; iexists aidB, amB; isplitr; · ipureintro; exact ⟨rfl, hdurB, horigB, hroBf⟩
          · iframe HiB HlB
        · iapply wpt_int_to_fullBlock aidB amB (.declared (.int tInt)) b htag hszB4; unfold WritablePointsTo; isplitr; · ipureintro; exact hroBf
          · iexact HpB'
        · iintro !>
          iapply wp_transfer_ret_param ⟨some 0, [], [(1, aidA)]⟩ 1 aidA [] (.ofInt tInt (a - b)) ks absDiffFun (.int tInt) amA (.declared (.int tInt)) (by omega) hfn0 rfl rfl
            $$ [HlA] [HpA']
          · unfold C11.IrisLogic.stackAlloc; iexists aidA, amA; isplitr; · ipureintro; exact ⟨rfl, hdurA, horigA, hroAf⟩
            · iframe HiA HlA
          · iapply wpt_int_to_fullBlock aidA amA (.declared (.int tInt)) a htag hszA4; unfold WritablePointsTo; isplitr; · ipureintro; exact hroAf
            · iexact HpA'
          · iintro !>
            iapply wp_transfer_ret_done ⟨some 0, [], []⟩ (.ofInt tInt (a - b)) ks rfl rfl
            iintro !>
            dsimp only [ks, finish]
            iapply wp_val
            iexact HΦ
    · simp only [hcmp, ↓reduceIte] at hdiff ⊢
      dsimp only [finish]
      iapply wp_resume_branch_false a1 1 2 (.ofInt tInt 0) ks (fun _ => rfl)
      iintro !>
      iapply wp_transfer_block a1 2 ks absDiffFun absDiffFun.blocks[2] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some a1 2 _ ks absDiffFun absDiffFun.blocks[2] hfn1 rfl rfl
      iintro !>
      have hsub : C11.evalTermBinOp .sub tInt (.ofInt tInt b) (.ofInt tInt a) =
          .ok (.ofInt tInt (b - a)) := evalTermBinOp_sub_int b a hb ha hdiff
      iapply wp_expr_ro a1 _ (.stmt a1 .ret :: ks)
      iapply wpΔ_binOp_ro a1 .sub tInt _ _ (.ofInt tInt b) (.ofInt tInt a)
        (.ofInt tInt (b - a)) _ _ hsub $$ HpB HpA [] [] [HΦ HlA HlB]
      · iintro Hp
        iapply wpΔ_load_int_ro a1 amB (.declared (.int tInt)) _ b 1 _ hloadB $$ Hp
        iintro Hp'; isplitr; · ipureintro; rfl
        · iexact Hp'
      · iintro Hp
        iapply wpΔ_load_int_ro a1 amA (.declared (.int tInt)) _ a 1 _ hloadA $$ Hp
        iintro Hp'; isplitr; · ipureintro; rfl
        · iexact Hp'
      · iintro HpB' HpA'
        dsimp only [finish]
        iapply wp_resume_stmt_ret
        iintro !>
        iapply wp_transfer_pop_empty a1 1 [] (.ret (.ofInt tInt (b - a))) ks absDiffFun [] hfn1 rfl rfl (Nat.zero_lt_one)
        iintro !>
        iapply wp_transfer_ret_param a0 2 aidB [(1, aidA)] (.ofInt tInt (b - a)) ks absDiffFun (.int tInt) amB (.declared (.int tInt)) (by omega) hfn0 rfl rfl
          $$ [HlB] [HpB']
        · unfold C11.IrisLogic.stackAlloc; iexists aidB, amB; isplitr; · ipureintro; exact ⟨rfl, hdurB, horigB, hroBf⟩
          · iframe HiB HlB
        · iapply wpt_int_to_fullBlock aidB amB (.declared (.int tInt)) b htag hszB4; unfold WritablePointsTo; isplitr; · ipureintro; exact hroBf
          · iexact HpB'
        · iintro !>
          iapply wp_transfer_ret_param ⟨some 0, [], [(1, aidA)]⟩ 1 aidA [] (.ofInt tInt (b - a)) ks absDiffFun (.int tInt) amA (.declared (.int tInt)) (by omega) hfn0 rfl rfl
            $$ [HlA] [HpA']
          · unfold C11.IrisLogic.stackAlloc; iexists aidA, amA; isplitr; · ipureintro; exact ⟨rfl, hdurA, horigA, hroAf⟩
            · iframe HiA HlA
          · iapply wpt_int_to_fullBlock aidA amA (.declared (.int tInt)) a htag hszA4; unfold WritablePointsTo; isplitr; · ipureintro; exact hroAf
            · iexact HpA'
          · iintro !>
            iapply wp_transfer_ret_done ⟨some 0, [], []⟩ (.ofInt tInt (b - a)) ks rfl rfl
            iintro !>
            dsimp only [ks, finish]
            iapply wp_val
            iexact HΦ

theorem abs_diff_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState absDiffProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain absDiffProg) σ0 (fun v _ => v = .ofInt tInt 17) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S absDiffProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, absDiffMainFun) := by rw [hprog]; rfl
  have hlkA : C11.lookupFunByName G.prog "abs_diff" = some (0, absDiffFun) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct Activation.empty "main" 1 absDiffMainFun none [] hlkM rfl rfl
  iintro !>
  dsimp only [absDiffMainFun]
  iapply C11.IrisLogic.wp_bindParams_nil_any 1 [] 1 [Frame.call Activation.empty] []
  iintro !>
  let am0 : Activation := ⟨some 1, [], []⟩
  have hfnM0 : am0.fn.bind (C11.lookupFunById G.prog) = some absDiffMainFun := by rw [hprog]; rfl
  iapply wp_transfer_enter am0 1 2 absDiffMainFun absDiffMainFun.blocks[1] absDiffMainFun.scopes[0] [Frame.call Activation.empty] hfnM0 rfl rfl rfl rfl
  iintro !>
  simp only [absDiffMainFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil am0 2 [] (.block 1) [Frame.call Activation.empty]
  iintro !>
  let am1 : Activation := ⟨some 1, [⟨2, []⟩], []⟩
  have hfnM1 : am1.fn.bind (C11.lookupFunById G.prog) = some absDiffMainFun := by rw [hprog]; rfl
  iapply wp_transfer_block am1 1 [Frame.call Activation.empty] absDiffMainFun absDiffMainFun.blocks[1] hfnM1 rfl rfl
  iintro !>
  iapply wp_stmt_ret_some am1 1 _ [Frame.call Activation.empty] absDiffMainFun absDiffMainFun.blocks[1] hfnM1 rfl rfl
  iintro !>
  let kRet := Frame.stmt am1 .ret
  let kOut := Frame.call Activation.empty
  iapply wp_call2_ro am1 "abs_diff" 0 absDiffFun
    (.val (.ofInt tInt 10)) (.val (.ofInt tInt 27))
    (.ofInt tInt 10) (.ofInt tInt 27) iprop(True) iprop(True) [kRet, kOut] hlkA
    (by iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial)
    (by iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial)
    rfl
  · itrivial
  · itrivial
  · iintro _ _
    have hbl := C11.IrisLogic.wp_bind_list (s := Iris.Stuckness.NotStuck) (E := ⊤)
      (Φ := fun v => iprop(⌜v = .ofInt tInt 17⌝))
      [Frame.call am1, kRet, kOut]
      (ExecExpr.bindParams 0 [(1, .int tInt, .ofInt tInt 10), (2, .int tInt, .ofInt tInt 27)] [] 3 [] [])
    rw [C11.IrisLogic.plugList_bindParams] at hbl
    simp only [absDiffFun, List.zip, List.map, List.zipWith]
    iapply hbl
    iapply abs_diff_spec hprog 10 27 (by decide) (by decide) (by decide)
      (fun v => iprop(WP (finish v [Frame.call am1, kRet, kOut]) @ Iris.Stuckness.NotStuck; ⊤ {{ v, ⌜v = .ofInt tInt 17⌝ }}))
    dsimp only [finish]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish, kRet]
    iapply wp_resume_stmt_ret
    iintro !>
    have h17 : (if (10 : Int) ≥ 27 then (10 : Int) - 27 else 27 - 10) = 17 := by decide
    simp only [h17]
    iapply wp_transfer_pop_empty am1 2 [] (.ret (.ofInt tInt 17)) [kOut] absDiffMainFun [] hfnM1 rfl rfl (Nat.zero_lt_one)
    iintro !>
    iapply wp_transfer_ret_done am0 (.ofInt tInt 17) [kOut] rfl rfl
    iintro !>
    dsimp only [finish, kOut]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish]
    iapply wp_val
    ipureintro; rfl

-- =========================================================================
-- Proof 2: swap_ints.c — Separation-Logic `swap` Spec & Adequacy (3111)
-- =========================================================================

theorem swap_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = swapIntsProg)
    (amA amB : AllocMeta) (EeffA EeffB : EffTypeState) (pA pB : PtrVal) (vA vB : Int)
    (hvA : C11.inRange tInt vA = true) (hvB : C11.inRange tInt vB = true)
    (hncA : ∀ aid dom idx, pA = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv amA.origin (C11.accessPathOf dom idx) = false)
    (hncB : ∀ aid dom idx, pB = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv amB.origin (C11.accessPathOf dom idx) = false)
    (heffA : ∀ (σ₁ : State) aid dom idx off, pA = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some EeffA →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amA
        (C11.accessPathOf dom idx) off (.int tInt) = .ok EeffA)
    (heffB : ∀ (σ₁ : State) aid dom idx off, pB = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some EeffB →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amB
        (C11.accessPathOf dom idx) off (.int tInt) = .ok EeffB) :
    ∀ (Φ : Val → IProp GF),
      WritablePointsTo (GF := GF) amA EeffA pA (.int tInt) 1 (.specified (.int tInt vA)) -∗
      WritablePointsTo (GF := GF) amB EeffB pB (.int tInt) 1 (.specified (.int tInt vB)) -∗
      (WritablePointsTo amA EeffA pA (.int tInt) 1 (.specified (.int tInt vB)) -∗
       WritablePointsTo amB EeffB pB (.int tInt) 1 (.specified (.int tInt vA)) -∗
       Φ .unit) -∗
      WP (ExecExpr.bindParams 0
        [(1, pInt, .ofPtr pA), (2, pInt, .ofPtr pB)] [] 3 [] [])
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  intro Φ
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; decide
  have hsz8 : C11.sizeof G.prog.tagEnv pInt = 8 := by rw [hprog]; decide
  have hal8 : C11.alignof G.prog.tagEnv pInt = 8 := by rw [hprog]; decide
  have hencPA : C11.encodeObj G.prog.tagEnv pInt (.specified (.ptr pA)) = some (C11.encodePtr pA) :=
    encodeObj_ptr_ok G.prog.tagEnv (.int tInt) pA
  have hencPB : C11.encodeObj G.prog.tagEnv pInt (.specified (.ptr pB)) = some (C11.encodePtr pB) :=
    encodeObj_ptr_ok G.prog.tagEnv (.int tInt) pB
  have hlenPA : (C11.encodePtr pA).length = 8 := C11.encodePtr_length pA
  have hlenPB : (C11.encodePtr pB).length = 8 := C11.encodePtr_length pB
  iintro HwA HwB HΦ
  iapply wp_bindParams_cons 0 1 pInt (.ofPtr pA) (.specified (.ptr pA))
    [(2, pInt, .ofPtr pB)] [] 3 [] [] (C11.encodePtr pA) rfl (by omega) hencPA (by omega)
  iintro !> %aidPA %amPA %⟨hdurPA, horigPA, hszPA, hroPA⟩ #HiPA HlPA HsPA
  iapply wp_bindParams_cons 0 2 pInt (.ofPtr pB) (.specified (.ptr pB))
    [] [(1, aidPA)] 3 [] [] (C11.encodePtr pB) rfl (by omega) hencPB (by omega)
  iintro !> %aidPB %amPB %⟨hdurPB, horigPB, hszPB, hroPB⟩ #HiPB HlPB HsPB
  iapply C11.IrisLogic.wp_bindParams_nil_any 0 [(2, aidPB), (1, aidPA)] 3 [] []
  iintro !>
  let a0 : Activation := ⟨some 0, [], [(2, aidPB), (1, aidPA)]⟩
  have hfn0 : a0.fn.bind (C11.lookupFunById G.prog) = some swapFun := by rw [hprog]; rfl
  iapply wp_transfer_enter a0 3 1 swapFun swapFun.blocks[3] swapFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [swapFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons a0 1 3 (.int tInt) [] [] (.block 3) [] (by omega)
  iintro !> %aidT %amT %⟨hdurT, horigT, hszT, halT, hroT⟩ HsaT HsT
  iapply wp_enterScope_nil a0 1 [(3, aidT)] (.block 3) []
  iintro !>
  let a1 : Activation := ⟨some 0, [⟨1, [(3, aidT)]⟩], [(2, aidPB), (1, aidPA)]⟩
  have hfn1 : a1.fn.bind (C11.lookupFunById G.prog) = some swapFun := by rw [hprog]; rfl
  iapply wp_transfer_block a1 3 [] swapFun swapFun.blocks[3] hfn1 rfl rfl
  iintro !>
  -- Block 3: int tmp = *a;
  iapply wp_stmt_init a1 3 2 3 _ [] swapFun swapFun.blocks[3] hfn1 rfl rfl
  iintro !>
  have hroPAf : amPA.readOnly = false := by simpa using hroPA
  have hroPBf : amPB.readOnly = false := by simpa using hroPB
  have hszPA8 : amPA.size = 8 := by omega
  have hszPB8 : amPB.size = 8 := by omega
  have hszT4 : amT.size = 4 := by omega
  ihave HwPA : WritablePointsTo amPA (.declared pInt) (C11.initialDeclaredPtr aidPA pInt)
      pInt 1 (.specified (.ptr pA)) $$ [HsPA]
  · iapply slice_ptr_to_wpt aidPA amPA (.int tInt) pA hsz8 hal8 hszPA8 hroPAf $$ HsPA
  ihave HwPB : WritablePointsTo amPB (.declared pInt) (C11.initialDeclaredPtr aidPB pInt)
      pInt 1 (.specified (.ptr pB)) $$ [HsPB]
  · iapply slice_ptr_to_wpt aidPB amPB (.int tInt) pB hsz8 hal8 hszPB8 hroPBf $$ HsPB
  ihave HpPA : PointsTo amPA (.declared pInt) (C11.initialDeclaredPtr aidPA pInt) pInt 1 (.specified (.ptr pA)) $$ [HwPA]
  · unfold WritablePointsTo; icases HwPA with ⟨_, Hp⟩; iexact Hp
  ihave HpPB : PointsTo amPB (.declared pInt) (C11.initialDeclaredPtr aidPB pInt) pInt 1 (.specified (.ptr pB)) $$ [HwPB]
  · unfold WritablePointsTo; icases HwPB with ⟨_, Hp⟩; iexact Hp
  have hrA_and : ∀ {Q : IProp GF}, WritablePointsTo (GF := GF) amA EeffA pA (.int tInt) 1 (.specified (.int tInt vA)) -∗
      (⌜amA.readOnly = false⌝ -∗ PointsTo amA EeffA pA (.int tInt) 1 (.specified (.int tInt vA)) -∗ Q) -∗ Q := by
    intro Q; unfold WritablePointsTo; iintro ⟨%h, Hp⟩ H; iapply H $$ %h Hp
  have hrB_and : ∀ {Q : IProp GF}, WritablePointsTo (GF := GF) amB EeffB pB (.int tInt) 1 (.specified (.int tInt vB)) -∗
      (⌜amB.readOnly = false⌝ -∗ PointsTo amB EeffB pB (.int tInt) 1 (.specified (.int tInt vB)) -∗ Q) -∗ Q := by
    intro Q; unfold WritablePointsTo; iintro ⟨%h, Hp⟩ H; iapply H $$ %h Hp
  iapply hrA_and $$ HwA; iintro %hrA HpA
  iapply hrB_and $$ HwB; iintro %hrB HpB
  have haddrPA : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a1 (.localAddr 1) [])
      (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidPA pInt)⌝ ∗ Q)) := by
    intro Q; iintro HQ; iapply wpΔ_localAddr_ro a1 1 swapFun aidPA pInt hfn1 rfl rfl
    isplitr; (ipureintro; rfl); iexact HQ
  have haddrPB : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a1 (.localAddr 2) [])
      (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidPB pInt)⌝ ∗ Q)) := by
    intro Q; iintro HQ; iapply wpΔ_localAddr_ro a1 2 swapFun aidPB pInt hfn1 rfl rfl
    isplitr; (ipureintro; rfl); iexact HQ
  have haddrT : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a1 (.localAddr 3) [])
      (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidT (.int tInt))⌝ ∗ Q)) := by
    intro Q; iintro HQ; iapply wpΔ_localAddr_ro a1 3 swapFun aidT (.int tInt) hfn1 rfl rfl
    isplitr; (ipureintro; rfl); iexact HQ
  have hload_int_deref : ∀ (aidP : AllocId) (amP : AllocMeta) (didP : C11.DeclId)
      (pT : PtrVal) (amT : AllocMeta) (EeffT : EffTypeState) (vT : Int),
      C11.lookupSlot a1 didP = some aidP →
      C11.lookupDeclType swapFun didP = some pInt →
      PointsTo (GF := GF) amP (.declared pInt) (C11.initialDeclaredPtr aidP pInt) pInt 1 (.specified (.ptr pT)) ∗
      PointsTo (GF := GF) amT EeffT pT (.int tInt) 1 (.specified (.int tInt vT)) ⊢
      C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤
        (.expr a1 (.load (.int tInt) (.load pInt (.localAddr didP))) [])
        (fun v => iprop(⌜v = .loaded (.specified (.int tInt vT))⌝ ∗
          PointsTo amP (.declared pInt) (C11.initialDeclaredPtr aidP pInt) pInt 1 (.specified (.ptr pT)) ∗
          PointsTo amT EeffT pT (.int tInt) 1 (.specified (.int tInt vT)))) := by
    intro aidP amP didP pT amT EeffT vT hslotP htyP
    iintro ⟨HpP, HpT⟩
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(⌜v = .loaded (.specified (.int tInt vT))⌝ ∗
        PointsTo amP (.declared pInt) (C11.initialDeclaredPtr aidP pInt) pInt 1 (.specified (.ptr pT)) ∗
        PointsTo amT EeffT pT (.int tInt) 1 (.specified (.int tInt vT))))
      (.expr a1 (.load (.int tInt))) (.expr a1 (.load pInt (.localAddr didP)) [])
    dsimp only [plug, List.nil_append] at hb
    iapply hb
    iapply (C11.IrisLogic.wpΔ_wand (Φ := fun v => iprop(⌜v = .ofPtr pT⌝ ∗
        PointsTo amP (.declared pInt) (C11.initialDeclaredPtr aidP pInt) pInt 1 (.specified (.ptr pT))))) $$ [HpP] [HpT]
    · iapply wpΔ_load_ptr_ro a1 amP (.declared pInt) _ pT (.int tInt) 1 _
        (fun Q => by
          iintro HQ
          iapply wpΔ_localAddr_ro a1 didP swapFun aidP pInt hfn1 hslotP htyP
          isplitr; (ipureintro; rfl); iexact HQ) $$ HpP
      iintro HpP'; isplitr; (ipureintro; rfl); iexact HpP'
    · iintro %v ⟨%hv, HpP'⟩
      subst hv
      iapply C11.IrisLogic.wpΔ_load_int a1 amT EeffT pT tInt 1 vT [] $$ HpT
      iintro !> HpT'
      dsimp only [finish]
      iapply C11.IrisLogic.wpΔ_val
      isplitr; (ipureintro; rfl); iframe HpP' HpT'
  have hencA := encodeObj_int_ok G.prog.tagEnv vA hvA
  have hencB := encodeObj_int_ok G.prog.tagEnv vB hvB
  have hlenA : (encodeInt tInt vA).length = 4 := encodeInt_length tInt vA
  have hlenB : (encodeInt tInt vB).length = 4 := encodeInt_length tInt vB
  have hrepA := represents_int_ok G.prog.tagEnv vA hvA
  have hrepB := represents_int_ok G.prog.tagEnv vB hvB
  -- Block 3: int tmp = *a;
  iapply wp_expr_ro a1 _ [.stmt a1 (.initDecl 3 2)]
  iapply C11.IrisLogic.wpΔ_wand $$ [HpPA HpA] [HΦ HsaT HsT HpPB HpB HlPA HlPB]
  · iapply hload_int_deref aidPA amPA 1 pA amA EeffA vA rfl rfl $$ [HpPA HpA]
    iframe HpPA HpA
  · iintro %v ⟨%hv, HpPA', HpA'⟩
    subst hv
    dsimp only [finish]
    iapply wp_resume_initDecl a1 3 2 swapFun aidT amT (.int tInt)
      (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
      (encodeInt tInt vA) (.specified (.int tInt vA)) []
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hsz4, hszT4]) hencA (by omega) $$ HsT
    iintro !> HsT'
    ihave HwT : WritablePointsTo amT (.declared (.int tInt)) (C11.initialDeclaredPtr aidT (.int tInt))
        (.int tInt) 1 (.specified (.int tInt vA)) $$ [HsT']
    · iapply slice_int_to_wpt aidT amT vA htag hszT4 hroT hvA $$ HsT'
    have hrT_and : ∀ {Q : IProp GF}, WritablePointsTo (GF := GF) amT (.declared (.int tInt))
        (C11.initialDeclaredPtr aidT (.int tInt)) (.int tInt) 1 (.specified (.int tInt vA)) -∗
        (⌜amT.readOnly = false⌝ -∗ PointsTo amT (.declared (.int tInt))
          (C11.initialDeclaredPtr aidT (.int tInt)) (.int tInt) 1 (.specified (.int tInt vA)) -∗ Q) -∗ Q := by
      intro Q; unfold WritablePointsTo; iintro ⟨%h, Hp⟩ H; iapply H $$ %h Hp
    iapply wp_transfer_block a1 2 [] swapFun swapFun.blocks[2] hfn1 rfl rfl
    iintro !>
    -- Block 2: *a = *b;
    iapply wp_stmt_eval a1 2 1 _ [] swapFun swapFun.blocks[2] hfn1 rfl rfl
    iintro !>
    ihave HwA' : WritablePointsTo amA EeffA pA (.int tInt) 1 (.specified (.int tInt vA)) $$ [HpA']
    · unfold WritablePointsTo; isplitr; (ipureintro; exact hrA); iexact HpA'
    iapply wp_store_ro_sep a1 amA EeffA pA (.int tInt) (.specified (.int tInt vA)) (.specified (.int tInt vB))
      (encodeInt tInt vB) (.load pInt (.localAddr 1)) (.load (.int tInt) (.load pInt (.localAddr 2)))
      [.stmt a1 (.next 1)]
      (PointsTo amPA (.declared pInt) (C11.initialDeclaredPtr aidPA pInt) pInt 1 (.specified (.ptr pA)))
      iprop(PointsTo amPB (.declared pInt) (C11.initialDeclaredPtr aidPB pInt) pInt 1 (.specified (.ptr pB)) ∗
            PointsTo amB EeffB pB (.int tInt) 1 (.specified (.int tInt vB)))
      hncA hencB (by omega) hrepB heffA $$ HpPA' [HpPB HpB] HwA' [] []
      [HΦ HsaT HwT HlPA HlPB]
    · iframe HpPB HpB
    · iintro Hp; iapply wpΔ_load_ptr_ro a1 amPA (.declared pInt) _ pA (.int tInt) 1 _ haddrPA $$ Hp
      iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
    · iintro Hpair; iapply hload_int_deref aidPB amPB 2 pB amB EeffB vB rfl rfl $$ Hpair
    · iintro HpPA'' ⟨HpPB', HpB'⟩ HwA''
      dsimp only [finish]
      iapply wp_resume_stmt_next
      iintro !>
      iapply wp_transfer_block a1 1 [] swapFun swapFun.blocks[1] hfn1 rfl rfl
      iintro !>
      -- Block 1: *b = tmp;
      iapply wp_stmt_eval a1 1 0 _ [] swapFun swapFun.blocks[1] hfn1 rfl rfl
      iintro !>
      ihave HwB' : WritablePointsTo amB EeffB pB (.int tInt) 1 (.specified (.int tInt vB)) $$ [HpB']
      · unfold WritablePointsTo; isplitr; (ipureintro; exact hrB); iexact HpB'
      iapply hrT_and $$ HwT; iintro %hrT HpT
      iapply wp_store_ro_sep a1 amB EeffB pB (.int tInt) (.specified (.int tInt vB)) (.specified (.int tInt vA))
        (encodeInt tInt vA) (.load pInt (.localAddr 2)) (.load (.int tInt) (.localAddr 3))
        [.stmt a1 (.next 0)] _ _ hncB hencA (by omega) hrepA heffB $$ HpPB' HpT HwB' [] []
        [HΦ HsaT HwA'' HpPA'' HlPA HlPB]
      · iintro Hp; iapply wpΔ_load_ptr_ro a1 amPB (.declared pInt) _ pB (.int tInt) 1 _ haddrPB $$ Hp
        iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
      · iintro Hp; iapply wpΔ_load_int_ro a1 amT (.declared (.int tInt)) _ vA 1 _ haddrT $$ Hp
        iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
      · iintro HpPB'' HpT' HwB''
        dsimp only [finish]
        iapply wp_resume_stmt_next
        iintro !>
        iapply wp_transfer_pop_slot a1 1 3 aidT [] [] (.block 0) [] swapFun [] (.int tInt) amT (.declared (.int tInt))
          (by omega) hfn1 rfl rfl (Nat.zero_lt_one) $$ HsaT [HpT']
        · iapply wpt_int_to_fullBlock aidT amT (.declared (.int tInt)) vA htag hszT4
          unfold WritablePointsTo; isplitr; (ipureintro; exact hrT); iexact HpT'
        · iintro !>
          iapply wp_transfer_pop_empty ⟨some 0, [⟨1, []⟩], [(2, aidPB), (1, aidPA)]⟩ 1 [] (.block 0) [] swapFun []
            hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply wp_transfer_block a0 0 [] swapFun swapFun.blocks[0] hfn0 rfl rfl
          iintro !>
          -- Block 0: return;
          iapply wp_stmt_ret_none a0 0 [] swapFun swapFun.blocks[0] hfn0 rfl rfl
          iintro !>
          iapply wp_transfer_ret_param a0 2 aidPB [(1, aidPA)] .unit [] swapFun pInt amPB (.declared pInt)
            (by omega) hfn0 rfl rfl $$ [HlPB] [HpPB'']
          · unfold C11.IrisLogic.stackAlloc; iexists aidPB, amPB; isplitr; (ipureintro; exact ⟨rfl, hdurPB, horigPB, hroPBf⟩); iframe HiPB HlPB
          · iapply wpt_ptr_to_fullBlock aidPB amPB (.int tInt) pB hsz8 hszPB8
            unfold WritablePointsTo; isplitr; (ipureintro; exact hroPBf); iexact HpPB''
          · iintro !>
            iapply wp_transfer_ret_param ⟨some 0, [], [(1, aidPA)]⟩ 1 aidPA [] .unit [] swapFun pInt amPA (.declared pInt)
              (by omega) hfn0 rfl rfl $$ [HlPA] [HpPA'']
            · unfold C11.IrisLogic.stackAlloc; iexists aidPA, amPA; isplitr; (ipureintro; exact ⟨rfl, hdurPA, horigPA, hroPAf⟩); iframe HiPA HlPA
            · iapply wpt_ptr_to_fullBlock aidPA amPA (.int tInt) pA hsz8 hszPA8
              unfold WritablePointsTo; isplitr; (ipureintro; exact hroPAf); iexact HpPA''
            · iintro !>
              iapply wp_transfer_ret_done ⟨some 0, [], []⟩ .unit [] rfl rfl
              iintro !>
              dsimp only [finish]
              iapply wp_val
              iapply HΦ $$ HwA'' HwB''

theorem swap_ints_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState swapIntsProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain swapIntsProg) σ0 (fun v _ => v = .ofInt tInt 3111) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S swapIntsProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; decide
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, swapMainFun) := by rw [hprog]; rfl
  have hlkS : C11.lookupFunByName G.prog "swap" = some (0, swapFun) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct Activation.empty "main" 1 swapMainFun none [] hlkM rfl rfl
  iintro !>
  dsimp only [swapMainFun]
  iapply C11.IrisLogic.wp_bindParams_nil_any 1 [] 4 [Frame.call Activation.empty] []
  iintro !>
  let am0 : Activation := ⟨some 1, [], []⟩
  have hfnM0 : am0.fn.bind (C11.lookupFunById G.prog) = some swapMainFun := by rw [hprog]; rfl
  let kOut := Frame.call Activation.empty
  iapply wp_transfer_enter am0 4 2 swapMainFun swapMainFun.blocks[4] swapMainFun.scopes[0] [kOut] hfnM0 rfl rfl rfl rfl
  iintro !>
  simp only [swapMainFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons am0 2 10 (.int tInt) [(11, .int tInt)] [] (.block 4) [kOut] (by omega)
  iintro !> %aidX %amX %⟨hdurX, horigX, hszX, halX, hroX⟩ HsaX HsX
  iapply wp_enterScope_cons am0 2 11 (.int tInt) [] [(10, aidX)] (.block 4) [kOut] (by omega)
  iintro !> %aidY %amY %⟨hdurY, horigY, hszY, halY, hroY⟩ HsaY HsY
  iapply wp_enterScope_nil am0 2 [(11, aidY), (10, aidX)] (.block 4) [kOut]
  iintro !>
  let am1 : Activation := ⟨some 1, [⟨2, [(11, aidY), (10, aidX)]⟩], []⟩
  have hfnM1 : am1.fn.bind (C11.lookupFunById G.prog) = some swapMainFun := by rw [hprog]; rfl
  have hszX4 : amX.size = 4 := by omega
  have hszY4 : amY.size = 4 := by omega
  iapply wp_transfer_block am1 4 [kOut] swapMainFun swapMainFun.blocks[4] hfnM1 rfl rfl
  iintro !>
  -- Block 4: int x = 11;
  iapply wp_stmt_init am1 4 3 10 _ [kOut] swapMainFun swapMainFun.blocks[4] hfnM1 rfl rfl
  iintro !>
  iapply wp_term_val am1 (.ofInt tInt 11) _
  iintro !>
  dsimp only [finish]
  have hlen11 : (encodeInt tInt 11).length = 4 := encodeInt_length tInt 11
  have hlen31 : (encodeInt tInt 31).length = 4 := encodeInt_length tInt 31
  dsimp only [finish, Val.ofInt]
  iapply wp_resume_initDecl am1 10 3 swapMainFun aidX amX (.int tInt)
    (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
    (encodeInt tInt 11) (.specified (.int tInt 11)) [kOut]
    hfnM1 rfl rfl (by omega) (by omega) (by omega) (by simp [hsz4, hszX4])
    (encodeObj_int_ok G.prog.tagEnv 11 (by decide)) (by rw [hlen11]; omega) $$ HsX
  iintro !> HsX'
  iapply wp_transfer_block am1 3 [kOut] swapMainFun swapMainFun.blocks[3] hfnM1 rfl rfl
  iintro !>
  -- Block 3: int y = 31;
  iapply wp_stmt_init am1 3 2 11 _ [kOut] swapMainFun swapMainFun.blocks[3] hfnM1 rfl rfl
  iintro !>
  iapply wp_term_val am1 (.ofInt tInt 31) _
  iintro !>
  dsimp only [finish, Val.ofInt]
  iapply wp_resume_initDecl am1 11 2 swapMainFun aidY amY (.int tInt)
    (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
    (encodeInt tInt 31) (.specified (.int tInt 31)) [kOut]
    hfnM1 rfl rfl (by omega) (by omega) (by omega) (by simp [hsz4, hszY4])
    (encodeObj_int_ok G.prog.tagEnv 31 (by decide)) (by rw [hlen31]; omega) $$ HsY
  iintro !> HsY'
  ihave HwX : WritablePointsTo amX (.declared (.int tInt)) (C11.initialDeclaredPtr aidX (.int tInt))
      (.int tInt) 1 (.specified (.int tInt 11)) $$ [HsX']
  · iapply slice_int_to_wpt aidX amX 11 htag hszX4 hroX (by decide) $$ HsX'
  ihave HwY : WritablePointsTo amY (.declared (.int tInt)) (C11.initialDeclaredPtr aidY (.int tInt))
      (.int tInt) 1 (.specified (.int tInt 31)) $$ [HsY']
  · iapply slice_int_to_wpt aidY amY 31 htag hszY4 hroY (by decide) $$ HsY'
  iapply wp_transfer_block am1 2 [kOut] swapMainFun swapMainFun.blocks[2] hfnM1 rfl rfl
  iintro !>
  -- Block 2: swap(&x, &y);
  iapply wp_stmt_eval am1 2 1 _ [kOut] swapMainFun swapMainFun.blocks[2] hfnM1 rfl rfl
  iintro !>
  let kN1 := Frame.stmt am1 (.next 1)
  iapply wp_call2_ro am1 "swap" 0 swapFun (.localAddr 10) (.localAddr 11)
    (.ofPtr (C11.initialDeclaredPtr aidX (.int tInt))) (.ofPtr (C11.initialDeclaredPtr aidY (.int tInt)))
    iprop(True) iprop(True) [kN1, kOut] hlkS
    (by iintro _; iapply wpΔ_localAddr_ro am1 10 swapMainFun aidX (.int tInt) hfnM1 rfl rfl; isplitr; (ipureintro; rfl); itrivial)
    (by iintro _; iapply wpΔ_localAddr_ro am1 11 swapMainFun aidY (.int tInt) hfnM1 rfl rfl; isplitr; (ipureintro; rfl); itrivial)
    rfl
  · itrivial
  · itrivial
  · iintro _ _
    have hbl := C11.IrisLogic.wp_bind_list (s := Iris.Stuckness.NotStuck) (E := ⊤)
      (Φ := fun v => iprop(⌜v = Val.loaded (.specified (.int tInt 3111))⌝))
      [Frame.call am1, kN1, kOut]
      (ExecExpr.bindParams 0
        [(1, pInt, .ofPtr (C11.initialDeclaredPtr aidX (.int tInt))),
         (2, pInt, .ofPtr (C11.initialDeclaredPtr aidY (.int tInt)))] [] 3 [] [])
    rw [C11.IrisLogic.plugList_bindParams] at hbl
    simp only [swapFun, List.zip, List.map, List.zipWith] at hbl ⊢
    iapply hbl
    iapply swap_spec hprog amX amY (.declared (.int tInt)) (.declared (.int tInt))
      (C11.initialDeclaredPtr aidX (.int tInt)) (C11.initialDeclaredPtr aidY (.int tInt))
      11 31 (by decide) (by decide)
      (by intro aid dom idx heq; cases heq; rw [htag, horigX]; decide)
      (by intro aid dom idx heq; cases heq; rw [htag, horigY]; decide)
      (by intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he; cases heq
          rw [htag] at hdom
          have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
            have hd : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
            rw [hd] at hdom; exact (Option.some.inj hdom).symm
          subst hdi; simp at hoff; subst hoff
          have hok : C11.resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
          have hnc : C11.isCharacterType (.int tInt) = false := by decide
          unfold C11.checkEffectiveWrite
          rw [he, htag, hnc]
          cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, hok])
      (by intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he; cases heq
          rw [htag] at hdom
          have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
            have hd : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
            rw [hd] at hdom; exact (Option.some.inj hdom).symm
          subst hdi; simp at hoff; subst hoff
          have hok : C11.resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
          have hnc : C11.isCharacterType (.int tInt) = false := by decide
          unfold C11.checkEffectiveWrite
          rw [he, htag, hnc]
          cases G.cfg.strictAliasing <;> simp [C11.accessPathOf, hok])
      $$ HwX HwY [HsaX HsaY]
    iintro HwX' HwY'
    dsimp only [finish]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish, kN1]
    iapply wp_resume_stmt_next
    iintro !>
    iapply wp_transfer_block am1 1 [kOut] swapMainFun swapMainFun.blocks[1] hfnM1 rfl rfl
    iintro !>
    -- Block 1: return x * 100 + y;
    iapply wp_stmt_ret_some am1 1 _ [kOut] swapMainFun swapMainFun.blocks[1] hfnM1 rfl rfl
    iintro !>
    ihave HpX' : PointsTo amX (.declared (.int tInt)) (C11.initialDeclaredPtr aidX (.int tInt))
        (.int tInt) 1 (.specified (.int tInt 31)) $$ [HwX']
    · unfold WritablePointsTo; icases HwX' with ⟨_, Hp⟩; iexact Hp
    ihave HpY' : PointsTo amY (.declared (.int tInt)) (C11.initialDeclaredPtr aidY (.int tInt))
        (.int tInt) 1 (.specified (.int tInt 11)) $$ [HwY']
    · unfold WritablePointsTo; icases HwY' with ⟨_, Hp⟩; iexact Hp
    have haddrX : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤ (.expr am1 (.localAddr 10) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidX (.int tInt))⌝ ∗ Q)) := by
      intro Q; iintro HQ; iapply wpΔ_localAddr_ro am1 10 swapMainFun aidX (.int tInt) hfnM1 rfl rfl
      isplitr; (ipureintro; rfl); iexact HQ
    have haddrY : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤ (.expr am1 (.localAddr 11) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidY (.int tInt))⌝ ∗ Q)) := by
      intro Q; iintro HQ; iapply wpΔ_localAddr_ro am1 11 swapMainFun aidY (.int tInt) hfnM1 rfl rfl
      isplitr; (ipureintro; rfl); iexact HQ
    iapply wp_expr_ro am1 _ [Frame.stmt am1 .ret, kOut]
    iapply wpΔ_binOp_ro am1 .add tInt _ _ (.ofInt tInt 3100) (.ofInt tInt 11) (.ofInt tInt 3111) _ _
      (evalTermBinOp_add_int 3100 11 (by decide) (by decide) (by decide)) $$ HpX' HpY' [] [] [HsaX HsaY]
    · iintro HpX1
      iapply wpΔ_binOp_ro am1 .mul tInt _ _ (.ofInt tInt 31) (.ofInt tInt 100) (.ofInt tInt 3100) _ iprop(True)
        (evalTermBinOp_mul_int 31 100 (by decide) (by decide) (by decide)) $$ HpX1 [] [] []
      · itrivial
      · iintro Hp
        iapply wpΔ_load_int_ro am1 amX (.declared (.int tInt)) _ 31 1 _ haddrX $$ Hp
        iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
      · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
      · iintro Hp' _; isplitr; (ipureintro; rfl); iexact Hp'
    · iintro HpY1
      iapply wpΔ_load_int_ro am1 amY (.declared (.int tInt)) _ 11 1 _ haddrY $$ HpY1
      iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
    · iintro HpX'' HpY''
      dsimp only [finish]
      iapply wp_resume_stmt_ret
      iintro !>
      iapply wp_transfer_pop_slot am1 2 11 aidY [(10, aidX)] [] (.ret (.ofInt tInt 3111)) [kOut] swapMainFun []
        (.int tInt) amY (.declared (.int tInt)) (by omega) hfnM1 rfl rfl (Nat.zero_lt_one) $$ HsaY [HpY'']
      · iapply wpt_int_to_fullBlock aidY amY (.declared (.int tInt)) 11 htag hszY4
        unfold WritablePointsTo; isplitr; (ipureintro; exact hroY); iexact HpY''
      · iintro !>
        iapply wp_transfer_pop_slot ⟨some 1, [⟨2, [(10, aidX)]⟩], []⟩ 2 10 aidX [] [] (.ret (.ofInt tInt 3111)) [kOut] swapMainFun []
          (.int tInt) amX (.declared (.int tInt)) (by omega) hfnM1 rfl rfl (Nat.zero_lt_one) $$ HsaX [HpX'']
        · iapply wpt_int_to_fullBlock aidX amX (.declared (.int tInt)) 31 htag hszX4
          unfold WritablePointsTo; isplitr; (ipureintro; exact hroX); iexact HpX''
        · iintro !>
          iapply wp_transfer_pop_empty ⟨some 1, [⟨2, []⟩], []⟩ 2 [] (.ret (.ofInt tInt 3111)) [kOut] swapMainFun []
            hfnM1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply wp_transfer_ret_done am0 (.ofInt tInt 3111) [kOut] rfl rfl
          iintro !>
          dsimp only [finish, kOut]
          iapply wp_resume_call
          iintro !>
          dsimp only [finish]
          iapply wp_val
          ipureintro; rfl

-- =========================================================================
-- Proof 3: heap_pair.c — Nondeterministic `malloc`, Struct Fields & `free`
-- =========================================================================

theorem heap_pair_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState heapPairProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain heapPairProg) σ0
        (fun v _ => v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S heapPairProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have htag : G.prog.tagEnv = pairTagEnv := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; decide
  have hsz8 : C11.sizeof G.prog.tagEnv (.struct "Pair") = 8 := by rw [hprog]; decide
  have hszP8 : C11.sizeof G.prog.tagEnv pPair = 8 := by rw [hprog]; decide
  have halP8 : C11.alignof G.prog.tagEnv pPair = 8 := by rw [hprog]; decide
  have hal4 : C11.alignof G.prog.tagEnv (.struct "Pair") = 4 := by rw [hprog]; decide
  have halI4 : C11.alignof G.prog.tagEnv (.int tInt) = 4 := by rw [hprog]; decide
  have hlkM : C11.lookupFunByName G.prog "main" = some (0, heapPairMainFun) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct Activation.empty "main" 0 heapPairMainFun none [] hlkM rfl rfl
  iintro !>
  dsimp only [heapPairMainFun]
  iapply C11.IrisLogic.wp_bindParams_nil_any 0 [] 8 [Frame.call Activation.empty] []
  iintro !>
  let am0 : Activation := ⟨some 0, [], []⟩
  let kOut := Frame.call Activation.empty
  have hfn0 : am0.fn.bind (C11.lookupFunById G.prog) = some heapPairMainFun := by rw [hprog]; rfl
  iapply wp_transfer_enter am0 8 1 heapPairMainFun heapPairMainFun.blocks[8] heapPairMainFun.scopes[0] [kOut] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [heapPairMainFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons am0 1 10 pPair [(11, .int tInt)] [] (.block 8) [kOut] (by omega)
  iintro !> %aidP %amP %⟨hdurP, horigP, hszP, halP, hroP⟩ HsaP HsP
  iapply wp_enterScope_cons am0 1 11 (.int tInt) [] [(10, aidP)] (.block 8) [kOut] (by omega)
  iintro !> %aidS %amS %⟨hdurS, horigS, hszS, halS, hroS⟩ HsaS HsS
  iapply wp_enterScope_nil am0 1 [(11, aidS), (10, aidP)] (.block 8) [kOut]
  iintro !>
  let am1 : Activation := ⟨some 0, [⟨1, [(11, aidS), (10, aidP)]⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some heapPairMainFun := by rw [hprog]; rfl
  have hszP_eq : amP.size = 8 := by omega
  have hszS_eq : amS.size = 4 := by omega
  iapply wp_transfer_block am1 8 [kOut] heapPairMainFun heapPairMainFun.blocks[8] hfn1 rfl rfl
  iintro !>
  -- Block 8: struct Pair *p = malloc(sizeof(struct Pair));
  iapply wp_stmt_init am1 8 7 10 _ [kOut] heapPairMainFun heapPairMainFun.blocks[8] hfn1 rfl rfl
  iintro !>
  have hconv_step : ∀ ks,
      ▷ WP (ExecExpr.expr am1 (.malloc (some (.struct "Pair")) 8 8)
            (.expr am1 (.convPtr (.struct "Pair")) :: ks)) @ Iris.Stuckness.NotStuck; ⊤
            {{ v, ⌜v = Val.ofInt tInt (-1) ∨ v = Val.ofInt tInt 42⌝ }} ⊢
      WP (ExecExpr.expr am1 (.convPtr (.struct "Pair") (.malloc (some (.struct "Pair")) 8 8)) ks)
            @ Iris.Stuckness.NotStuck; ⊤ {{ v, ⌜v = Val.ofInt tInt (-1) ∨ v = Val.ofInt tInt 42⌝ }} :=
    fun _ => wp_step_det_pure rfl (fun _ _ _ => rfl)
  iapply hconv_step
  iintro !>
  iapply wp_malloc_nondet am1 (.struct "Pair") 8 8 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  iintro !>
  isplit
  · -- Branch A: malloc returned NULL -> return -1
    dsimp only [finish]
    iapply wp_step_det_pure rfl (fun σ _ _ => by
      simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]
      rfl)
    iintro !>
    iapply wp_resume_initDecl am1 10 7 heapPairMainFun aidP amP pPair
      (List.replicate (C11.sizeof G.prog.tagEnv pPair) .unspec)
      (C11.encodePtr .null) (.specified (.ptr .null)) [kOut]
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszP_eq])
      (encodeObj_ptr_ok G.prog.tagEnv (.struct "Pair") .null)
      (by rw [C11.encodePtr_length]; omega) $$ HsP
    iintro !> HsP'
    ihave HwP : WritablePointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair)
        pPair 1 (.specified (.ptr .null)) $$ [HsP']
    · iapply slice_ptr_to_wpt aidP amP (.struct "Pair") .null hszP8 halP8 hszP_eq hroP $$ HsP'
    ihave HpP : PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair)
        pPair 1 (.specified (.ptr .null)) $$ [HwP]
    · unfold WritablePointsTo; icases HwP with ⟨_, Hp⟩; iexact Hp
    iapply wp_transfer_block am1 7 [kOut] heapPairMainFun heapPairMainFun.blocks[7] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_branch am1 7 6 5 _ [kOut] heapPairMainFun heapPairMainFun.blocks[7] hfn1 rfl rfl
    iintro !>
    have haddrP : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤ (.expr am1 (.localAddr 10) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidP pPair)⌝ ∗ Q)) := by
      intro Q; iintro HQ; iapply wpΔ_localAddr_ro am1 10 heapPairMainFun aidP pPair hfn1 rfl rfl
      isplitr; (ipureintro; rfl); iexact HQ
    iapply wp_expr_ro am1 _ [Frame.stmt am1 (.branch 6 5), kOut]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := C11.IrisLogic.wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42⌝ }}))
      (.expr am1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr am1 (.load pPair (.localAddr 10)) []) (.expr am1 (.val (.ofPtr .null)) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
    iapply hb
    have hu := C11.IrisLogic.wp_unseq (GF := C11S) (E := ⊤)
      (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr am1 (.load pPair (.localAddr 10)) []) (e2 := .expr am1 (.val (.ofPtr .null)) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair 1 (.specified (.ptr .null))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr am1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤
          {{ v, ⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42⌝ }}))))
      C11.IrisLogic.boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [C11.IrisLogic.bound_readOnly_union] at hu
    dsimp only [ExecExpr.unseqInit] at hu
    iapply hu $$ [HpP] [] [HsaP HsaS HsS]
    · iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ .null (.struct "Pair") 1 _ haddrP $$ HpP
      iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
    · iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HpP'⟩ %hv2
      subst hv1 hv2
      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ _ _ => by
        simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.ptrCmp, finish]
        rfl)
      iintro !>
      iapply C11.IrisLogic.wpΔ_val
      dsimp only [finish]
      iapply wp_resume_branch_true am1 6 5 (.ofInt tInt 1) [kOut] (fun _ => rfl)
      iintro !>
      iapply wp_transfer_block am1 6 [kOut] heapPairMainFun heapPairMainFun.blocks[6] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_ret_some am1 6 _ [kOut] heapPairMainFun heapPairMainFun.blocks[6] hfn1 rfl rfl
      iintro !>
      iapply wp_term_val am1 (.ofInt tInt (-1)) _
      iintro !>
      dsimp only [finish]
      iapply wp_resume_stmt_ret
      iintro !>
      iapply wp_transfer_pop_slot am1 1 11 aidS [(10, aidP)] [] (.ret (.ofInt tInt (-1))) [kOut] heapPairMainFun []
        (.int tInt) amS (.declared (.int tInt)) (by omega) hfn1 rfl rfl (Nat.zero_lt_one) $$ HsaS [HsS]
      · unfold C11.IrisLogic.FullBlock; iexists (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
        isplitr; (ipureintro; simp [hsz4, hszS_eq]); iexact HsS
      · iintro !>
        iapply wp_transfer_pop_slot ⟨some 0, [⟨1, [(10, aidP)]⟩], []⟩ 1 10 aidP [] [] (.ret (.ofInt tInt (-1))) [kOut] heapPairMainFun []
          pPair amP (.declared pPair) (by omega) hfn1 rfl rfl (Nat.zero_lt_one) $$ HsaP [HpP']
        · iapply wpt_ptr_to_fullBlock aidP amP (.struct "Pair") .null hszP8 hszP_eq
          unfold WritablePointsTo; isplitr; (ipureintro; exact hroP); iexact HpP'
        · iintro !>
          iapply wp_transfer_pop_empty ⟨some 0, [⟨1, []⟩], []⟩ 1 [] (.ret (.ofInt tInt (-1))) [kOut] heapPairMainFun []
            hfn1 rfl rfl (Nat.zero_lt_one)
          iintro !>
          iapply wp_transfer_ret_done am0 (.ofInt tInt (-1)) [kOut] rfl rfl
          iintro !>
          dsimp only [finish, kOut]
          iapply wp_resume_call
          iintro !>
          dsimp only [finish]
          iapply wp_val
          ipureintro; exact .inl rfl
  · -- Branch B: malloc succeeded -> allocate Pair, write x=17, y=25, sum=42, free, return 42
    iintro %aidH %pH %amH %⟨hpH_eq, hdurH, horigH, hszH, halH, hroH⟩ HmH HsH
    dsimp only [finish]
    have hcvH : ∀ m, C11.requireLive m aidH = .ok amH →
        C11.convPtr G.prog.tagEnv m (.struct "Pair") pH = .ok pH := by
      intro m hreq
      rw [htag, hpH_eq]
      simp [C11.convPtr, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
        show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide,
        show C11.alignof pairTagEnv (.struct "Pair") = 4 by decide,
        show C11.isCharacterType (.struct "Pair") = false by decide,
        show C11.typesCompatible (.struct "Pair") (.struct "Pair") = true by decide]
      rfl
    have hlenH : (List.replicate 8 MemByte.unspec).length > 0 := by decide
    iapply C11.IrisLogic.wp_step_det_slice hlenH rfl (fun σ hp _ hreq => by
      have hcv' := hcvH σ.mem hreq
      simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcv', finish]
      rfl) $$ HsH
    iintro !> HsH
    iapply wp_resume_initDecl am1 10 7 heapPairMainFun aidP amP pPair
      (List.replicate (C11.sizeof G.prog.tagEnv pPair) .unspec)
      (C11.encodePtr pH) (.specified (.ptr pH)) [kOut]
      hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hszP8, hszP_eq])
      (encodeObj_ptr_ok G.prog.tagEnv (.struct "Pair") pH)
      (by rw [C11.encodePtr_length]; omega) $$ HsP
    iintro !> HsP'
    ihave HwP : WritablePointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair)
        pPair 1 (.specified (.ptr pH)) $$ [HsP']
    · iapply slice_ptr_to_wpt aidP amP (.struct "Pair") pH hszP8 halP8 hszP_eq hroP $$ HsP'
    ihave HpP : PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair)
        pPair 1 (.specified (.ptr pH)) $$ [HwP]
    · unfold WritablePointsTo; icases HwP with ⟨_, Hp⟩; iexact Hp
    -- Split 8-byte struct Slice into field x (bytes 0..3) and field y (bytes 4..7)
    have hsp := C11.IrisLogic.Slice_split_at (GF := C11S) aidH 0 1 amH (.planned (.struct "Pair"))
      (List.replicate 8 MemByte.unspec) 4
    have htk : (List.replicate 8 MemByte.unspec).take 4 = List.replicate 4 MemByte.unspec := rfl
    have hdp : (List.replicate 8 MemByte.unspec).drop 4 = List.replicate 4 MemByte.unspec := rfl
    rw [htk, hdp] at hsp
    rw [show 0 + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp
    icases hsp.mp $$ HsH with ⟨HsX, HsY⟩
    let pX : PtrVal := .obj aidH (.single (.struct "Pair") [.field 0]) 0
    let pY : PtrVal := .obj aidH (.single (.struct "Pair") [.field 1]) 0
    have hvtaX : C11.IrisLogic.validTypedAccess G.prog.tagEnv amH (.planned (.struct "Pair"))
        pX (.int tInt) aidH 0 := by
      rw [htag]
      refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, rfl, by rw [hszH]; decide,
        by decide, .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
    have hvtaY : C11.IrisLogic.validTypedAccess G.prog.tagEnv amH (.planned (.struct "Pair"))
        pY (.int tInt) aidH 4 := by
      rw [htag]
      refine ⟨rfl, ⟨4, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, rfl, by rw [hszH]; decide,
        by decide, .inr ⟨4, .int tInt, by decide, rfl, by decide, by decide⟩⟩
    -- Keep raw Slices HsX, HsY through block 7's ptrCmp check, then convert to WritablePointsTo
    have haddrP : ∀ Q, Q -∗ C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤ (.expr am1 (.localAddr 10) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidP pPair)⌝ ∗ Q)) := by
      intro Q; iintro HQ; iapply wpΔ_localAddr_ro am1 10 heapPairMainFun aidP pPair hfn1 rfl rfl
      isplitr; (ipureintro; rfl); iexact HQ
    have hmsX : ∀ m, C11.requireLive m aidH = .ok amH → C11.memberShift G.prog.tagEnv m pH "Pair" "x" = .ok pX := by
      intro m hreq; rw [htag, hpH_eq]
      simp [C11.memberShift, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
        C11.SubobjDomain.elemPath, pX,
        show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide, bind, Except.bind]
      simp [C11.lookupTag, pairTagEnv, C11.findFieldOrd]
    have hmsY : ∀ m, C11.requireLive m aidH = .ok amH → C11.memberShift G.prog.tagEnv m pH "Pair" "y" = .ok pY := by
      intro m hreq; rw [htag, hpH_eq]
      simp [C11.memberShift, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
        C11.SubobjDomain.elemPath, pY,
        show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide, bind, Except.bind]
      simp [C11.lookupTag, pairTagEnv, C11.findFieldOrd]
    -- Block 7: if (p == NULL) ... -> false
    iapply wp_transfer_block am1 7 [kOut] heapPairMainFun heapPairMainFun.blocks[7] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_branch am1 7 6 5 _ [kOut] heapPairMainFun heapPairMainFun.blocks[7] hfn1 rfl rfl
    iintro !>
    iapply wp_expr_ro am1 _ [Frame.stmt am1 (.branch 6 5), kOut]
    iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb7 := C11.IrisLogic.wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤
        {{ v, ⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42⌝ }}))
      (.expr am1 (.ptrCmpJoin .eq)) (ExecExpr.unseqInit (.expr am1 (.load pPair (.localAddr 10)) []) (.expr am1 (.val (.ofPtr .null)) []) [])
    dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb7 ⊢
    iapply hb7
    have hu7 := C11.IrisLogic.wp_unseq (GF := C11S) (E := ⊤)
      (δ1 := C11.Bound.readOnly) (δ2 := C11.Bound.readOnly)
      (e1 := .expr am1 (.load pPair (.localAddr 10)) []) (e2 := .expr am1 (.val (.ofPtr .null)) [])
      (Φ1 := fun v => iprop(⌜v = .ofPtr pH⌝ ∗ PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair 1 (.specified (.ptr pH))))
      (Φ2 := fun v => iprop(⌜v = .ofPtr .null⌝))
      (Ψ := fun v => iprop(C11.IrisLogic.WPΔ (GF := C11S) C11.Bound.readOnly ⊤
        (ExecExpr.resume (.expr am1 (.ptrCmpJoin .eq)) v [])
        (fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤
          {{ v, ⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42⌝ }}))))
      C11.IrisLogic.boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [C11.IrisLogic.bound_readOnly_union] at hu7
    dsimp only [ExecExpr.unseqInit] at hu7
    iapply hu7 $$ [HpP] [] [HsaP HsaS HsS HmH HsX HsY]
    · iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") 1 _ haddrP $$ HpP
      iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
    · iapply wpΔ_val_ro; ipureintro; rfl
    · iintro %v1 %v2 ⟨%hv1, HpP'⟩ %hv2
      subst hv1 hv2
      have hcmp0 : ∀ m, C11.requireLive m aidH = .ok amH → C11.ptrCmp G.prog.tagEnv m .eq pH .null = .ok 0 := by
        intro m hreq; rw [htag, hpH_eq]
        simp [C11.ptrCmp, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
          show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide, bind, Except.bind]
      iapply C11.IrisLogic.wpΔ_step_det_slice (by decide : (List.replicate 4 MemByte.unspec).length > 0)
        rfl (by intro r h; cases h) (fun σ hp _ hreq => by
        have hcmp' := hcmp0 σ.mem hreq
        simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcmp', finish]
        rfl) $$ HsX
      iintro !> HsX
      iapply C11.IrisLogic.wpΔ_val
      dsimp only [finish]
      iapply wp_resume_branch_false am1 6 5 (.ofInt tInt 0) [kOut] (fun _ => rfl)
      iintro !>
      -- Convert split slice HsX into WritablePointsTo for p->x (keeping raw HsY as liveness witness)
      ihave HwX : WritablePointsTo amH (.planned (.struct "Pair")) pX (.int tInt) 1 (.unspecified (.int tInt)) $$ [HsX]
      · iapply slice_unspec4_to_wpt_int aidH amH (.planned (.struct "Pair")) 0 pX hvtaX hroH $$ HsX
      have hncX : ∀ aid dom idx, pX = .obj aid dom idx →
          C11.pathIsConst G.prog.tagEnv amH.origin (C11.accessPathOf dom idx) = false := by
        intro aid dom idx heq; dsimp only [pX] at heq; cases heq; rw [htag, horigH]; decide
      have hncY : ∀ aid dom idx, pY = .obj aid dom idx →
          C11.pathIsConst G.prog.tagEnv amH.origin (C11.accessPathOf dom idx) = false := by
        intro aid dom idx heq; dsimp only [pY] at heq; cases heq; rw [htag, horigH]; decide
      have heffX : ∀ (σ₁ : State) aid dom idx off, pX = .obj aid dom idx →
          (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
          σ₁.mem.effective.get? aid = some (.planned (.struct "Pair")) →
          C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amH
            (C11.accessPathOf dom idx) off (.int tInt) = .ok (.planned (.struct "Pair")) := by
        intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he; dsimp only [pX] at heq; cases heq
        rw [htag] at hdom
        have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
          have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
          rw [this] at hdom; exact (Option.some.inj hdom).symm
        subst hdi; simp at hoff; subst hoff
        have hok : C11.resolveEffSubobj pairTagEnv (.struct "Pair") [.field 0] 0 (.int tInt) = true := by decide
        rw [Std.ExtTreeMap.get?_eq_getElem?] at he
        cases hst : G.cfg.strictAliasing <;>
          simp [C11.checkEffectiveWrite, he, htag,
            show C11.isCharacterType (.int tInt) = false by decide, C11.accessPathOf, hok]
      have heffY : ∀ (σ₁ : State) aid dom idx off, pY = .obj aid dom idx →
          (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
          σ₁.mem.effective.get? aid = some (.planned (.struct "Pair")) →
          C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amH
            (C11.accessPathOf dom idx) off (.int tInt) = .ok (.planned (.struct "Pair")) := by
        intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he; dsimp only [pY] at heq; cases heq
        rw [htag] at hdom
        have hdi : di = ⟨4, .int tInt, 4, 1⟩ := by
          have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 1]) = some ⟨4, .int tInt, 4, 1⟩ := by decide
          rw [this] at hdom; exact (Option.some.inj hdom).symm
        subst hdi; simp at hoff; subst hoff
        have hok : C11.resolveEffSubobj pairTagEnv (.struct "Pair") [.field 1] 4 (.int tInt) = true := by decide
        rw [Std.ExtTreeMap.get?_eq_getElem?] at he
        cases hst : G.cfg.strictAliasing <;>
          simp [C11.checkEffectiveWrite, he, htag,
            show C11.isCharacterType (.int tInt) = false by decide, C11.accessPathOf, hok]
      -- Block 5: p->x = 17;
      iapply wp_transfer_block am1 5 [kOut] heapPairMainFun heapPairMainFun.blocks[5] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_eval am1 5 4 _ [kOut] heapPairMainFun heapPairMainFun.blocks[5] hfn1 rfl rfl
      iintro !>
      have hlen17 : (encodeInt tInt 17).length = 4 := encodeInt_length tInt 17
      have hlen25 : (encodeInt tInt 25).length = 4 := encodeInt_length tInt 25
      iapply wp_store_ro_sep am1 amH (.planned (.struct "Pair")) pX (.int tInt)
        (.unspecified (.int tInt)) (.specified (.int tInt 17)) (encodeInt tInt 17)
        (.memberShift (.load pPair (.localAddr 10)) "Pair" "x") (.val (.ofInt tInt 17))
        [Frame.stmt am1 (.next 4), kOut]
        iprop(PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair 1 (.specified (.ptr pH)) ∗
              Slice aidH 4 1 amH (.planned (.struct "Pair")) (List.replicate 4 .unspec))
        iprop(True)
        hncX (encodeObj_int_ok G.prog.tagEnv 17 (by decide)) (by omega)
        (represents_int_ok G.prog.tagEnv 17 (by decide)) heffX
        $$ [HpP' HsY] [] HwX [] [] [HsaP HsaS HsS HmH]
      · iframe HpP' HsY
      · itrivial
      · iintro ⟨HpP1, HsY1⟩
        iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "x" pH pX aidH 4 1 amH (.planned (.struct "Pair"))
          (List.replicate 4 .unspec) _ (by decide) hmsX $$ HpP1 HsY1 [] []
        · iintro Hp; iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") 1 _ haddrP $$ Hp
          iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
        · iintro Hp' HsY2; isplitr; (ipureintro; rfl); iframe Hp' HsY2
      · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
      · iintro ⟨HpP1, HsY1⟩ _ HwX1
        dsimp only [finish]
        iapply wp_resume_stmt_next
        iintro !>
        -- Extract raw Slice HsX1 from HwX1 (for liveness witness during p->y = 25)
        have hunpackX : ∀ {Q : IProp C11S},
            WritablePointsTo (GF := C11S) amH (.planned (.struct "Pair")) pX (.int tInt) 1 (.specified (.int tInt 17)) -∗
            (Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt 17) -∗ Q) -∗ Q := by
          intro Q; unfold WritablePointsTo PointsTo
          iintro ⟨_, %a', %o', %bs', %⟨hv, hl, hrep⟩, Hs⟩ Hcont
          have ha' : a' = aidH := hv.1.symm; subst a'
          have ho' : o' = 0 := by
            rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
            rw [htag] at hdom
            have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
            rw [this] at hdom; have hdi := (Option.some.inj hdom).symm; subst hdi
            simpa using hoff
          subst o'
          have hbs' : bs' = encodeInt tInt 17 := rep_int_bytes hrep
          subst bs'
          iapply Hcont $$ Hs
        iapply hunpackX $$ HwX1; iintro HsX1
        ihave HwY : WritablePointsTo amH (.planned (.struct "Pair")) pY (.int tInt) 1 (.unspecified (.int tInt)) $$ [HsY1]
        · iapply slice_unspec4_to_wpt_int aidH amH (.planned (.struct "Pair")) 4 pY hvtaY hroH $$ HsY1
        -- Block 4: p->y = 25;
        iapply wp_transfer_block am1 4 [kOut] heapPairMainFun heapPairMainFun.blocks[4] hfn1 rfl rfl
        iintro !>
        iapply wp_stmt_eval am1 4 3 _ [kOut] heapPairMainFun heapPairMainFun.blocks[4] hfn1 rfl rfl
        iintro !>
        iapply wp_store_ro_sep am1 amH (.planned (.struct "Pair")) pY (.int tInt)
          (.unspecified (.int tInt)) (.specified (.int tInt 25)) (encodeInt tInt 25)
          (.memberShift (.load pPair (.localAddr 10)) "Pair" "y") (.val (.ofInt tInt 25))
          [Frame.stmt am1 (.next 3), kOut]
          iprop(PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair 1 (.specified (.ptr pH)) ∗
                Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt 17))
          iprop(True)
          hncY (encodeObj_int_ok G.prog.tagEnv 25 (by decide)) (by omega)
          (represents_int_ok G.prog.tagEnv 25 (by decide)) heffY
          $$ [HpP1 HsX1] [] HwY [] [] [HsaP HsaS HsS HmH]
        · iframe HpP1 HsX1
        · itrivial
        · iintro ⟨HpP2, HsX2⟩
          iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "y" pH pY aidH 0 1 amH (.planned (.struct "Pair"))
            (encodeInt tInt 17) _ (by rw [hlen17]; omega) hmsY $$ HpP2 HsX2 [] []
          · iintro Hp; iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") 1 _ haddrP $$ Hp
            iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
          · iintro Hp' HsX3; isplitr; (ipureintro; rfl); iframe Hp' HsX3
        · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
        · iintro ⟨HpP2, HsX2⟩ _ HwY1
          dsimp only [finish]
          iapply wp_resume_stmt_next
          iintro !>
          have hunpackY : ∀ {Q : IProp C11S},
              WritablePointsTo (GF := C11S) amH (.planned (.struct "Pair")) pY (.int tInt) 1 (.specified (.int tInt 25)) -∗
              (Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt 25) -∗ Q) -∗ Q := by
            intro Q; unfold WritablePointsTo PointsTo
            iintro ⟨_, %a', %o', %bs', %⟨hv, hl, hrep⟩, Hs⟩ Hcont
            have ha' : a' = aidH := hv.1.symm; subst a'
            have ho' : o' = 4 := by
              rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
              rw [htag] at hdom
              have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 1]) = some ⟨4, .int tInt, 4, 1⟩ := by decide
              rw [this] at hdom; have hdi := (Option.some.inj hdom).symm; subst hdi
              simpa using hoff
            subst o'
            have hbs' : bs' = encodeInt tInt 25 := rep_int_bytes hrep
            subst bs'
            iapply Hcont $$ Hs
          iapply hunpackY $$ HwY1; iintro HsY2
          -- Block 3: int sum = p->x + p->y; (split p into two 1/2 shares!)
          iapply wp_transfer_block am1 3 [kOut] heapPairMainFun heapPairMainFun.blocks[3] hfn1 rfl rfl
          iintro !>
          iapply wp_stmt_init am1 3 2 11 _ [kOut] heapPairMainFun heapPairMainFun.blocks[3] hfn1 rfl rfl
          iintro !>
          have hsplitP : PointsTo (GF := C11S) amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair)
              pPair 1 (.specified (.ptr pH)) ⊣⊢
            PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) ∗
            PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) := by
            have hq : (1 : Qp) = Qp.half 1 + Qp.half 1 := (Qp.half_add_half 1).symm
            unfold PointsTo
            constructor
            · iintro ⟨%a', %o', %bs', %hpure, Hs⟩
              have hsm := (C11.IrisLogic.Slice_split_merge a' o' amP (.declared pPair) bs' (Qp.half 1) (Qp.half 1)).mp
              rw [Qp.half_add_half 1] at hsm
              icases hsm $$ Hs with ⟨H1, H2⟩
              isplitl [H1]; (iexists a', o', bs'; isplitr; (ipureintro; exact hpure); iexact H1)
              iexists a', o', bs'; isplitr; (ipureintro; exact hpure); iexact H2
            · iintro ⟨⟨%a1, %o1, %bs1, %⟨hv1, hl1, hr1⟩, H1⟩, ⟨%a2, %o2, %bs2, %⟨hv2, hl2, _⟩, H2⟩⟩
              have ha12 : a1 = a2 := hv1.1.symm.trans hv2.1; subst a2
              have ho12 : o1 = o2 := by
                rcases hv1 with ⟨_, d1, hd1, _, _, ho1, _, _, _⟩
                rcases hv2 with ⟨_, d2, hd2, _, _, ho2, _, _, _⟩
                rw [hd1] at hd2; have := Option.some.inj hd2; subst d2; rw [ho1, ho2]
              subst o2
              icases C11.IrisLogic.Slice_agree_bytes (by rw [hl1, hl2]) $$ H1 H2 with %hbs
              subst bs2
              iexists a1, o1, bs1; isplitr; (ipureintro; exact ⟨hv1, hl1, hr1⟩)
              have hsm := (C11.IrisLogic.Slice_split_merge a1 o1 amP (.declared pPair) bs1 (Qp.half 1) (Qp.half 1)).mpr
              rw [Qp.half_add_half 1] at hsm
              iapply hsm; iframe H1 H2
          icases hsplitP.mp $$ HpP2 with ⟨HpP_L, HpP_R⟩
          iapply wp_expr_ro am1 _ [Frame.stmt am1 (.initDecl 11 2), kOut]
          iapply wpΔ_binOp_ro am1 .add tInt _ _ (.ofInt tInt 17) (.ofInt tInt 25) (.ofInt tInt 42)
            iprop(PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                  Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt 17))
            iprop(PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                  Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt 25))
            (evalTermBinOp_add_int 17 25 (by decide) (by decide) (by decide))
            $$ [HpP_L HsX2] [HpP_R HsY2] [] [] [HsaP HsaS HsS HmH]
          · iframe HpP_L HsX2
          · iframe HpP_R HsY2
          · iintro ⟨HpL, HsX⟩
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
            iintro !>
            have hb := C11.IrisLogic.wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
              (Φ := fun v => iprop(⌜v = .ofInt tInt 17⌝ ∗
                (PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                 Slice aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt 17))))
              (.expr am1 (.load (.int tInt))) (.expr am1 (.memberShift (.load pPair (.localAddr 10)) "Pair" "x") [])
            dsimp only [plug, List.nil_append] at hb; iapply hb
            -- Read p->x with 1/2 share of p
            iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "x" pH pX aidH 0 1 amH (.planned (.struct "Pair"))
              (encodeInt tInt 17) _ (by rw [hlen17]; omega) hmsX $$ HpL HsX [] []
            · iintro Hp; iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") (Qp.half 1) _ haddrP $$ Hp
              iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
            · iintro HpL' HsX'
              ihave HptX : PointsTo amH (.planned (.struct "Pair")) pX (.int tInt) 1 (.specified (.int tInt 17)) $$ [HsX']
              · unfold PointsTo; iexists aidH, 0, encodeInt tInt 17
                isplitr; (ipureintro; exact ⟨hvtaX, by rw [hlen17, hsz4], represents_int_ok G.prog.tagEnv 17 (by decide)⟩)
                iexact HsX'
              iapply C11.IrisLogic.wpΔ_load_int am1 amH (.planned (.struct "Pair")) pX tInt 1 17 [] $$ HptX
              iintro !> HptX'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
              unfold PointsTo; icases HptX' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
              have : a' = aidH := hv.1.symm; subst a'
              have : o' = 0 := by
                rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
                rw [htag] at hdom
                have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
                rw [this] at hdom; have hdi := (Option.some.inj hdom).symm; subst hdi; simpa using hoff
              subst o'
              have : bs' = encodeInt tInt 17 := rep_int_bytes hr; subst bs'
              isplitr; (ipureintro; rfl); iframe HpL' Hs
          · iintro ⟨HpR, HsY⟩
            iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
            iintro !>
            have hb := C11.IrisLogic.wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
              (Φ := fun v => iprop(⌜v = .ofInt tInt 25⌝ ∗
                (PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                 Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt 25))))
              (.expr am1 (.load (.int tInt))) (.expr am1 (.memberShift (.load pPair (.localAddr 10)) "Pair" "y") [])
            dsimp only [plug, List.nil_append] at hb; iapply hb
            iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "y" pH pY aidH 4 1 amH (.planned (.struct "Pair"))
              (encodeInt tInt 25) _ (by rw [hlen25]; omega) hmsY $$ HpR HsY [] []
            · iintro Hp; iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") (Qp.half 1) _ haddrP $$ Hp
              iintro Hp'; isplitr; (ipureintro; rfl); iexact Hp'
            · iintro HpR' HsY'
              ihave HptY : PointsTo amH (.planned (.struct "Pair")) pY (.int tInt) 1 (.specified (.int tInt 25)) $$ [HsY']
              · unfold PointsTo; iexists aidH, 4, encodeInt tInt 25
                isplitr; (ipureintro; exact ⟨hvtaY, by rw [hlen25, hsz4], represents_int_ok G.prog.tagEnv 25 (by decide)⟩)
                iexact HsY'
              iapply C11.IrisLogic.wpΔ_load_int am1 amH (.planned (.struct "Pair")) pY tInt 1 25 [] $$ HptY
              iintro !> HptY'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
              unfold PointsTo; icases HptY' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
              have : a' = aidH := hv.1.symm; subst a'
              have : o' = 4 := by
                rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
                rw [htag] at hdom
                have : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 1]) = some ⟨4, .int tInt, 4, 1⟩ := by decide
                rw [this] at hdom; have hdi := (Option.some.inj hdom).symm; subst hdi; simpa using hoff
              subst o'
              have : bs' = encodeInt tInt 25 := rep_int_bytes hr; subst bs'
              isplitr; (ipureintro; rfl); iframe HpR' Hs
          · iintro ⟨HpL, HsX⟩ ⟨HpR, HsY⟩
            ihave HpP3 : PointsTo amP (.declared pPair) (C11.initialDeclaredPtr aidP pPair) pPair 1 (.specified (.ptr pH)) $$ [HpL HpR]
            · iapply hsplitP.mpr; iframe HpL HpR
            dsimp only [finish, Val.ofInt]
            have hlen42 : (encodeInt tInt 42).length = 4 := encodeInt_length tInt 42
            iapply wp_resume_initDecl am1 11 2 heapPairMainFun aidS amS (.int tInt)
              (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
              (encodeInt tInt 42) (.specified (.int tInt 42)) [kOut]
              hfn1 rfl rfl (by omega) (by omega) (by omega) (by simp [hsz4, hszS_eq])
              (encodeObj_int_ok G.prog.tagEnv 42 (by decide)) (by rw [hlen42]; omega) $$ HsS
            iintro !> HsS'
            -- Block 2: free(p);
            iapply wp_transfer_block am1 2 [kOut] heapPairMainFun heapPairMainFun.blocks[2] hfn1 rfl rfl
            iintro !>
            iapply wp_stmt_eval am1 2 1 _ [kOut] heapPairMainFun heapPairMainFun.blocks[2] hfn1 rfl rfl
            iintro !>
            iapply wp_term_free am1 _ _
            iintro !>
            have hbf := C11.IrisLogic.wp_bind_list (s := Iris.Stuckness.NotStuck) (E := ⊤)
              (Φ := fun v => iprop(⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42⌝))
              [Frame.expr am1 .free, Frame.stmt am1 (.next 1), kOut]
              (.expr am1 (.load pPair (.localAddr 10)) [])
            rw [C11.IrisLogic.plugList_expr] at hbf
            dsimp only [Val.ofInt] at hbf ⊢
            iapply hbf
            iapply C11.IrisLogic.wpΔ_erase
            iapply wpΔ_load_ptr_ro am1 amP (.declared pPair) _ pH (.struct "Pair") 1 _ haddrP $$ HpP3
            iintro HpP4
            dsimp only [finish]
            have hfullH : Slice (GF := C11S) aidH 0 1 amH (.planned (.struct "Pair")) (encodeInt tInt 17) ∗
                Slice aidH 4 1 amH (.planned (.struct "Pair")) (encodeInt tInt 25) ⊢
                C11.IrisLogic.FullBlock aidH amH (.planned (.struct "Pair")) := by
              unfold C11.IrisLogic.FullBlock
              iintro ⟨H1, H2⟩
              iexists (encodeInt tInt 17 ++ encodeInt tInt 25)
              isplitr; (ipureintro; simp [hlen17, hlen25, hszH])
              iapply (C11.IrisLogic.Slice_append aidH 0 1 amH (.planned (.struct "Pair"))
                (encodeInt tInt 17) (encodeInt tInt 25)).mpr
              rw [show (0 : Nat) + (encodeInt tInt 17).length = 4 by omega]
              iframe H1 H2
            have hofp : Val.loaded (.specified (.ptr pH)) = Val.ofPtr pH := rfl
            rw [hofp]
            iapply wp_free am1 pH (.struct "Pair") aidH amH (.planned (.struct "Pair"))
              [Frame.stmt am1 (.next 1), kOut] (by omega) (by omega) (by rw [hpH_eq, hszH])
              $$ HmH [HsX HsY] [HsaP HsaS HpP4 HsS']
            · iapply hfullH; iframe HsX HsY
            · iintro !>
              dsimp only [finish]
              iapply wp_resume_stmt_next
              iintro !>
              -- Block 1: return sum;
              iapply wp_transfer_block am1 1 [kOut] heapPairMainFun heapPairMainFun.blocks[1] hfn1 rfl rfl
              iintro !>
              iapply wp_stmt_ret_some am1 1 _ [kOut] heapPairMainFun heapPairMainFun.blocks[1] hfn1 rfl rfl
              iintro !>
              ihave HptS : PointsTo amS (.declared (.int tInt)) (C11.initialDeclaredPtr aidS (.int tInt))
                  (.int tInt) 1 (.specified (.int tInt 42)) $$ [HsS']
              · unfold PointsTo; iexists aidS, 0, encodeInt tInt 42
                isplitr
                · ipureintro
                  refine ⟨?_, by rw [hlen42, hsz4], represents_int_ok G.prog.tagEnv 42 (by decide)⟩
                  rw [htag]
                  refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, rfl, by rw [hszS_eq]; decide, by decide,
                    .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
                · iexact HsS'
              iapply wp_expr_ro am1 _ [Frame.stmt am1 .ret, kOut]
              iapply wpΔ_load_int_ro am1 amS (.declared (.int tInt)) _ 42 1 _
                (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro am1 11 heapPairMainFun aidS (.int tInt) hfn1 rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                $$ HptS
              iintro HptS'
              dsimp only [finish]
              iapply wp_resume_stmt_ret
              iintro !>
              have hofi42 : Val.loaded (.specified (.int tInt 42)) = Val.ofInt tInt 42 := rfl
              rw [hofi42]
              iapply wp_transfer_pop_slot am1 1 11 aidS [(10, aidP)] [] (.ret (.ofInt tInt 42)) [kOut] heapPairMainFun []
                (.int tInt) amS (.declared (.int tInt)) (by omega) hfn1 rfl rfl (Nat.zero_lt_one) $$ HsaS [HptS']
              · unfold PointsTo C11.IrisLogic.FullBlock
                icases HptS' with ⟨%a', %o', %bs', %⟨hv, hl, _⟩, Hs⟩
                have : a' = aidS := hv.1.symm; subst a'
                have : o' = 0 := by
                  rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
                  rw [htag] at hdom
                  have : C11.resolveDomain pairTagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
                  rw [this] at hdom; have hdi := (Option.some.inj hdom).symm; subst hdi; simpa using hoff
                subst o'
                iexists bs'; isplitr; (ipureintro; rw [hl, hsz4, hszS_eq]); iexact Hs
              · iintro !>
                iapply wp_transfer_pop_slot ⟨some 0, [⟨1, [(10, aidP)]⟩], []⟩ 1 10 aidP [] [] (.ret (.ofInt tInt 42)) [kOut] heapPairMainFun []
                  pPair amP (.declared pPair) (by omega) hfn1 rfl rfl (Nat.zero_lt_one) $$ HsaP [HpP4]
                · iapply wpt_ptr_to_fullBlock aidP amP (.struct "Pair") pH hszP8 hszP_eq
                  unfold WritablePointsTo; isplitr; (ipureintro; exact hroP); iexact HpP4
                · iintro !>
                  iapply wp_transfer_pop_empty ⟨some 0, [⟨1, []⟩], []⟩ 1 [] (.ret (.ofInt tInt 42)) [kOut] heapPairMainFun []
                    hfn1 rfl rfl (Nat.zero_lt_one)
                  iintro !>
                  iapply wp_transfer_ret_done am0 (.ofInt tInt 42) [kOut] rfl rfl
                  iintro !>
                  dsimp only [finish, kOut]
                  iapply wp_resume_call
                  iintro !>
                  dsimp only [finish]
                  iapply wp_val
                  ipureintro; exact .inr rfl

-- =========================================================================
-- Proof 4: sum_array.c — for-loop invariant via wp_cfg_invariants (100)
-- =========================================================================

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

theorem sum_array_spec {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = sumArrayExProg) :
    ⊢ (WP (ExecExpr.transfer ⟨some 0, [], []⟩ (.block sumArrayExFun.entry) [])
        @ Iris.Stuckness.NotStuck; ⊤ {{ v, ⌜v = Val.ofInt tInt 100⌝ }} : IProp GF) := by
  have htag : G.prog.tagEnv = [] := by rw [hprog]; rfl
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hsz16 : C11.sizeof G.prog.tagEnv arr4 = 16 := by rw [htag]; decide
  have hal4 : C11.alignof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hal16 : C11.alignof G.prog.tagEnv arr4 = 4 := by rw [htag]; decide
  have hfn0 : (⟨some 0, [], []⟩ : Activation).fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by
    rw [hprog]; rfl
  -- Enter scope 1: (10, int[4]) then (11, int)
  dsimp only [sumArrayExFun]
  iapply wp_transfer_enter ⟨some 0, [], []⟩ 10 1 sumArrayExFun sumArrayExFun.blocks[10]
    sumArrayExFun.scopes[0] [] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sumArrayExFun, List.getElem_cons_zero]
  iapply wp_enterScope_cons ⟨some 0, [], []⟩ 1 10 arr4 [(11, .int tInt)] [] (.block 10) [] (by omega)
  iintro !> %aidA %amA %⟨hdurA, horigA, hszA, halA, hroA⟩ HsaA HsA
  have hszA_eq : amA.size = 16 := by omega
  iapply wp_enterScope_cons ⟨some 0, [], []⟩ 1 11 (.int tInt) [] [(10, aidA)] (.block 10) [] (by omega)
  iintro !> %aidT %amT %⟨hdurT, horigT, hszT, halT, hroT⟩ HsaT HsT
  have hszT_eq : amT.size = 4 := by omega
  iapply wp_enterScope_nil ⟨some 0, [], []⟩ 1 [(11, aidT), (10, aidA)] (.block 10) []
  iintro !>
  let am1 : Activation := ⟨some 0, [⟨1, [(11, aidT), (10, aidA)]⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
  -- Split 16-byte array Slice into four 4-byte element Slices
  have hsp0 := C11.IrisLogic.Slice_split_at (GF := GF) aidA 0 1 amA (.declared arr4)
    (List.replicate 16 MemByte.unspec) 4
  have htk16 : (List.replicate 16 MemByte.unspec).take 4 = List.replicate 4 MemByte.unspec := rfl
  have hdp16 : (List.replicate 16 MemByte.unspec).drop 4 = List.replicate 12 MemByte.unspec := rfl
  rw [htk16, hdp16, show (0 : Nat) + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp0
  have hszA_rep : List.replicate (C11.sizeof G.prog.tagEnv arr4) MemByte.unspec = List.replicate 16 MemByte.unspec := by
    rw [hsz16]
  rw [hszA_rep]
  icases hsp0.mp $$ HsA with ⟨Hs0, HsRest1⟩
  have hsp1 := C11.IrisLogic.Slice_split_at (GF := GF) aidA 4 1 amA (.declared arr4)
    (List.replicate 12 MemByte.unspec) 4
  have htk12 : (List.replicate 12 MemByte.unspec).take 4 = List.replicate 4 MemByte.unspec := rfl
  have hdp12 : (List.replicate 12 MemByte.unspec).drop 4 = List.replicate 8 MemByte.unspec := rfl
  rw [htk12, hdp12, show (4 : Nat) + (List.replicate 4 MemByte.unspec).length = 8 by decide] at hsp1
  icases hsp1.mp $$ HsRest1 with ⟨Hs1, HsRest2⟩
  have hsp2 := C11.IrisLogic.Slice_split_at (GF := GF) aidA 8 1 amA (.declared arr4)
    (List.replicate 8 MemByte.unspec) 4
  have htk8 : (List.replicate 8 MemByte.unspec).take 4 = List.replicate 4 MemByte.unspec := rfl
  have hdp8 : (List.replicate 8 MemByte.unspec).drop 4 = List.replicate 4 MemByte.unspec := rfl
  rw [htk8, hdp8, show (8 : Nat) + (List.replicate 4 MemByte.unspec).length = 12 by decide] at hsp2
  icases hsp2.mp $$ HsRest2 with ⟨Hs2, Hs3⟩
  -- Element pointers & validity lemmas
  let pElem : Nat → PtrVal := fun k => .obj aidA (.array arr4 []) k
  let pT : PtrVal := C11.initialDeclaredPtr aidT (.int tInt)
  have hvtaE : ∀ k, k < 4 →
      C11.IrisLogic.validTypedAccess G.prog.tagEnv amA (.declared arr4) (pElem k) (.int tInt) aidA (k * 4) := by
    intro k hk; rw [htag]
    refine ⟨rfl, ⟨0, .int tInt, 4, 4⟩, by decide, hk, by decide, by simp,
      by rw [hszA_eq]; change k * 4 + 4 ≤ 16; omega,
      ?_, .inr ⟨k * 4, .int tInt, ?_, rfl, by decide, by decide⟩⟩
    · simp [C11.alignof, C11.alignofInt, C11.sizeofInt, tInt]
    · match k, hk with
      | 0, _ | 1, _ | 2, _ | 3, _ => decide
  have hvtaT : C11.IrisLogic.validTypedAccess G.prog.tagEnv amT (.declared (.int tInt)) pT (.int tInt) aidT 0 := by
    rw [htag]
    refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, rfl, by rw [hszT_eq]; decide,
      by decide, .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
  have hncE : ∀ k aid dom idx, pElem k = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv amA.origin (C11.accessPathOf dom idx) = false := by
    intro k aid dom idx heq; dsimp only [pElem] at heq; cases heq; rw [htag, horigA]
    simp [C11.pathIsConst, C11.pathIsConst.go, C11.accessPathOf, arr4]
  have hncT : ∀ aid dom idx, pT = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv amT.origin (C11.accessPathOf dom idx) = false := by
    intro aid dom idx heq; dsimp only [pT, C11.initialDeclaredPtr] at heq; cases heq; rw [htag, horigT]; decide
  have heffE : ∀ k (hk : k < 4) (σ₁ : State) aid dom idx off, pElem k = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some (.declared arr4) →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amA
        (C11.accessPathOf dom idx) off (.int tInt) = .ok (.declared arr4) := by
    intro k hk σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he
    dsimp only [pElem] at heq; cases heq
    rw [htag] at hdom
    have hdi : di = ⟨0, .int tInt, 4, 4⟩ := by
      have : C11.resolveDomain [] (.array arr4 []) = some ⟨0, .int tInt, 4, 4⟩ := by decide
      rw [this] at hdom; exact (Option.some.inj hdom).symm
    subst hdi; simp at hoff; subst hoff
    have hok : C11.resolveEffSubobj [] arr4 [.index k] (k * 4) (.int tInt) = true := by
      match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ => decide
    rw [Std.ExtTreeMap.get?_eq_getElem?] at he
    cases hst : G.cfg.strictAliasing <;>
      simp [C11.checkEffectiveWrite, he, htag, show C11.isCharacterType (.int tInt) = false by decide,
        C11.accessPathOf, hok]
  have heffT : ∀ (σ₁ : State) aid dom idx off, pT = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some (.declared (.int tInt)) →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amT
        (C11.accessPathOf dom idx) off (.int tInt) = .ok (.declared (.int tInt)) := by
    intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he
    dsimp only [pT, C11.initialDeclaredPtr] at heq; cases heq
    rw [htag] at hdom
    have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
      have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
      rw [this] at hdom; exact (Option.some.inj hdom).symm
    subst hdi; simp at hoff; subst hoff
    have hok : C11.resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
    rw [Std.ExtTreeMap.get?_eq_getElem?] at he
    cases hst : G.cfg.strictAliasing <;>
      simp [C11.checkEffectiveWrite, he, htag, show C11.isCharacterType (.int tInt) = false by decide,
        C11.accessPathOf, hok]
  have hadA : ∀ m, C11.requireLive m aidA = .ok amA →
      C11.arrayDecay G.prog.tagEnv m (C11.initialDeclaredPtr aidA arr4) = .ok (pElem 0) := by
    intro m hreq; rw [htag]
    simp [C11.arrayDecay, C11.initialDeclaredPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
      C11.SubobjDomain.elemPath, pElem, show C11.sizeof [] arr4 = 16 by decide, bind, Except.bind]
  have hasA : ∀ k (hk : k < 4) m, C11.requireLive m aidA = .ok amA →
      C11.arrayShift G.prog.tagEnv m (pElem 0) (Int.ofNat k) = .ok (pElem k) := by
    intro k hk m hreq; rw [htag]
    simp [C11.arrayShift, pElem, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
      show C11.sizeof [] (.int tInt) = 4 by decide, bind, Except.bind]
    omega
  have haddrA : ∀ a (hfn : a.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun)
      (hslot : C11.lookupSlot a 10 = some aidA) Q,
      Q -∗ C11.IrisLogic.WPΔ (GF := GF) C11.Bound.readOnly ⊤ (.expr a (.localAddr 10) [])
        (fun v => iprop(⌜v = .ofPtr (C11.initialDeclaredPtr aidA arr4)⌝ ∗ Q)) := by
    intro a hfn hslot Q; iintro HQ
    iapply wpΔ_localAddr_ro a 10 sumArrayExFun aidA arr4 hfn hslot rfl
    isplitr; (ipureintro; rfl); iexact HQ
  -- Helper to unpack a WritablePointsTo integer cell back to its raw Slice
  have hunpackInt : ∀ (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal)
      (off : Nat) (n : Int) {Q : IProp GF},
      (∀ a' o', C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p (.int tInt) a' o' →
        a' = aid ∧ o' = off) →
      ⊢ WritablePointsTo (GF := GF) am Eeff p (.int tInt) 1 (.specified (.int tInt n)) -∗
        (Slice aid off 1 am Eeff (encodeInt tInt n) -∗ Q) -∗ Q := by
    intro aid am Eeff p off n Q hloc
    unfold WritablePointsTo PointsTo
    iintro ⟨_, %a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩ Hcont
    obtain ⟨rfl, rfl⟩ := hloc a' o' hv
    have hbs' : bs' = encodeInt tInt n := rep_int_bytes hr
    subst bs'
    iapply Hcont $$ Hs
  have hlocE : ∀ k (hk : k < 4) a' o',
      C11.IrisLogic.validTypedAccess G.prog.tagEnv amA (.declared arr4) (pElem k) (.int tInt) a' o' →
      a' = aidA ∧ o' = k * 4 := by
    intro k hk a' o' hv
    refine ⟨hv.1.symm, ?_⟩
    rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩
    rw [htag] at hdom
    have hdi : di = ⟨0, .int tInt, 4, 4⟩ := by
      have : C11.resolveDomain [] (.array arr4 []) = some ⟨0, .int tInt, 4, 4⟩ := by decide
      rw [this] at hdom; exact (Option.some.inj hdom).symm
    subst hdi; simp at hoff; omega
  have hlen10 : (encodeInt tInt 10).length = 4 := encodeInt_length tInt 10
  have hlen20 : (encodeInt tInt 20).length = 4 := encodeInt_length tInt 20
  have hlen30 : (encodeInt tInt 30).length = 4 := encodeInt_length tInt 30
  have hlen40 : (encodeInt tInt 40).length = 4 := encodeInt_length tInt 40
  -- Split Hs1/Hs2/Hs3 into half shares so arrayDecay/arrayShift keep a witness disjoint from the target cell
  -- Block 10: a[0] = 10
  dsimp only []
  iapply wp_transfer_block am1 10 [] sumArrayExFun sumArrayExFun.blocks[10] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_eval am1 10 9 _ [] sumArrayExFun sumArrayExFun.blocks[10] hfn1 rfl rfl
  iintro !>
  ihave Hw0 : WritablePointsTo amA (.declared arr4) (pElem 0) (.int tInt) 1 (.unspecified (.int tInt)) $$ [Hs0]
  · iapply slice_unspec4_to_wpt_int aidA amA (.declared arr4) 0 (pElem 0) (hvtaE 0 (by omega)) hroA $$ Hs0
  iapply wp_store_ro_sep am1 amA (.declared arr4) (pElem 0) (.int tInt)
    (.unspecified (.int tInt)) (.specified (.int tInt 10)) (encodeInt tInt 10)
    (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 0))) (.val (.ofInt tInt 10))
    [Frame.stmt am1 (.next 9)]
    (Slice aidA 4 1 amA (.declared arr4) (List.replicate 4 .unspec))
    (Slice aidA 8 1 amA (.declared arr4) (List.replicate 4 .unspec))
    (hncE 0) (encodeObj_int_ok G.prog.tagEnv 10 (by decide)) (by rw [hlen10, hsz4])
    (represents_int_ok G.prog.tagEnv 10 (by decide)) (heffE 0 (by omega))
    $$ [Hs1] [Hs2] Hw0 [] [] [HsaA HsaT HsT Hs3]
  · iexact Hs1
  · iexact Hs2
  · iintro Hs1'
    have hsm1 := (C11.IrisLogic.Slice_split_merge aidA 4 amA (.declared arr4) (List.replicate 4 .unspec) (Qp.half 1) (Qp.half 1))
    have hsm1mp := hsm1.mp; rw [Qp.half_add_half 1] at hsm1mp
    have hsm1mpr := hsm1.mpr; rw [Qp.half_add_half 1] at hsm1mpr
    icases hsm1mp $$ Hs1' with ⟨Hs1a, Hs1b⟩
    iapply wpΔ_arrayShift_ro_sep am1 _ _ (pElem 0) (pElem 0) tInt 0
      aidA 4 (Qp.half 1) amA (.declared arr4) (List.replicate 4 .unspec)
      (Slice aidA 4 (Qp.half 1) amA (.declared arr4) (List.replicate 4 .unspec)) iprop(True)
      (by decide) (hasA 0 (by omega)) $$ Hs1a [] Hs1b
    · itrivial
    · iintro Ha
      iapply wpΔ_arrayDecay_ro am1 _ (C11.initialDeclaredPtr aidA arr4) (pElem 0)
        aidA 4 (Qp.half 1) amA (.declared arr4) (List.replicate 4 .unspec)
        (by decide) hadA (haddrA am1 hfn1 rfl) $$ Ha
      iintro Ha'; isplitr; (ipureintro; rfl); iexact Ha'
    · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
    · iintro Ha' _ Hb'; isplitr; (ipureintro; rfl); iapply hsm1mpr; iframe Ha' Hb'
  · iintro Hs2'; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); iexact Hs2'
  · iintro Hs1' Hs2' Hw0'
    dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
    iapply hunpackInt aidA amA (.declared arr4) (pElem 0) 0 10 (hlocE 0 (by omega)) $$ Hw0'
    iintro Hs0'
    -- Block 9: a[1] = 20
    iapply wp_transfer_block am1 9 [] sumArrayExFun sumArrayExFun.blocks[9] hfn1 rfl rfl
    iintro !>
    iapply wp_stmt_eval am1 9 8 _ [] sumArrayExFun sumArrayExFun.blocks[9] hfn1 rfl rfl
    iintro !>
    ihave Hw1 : WritablePointsTo amA (.declared arr4) (pElem 1) (.int tInt) 1 (.unspecified (.int tInt)) $$ [Hs1']
    · iapply slice_unspec4_to_wpt_int aidA amA (.declared arr4) 4 (pElem 1) (hvtaE 1 (by omega)) hroA $$ Hs1'
    iapply wp_store_ro_sep am1 amA (.declared arr4) (pElem 1) (.int tInt)
      (.unspecified (.int tInt)) (.specified (.int tInt 20)) (encodeInt tInt 20)
      (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 1))) (.val (.ofInt tInt 20))
      [Frame.stmt am1 (.next 8)]
      (Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
      (hncE 1) (encodeObj_int_ok G.prog.tagEnv 20 (by decide)) (by rw [hlen20, hsz4])
      (represents_int_ok G.prog.tagEnv 20 (by decide)) (heffE 1 (by omega))
      $$ [Hs0'] [] Hw1 [] [] [HsaA HsaT HsT Hs2' Hs3]
    · iexact Hs0'
    · itrivial
    · iintro Ha0
      have hsm0 := (C11.IrisLogic.Slice_split_merge aidA 0 amA (.declared arr4) (encodeInt tInt 10) (Qp.half 1) (Qp.half 1))
      have hsm0mp := hsm0.mp; rw [Qp.half_add_half 1] at hsm0mp
      have hsm0mpr := hsm0.mpr; rw [Qp.half_add_half 1] at hsm0mpr
      icases hsm0mp $$ Ha0 with ⟨Ha0a, Ha0b⟩
      iapply wpΔ_arrayShift_ro_sep am1 _ _ (pElem 0) (pElem 1) tInt 1
        aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
        (Slice aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
        (by rw [hlen10]; omega) (hasA 1 (by omega)) $$ Ha0a [] Ha0b
      · itrivial
      · iintro Ha
        iapply wpΔ_arrayDecay_ro am1 _ (C11.initialDeclaredPtr aidA arr4) (pElem 0)
          aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
          (by rw [hlen10]; omega) hadA (haddrA am1 hfn1 rfl) $$ Ha
        iintro Ha'; isplitr; (ipureintro; rfl); iexact Ha'
      · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
      · iintro Ha' _ Hb'; isplitr; (ipureintro; rfl); iapply hsm0mpr; iframe Ha' Hb'
    · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
    · iintro Hs0'' _ Hw1'
      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
      iapply hunpackInt aidA amA (.declared arr4) (pElem 1) 4 20 (hlocE 1 (by omega)) $$ Hw1'
      iintro Hs1''
      -- Block 8: a[2] = 30
      iapply wp_transfer_block am1 8 [] sumArrayExFun sumArrayExFun.blocks[8] hfn1 rfl rfl
      iintro !>
      iapply wp_stmt_eval am1 8 7 _ [] sumArrayExFun sumArrayExFun.blocks[8] hfn1 rfl rfl
      iintro !>
      ihave Hw2 : WritablePointsTo amA (.declared arr4) (pElem 2) (.int tInt) 1 (.unspecified (.int tInt)) $$ [Hs2']
      · iapply slice_unspec4_to_wpt_int aidA amA (.declared arr4) 8 (pElem 2) (hvtaE 2 (by omega)) hroA $$ Hs2'
      iapply wp_store_ro_sep am1 amA (.declared arr4) (pElem 2) (.int tInt)
        (.unspecified (.int tInt)) (.specified (.int tInt 30)) (encodeInt tInt 30)
        (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 2))) (.val (.ofInt tInt 30))
        [Frame.stmt am1 (.next 7)]
        (Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
        (hncE 2) (encodeObj_int_ok G.prog.tagEnv 30 (by decide)) (by rw [hlen30, hsz4])
        (represents_int_ok G.prog.tagEnv 30 (by decide)) (heffE 2 (by omega))
        $$ [Hs0''] [] Hw2 [] [] [HsaA HsaT HsT Hs1'' Hs3]
      · iexact Hs0''
      · itrivial
      · iintro Ha0
        have hsm0 := (C11.IrisLogic.Slice_split_merge aidA 0 amA (.declared arr4) (encodeInt tInt 10) (Qp.half 1) (Qp.half 1))
        have hsm0mp := hsm0.mp; rw [Qp.half_add_half 1] at hsm0mp
        have hsm0mpr := hsm0.mpr; rw [Qp.half_add_half 1] at hsm0mpr
        icases hsm0mp $$ Ha0 with ⟨Ha0a, Ha0b⟩
        iapply wpΔ_arrayShift_ro_sep am1 _ _ (pElem 0) (pElem 2) tInt 2
          aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
          (Slice aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
          (by rw [hlen10]; omega) (hasA 2 (by omega)) $$ Ha0a [] Ha0b
        · itrivial
        · iintro Ha
          iapply wpΔ_arrayDecay_ro am1 _ (C11.initialDeclaredPtr aidA arr4) (pElem 0)
            aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
            (by rw [hlen10]; omega) hadA (haddrA am1 hfn1 rfl) $$ Ha
          iintro Ha'; isplitr; (ipureintro; rfl); iexact Ha'
        · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
        · iintro Ha' _ Hb'; isplitr; (ipureintro; rfl); iapply hsm0mpr; iframe Ha' Hb'
      · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
      · iintro Hs0''' _ Hw2'
        dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
        iapply hunpackInt aidA amA (.declared arr4) (pElem 2) 8 30 (hlocE 2 (by omega)) $$ Hw2'
        iintro Hs2''
        -- Block 7: a[3] = 40
        iapply wp_transfer_block am1 7 [] sumArrayExFun sumArrayExFun.blocks[7] hfn1 rfl rfl
        iintro !>
        iapply wp_stmt_eval am1 7 6 _ [] sumArrayExFun sumArrayExFun.blocks[7] hfn1 rfl rfl
        iintro !>
        ihave Hw3 : WritablePointsTo amA (.declared arr4) (pElem 3) (.int tInt) 1 (.unspecified (.int tInt)) $$ [Hs3]
        · iapply slice_unspec4_to_wpt_int aidA amA (.declared arr4) 12 (pElem 3) (hvtaE 3 (by omega)) hroA $$ Hs3
        iapply wp_store_ro_sep am1 amA (.declared arr4) (pElem 3) (.int tInt)
          (.unspecified (.int tInt)) (.specified (.int tInt 40)) (encodeInt tInt 40)
          (.arrayShift (.arrayDecay (.localAddr 10)) (.val (.ofInt tInt 3))) (.val (.ofInt tInt 40))
          [Frame.stmt am1 (.next 6)]
          (Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
          (hncE 3) (encodeObj_int_ok G.prog.tagEnv 40 (by decide)) (by rw [hlen40, hsz4])
          (represents_int_ok G.prog.tagEnv 40 (by decide)) (heffE 3 (by omega))
          $$ [Hs0'''] [] Hw3 [] [] [HsaA HsaT HsT Hs1'' Hs2'']
        · iexact Hs0'''
        · itrivial
        · iintro Ha0
          have hsm0 := (C11.IrisLogic.Slice_split_merge aidA 0 amA (.declared arr4) (encodeInt tInt 10) (Qp.half 1) (Qp.half 1))
          have hsm0mp := hsm0.mp; rw [Qp.half_add_half 1] at hsm0mp
          have hsm0mpr := hsm0.mpr; rw [Qp.half_add_half 1] at hsm0mpr
          icases hsm0mp $$ Ha0 with ⟨Ha0a, Ha0b⟩
          iapply wpΔ_arrayShift_ro_sep am1 _ _ (pElem 0) (pElem 3) tInt 3
            aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
            (Slice aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)) iprop(True)
            (by rw [hlen10]; omega) (hasA 3 (by omega)) $$ Ha0a [] Ha0b
          · itrivial
          · iintro Ha
            iapply wpΔ_arrayDecay_ro am1 _ (C11.initialDeclaredPtr aidA arr4) (pElem 0)
              aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
              (by rw [hlen10]; omega) hadA (haddrA am1 hfn1 rfl) $$ Ha
            iintro Ha'; isplitr; (ipureintro; rfl); iexact Ha'
          · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
          · iintro Ha' _ Hb'; isplitr; (ipureintro; rfl); iapply hsm0mpr; iframe Ha' Hb'
        · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
        · iintro Hs0F _ Hw3'
          dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
          iapply hunpackInt aidA amA (.declared arr4) (pElem 3) 12 40 (hlocE 3 (by omega)) $$ Hw3'
          iintro Hs3F
          -- Block 6: int total = 0;
          iapply wp_transfer_block am1 6 [] sumArrayExFun sumArrayExFun.blocks[6] hfn1 rfl rfl
          iintro !>
          iapply wp_stmt_init am1 6 3 11 _ [] sumArrayExFun sumArrayExFun.blocks[6] hfn1 rfl rfl
          iintro !>
          iapply wp_term_val am1 (.ofInt tInt 0) _
          iintro !>
          dsimp only [finish, Val.ofInt]
          have hlen0 : (encodeInt tInt 0).length = 4 := encodeInt_length tInt 0
          iapply wp_resume_initDecl am1 11 3 sumArrayExFun aidT amT (.int tInt)
            (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
            (encodeInt tInt 0) (.specified (.int tInt 0)) []
            hfn1 rfl rfl (by omega) (by omega) (by omega) hszT_eq.symm
            (encodeObj_int_ok G.prog.tagEnv 0 (by decide)) (by rw [hlen0, hszT_eq]) $$ HsT
          iintro !> HsT0
          -- Enter scope 3: (12, int)
          iapply wp_transfer_enter am1 3 3 sumArrayExFun sumArrayExFun.blocks[3]
            sumArrayExFun.scopes[1] [] hfn1 rfl rfl rfl rfl
          iintro !>
          simp only [sumArrayExFun, List.getElem_cons_succ, List.getElem_cons_zero]
          iapply wp_enterScope_cons am1 3 12 (.int tInt) [] [] (.block 3) [] (by omega)
          iintro !> %aidI %amI %⟨hdurI, horigI, hszI, halI, hroI⟩ HsaI HsI
          have hszI_eq : amI.size = 4 := by omega
          iapply wp_enterScope_nil am1 3 [(12, aidI)] (.block 3) []
          iintro !>
          let amLoop : Activation := ⟨some 0, [⟨3, [(12, aidI)]⟩, ⟨1, [(11, aidT), (10, aidA)]⟩], []⟩
          have hfnL : amLoop.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
          -- Block 3: int i = 0;
          iapply wp_transfer_block amLoop 3 [] sumArrayExFun sumArrayExFun.blocks[3] hfnL rfl rfl
          iintro !>
          iapply wp_stmt_init amLoop 3 2 12 _ [] sumArrayExFun sumArrayExFun.blocks[3] hfnL rfl rfl
          iintro !>
          iapply wp_term_val amLoop (.ofInt tInt 0) _
          iintro !>
          dsimp only [finish, Val.ofInt]
          iapply wp_resume_initDecl amLoop 12 2 sumArrayExFun aidI amI (.int tInt)
            (List.replicate (C11.sizeof G.prog.tagEnv (.int tInt)) .unspec)
            (encodeInt tInt 0) (.specified (.int tInt 0)) []
            hfnL rfl rfl (by omega) (by omega) (by omega) hszI_eq.symm
            (encodeObj_int_ok G.prog.tagEnv 0 (by decide)) (by rw [hlen0, hszI_eq]) $$ HsI
          iintro !> HsI0
          let pI : PtrVal := C11.initialDeclaredPtr aidI (.int tInt)
          have hvtaI : C11.IrisLogic.validTypedAccess G.prog.tagEnv amI (.declared (.int tInt)) pI (.int tInt) aidI 0 := by
            rw [htag]
            refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, Nat.zero_lt_one, by decide, rfl, by rw [hszI_eq]; decide,
              by decide, .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
          have hncI : ∀ aid dom idx, pI = .obj aid dom idx →
              C11.pathIsConst G.prog.tagEnv amI.origin (C11.accessPathOf dom idx) = false := by
            intro aid dom idx heq; dsimp only [pI, C11.initialDeclaredPtr] at heq; cases heq; rw [htag, horigI]; decide
          have heffI : ∀ (σ₁ : State) aid dom idx off, pI = .obj aid dom idx →
              (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
              σ₁.mem.effective.get? aid = some (.declared (.int tInt)) →
              C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid amI
                (C11.accessPathOf dom idx) off (.int tInt) = .ok (.declared (.int tInt)) := by
            intro σ₁ aid dom idx off heq ⟨di, hdom, hoff⟩ he
            dsimp only [pI, C11.initialDeclaredPtr] at heq; cases heq
            rw [htag] at hdom
            have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
              have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
              rw [this] at hdom; exact (Option.some.inj hdom).symm
            subst hdi; simp at hoff; subst hoff
            have hok : C11.resolveEffSubobj [] (.int tInt) [] 0 (.int tInt) = true := by decide
            rw [Std.ExtTreeMap.get?_eq_getElem?] at he
            cases hst : G.cfg.strictAliasing <;>
              simp [C11.checkEffectiveWrite, he, htag, show C11.isCharacterType (.int tInt) = false by decide,
                C11.accessPathOf, hok]
          have hlocT : ∀ a' o',
              C11.IrisLogic.validTypedAccess G.prog.tagEnv amT (.declared (.int tInt)) pT (.int tInt) a' o' →
              a' = aidT ∧ o' = 0 := by
            intro a' o' hv; refine ⟨hv.1.symm, ?_⟩
            rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩; rw [htag] at hdom
            have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
              have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
              rw [this] at hdom; exact (Option.some.inj hdom).symm
            subst hdi; simp at hoff; omega
          have hlocI : ∀ a' o',
              C11.IrisLogic.validTypedAccess G.prog.tagEnv amI (.declared (.int tInt)) pI (.int tInt) a' o' →
              a' = aidI ∧ o' = 0 := by
            intro a' o' hv; refine ⟨hv.1.symm, ?_⟩
            rcases hv with ⟨_, di, hdom, _, _, hoff, _, _, _⟩; rw [htag] at hdom
            have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
              have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
              rw [this] at hdom; exact (Option.some.inj hdom).symm
            subst hdi; simp at hoff; omega
          ihave HwT0 : WritablePointsTo amT (.declared (.int tInt)) pT (.int tInt) 1 (.specified (.int tInt 0)) $$ [HsT0]
          · unfold WritablePointsTo PointsTo
            isplitr; (ipureintro; exact hroT)
            iexists aidT, 0, encodeInt tInt 0
            isplitr; (ipureintro; exact ⟨hvtaT, by rw [hlen0, hsz4], represents_int_ok G.prog.tagEnv 0 (by decide)⟩)
            iexact HsT0
          ihave HwI0 : WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt 0)) $$ [HsI0]
          · unfold WritablePointsTo PointsTo
            isplitr; (ipureintro; exact hroI)
            iexists aidI, 0, encodeInt tInt 0
            isplitr; (ipureintro; exact ⟨hvtaI, by rw [hlen0, hsz4], represents_int_ok G.prog.tagEnv 0 (by decide)⟩)
            iexact HsI0
          -- Loop invariant I pc a (non-False only at pc = 2, a = amLoop)
          let Inv : IProp GF := iprop(
            ∃ k : Nat, ⌜k ≤ 4⌝ ∗
              C11.IrisLogic.stackAlloc (C11.initialDeclaredPtr aidA arr4) arr4 ∗
              C11.IrisLogic.stackAlloc pT (.int tInt) ∗
              C11.IrisLogic.stackAlloc pI (.int tInt) ∗
              Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) ∗
              Slice aidA 4 1 amA (.declared arr4) (encodeInt tInt 20) ∗
              Slice aidA 8 1 amA (.declared arr4) (encodeInt tInt 30) ∗
              Slice aidA 12 1 amA (.declared arr4) (encodeInt tInt 40) ∗
              WritablePointsTo amT (.declared (.int tInt)) pT (.int tInt) 1 (.specified (.int tInt (sumFirst k))) ∗
              WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
          let I : BlockId → Activation → IProp GF := fun pc a =>
            if pc = 2 ∧ a = amLoop then Inv else iprop(False)
          iapply wp_transfer_block amLoop 2 [] sumArrayExFun sumArrayExFun.blocks[2] hfnL rfl rfl
          iintro !>
          iapply wp_cfg_invariants I ?_ 2 amLoop $$ [HsaA HsaT HsaI Hs0F Hs1'' Hs2'' Hs3F HwT0 HwI0]
          · -- Prove preservation of loop invariant I at pc = 2
            intro pc a
            by_cases hpc : pc = 2 ∧ a = amLoop
            · rcases hpc with ⟨rfl, rfl⟩
              simp only [I, _root_.and_self, ↓reduceIte]
              iintro IH HI
              icases HI with ⟨%k, %hk, HsaA, HsaT, HsaI, Hs0, Hs1, Hs2, Hs3, HwT, HwI⟩
              iapply wp_stmt_branch amLoop 2 5 1 _ [] sumArrayExFun sumArrayExFun.blocks[2] hfnL rfl rfl
              iintro !>
              have hk_ir : C11.inRange tInt (Int.ofNat k) = true := by
                match k, hk with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => decide
              have hbr_eval : ∀ (σ : State), True := fun _ => trivial
              iapply wp_expr_ro amLoop _ [Frame.stmt amLoop (.branch 5 1)]
              iapply wpΔ_binOp_ro amLoop .lt tInt _ _ (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 4)
                (.ofInt tInt (if Int.ofNat k < 4 then 1 else 0))
                (WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
                iprop(True)
                (evalTermBinOp_lt_int (Int.ofNat k) 4 hk_ir (by decide))
                $$ [HwI] [] [] [] [IH HsaA HsaT HsaI Hs0 Hs1 Hs2 Hs3 HwT]
              · iexact HwI
              · itrivial
              · iintro HwI'
                unfold WritablePointsTo; icases HwI' with ⟨%hro', HpI⟩
                iapply wpΔ_load_int_ro amLoop amI (.declared (.int tInt)) _ (Int.ofNat k) 1 _
                  (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro amLoop 12 sumArrayExFun aidI (.int tInt) hfnL rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                  $$ HpI
                iintro HpI'; isplitr; (ipureintro; rfl); isplitr; (ipureintro; exact hro'); iexact HpI'
              · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
              · iintro HwI' _
                dsimp only [finish]
                by_cases hlt : k < 4
                · have hcond : (if Int.ofNat k < 4 then (1 : Int) else 0) = 1 := by
                    rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
                  rw [hcond]
                  iapply wp_resume_branch_true amLoop 5 1 (.ofInt tInt 1) [] (fun _ => rfl)
                  iintro !>
                  -- Enter empty scope 2: block 5
                  iapply wp_transfer_enter amLoop 5 2 sumArrayExFun sumArrayExFun.blocks[5]
                    sumArrayExFun.scopes[2] [] hfnL rfl rfl rfl rfl
                  iintro !>
                  simp only [sumArrayExFun, List.getElem_cons_succ, List.getElem_cons_zero]
                  iapply wp_enterScope_nil amLoop 2 [] (.block 5) []
                  iintro !>
                  let amBody : Activation := ⟨some 0, [⟨2, []⟩, ⟨3, [(12, aidI)]⟩, ⟨1, [(11, aidT), (10, aidA)]⟩], []⟩
                  have hfnB : amBody.fn.bind (C11.lookupFunById G.prog) = some sumArrayExFun := by rw [hprog]; rfl
                  iapply wp_transfer_block amBody 5 [] sumArrayExFun sumArrayExFun.blocks[5] hfnB rfl rfl
                  iintro !>
                  iapply wp_stmt_eval amBody 5 4 _ [] sumArrayExFun sumArrayExFun.blocks[5] hfnB rfl rfl
                  iintro !>
                  -- Compute element value at index k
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
                  -- Block 5: total = total + a[k]
                  iapply wp_store_self_ro amBody amT (.declared (.int tInt)) pT (.int tInt)
                    (.specified (.int tInt (sumFirst k))) (.specified (.int tInt (sumFirst (k + 1))))
                    (encodeInt tInt (sumFirst (k + 1)))
                    (.localAddr 11)
                    (.binOp .add tInt (.load (.int tInt) (.localAddr 11))
                      (.load (.int tInt) (.arrayShift (.arrayDecay (.localAddr 10)) (.load (.int tInt) (.localAddr 12)))))
                    [Frame.stmt amBody (.next 4)]
                    iprop(Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) ∗
                          Slice aidA 4 1 amA (.declared arr4) (encodeInt tInt 20) ∗
                          Slice aidA 8 1 amA (.declared arr4) (encodeInt tInt 30) ∗
                          Slice aidA 12 1 amA (.declared arr4) (encodeInt tInt 40) ∗
                          WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
                    hncT (encodeObj_int_ok G.prog.tagEnv (sumFirst (k + 1)) hsum1_ir)
                    (by rw [encodeInt_length, htag]; decide)
                    (represents_int_ok G.prog.tagEnv (sumFirst (k + 1)) hsum1_ir) heffT
                    $$ [Hs0 Hs1 Hs2 Hs3 HwI'] HwT [] [] [HsaA HsaT HsaI IH]
                  · iframe Hs0 Hs1 Hs2 Hs3 HwI'
                  · iapply wpΔ_localAddr_ro amBody 11 sumArrayExFun aidT (.int tInt) hfnB rfl rfl
                    ipureintro; rfl
                  · iintro ⟨Hs0, Hs1, Hs2, Hs3, HwI'⟩ HwT
                    iapply wpΔ_binOp_ro amBody .add tInt _ _ (.ofInt tInt (sumFirst k)) (.ofInt tInt (arrElemVal k))
                      (.ofInt tInt (sumFirst (k + 1)))
                      (WritablePointsTo amT (.declared (.int tInt)) pT (.int tInt) 1 (.specified (.int tInt (sumFirst k))))
                      iprop(Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) ∗
                            Slice aidA 4 1 amA (.declared arr4) (encodeInt tInt 20) ∗
                            Slice aidA 8 1 amA (.declared arr4) (encodeInt tInt 30) ∗
                            Slice aidA 12 1 amA (.declared arr4) (encodeInt tInt 40) ∗
                            WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
                      hadd_ok $$ [HwT] [Hs0 Hs1 Hs2 Hs3 HwI'] [] [] []
                    · iexact HwT
                    · iframe Hs0 Hs1 Hs2 Hs3 HwI'
                    · iintro HwT'
                      unfold WritablePointsTo; icases HwT' with ⟨%hro', HpT⟩
                      iapply wpΔ_load_int_ro amBody amT (.declared (.int tInt)) _ (sumFirst k) 1 _
                        (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro amBody 11 sumArrayExFun aidT (.int tInt) hfnB rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                        $$ HpT
                      iintro HpT'; isplitr; (ipureintro; rfl); isplitr; (ipureintro; exact hro'); iexact HpT'
                    · iintro ⟨Hs0, Hs1, Hs2, Hs3, HwI'⟩
                      iapply C11.IrisLogic.wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
                      iintro !>
                      have hbl := C11.IrisLogic.wpΔ_bind_frame (GF := GF) (E := ⊤) (δ := C11.Bound.readOnly)
                        (Φ := fun v => iprop(⌜v = .ofInt tInt (arrElemVal k)⌝ ∗
                          (Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) ∗
                           Slice aidA 4 1 amA (.declared arr4) (encodeInt tInt 20) ∗
                           Slice aidA 8 1 amA (.declared arr4) (encodeInt tInt 30) ∗
                           Slice aidA 12 1 amA (.declared arr4) (encodeInt tInt 40) ∗
                           WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))))
                        (.expr amBody (.load (.int tInt))) (.expr amBody (.arrayShift (.arrayDecay (.localAddr 10)) (.load (.int tInt) (.localAddr 12))) [])
                      dsimp only [plug, List.nil_append] at hbl; iapply hbl
                      -- Split Hs0 into two halves so arrayDecay and arrayShift have witness independent of element k
                      have hsm0 := (C11.IrisLogic.Slice_split_merge aidA 0 amA (.declared arr4) (encodeInt tInt 10) (Qp.half 1) (Qp.half 1))
                      have hsm0mp := hsm0.mp; rw [Qp.half_add_half 1] at hsm0mp
                      have hsm0mpr := hsm0.mpr; rw [Qp.half_add_half 1] at hsm0mpr
                      icases hsm0mp $$ Hs0 with ⟨Hs0a, Hs0b⟩
                      iapply wpΔ_arrayShift_ro_sep amBody _ _ (pElem 0) (pElem k) tInt (Int.ofNat k)
                        aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
                        (Slice aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10))
                        (WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
                        (by rw [hlen10]; omega) (hasA k hlt) $$ Hs0a HwI' Hs0b [] [] [Hs1 Hs2 Hs3]
                      · iintro Ha
                        iapply wpΔ_arrayDecay_ro amBody _ (C11.initialDeclaredPtr aidA arr4) (pElem 0)
                          aidA 0 (Qp.half 1) amA (.declared arr4) (encodeInt tInt 10)
                          (by rw [hlen10]; omega) hadA (haddrA amBody hfnB rfl) $$ Ha
                        iintro Ha'; isplitr; (ipureintro; rfl); iexact Ha'
                      · iintro HwI'
                        unfold WritablePointsTo; icases HwI' with ⟨%hro', HpI⟩
                        iapply wpΔ_load_int_ro amBody amI (.declared (.int tInt)) _ (Int.ofNat k) 1 _
                          (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro amBody 12 sumArrayExFun aidI (.int tInt) hfnB rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                          $$ HpI
                        iintro HpI'; isplitr; (ipureintro; rfl); isplitr; (ipureintro; exact hro'); iexact HpI'
                      · iintro Ha' HwI'' Hb'
                        ihave Hs0R : Slice aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) $$ [Ha' Hb']
                        · iapply hsm0mpr; iframe Ha' Hb'
                        -- Case-split k ∈ {0, 1, 2, 3} to read the exact element slice
                        rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl
                        · ihave Hp0 : PointsTo amA (.declared arr4) (pElem 0) (.int tInt) 1 (.specified (.int tInt 10)) $$ [Hs0R]
                          · unfold PointsTo; iexists aidA, 0, encodeInt tInt 10
                            isplitr; (ipureintro; exact ⟨hvtaE 0 (by omega), by rw [hlen10, hsz4], represents_int_ok G.prog.tagEnv 10 (by decide)⟩); iexact Hs0R
                          iapply C11.IrisLogic.wpΔ_load_int amBody amA (.declared arr4) (pElem 0) tInt 1 10 [] $$ Hp0
                          iintro !> Hp0'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
                          unfold PointsTo; icases Hp0' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
                          obtain ⟨rfl, rfl⟩ := hlocE 0 (by omega) a' o' hv
                          have : bs' = encodeInt tInt 10 := rep_int_bytes hr; subst bs'
                          isplitr; (ipureintro; rfl); iframe Hs Hs1 Hs2 Hs3 HwI''
                        · ihave Hp1 : PointsTo amA (.declared arr4) (pElem 1) (.int tInt) 1 (.specified (.int tInt 20)) $$ [Hs1]
                          · unfold PointsTo; iexists aidA, 4, encodeInt tInt 20
                            isplitr; (ipureintro; exact ⟨hvtaE 1 (by omega), by rw [hlen20, hsz4], represents_int_ok G.prog.tagEnv 20 (by decide)⟩); iexact Hs1
                          iapply C11.IrisLogic.wpΔ_load_int amBody amA (.declared arr4) (pElem 1) tInt 1 20 [] $$ Hp1
                          iintro !> Hp1'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
                          unfold PointsTo; icases Hp1' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
                          obtain ⟨rfl, rfl⟩ := hlocE 1 (by omega) a' o' hv
                          have : bs' = encodeInt tInt 20 := rep_int_bytes hr; subst bs'
                          isplitr; (ipureintro; rfl); iframe Hs0R Hs Hs2 Hs3 HwI''
                        · ihave Hp2 : PointsTo amA (.declared arr4) (pElem 2) (.int tInt) 1 (.specified (.int tInt 30)) $$ [Hs2]
                          · unfold PointsTo; iexists aidA, 8, encodeInt tInt 30
                            isplitr; (ipureintro; exact ⟨hvtaE 2 (by omega), by rw [hlen30, hsz4], represents_int_ok G.prog.tagEnv 30 (by decide)⟩); iexact Hs2
                          iapply C11.IrisLogic.wpΔ_load_int amBody amA (.declared arr4) (pElem 2) tInt 1 30 [] $$ Hp2
                          iintro !> Hp2'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
                          unfold PointsTo; icases Hp2' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
                          obtain ⟨rfl, rfl⟩ := hlocE 2 (by omega) a' o' hv
                          have : bs' = encodeInt tInt 30 := rep_int_bytes hr; subst bs'
                          isplitr; (ipureintro; rfl); iframe Hs0R Hs1 Hs Hs3 HwI''
                        · ihave Hp3 : PointsTo amA (.declared arr4) (pElem 3) (.int tInt) 1 (.specified (.int tInt 40)) $$ [Hs3]
                          · unfold PointsTo; iexists aidA, 12, encodeInt tInt 40
                            isplitr; (ipureintro; exact ⟨hvtaE 3 (by omega), by rw [hlen40, hsz4], represents_int_ok G.prog.tagEnv 40 (by decide)⟩); iexact Hs3
                          iapply C11.IrisLogic.wpΔ_load_int amBody amA (.declared arr4) (pElem 3) tInt 1 40 [] $$ Hp3
                          iintro !> Hp3'; dsimp only [finish]; iapply C11.IrisLogic.wpΔ_val
                          unfold PointsTo; icases Hp3' with ⟨%a', %o', %bs', %⟨hv, _, hr⟩, Hs⟩
                          obtain ⟨rfl, rfl⟩ := hlocE 3 (by omega) a' o' hv
                          have : bs' = encodeInt tInt 40 := rep_int_bytes hr; subst bs'
                          isplitr; (ipureintro; rfl); iframe Hs0R Hs1 Hs2 Hs HwI''
                    · iintro HwT' ⟨Hs0, Hs1, Hs2, Hs3, HwI''⟩
                      isplitr; (ipureintro; rfl); iframe Hs0 Hs1 Hs2 Hs3 HwI'' HwT'
                  · iintro ⟨Hs0, Hs1, Hs2, Hs3, HwI'⟩ HwT1
                    dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                    -- Transfer to block 4 (pops empty scope 2)
                    iapply wp_transfer_pop_empty amBody 2 [⟨3, [(12, aidI)]⟩, ⟨1, [(11, aidT), (10, aidA)]⟩] (.block 4) [] sumArrayExFun
                      [1, 3] hfnB rfl rfl (by simp [amBody, C11.Activation.scopePath, C11.commonPrefixLen])
                    iintro !>
                    iapply wp_transfer_block amLoop 4 [] sumArrayExFun sumArrayExFun.blocks[4] hfnL rfl rfl
                    iintro !>
                    iapply wp_stmt_eval amLoop 4 2 _ [] sumArrayExFun sumArrayExFun.blocks[4] hfnL rfl rfl
                    iintro !>
                    have hk1_ir : C11.inRange tInt (Int.ofNat (k + 1)) = true := by
                      rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl | rfl <;> decide
                    have hinc_ok : C11.evalTermBinOp .add tInt (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 1) =
                        .ok (.ofInt tInt (Int.ofNat (k + 1))) := by
                      have h := evalTermBinOp_add_int (Int.ofNat k) 1 hk_ir (by decide) (by simpa using hk1_ir)
                      simpa using h
                    -- Block 4: i = i + 1;
                    iapply wp_store_self_ro amLoop amI (.declared (.int tInt)) pI (.int tInt)
                      (.specified (.int tInt (Int.ofNat k))) (.specified (.int tInt (Int.ofNat (k + 1))))
                      (encodeInt tInt (Int.ofNat (k + 1)))
                      (.localAddr 12) (.binOp .add tInt (.load (.int tInt) (.localAddr 12)) (.val (.ofInt tInt 1)))
                      [Frame.stmt amLoop (.next 2)] iprop(True)
                      hncI (encodeObj_int_ok G.prog.tagEnv (Int.ofNat (k + 1)) hk1_ir)
                      (by rw [encodeInt_length, htag]; decide)
                      (represents_int_ok G.prog.tagEnv (Int.ofNat (k + 1)) hk1_ir) heffI
                      $$ [] HwI' [] [] [HsaA HsaT HsaI Hs0 Hs1 Hs2 Hs3 HwT1 IH]
                    · itrivial
                    · iapply wpΔ_localAddr_ro amLoop 12 sumArrayExFun aidI (.int tInt) hfnL rfl rfl
                      ipureintro; rfl
                    · iintro _ HwI
                      iapply wpΔ_binOp_ro amLoop .add tInt _ _ (.ofInt tInt (Int.ofNat k)) (.ofInt tInt 1)
                        (.ofInt tInt (Int.ofNat (k + 1)))
                        (WritablePointsTo amI (.declared (.int tInt)) pI (.int tInt) 1 (.specified (.int tInt (Int.ofNat k))))
                        iprop(True) hinc_ok $$ [HwI] [] [] [] []
                      · iexact HwI
                      · itrivial
                      · iintro HwI'
                        unfold WritablePointsTo; icases HwI' with ⟨%hro', HpI⟩
                        iapply wpΔ_load_int_ro amLoop amI (.declared (.int tInt)) _ (Int.ofNat k) 1 _
                          (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro amLoop 12 sumArrayExFun aidI (.int tInt) hfnL rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                          $$ HpI
                        iintro HpI'; isplitr; (ipureintro; rfl); isplitr; (ipureintro; exact hro'); iexact HpI'
                      · iintro _; iapply wpΔ_val_ro; isplitr; (ipureintro; rfl); itrivial
                      · iintro HwI' _; isplitr; (ipureintro; rfl); isplitr; itrivial; iexact HwI'
                    · iintro _ HwI1
                      dsimp only [finish]; iapply wp_resume_stmt_next; iintro !>
                      iapply wp_transfer_block amLoop 2 [] sumArrayExFun sumArrayExFun.blocks[2] hfnL rfl rfl
                      iintro !>
                      iapply IH $$ %2 %amLoop
                      simp only [I, _root_.and_self, ↓reduceIte]
                      iexists (k + 1); isplitr; (ipureintro; omega)
                      iframe HsaA HsaT HsaI Hs0 Hs1 Hs2 Hs3 HwT1 HwI1
                · -- Exit loop: k = 4, sumFirst 4 = 100
                  have hk4 : k = 4 := by omega
                  subst hk4
                  have hcond : (if Int.ofNat 4 < 4 then (1 : Int) else 0) = 0 := by decide
                  rw [hcond]
                  iapply wp_resume_branch_false amLoop 5 1 (.ofInt tInt 0) [] (fun _ => rfl)
                  iintro !>
                  -- Transfer to block 1: pop scope 3 (aidI)
                  iapply wp_transfer_pop_slot amLoop 3 12 aidI [] [⟨1, [(11, aidT), (10, aidA)]⟩]
                    (.block 1) [] sumArrayExFun [1]
                    (.int tInt) amI (.declared (.int tInt)) (by omega) hfnL rfl rfl
                    (by simp [amLoop, C11.Activation.scopePath, C11.commonPrefixLen])
                    $$ HsaI [HwI']
                  · unfold WritablePointsTo PointsTo C11.IrisLogic.FullBlock
                    icases HwI' with ⟨_, %a', %o', %bs', %⟨hv, hl, _⟩, Hs⟩
                    obtain ⟨rfl, rfl⟩ := hlocI a' o' hv
                    iexists bs'; isplitr; (ipureintro; rw [hl, hsz4, hszI_eq]); iexact Hs
                  · iintro !>
                    iapply wp_transfer_pop_empty ⟨some 0, [⟨3, []⟩, ⟨1, [(11, aidT), (10, aidA)]⟩], []⟩
                      3 [⟨1, [(11, aidT), (10, aidA)]⟩] (.block 1) [] sumArrayExFun [1]
                      hfnL rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
                    iintro !>
                    -- Block 1: return total (= 100)
                    iapply wp_transfer_block am1 1 [] sumArrayExFun sumArrayExFun.blocks[1] hfn1 rfl rfl
                    iintro !>
                    iapply wp_stmt_ret_some am1 1 _ [] sumArrayExFun sumArrayExFun.blocks[1] hfn1 rfl rfl
                    iintro !>
                    unfold WritablePointsTo; icases HwT with ⟨_, HpT⟩
                    dsimp only [sumFirst]
                    iapply wp_expr_ro am1 _ [Frame.stmt am1 .ret]
                    iapply wpΔ_load_int_ro am1 amT (.declared (.int tInt)) _ 100 1 _
                      (fun Q => by iintro HQ; iapply wpΔ_localAddr_ro am1 11 sumArrayExFun aidT (.int tInt) hfn1 rfl rfl; isplitr; (ipureintro; rfl); iexact HQ)
                      $$ HpT
                    iintro HpT'
                    dsimp only [finish]
                    iapply wp_resume_stmt_ret
                    iintro !>
                    have hofi100 : Val.loaded (.specified (.int tInt 100)) = Val.ofInt tInt 100 := rfl
                    rw [hofi100]
                    -- Pop scope 1: aidT then aidA (merging 4 slices back into FullBlock)
                    iapply wp_transfer_pop_slot am1 1 11 aidT [(10, aidA)] [] (.ret (.ofInt tInt 100)) []
                      sumArrayExFun [] (.int tInt) amT (.declared (.int tInt)) (by omega) hfn1 rfl rfl Nat.zero_lt_one
                      $$ HsaT [HpT']
                    · unfold PointsTo C11.IrisLogic.FullBlock
                      icases HpT' with ⟨%a', %o', %bs', %⟨hv, hl, _⟩, Hs⟩
                      obtain ⟨rfl, rfl⟩ := hlocT a' o' hv
                      iexists bs'; isplitr; (ipureintro; rw [hl, hsz4, hszT_eq]); iexact Hs
                    · iintro !>
                      iapply wp_transfer_pop_slot ⟨some 0, [⟨1, [(10, aidA)]⟩], []⟩ 1 10 aidA [] []
                        (.ret (.ofInt tInt 100)) [] sumArrayExFun [] arr4 amA (.declared arr4)
                        (by omega) hfn1 rfl rfl Nat.zero_lt_one $$ HsaA [Hs0 Hs1 Hs2 Hs3]
                      · unfold C11.IrisLogic.FullBlock
                        iexists (encodeInt tInt 10 ++ encodeInt tInt 20 ++ encodeInt tInt 30 ++ encodeInt tInt 40)
                        isplitr; (ipureintro; simp [hlen10, hlen20, hlen30, hlen40, hszA_eq])
                        have ha2 := (C11.IrisLogic.Slice_append (GF := GF) aidA 8 1 amA (.declared arr4) (encodeInt tInt 30) (encodeInt tInt 40)).mpr
                        rw [show (8 : Nat) + (encodeInt tInt 30).length = 12 by omega] at ha2
                        ihave Hs23 : Slice aidA 8 1 amA (.declared arr4) (encodeInt tInt 30 ++ encodeInt tInt 40) $$ [Hs2 Hs3]
                        · iapply ha2; iframe Hs2 Hs3
                        have ha1 := (C11.IrisLogic.Slice_append (GF := GF) aidA 4 1 amA (.declared arr4) (encodeInt tInt 20) (encodeInt tInt 30 ++ encodeInt tInt 40)).mpr
                        rw [show (4 : Nat) + (encodeInt tInt 20).length = 8 by omega] at ha1
                        ihave Hs123 : Slice aidA 4 1 amA (.declared arr4) (encodeInt tInt 20 ++ (encodeInt tInt 30 ++ encodeInt tInt 40)) $$ [Hs1 Hs23]
                        · iapply ha1; iframe Hs1 Hs23
                        have ha0 := (C11.IrisLogic.Slice_append (GF := GF) aidA 0 1 amA (.declared arr4) (encodeInt tInt 10) (encodeInt tInt 20 ++ (encodeInt tInt 30 ++ encodeInt tInt 40))).mpr
                        rw [show (0 : Nat) + (encodeInt tInt 10).length = 4 by omega] at ha0
                        rw [List.append_assoc, List.append_assoc]
                        iapply ha0; iframe Hs0 Hs123
                      · iintro !>
                        iapply wp_transfer_pop_empty ⟨some 0, [⟨1, []⟩], []⟩ 1 [] (.ret (.ofInt tInt 100)) []
                          sumArrayExFun [] hfn1 rfl rfl Nat.zero_lt_one
                        iintro !>
                        iapply wp_transfer_ret_done ⟨some 0, [], []⟩ (.ofInt tInt 100) [] rfl rfl
                        iintro !>
                        dsimp only [finish]
                        iapply wp_val
                        ipureintro; rfl
            · simp only [I, hpc, ↓reduceIte]; iintro _ HI; iexfalso; iexact HI
          · simp only [I, _root_.and_self, ↓reduceIte]
            dsimp only [Inv, sumFirst]
            iexists 0; isplitr; (ipureintro; omega)
            iframe HsaA HsaT HsaI Hs0F Hs1'' Hs2'' Hs3F HwT0 HwI0

theorem sum_array_adequate (cfg : Config) (σ0 : State)
    (hinit : initState sumArrayExProg cfg = .ok σ0) :
    adequate Iris.Stuckness.NotStuck (callMain sumArrayExProg) σ0 (fun v _ => v = .ofInt tInt 100) := by
  apply C11.IrisLogic.c11_adequacy_C11S sumArrayExProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (1, sumArrayExMainFun) := by rw [hprog]; rfl
  have hlkS : C11.lookupFunByName G.prog "sum_array" = some (0, sumArrayExFun) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct Activation.empty "main" 1 sumArrayExMainFun none [] hlkM rfl rfl
  iintro !>
  dsimp only [sumArrayExMainFun]
  iapply C11.IrisLogic.wp_bindParams_nil_any 1 [] 1 [Frame.call Activation.empty] []
  iintro !>
  let am0 : Activation := ⟨some 1, [], []⟩
  let kOut : Frame := Frame.call Activation.empty
  have hfn0 : am0.fn.bind (C11.lookupFunById G.prog) = some sumArrayExMainFun := by rw [hprog]; rfl
  iapply wp_transfer_enter am0 1 3 sumArrayExMainFun sumArrayExMainFun.blocks[1]
    sumArrayExMainFun.scopes[0] [kOut] hfn0 rfl rfl rfl rfl
  iintro !>
  simp only [sumArrayExMainFun, List.getElem_cons_zero]
  iapply wp_enterScope_nil am0 3 [] (.block 1) [kOut]
  iintro !>
  let am1 : Activation := ⟨some 1, [⟨3, []⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some sumArrayExMainFun := by rw [hprog]; rfl
  iapply wp_transfer_block am1 1 [kOut] sumArrayExMainFun sumArrayExMainFun.blocks[1] hfn1 rfl rfl
  iintro !>
  iapply wp_stmt_ret_some am1 1 _ [kOut] sumArrayExMainFun sumArrayExMainFun.blocks[1] hfn1 rfl rfl
  iintro !>
  iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
  iintro !>
  iapply wp_term_val am1 (.ofPtr (.funPtr "sum_array")) _
  iintro !>
  dsimp only [finish]
  iapply wp_call_direct am1 "sum_array" 0 sumArrayExFun none [Frame.stmt am1 .ret, kOut] hlkS rfl rfl
  iintro !>
  dsimp only [sumArrayExFun]
  iapply C11.IrisLogic.wp_bindParams_nil_any 0 [] 10 [Frame.call am1, Frame.stmt am1 .ret, kOut] []
  iintro !>
  have hbf := C11.IrisLogic.wp_bind_list (s := Iris.Stuckness.NotStuck) (E := ⊤)
    (Φ := fun v => iprop(⌜v = Val.ofInt tInt 100⌝))
    [Frame.call am1, Frame.stmt am1 .ret, kOut]
    (.transfer ⟨some 0, [], []⟩ (.block sumArrayExFun.entry) [])
  dsimp only [C11.IrisLogic.plugList, plug, List.nil_append, List.cons_append, List.append_nil, sumArrayExFun] at hbf
  iapply hbf
  iapply wp_wand $$ []
  · have hsp := sum_array_spec hprog
    dsimp only [sumArrayExFun] at hsp
    iapply hsp
  · iintro %v %hv; subst hv
    dsimp only [finish]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish]
    iapply wp_resume_stmt_ret
    iintro !>
    iapply wp_transfer_pop_empty am1 3 [] (.ret (.ofInt tInt 100)) [kOut] sumArrayExMainFun []
      hfn1 rfl rfl Nat.zero_lt_one
    iintro !>
    iapply wp_transfer_ret_done am0 (.ofInt tInt 100) [kOut] rfl rfl
    iintro !>
    dsimp only [finish, kOut]
    iapply wp_resume_call
    iintro !>
    dsimp only [finish]
    iapply wp_val
    ipureintro; rfl

end C11.Examples

#print axioms C11.Examples.lower_absDiff_eq
#print axioms C11.Examples.lower_swapInts_eq
#print axioms C11.Examples.lower_heapPair_eq
#print axioms C11.Examples.lower_sumArrayEx_eq
#print axioms C11.Examples.lower_strictAliasBug_eq
#print axioms C11.Examples.lower_unseqRaceBug_eq
#print axioms C11.Examples.absDiffProg_wf
#print axioms C11.Examples.swapIntsProg_wf
#print axioms C11.Examples.heapPairProg_wf
#print axioms C11.Examples.sumArrayExProg_wf
#print axioms C11.Examples.strictAliasBugProg_wf
#print axioms C11.Examples.unseqRaceBugProg_wf
#print axioms C11.Examples.abs_diff_spec
#print axioms C11.Examples.abs_diff_adequate
#print axioms C11.Examples.swap_spec
#print axioms C11.Examples.swap_ints_adequate
#print axioms C11.Examples.heap_pair_adequate
#print axioms C11.Examples.sum_array_spec
#print axioms C11.Examples.sum_array_adequate
#print axioms C11.Examples.strict_alias_bug_not_adequate
#print axioms C11.Examples.unseq_race_bug_not_adequate
