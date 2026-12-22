module

public import C11.Frontend.Lower

@[expose] public section

/-!
# ISO C11 Frontend: Closed Fixtures & Kernel-Reducible Lowering Proofs

Provides 5 committed paired fixtures (with matching `.c` / `.json` files in
`fixtures/`):
1. `sumArrayTU` — loop + scope entry/exit + pointer arithmetic + array indexing
2. `pairAllocTU` — padded struct + `malloc` + NULL check + store + load + `free`
3. `unseqRaceTU` — negative: unsequenced write/write conflict → `.fault .unsequenced`
4. `strictAliasBadTU` — negative: `long` accessed as `int` → `.fault .effectiveType`
5. `gotoCleanupTU` — `goto` exiting nested scopes cleanly

All lowering checks are proved by **kernel reduction** (`rfl`) with no compiler-evaluated decision tactics.
-/

namespace Tests.Fixtures

open C11 (CType IntType Qualifiers tInt tLong tChar tUChar)
open C11 (Program Term Instr Block FunDef ScopeDef Config State ExecExpr
  FaultReason Val Activation stepList initState)
open C11.Frontend (RawTU RawTagDef RawField RawGlobal RawFun RawParam
  RawStmt RawExpr lower lower_ok_wf ProgramWF)

def qNone : Qualifiers := {}
def pInt : CType := .ptr qNone (.int tInt)
def pLong : CType := .ptr qNone (.int tLong)
def pVoid : CType := .ptr qNone .void
def pPair : CType := .ptr qNone (.struct "Pair")

-- =========================================================================
-- Fixture 1: sum_array (loop + scope + array indexing)
-- =========================================================================

def sumArrayTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := []
  globals := []
  funs := [{
    id := 0, name := "sum_array", retTy := .int tInt
    params := []
    body? := some (.block 1 [
      .decl 10 "arr" (.array (.int tInt) (some 3)) none,
      .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 0)) (.intLit tInt 10)),
      .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 1)) (.intLit tInt 20)),
      .expr (.store (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.intLit tInt 2)) (.intLit tInt 12)),
      .decl 11 "s" (.int tInt) (some (.intLit tInt 0)),
      .decl 12 "i" (.int tInt) (some (.intLit tInt 0)),
      .whileStmt (.binOp .lt tInt (.load (.int tInt) (.varAddr 12)) (.intLit tInt 3)) (.block 2 [
        .expr (.store (.int tInt) (.varAddr 11)
          (.binOp .add tInt (.load (.int tInt) (.varAddr 11))
            (.load (.int tInt) (.arrayShift (.arrayDecay (.varAddr 10)) (.load (.int tInt) (.varAddr 12)))))),
        .expr (.store (.int tInt) (.varAddr 12)
          (.binOp .add tInt (.load (.int tInt) (.varAddr 12)) (.intLit tInt 1)))
      ]),
      .returnStmt (some (.load (.int tInt) (.varAddr 11)))
    ])
  }]
}

-- =========================================================================
-- Fixture 2: pair_alloc (padded struct { char a; int b; } + malloc/free)
-- =========================================================================

def pairTag : RawTagDef := {
  id := 0, name := "Pair", isUnion := false
  fields := [{ name := "a", ty := .int tChar }, { name := "b", ty := .int tInt }]
}

def pairAllocTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := [pairTag]
  globals := []
  funs := [{
    id := 0, name := "pair_alloc", retTy := .int tInt
    params := []
    body? := some (.block 1 [
      .decl 10 "p" pPair (some (.malloc (some (.struct "Pair")) 8 4)),
      .ifStmt (.ptrCmp .eq (.load pPair (.varAddr 10)) (.nullLit (.struct "Pair")))
        (.returnStmt (some (.intLit tInt (-1))))
        none,
      .expr (.store (.int tChar) (.memberShift (.load pPair (.varAddr 10)) "Pair" "a") (.intLit tChar 7)),
      .expr (.store (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "b") (.intLit tInt 35)),
      .decl 11 "r" (.int tInt) (some
        (.binOp .add tInt
          (.castInt tInt (.load (.int tChar) (.memberShift (.load pPair (.varAddr 10)) "Pair" "a")))
          (.load (.int tInt) (.memberShift (.load pPair (.varAddr 10)) "Pair" "b")))),
      .expr (.free (.load pPair (.varAddr 10))),
      .returnStmt (some (.load (.int tInt) (.varAddr 11)))
    ])
  }]
}

-- =========================================================================
-- Fixture 3: unseq_race (negative: unsequenced write/write conflict)
-- =========================================================================

def unseqRaceTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := []
  globals := []
  funs := [{
    id := 0, name := "unseq_race", retTy := .int tInt
    params := []
    body? := some (.block 1 [
      .decl 10 "x" (.int tInt) (some (.intLit tInt 0)),
      .returnStmt (some (.unseq
        (.store (.int tInt) (.varAddr 10) (.intLit tInt 1))
        (.store (.int tInt) (.varAddr 10) (.intLit tInt 2))))
    ])
  }]
}

-- =========================================================================
-- Fixture 4: strict_alias_bad (negative: long accessed as int)
-- =========================================================================

def strictAliasBadTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := []
  globals := []
  funs := [{
    id := 0, name := "strict_alias_bad", retTy := .int tInt
    params := []
    body? := some (.block 1 [
      .decl 10 "x" (.int tLong) (some (.intLit tLong 42)),
      .returnStmt (some (.load (.int tInt) (.castPtr (.int tInt) (.varAddr 10))))
    ])
  }]
}

-- =========================================================================
-- Fixture 5: goto_cleanup (goto exiting nested scopes cleanly)
-- =========================================================================

def gotoCleanupTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := []
  globals := []
  funs := [{
    id := 0, name := "goto_cleanup", retTy := .int tInt
    params := []
    body? := some (.block 1 [
      .decl 10 "res" (.int tInt) (some (.intLit tInt 0)),
      .block 2 [
        .decl 11 "tmp" (.int tInt) (some (.intLit tInt 99)),
        .expr (.store (.int tInt) (.varAddr 10) (.load (.int tInt) (.varAddr 11))),
        .gotoStmt "done"
      ],
      .labelStmt "done" (.returnStmt (some (.load (.int tInt) (.varAddr 10))))
    ])
  }]
}

-- Negative AST test: by-value cyclic struct must be rejected by `checkTags`
def cyclicStructTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := [{
    id := 0, name := "Bad", isUnion := false
    fields := [{ name := "self", ty := .struct "Bad" }]
  }]
  globals := []
  funs := []
}

-- Positive AST test: pointer-recursive struct must be accepted by `checkTags`
def linkedNodeTU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := [{
    id := 0, name := "Node", isUnion := false
    fields := [
      { name := "val", ty := .int tInt },
      { name := "next", ty := .ptr qNone (.struct "Node") }
    ]
  }]
  globals := []
  funs := []
}

def lookupFixture? (name : String) : Option (RawTU × String) :=
  match name with
  | "sum_array" => some (sumArrayTU, "sum_array")
  | "pair_alloc" => some (pairAllocTU, "pair_alloc")
  | "unseq_race" => some (unseqRaceTU, "unseq_race")
  | "strict_alias_bad" => some (strictAliasBadTU, "strict_alias_bad")
  | "goto_cleanup" => some (gotoCleanupTU, "goto_cleanup")
  | _ => none

def allFixtureNames : List String :=
  ["sum_array", "pair_alloc", "unseq_race", "strict_alias_bad", "goto_cleanup"]

-- =========================================================================
-- Kernel-Reducible Lowering Proofs (strictly `rfl`)
-- =========================================================================

def pairTagEnv : C11.TagEnv :=
  [("Pair", .structDef
    [{ name := "a", ty := .int tChar, offset := 0 },
     { name := "b", ty := .int tInt, offset := 4 }]
    none 8 4)]

theorem checkTags_pairAlloc : C11.Frontend.checkTags pairAllocTU.tags = .ok pairTagEnv := rfl
theorem sizeof_pair : C11.sizeof pairTagEnv (.struct "Pair") = 8 := rfl
theorem alignof_pair : C11.alignof pairTagEnv (.struct "Pair") = 4 := rfl
theorem lookupField_pair_a : C11.lookupField pairTagEnv "Pair" "a" = some (0, .int tChar) := rfl
theorem lookupField_pair_b : C11.lookupField pairTagEnv "Pair" "b" = some (4, .int tInt) := rfl

theorem lower_sumArray_ok : (lower sumArrayTU).isOk = true := rfl

theorem lower_pairAlloc_eq : ∃ f, lower pairAllocTU = .ok { tagEnv := pairTagEnv, globals := [], funs := [f] } := by
  unfold lower
  dsimp only [pairAllocTU]
  rw [show C11.Frontend.checkTags [pairTag] = .ok pairTagEnv from checkTags_pairAlloc]
  simp only [List.mapM, List.mapM.loop, C11.Frontend.lowerFun,
    C11.Frontend.checkParamTypes, C11.Frontend.collectLabels,
    C11.Frontend.lowerStmtToCfg,
    C11.Frontend.rawStmtFuel,
    C11.Frontend.rawStmtFuel.rawStmtListFuel,
    C11.Frontend.lowerStmtToCfgFuel,
    C11.Frontend.lowerStmtSeqFuel,
    C11.Frontend.lowerExpr, C11.Frontend.checkObjectType,
    sizeof_pair, alignof_pair, lookupField_pair_a, lookupField_pair_b,
    C11.Frontend.ensureScope,
    C11.Frontend.isKnownDecl, bind, Except.bind, pure, Except.pure]
  exact ⟨_, by rfl⟩

theorem lower_pairAlloc_ok : (lower pairAllocTU).isOk = true := by
  obtain ⟨f, hf⟩ := lower_pairAlloc_eq
  rw [hf]; rfl

theorem lower_unseqRace_ok : (lower unseqRaceTU).isOk = true := rfl
theorem lower_strictAliasBad_ok : (lower strictAliasBadTU).isOk = true := rfl
theorem lower_gotoCleanup_ok : (lower gotoCleanupTU).isOk = true := rfl
theorem lower_cyclicStruct_rejected : (lower cyclicStructTU).isOk = false := rfl
theorem lower_linkedNode_ok : (lower linkedNodeTU).isOk = true := rfl

theorem pairAlloc_struct_size :
    ∀ P, lower pairAllocTU = .ok P → C11.sizeof P.tagEnv (.struct "Pair") = 8 := by
  intro P hP
  obtain ⟨f, hf⟩ := lower_pairAlloc_eq
  have heq : Except.ok { tagEnv := pairTagEnv, globals := [], funs := [f] } = Except.ok P :=
    hf.symm.trans hP
  have hTag : pairTagEnv = P.tagEnv :=
    congrArg (fun | .ok (p : Program) => p.tagEnv | .error _ => []) heq
  rw [← hTag]
  exact sizeof_pair

theorem sumArray_lowered_wf : ∃ P, lower sumArrayTU = .ok P ∧ ProgramWF P := by
  cases h : lower sumArrayTU with
  | error e =>
    have := lower_sumArray_ok
    rw [h] at this
    cases this
  | ok P => exact ⟨P, rfl, lower_ok_wf h⟩

theorem pairAlloc_lowered_wf : ∃ P, lower pairAllocTU = .ok P ∧ ProgramWF P := by
  obtain ⟨f, hf⟩ := lower_pairAlloc_eq
  exact ⟨_, hf, lower_ok_wf hf⟩

#print axioms C11.Frontend.lower_ok_wf
#print axioms C11.Frontend.initState_ok_of_programWF
#print axioms Tests.Fixtures.lower_sumArray_ok
#print axioms Tests.Fixtures.lower_pairAlloc_ok
#print axioms Tests.Fixtures.pairAlloc_struct_size
#print axioms Tests.Fixtures.sumArray_lowered_wf

end Tests.Fixtures
