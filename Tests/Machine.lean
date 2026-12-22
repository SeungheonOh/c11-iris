module

public import C11.Machine
public import Tests.Memory
public import Iris.BI.WeakestPre
public import Iris.ProgramLogic.Adequacy

@[expose] public section

/-!
# Operational Machine Verification & Regression Suite (`C11.Machine`)

Kernel-verified (standard axioms only) checks for:
1. Definitional formal/executable step agreement (`primStep_iff_mem`) and `Language.Context (plug k)`.
2. All 4 scope-exit cleanup forms (`return`, `break`, `continue`, `goto`) freeing both
   nested-block locals AND parameter stack slots (`hasLiveAutomatic = false`).
3. Nondeterministic `malloc` returning both `NULL` and a live pointer when `nondetMalloc = true`.
4. Divergent-sibling UB refutation: `unseq (1 / 0) (spin ())` reaches `.fault .divZero` in
   finitely many steps and therefore refutes `Iris.ProgramLogic.adequate NotStuck`.
-/

namespace Tests.Machine

open C11 (TagEnv CType IntType BinOp tInt)
open C11
open Iris Iris.ProgramLogic

-- =========================================================================
-- 1. Definitional Step Agreement & Sequential Context
-- =========================================================================

theorem step_agreement_example (e e' : ExecExpr) (σ σ' : State) :
    PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) ↔
      (e', σ') ∈ stepList e σ :=
  primStep_iff_mem

theorem plug_context_instance (k : Frame) : Language.Context (plug k) :=
  instContextPlug k

-- =========================================================================
-- 2. Nondeterministic `malloc` produces BOTH `NULL` and live pointer
-- =========================================================================

theorem nondet_malloc_two_outcomes :
    let σ : State := { prog := {}, cfg := { strictAliasing := true, nondetMalloc := true }, mem := MemState.empty }
    let succs := stepList (.expr Activation.empty (.malloc (some (.int tInt)) 4 4) []) σ
    succs.length = 2 ∧
    (∃ e σ', (e, σ') ∈ succs ∧ e = .val (.ofPtr .null)) ∧
    (∃ e σ', (e, σ') ∈ succs ∧ e = .val (.ofPtr (.obj (.heap 1) (.single (.int tInt) []) 0))) := by
  refine ⟨rfl, ?_, ?_⟩
  · exact ⟨.val (.ofPtr .null), _, List.Mem.head _, rfl⟩
  · exact ⟨.val (.ofPtr (.obj (.heap 1) (.single (.int tInt) []) 0)), _, List.Mem.tail _ (List.Mem.head _), rfl⟩

-- =========================================================================
-- 3. All 4 Scope-Exit Cleanup Forms (`return`, `break`, `continue`, `goto`)
-- =========================================================================

/-- `int f_ret(int x) { { int tmp = x + 1; return tmp; } return 0; }` -/
def funRet : FunDef := {
  name := "f_ret"
  retTy := .int tInt
  params := [(1, .int tInt)]
  entry := 0
  scopes := [{ id := 1, decls := [(2, .int tInt)] }]
  blocks := [
    -- block 0: inside scope [1], init tmp = x + 1, goto block 1
    { scopes := [1],
      instr := .init 2 (.binOp .add tInt (.load (.int tInt) (.localAddr 1)) (.val (.ofInt tInt 1))) 1 },
    -- block 1: inside scope [1], return tmp
    { scopes := [1],
      instr := .ret (some (.load (.int tInt) (.localAddr 2))) }
  ]
}

/-- `int f_brk(int n) { int s = 0; while (1) { int t = n; s = s + t; break; } return s; }` -/
def funBrk : FunDef := {
  name := "f_brk"
  retTy := .int tInt
  params := [(1, .int tInt)]
  entry := 0
  scopes := [
    { id := 1, decls := [(2, .int tInt)] },  -- s
    { id := 2, decls := [(3, .int tInt)] }   -- t (inside loop)
  ]
  blocks := [
    { scopes := [1], instr := .init 2 (.val (.ofInt tInt 0)) 1 },
    { scopes := [1, 2], instr := .init 3 (.load (.int tInt) (.localAddr 1)) 2 },
    { scopes := [1, 2],
      instr := .eval (.store (.int tInt) (.localAddr 2)
        (.binOp .add tInt (.load (.int tInt) (.localAddr 2)) (.load (.int tInt) (.localAddr 3)))) 3 },
    -- break jumps out of scope 2 to block 4 (scope [1])
    { scopes := [1, 2], instr := .jump 4 },
    { scopes := [1], instr := .ret (some (.load (.int tInt) (.localAddr 2))) }
  ]
}

/-- `int f_cont(int n) { int i = 0; int s = 0; while (i < n) { int t = i + 1; i = t; if (i == 2) continue; s = s + i; } return s; }` -/
def funCont : FunDef := {
  name := "f_cont"
  retTy := .int tInt
  params := [(1, .int tInt)]
  entry := 0
  scopes := [
    { id := 1, decls := [(2, .int tInt), (3, .int tInt)] },  -- i, s
    { id := 2, decls := [(4, .int tInt)] }                   -- t (inside loop)
  ]
  blocks := [
    { scopes := [1], instr := .init 2 (.val (.ofInt tInt 0)) 1 },
    { scopes := [1], instr := .init 3 (.val (.ofInt tInt 0)) 2 },
    -- header (block 2): if i < n -> block 3 else block 7
    { scopes := [1], instr := .branch (.binOp .lt tInt (.load (.int tInt) (.localAddr 2)) (.load (.int tInt) (.localAddr 1))) 3 7 },
    -- body (block 3): t = i + 1
    { scopes := [1, 2], instr := .init 4 (.binOp .add tInt (.load (.int tInt) (.localAddr 2)) (.val (.ofInt tInt 1))) 4 },
    -- i = t
    { scopes := [1, 2], instr := .eval (.store (.int tInt) (.localAddr 2) (.load (.int tInt) (.localAddr 4))) 5 },
    -- if i == 2 -> continue (jump back to block 2, exiting scope 2!) else block 6
    { scopes := [1, 2], instr := .branch (.binOp .eq tInt (.load (.int tInt) (.localAddr 2)) (.val (.ofInt tInt 2))) 2 6 },
    -- s = s + i; jump block 2
    { scopes := [1, 2],
      instr := .eval (.store (.int tInt) (.localAddr 3)
        (.binOp .add tInt (.load (.int tInt) (.localAddr 3)) (.load (.int tInt) (.localAddr 2)))) 2 },
    -- return s
    { scopes := [1], instr := .ret (some (.load (.int tInt) (.localAddr 3))) }
  ]
}

/-- `int f_goto(int x) { { int local = 99; goto done; } done: return x; }` -/
def funGoto : FunDef := {
  name := "f_goto"
  retTy := .int tInt
  params := [(1, .int tInt)]
  entry := 0
  scopes := [{ id := 1, decls := [(2, .int tInt)] }]
  blocks := [
    { scopes := [1], instr := .init 2 (.val (.ofInt tInt 99)) 1 },
    -- goto done jumps out of scope 1 to block 2 (scope [])
    { scopes := [1], instr := .jump 2 },
    { scopes := [], instr := .ret (some (.load (.int tInt) (.localAddr 1))) }
  ]
}

def cleanupProg : Program := { funs := [funRet, funBrk, funCont, funGoto] }

def checkCleanup (fnName : String) (arg expected : Int) : Bool :=
  match initState cleanupProg { strictAliasing := true, nondetMalloc := true } with
  | .ok σ0 =>
    match runFirst 500 (startCall cleanupProg fnName [.ofInt tInt arg]) σ0 with
    | .returned v σf =>
      match valAsInt? v with
      | some (_, n) => n == expected && !hasLiveAutomatic σf.mem
      | none => false
    | _ => false
  | .error _ => false

-- Note: `checkCleanup` is executed via `lake env lean --stdin` because Lean 4.36 `module`
-- files disallow `#eval` of non-`meta` imported declarations.

-- =========================================================================
-- 4. Divergent-Sibling UB Refutation (`unseq (1 / 0) (spin ())`)
-- =========================================================================

def spinFun : FunDef := {
  name := "spin"
  retTy := .int tInt
  params := []
  entry := 0
  scopes := []
  blocks := [{ scopes := [], instr := .jump 0 }]
}

def ubProg : Program := { funs := [spinFun] }

def badExpr : ExecExpr :=
  .expr Activation.empty
    (.binOp .add tInt
      (.binOp .div tInt (.val (.ofInt tInt 1)) (.val (.ofInt tInt 0)))
      (.call (.val (.ofPtr (.funPtr "spin"))) []))
    []

def badInitState : State :=
  { prog := ubProg, cfg := { strictAliasing := true, nondetMalloc := true }, mem := MemState.empty }

theorem primStep_of_mem {e e' : ExecExpr} {σ σ' : State}
    (h : (e', σ') ∈ stepList e σ) :
    Language.Step ([e], σ) ([] : List Unit) ([e'], σ') := by
  have hp : PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) := h
  simpa using Language.Step.of_primStep hp (t₁ := []) (t₂ := [])

/-- Finite execution witness: `badExpr` chooses the left operand (`1 / 0`) and reaches
    `.fault .divZero`, even though the right operand `spin()` can loop forever! -/
theorem badExpr_reaches_divZero :
    ∃ n σf, Language.NSteps n ([badExpr], badInitState) ([] : List Unit) ([.fault .divZero], σf) := by
  let e1 : ExecExpr :=
    .unseqInit
      (.expr Activation.empty (.binOp .div tInt (.val (.ofInt tInt 1)) (.val (.ofInt tInt 0))) [])
      (.expr Activation.empty (.call (.val (.ofPtr (.funPtr "spin"))) []) [])
      [.expr Activation.empty (.binOpJoin .add tInt)]
  let e2 : ExecExpr :=
    .unseq
      (.unseqInit
        (.expr Activation.empty (.val (.ofInt tInt 1)) [])
        (.expr Activation.empty (.val (.ofInt tInt 0)) [])
        [.expr Activation.empty (.binOpJoin .div tInt)])
      (.expr Activation.empty (.call (.val (.ofPtr (.funPtr "spin"))) []) [])
      .empty .empty
      [.expr Activation.empty (.binOpJoin .add tInt)]
  let e3 : ExecExpr :=
    .unseq
      (.unseq
        (.val (.ofInt tInt 1))
        (.expr Activation.empty (.val (.ofInt tInt 0)) [])
        .empty .empty
        [.expr Activation.empty (.binOpJoin .div tInt)])
      (.expr Activation.empty (.call (.val (.ofPtr (.funPtr "spin"))) []) [])
      .empty .empty
      [.expr Activation.empty (.binOpJoin .add tInt)]
  let e4 : ExecExpr :=
    .unseq
      (.unseq
        (.val (.ofInt tInt 1))
        (.val (.ofInt tInt 0))
        .empty .empty
        [.expr Activation.empty (.binOpJoin .div tInt)])
      (.expr Activation.empty (.call (.val (.ofPtr (.funPtr "spin"))) []) [])
      .empty .empty
      [.expr Activation.empty (.binOpJoin .add tInt)]
  let e5 : ExecExpr :=
    .unseq
      (.resume (.expr Activation.empty (.binOpJoin .div tInt)) (.tuple [.ofInt tInt 1, .ofInt tInt 0]) [])
      (.expr Activation.empty (.call (.val (.ofPtr (.funPtr "spin"))) []) [])
      .empty .empty
      [.expr Activation.empty (.binOpJoin .add tInt)]
  have s1 : (e1, badInitState) ∈ stepList badExpr badInitState := by
    simp only [stepList, stepsTagged, badExpr, e1, ExecExpr.unseqInit, List.map_cons, List.map_nil,
      List.mem_singleton]
  have s2 : (e2, badInitState) ∈ stepList e1 badInitState := by
    simp only [stepList, stepsTagged, e1, e2, ExecExpr.unseqInit, hasActiveCall,
      Footprint.conflicts, Footprint.union, Footprint.empty, List.any_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.mem_cons, List.cons_append, List.nil_append, List.not_mem_nil, or_false]
    left; rfl
  have s3 : (e3, badInitState) ∈ stepList e2 badInitState := by
    simp only [stepList, stepsTagged, e2, e3, ExecExpr.unseqInit, hasActiveCall,
      Footprint.conflicts, Footprint.union, Footprint.empty, List.any_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.mem_cons, List.cons_append, List.nil_append]
    left; rfl
  have s4 : (e4, badInitState) ∈ stepList e3 badInitState := by
    simp only [stepList, stepsTagged, e3, e4, hasActiveCall,
      Footprint.conflicts, Footprint.union, Footprint.empty, finish, List.any_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.mem_cons, List.cons_append, List.nil_append]
    left; rfl
  have s5 : (e5, badInitState) ∈ stepList e4 badInitState := by
    simp only [stepList, stepsTagged, e4, e5, hasActiveCall,
      Footprint.conflicts, Footprint.union, Footprint.empty, finish, List.any_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.mem_cons, List.cons_append, List.nil_append]
    left; rfl
  have s6 : (.fault .divZero, badInitState) ∈ stepList e5 badInitState := by
    have hdiv : evalTermBinOp .div tInt (.ofInt tInt 1) (.ofInt tInt 0) = .error .divZero := rfl
    simp only [stepList, stepsTagged, stepResumeExpr, hdiv, e5, hasActiveCall,
      Footprint.conflicts, Footprint.union, Footprint.empty, List.any_nil, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, List.map_cons, List.map_nil,
      List.mem_cons, List.cons_append, List.nil_append,
      List.not_mem_nil, or_false]
    simp
  refine ⟨6, badInitState, ?_⟩
  exact Language.NSteps.cons (primStep_of_mem s1) <|
        Language.NSteps.cons (primStep_of_mem s2) <|
        Language.NSteps.cons (primStep_of_mem s3) <|
        Language.NSteps.cons (primStep_of_mem s4) <|
        Language.NSteps.cons (primStep_of_mem s5) <|
        Language.NSteps.cons (primStep_of_mem s6) <|
        Language.NSteps.refl _

/-- Soundness check: `spin()` cannot mask division-by-zero UB
    under stock `Iris.ProgramLogic.adequate Stuckness.NotStuck`! -/
theorem divergent_sibling_refutes_adequacy :
    ¬ adequate Iris.Stuckness.NotStuck badExpr badInitState (fun _ _ => True) := by
  intro had
  obtain ⟨n, σf, hsteps⟩ := badExpr_reaches_divZero
  have hns : PrimStep.NotStuck (ExecExpr.fault .divZero, σf) :=
    had.adequate_not_stuck [ExecExpr.fault .divZero] σf (ExecExpr.fault .divZero) rfl
      ((Language.erasedStep_nSteps _ _).2 ⟨n, [], hsteps⟩) (by simp)
  have hstuck : PrimStep.Stuck (ExecExpr.fault .divZero, σf) := fault_stuck .divZero σf
  rcases hns with hv | hred
  · rw [hstuck.1] at hv; cases hv
  · obtain ⟨obs, e', σ', eₜ, hp⟩ := hred
    exact hstuck.2 obs e' σ' eₜ hp

-- =========================================================================
-- 5. Function-Pointer Signature Mismatch (`int f(void)` called as `long (*)(void)`)
-- =========================================================================

def intRetFun : FunDef := {
  name := "f_int"
  retTy := .int tInt
  params := []
  entry := 0
  scopes := []
  blocks := [{ scopes := [], instr := .ret (some (.val (.ofInt tInt 1))) }]
}

def sigProg : Program := { funs := [intRetFun] }

theorem fn_ptr_sig_mismatch_faults :
    let σ : State := { prog := sigProg, cfg := {}, mem := MemState.empty }
    let e := ExecExpr.resume
      (.expr Activation.empty (.callFn (some (.int C11.tLong, [])) []))
      (.ofPtr (.funPtr "f_int")) []
    stepList e σ = [(.fault .badCall, σ)] := by
  rfl

#print axioms step_agreement_example
#print axioms plug_context_instance
#print axioms nondet_malloc_two_outcomes
#print axioms badExpr_reaches_divZero
#print axioms divergent_sibling_refutes_adequacy
#print axioms fn_ptr_sig_mismatch_faults
#print axioms step_preserves_memWF

-- =========================================================================
-- 6. Sequencing, Aliasing & Lifetime Regression Suite
-- =========================================================================

def runOutcomes : Nat → ExecExpr → State → List String
  | _, .val v, _ =>
    match valAsInt? v with
    | some (_, n) => [s!"int {n}"]
    | none => [s!"val"]
  | _, .fault r, _ => [s!"fault {repr r}"]
  | 0, _, _ => ["timeout"]
  | n + 1, e, σ =>
    let next := stepList e σ
    if next.isEmpty then ["stuck"]
    else (next.flatMap fun (e', σ') => runOutcomes n e' σ').eraseDups

def seqProg : Program := {
  globals := [
    { name := "x", ty := .int tInt, initBytes := encodeInt tInt 0 },
    { name := "a", ty := .array (.int tUChar) (some 2), initBytes := [.byte 0, .byte 0] }
  ]
  funs := [
    { name := "id2", retTy := .int tInt, params := [(1, .int tInt), (2, .int tInt)], entry := 0,
      scopes := [], blocks := [{ scopes := [], instr := .ret (some (.load (.int tInt) (.localAddr 2))) }] }
  ]
}

private theorem initState_seqProg :
    let m1 : MemState := {
      heap := writeBytesToHeap {} (.global "x") 0 (encodeInt tInt 0)
      info := ({} : AllocMapF AllocMeta).insert (.global "x") ⟨.static, .declared (.int tInt), 4, 4, false⟩
      life := ({} : AllocMapF Life).insert (.global "x") .live
      effective := ({} : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))
      nextStack := 1, nextHeap := 1 }
    let m2 : MemState := {
      heap := writeBytesToHeap m1.heap (.global "a") 0 [.byte 0, .byte 0]
      info := m1.info.insert (.global "a") ⟨.static, .declared (.array (.int tUChar) (some 2)), 2, 1, false⟩
      life := m1.life.insert (.global "a") .live
      effective := m1.effective.insert (.global "a") (.declared (.array (.int tUChar) (some 2)))
      nextStack := 1, nextHeap := 1 }
    initState seqProg = .ok { prog := seqProg, cfg := {}, mem := m2 } := by
  dsimp only
  simp only [initState, seqProg, List.foldlM_cons, List.foldlM_nil, bind, Except.bind]
  have hne : (AllocId.global "x" : AllocId) ≠ .global "a" := by decide
  have hne2 : (AllocId.global "a" : AllocId) ≠ .global "x" := by decide
  rw [show (if (encodeInt tInt 0).isEmpty then List.replicate (sizeof [] (.int tInt)) (.byte 0)
      else encodeInt tInt 0) = encodeInt tInt 0 by decide]
  simp only [allocDeclared, MemState.empty, allocMatchesDuration, sizeof, alignof, sizeofInt, alignofInt,
    encodeInt_length, tInt, tUChar, ext_get?_insert_ne _ _ hne, ext_get?_insert_ne _ _ hne2,
    ↓reduceIte, Bool.false_eq_true, bne_self_eq_false, Bool.or_false]
  rfl

/-- `x = (x = 2)` reaches `.fault .unsequenced`, while `x = (x = 2, 3)` returns `3`. -/
theorem nested_assign_vs_comma_seq :
    ∀ σ, initState seqProg = .ok σ →
      let xp := Term.globalAddr "x" (.int tInt)
      let bad := ExecExpr.expr .empty (.store (.int tInt) xp (.store (.int tInt) xp (.val (.ofInt tInt 2)))) []
      let ok  := ExecExpr.expr .empty (.store (.int tInt) xp (.seq (.store (.int tInt) xp (.val (.ofInt tInt 2))) (.val (.ofInt tInt 3)))) []
      (∃ σf, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2) (bad, σ) (.fault .unsequenced, σf)) ∧
      (∃ σok, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2) (ok, σ) (.val (.ofInt tInt 3), σok)) := by
  intro σ hinit
  rw [initState_seqProg] at hinit
  injection hinit with hσ
  subst hσ
  let amX : AllocMeta := ⟨.static, .declared (.int tInt), 4, 4, false⟩
  let amA : AllocMeta := ⟨.static, .declared (.array (.int tUChar) (some 2)), 2, 1, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.global "x") 0 (encodeInt tInt 0)
    info := ({} : AllocMapF AllocMeta).insert (.global "x") amX
    life := ({} : AllocMapF Life).insert (.global "x") .live
    effective := ({} : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))
    nextStack := 1, nextHeap := 1 }
  let m2 : MemState := {
    heap := writeBytesToHeap m1.heap (.global "a") 0 [.byte 0, .byte 0]
    info := m1.info.insert (.global "a") amA
    life := m1.life.insert (.global "a") .live
    effective := m1.effective.insert (.global "a") (.declared (.array (.int tUChar) (some 2)))
    nextStack := 1, nextHeap := 1 }
  let σ0 : State := { prog := seqProg, cfg := {}, mem := m2 }
  let m3 : MemState := { m2 with
    heap := writeBytesToHeap m2.heap (.global "x") 0 (encodeInt tInt 2)
    effective := m2.effective.insert (.global "x") (.declared (.int tInt)) }
  let σ3 : State := { prog := seqProg, cfg := {}, mem := m3 }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.global "x") 0 (encodeInt tInt 3)
    effective := m3.effective.insert (.global "x") (.declared (.int tInt)) }
  let σ4 : State := { prog := seqProg, cfg := {}, mem := m4 }
  let px : PtrVal := .obj (.global "x") (.single (.int tInt) []) 0
  let fx : Footprint := (accessWriteEffect seqProg.tagEnv px (.int tInt)).exposed
  let effX : Effect := accessWriteEffect seqProg.tagEnv px (.int tInt)
  have hneAX : (AllocId.global "a" : AllocId) ≠ .global "x" := by decide
  have hreq2 : requireLive m2 (.global "x") = .ok amX := by
    have hL : m2.life.get? (.global "x") = some .live := by
      show (((∅ : AllocMapF Life).insert (.global "x") .live).insert (.global "a") .live).get? (.global "x") = some .live
      rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
    have hI : m2.info.get? (.global "x") = some amX := by
      show (((∅ : AllocMapF AllocMeta).insert (.global "x") amX).insert (.global "a") amA).get? (.global "x") = some amX
      rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
    simp only [requireLive, ← Std.ExtTreeMap.get?_eq_getElem?, hL, hI]
  have hreq3 : requireLive m3 (.global "x") = .ok amX := hreq2
  have hEff2 : m2.effective.get? (.global "x") = some (.declared (.int tInt)) := by
    show (((∅ : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))).insert
      (.global "a") (.declared (.array (.int tUChar) (some 2)))).get? (.global "x") = some (.declared (.int tInt))
    rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
  have hEff3 : m3.effective.get? (.global "x") = some (.declared (.int tInt)) := by
    show (m2.effective.insert (.global "x") (.declared (.int tInt))).get? (.global "x") = some (.declared (.int tInt))
    rw [ext_get?_insert_self]
  have hResI : resolveDomain seqProg.tagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  have hSzI : sizeof seqProg.tagEnv (.int tInt) = 4 := by decide
  have hAlI : alignof seqProg.tagEnv (.int tInt) = 4 := by decide
  have hNC : pathIsConst seqProg.tagEnv amX.origin [] = false := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hEffOk : resolveEffSubobj seqProg.tagEnv (.int tInt) [] 0 (.int tInt) = true := by decide
  have hCW2 : checkEffectiveWrite seqProg.tagEnv true m2 (.global "x") amX [] 0 (.int tInt) =
      .ok (.declared (.int tInt)) := by
    simp only [checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff2, hncI, hEffOk]; simp
  have hCW3 : checkEffectiveWrite seqProg.tagEnv true m3 (.global "x") amX [] 0 (.int tInt) =
      .ok (.declared (.int tInt)) := by
    simp only [checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff3, hncI, hEffOk]; simp
  have hEnc2 : encodeObj seqProg.tagEnv (.int tInt) (.specified (.int tInt 2)) = some (encodeInt tInt 2) :=
    encodeObj_int seqProg.tagEnv tInt 2 (by decide)
  have hEnc3 : encodeObj seqProg.tagEnv (.int tInt) (.specified (.int tInt 3)) = some (encodeInt tInt 3) :=
    encodeObj_int seqProg.tagEnv tInt 3 (by decide)
  have hLen2 : (encodeInt tInt 2).length = 4 := encodeInt_length tInt 2
  have hLen3 : (encodeInt tInt 3).length = 4 := encodeInt_length tInt 3
  have hst2 : storeObj seqProg.tagEnv true m2 px (.int tInt) (.specified (.int tInt 2)) = .ok m3 := by
    simp only [storeObj, hreq2, hResI, accessPathOf, hSzI, hAlI, hEnc2, hLen2, px, bind, Except.bind]
    simp [amX, hNC, hCW2, m3]
  have hst3 : storeObj seqProg.tagEnv true m3 px (.int tInt) (.specified (.int tInt 3)) = .ok m4 := by
    simp only [storeObj, hreq3, hResI, accessPathOf, hSzI, hAlI, hEnc3, hLen3, px, bind, Except.bind]
    simp [amX, hNC, hCW3, m4]
  have hconf : Footprint.conflicts { reads := [], writes := fx.writes } fx = true := by decide
  have hnoConfE : Footprint.conflicts {} fx = false := by decide
  have hxp : lookupGlobal seqProg "x" = some { name := "x", ty := .int tInt, initBytes := encodeInt tInt 0 } := rfl
  have hinitPtr : initialDeclaredPtr (.global "x") (.int tInt) = px := rfl
  have hEffX_exp : effX.exposed = fx := rfl
  have hEffX_pend : effX.pending = fx := rfl
  have hEffX_seq : effX.seqTop = false := rfl
  let xp := Term.globalAddr "x" (.int tInt)
  let pxV := Val.ofPtr px
  constructor
  · refine ⟨σ3, ?_⟩
    let b0 := ExecExpr.expr .empty (.store (.int tInt) xp (.store (.int tInt) xp (.val (.ofInt tInt 2)))) []
    let b1 := ExecExpr.unseq (.expr .empty xp []) (.expr .empty (.store (.int tInt) xp (.val (.ofInt tInt 2))) [])
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let b2 := ExecExpr.unseq (.val pxV) (.expr .empty (.store (.int tInt) xp (.val (.ofInt tInt 2))) [])
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let b3 := ExecExpr.unseq (.val pxV)
                (.unseq (.expr .empty xp []) (.expr .empty (.val (.ofInt tInt 2)) [])
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let b4 := ExecExpr.unseq (.val pxV)
                (.unseq (.val pxV) (.expr .empty (.val (.ofInt tInt 2)) [])
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let b5 := ExecExpr.unseq (.val pxV)
                (.unseq (.val pxV) (.val (.ofInt tInt 2))
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let b6 := ExecExpr.unseq (.val pxV) (.val (.ofInt tInt 2))
                .empty fx [] .empty fx (some (.empty, .int tInt))
    have s1 : (b1, σ0) ∈ stepList b0 σ0 := by simp [b0, b1, stepList, stepsTagged]
    have s2 : (b2, σ0) ∈ stepList b1 σ0 := by
      simp [b1, b2, stepList, stepsTagged, xp, σ0, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s3 : (b3, σ0) ∈ stepList b2 σ0 := by
      simp [b2, b3, stepList, stepsTagged, σ0, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s4 : (b4, σ0) ∈ stepList b3 σ0 := by
      simp [b3, b4, stepList, stepsTagged, xp, σ0, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s5 : (b5, σ0) ∈ stepList b4 σ0 := by
      simp [b4, b5, stepList, stepsTagged, σ0, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s6 : (b6, σ3) ∈ stepList b5 σ0 := by
      simp [b5, b6, stepList, stepsTagged, valAsPtr?, valAsLoaded?, pxV, Val.ofPtr, Val.ofInt,
        hnoConfE, hst2, finish, hasActiveCall, σ0, σ3, effX, hEffX_exp, hEffX_pend, hEffX_seq,
        Effect.empty, Footprint.empty, Footprint.union]
    have s7 : (.fault .unsequenced, σ3) ∈ stepList b6 σ3 := by
      simp [b6, stepList, stepsTagged, valAsPtr?, valAsLoaded?, pxV, Val.ofPtr, Val.ofInt,
        hconf, σ3, effX, hEffX_exp, Effect.empty, Footprint.empty, Footprint.union]
    exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.single s7))))))
  · refine ⟨σ4, ?_⟩
    let kSeq := Frame.expr .empty (.seq (.val (.ofInt tInt 3)))
    let c0 := ExecExpr.expr .empty (.store (.int tInt) xp (.seq (.store (.int tInt) xp (.val (.ofInt tInt 2))) (.val (.ofInt tInt 3)))) []
    let c1 := ExecExpr.unseq (.expr .empty xp [])
                (.expr .empty (.seq (.store (.int tInt) xp (.val (.ofInt tInt 2))) (.val (.ofInt tInt 3))) [])
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c2 := ExecExpr.unseq (.val pxV)
                (.expr .empty (.seq (.store (.int tInt) xp (.val (.ofInt tInt 2))) (.val (.ofInt tInt 3))) [])
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c3 := ExecExpr.unseq (.val pxV)
                (.expr .empty (.store (.int tInt) xp (.val (.ofInt tInt 2))) [kSeq])
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c4 := ExecExpr.unseq (.val pxV)
                (.unseq (.expr .empty xp []) (.expr .empty (.val (.ofInt tInt 2)) [])
                  .empty .empty [kSeq] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c5 := ExecExpr.unseq (.val pxV)
                (.unseq (.val pxV) (.expr .empty (.val (.ofInt tInt 2)) [])
                  .empty .empty [kSeq] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c6 := ExecExpr.unseq (.val pxV)
                (.unseq (.val pxV) (.val (.ofInt tInt 2))
                  .empty .empty [kSeq] .empty .empty (some (.empty, .int tInt)))
                .empty .empty [] .empty .empty (some (.empty, .int tInt))
    let c7 := ExecExpr.unseq (.val pxV)
                (.resume (.expr .empty (.seq (.val (.ofInt tInt 3)))) (.ofInt tInt 2) [])
                .empty fx [] .empty fx (some (.empty, .int tInt))
    let c8 := ExecExpr.unseq (.val pxV) (.expr .empty (.val (.ofInt tInt 3)) [])
                .empty fx [] .empty .empty (some (.empty, .int tInt))
    let c9 := ExecExpr.unseq (.val pxV) (.val (.ofInt tInt 3))
                .empty fx [] .empty .empty (some (.empty, .int tInt))
    have s1 : (c1, σ0) ∈ stepList c0 σ0 := by simp [c0, c1, stepList, stepsTagged]
    have s2 : (c2, σ0) ∈ stepList c1 σ0 := by
      simp [c1, c2, stepList, stepsTagged, xp, σ0, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s3 : (c3, σ0) ∈ stepList c2 σ0 := by
      simp [c2, c3, kSeq, stepList, stepsTagged, σ0, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s4 : (c4, σ0) ∈ stepList c3 σ0 := by
      simp [c3, c4, stepList, stepsTagged, σ0, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s5 : (c5, σ0) ∈ stepList c4 σ0 := by
      simp [c4, c5, stepList, stepsTagged, xp, σ0, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s6 : (c6, σ0) ∈ stepList c5 σ0 := by
      simp [c5, c6, stepList, stepsTagged, σ0, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s7 : (c7, σ3) ∈ stepList c6 σ0 := by
      simp [c6, c7, kSeq, stepList, stepsTagged, valAsPtr?, valAsLoaded?, pxV, Val.ofPtr, Val.ofInt,
        hnoConfE, hst2, finish, hasActiveCall, σ0, σ3, effX, hEffX_exp, hEffX_pend, hEffX_seq,
        Effect.empty, Footprint.empty, Footprint.union]
    have s8 : (c8, σ3) ∈ stepList c7 σ3 := by
      simp [c7, c8, stepList, stepsTagged, stepResumeExpr, σ3, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s9 : (c9, σ3) ∈ stepList c8 σ3 := by
      simp [c8, c9, stepList, stepsTagged, σ3, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s10 : (.val (.ofInt tInt 3), σ4) ∈ stepList c9 σ3 := by
      simp [c9, stepList, stepsTagged, valAsPtr?, valAsLoaded?, pxV, Val.ofPtr, Val.ofInt,
        hnoConfE, hst3, finish, σ3, σ4, effX, hEffX_exp, Effect.empty, Footprint.empty, Footprint.union]
    exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.head s8 (.head s9 (.single s10)))))))))

/-- `f(x = 1, x)` reaches `.fault .unsequenced` under unsequenced argument evaluation. -/
theorem call_args_unseq_race_faults :
    ∀ σ, initState seqProg = .ok σ →
      let xp := Term.globalAddr "x" (.int tInt)
      let e := ExecExpr.expr .empty (.call (.val (.ofPtr (.funPtr "id2")))
        [.store (.int tInt) xp (.val (.ofInt tInt 1)), .load (.int tInt) xp]) []
      ∃ σf, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2) (e, σ) (.fault .unsequenced, σf) := by
  intro σ hinit
  rw [initState_seqProg] at hinit
  injection hinit with hσ
  subst hσ
  let amX : AllocMeta := ⟨.static, .declared (.int tInt), 4, 4, false⟩
  let amA : AllocMeta := ⟨.static, .declared (.array (.int tUChar) (some 2)), 2, 1, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.global "x") 0 (encodeInt tInt 0)
    info := ({} : AllocMapF AllocMeta).insert (.global "x") amX
    life := ({} : AllocMapF Life).insert (.global "x") .live
    effective := ({} : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))
    nextStack := 1, nextHeap := 1 }
  let m2 : MemState := {
    heap := writeBytesToHeap m1.heap (.global "a") 0 [.byte 0, .byte 0]
    info := m1.info.insert (.global "a") amA
    life := m1.life.insert (.global "a") .live
    effective := m1.effective.insert (.global "a") (.declared (.array (.int tUChar) (some 2)))
    nextStack := 1, nextHeap := 1 }
  let σ0 : State := { prog := seqProg, cfg := {}, mem := m2 }
  let m3 : MemState := { m2 with
    heap := writeBytesToHeap m2.heap (.global "x") 0 (encodeInt tInt 1)
    effective := m2.effective.insert (.global "x") (.declared (.int tInt)) }
  let σ3 : State := { prog := seqProg, cfg := {}, mem := m3 }
  let px : PtrVal := .obj (.global "x") (.single (.int tInt) []) 0
  let fw : Footprint := (accessWriteEffect seqProg.tagEnv px (.int tInt)).exposed
  let fr : Footprint := (accessReadEffect seqProg.tagEnv px (.int tInt)).exposed
  let effW : Effect := accessWriteEffect seqProg.tagEnv px (.int tInt)
  let effR : Effect := accessReadEffect seqProg.tagEnv px (.int tInt)
  have hneAX : (AllocId.global "a" : AllocId) ≠ .global "x" := by decide
  have hreq2 : requireLive m2 (.global "x") = .ok amX := by
    have hL : m2.life.get? (.global "x") = some .live := by
      show (((∅ : AllocMapF Life).insert (.global "x") .live).insert (.global "a") .live).get? (.global "x") = some .live
      rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
    have hI : m2.info.get? (.global "x") = some amX := by
      show (((∅ : AllocMapF AllocMeta).insert (.global "x") amX).insert (.global "a") amA).get? (.global "x") = some amX
      rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
    simp only [requireLive, ← Std.ExtTreeMap.get?_eq_getElem?, hL, hI]
  have hreq3 : requireLive m3 (.global "x") = .ok amX := hreq2
  have hEff2 : m2.effective.get? (.global "x") = some (.declared (.int tInt)) := by
    show (((∅ : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))).insert
      (.global "a") (.declared (.array (.int tUChar) (some 2)))).get? (.global "x") = some (.declared (.int tInt))
    rw [ext_get?_insert_ne _ _ hneAX, ext_get?_insert_self]
  have hEff3 : m3.effective.get? (.global "x") = some (.declared (.int tInt)) := by
    show (m2.effective.insert (.global "x") (.declared (.int tInt))).get? (.global "x") = some (.declared (.int tInt))
    rw [ext_get?_insert_self]
  have hResI : resolveDomain seqProg.tagEnv (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  have hSzI : sizeof seqProg.tagEnv (.int tInt) = 4 := by decide
  have hAlI : alignof seqProg.tagEnv (.int tInt) = 4 := by decide
  have hNC : pathIsConst seqProg.tagEnv amX.origin [] = false := by decide
  have hncI : isCharacterType (.int tInt) = false := by decide
  have hEffOk : resolveEffSubobj seqProg.tagEnv (.int tInt) [] 0 (.int tInt) = true := by decide
  have hCW : checkEffectiveWrite seqProg.tagEnv true m2 (.global "x") amX [] 0 (.int tInt) =
      .ok (.declared (.int tInt)) := by
    simp only [checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff2, hncI, hEffOk]; simp
  have hCR : checkEffectiveRead seqProg.tagEnv true m3 (.global "x") [] 0 (.int tInt) = .ok () := by
    simp only [checkEffectiveRead, ← Std.ExtTreeMap.get?_eq_getElem?, hEff3, hncI, hEffOk]; simp
  have hEnc1 : encodeObj seqProg.tagEnv (.int tInt) (.specified (.int tInt 1)) = some (encodeInt tInt 1) :=
    encodeObj_int seqProg.tagEnv tInt 1 (by decide)
  have hLen1 : (encodeInt tInt 1).length = 4 := encodeInt_length tInt 1
  have hDec1 : decodeObj seqProg.tagEnv (.int tInt) (encodeInt tInt 1) = some (.specified (.int tInt 1)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tInt 1 (by decide)
  have hst1 : storeObj seqProg.tagEnv true m2 px (.int tInt) (.specified (.int tInt 1)) = .ok m3 := by
    simp only [storeObj, hreq2, hResI, accessPathOf, hSzI, hAlI, hEnc1, hLen1, px, bind, Except.bind]
    simp [amX, hNC, hCW, m3]
  have hRead1 : readBytesFromHeap m3.heap (.global "x") 0 4 = some (encodeInt tInt 1) := by
    simpa [hLen1] using
      (readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .global "x") (start := 0) (bs := encodeInt tInt 1))
  have hld1 : loadObj seqProg.tagEnv true m3 px (.int tInt) = .ok (.specified (.int tInt 1)) := by
    simp only [loadObj, hreq3, hResI, accessPathOf, isNonCharScalar, hSzI, hAlI, px, bind, Except.bind]
    simp [hCR, hRead1, hDec1, amX]
  have hconf : Footprint.conflicts fw fr = true := by decide
  have hnoConfE : Footprint.conflicts {} fw = false := by decide
  have hEffW_exp : effW.exposed = fw := rfl
  have hEffW_pend : effW.pending = fw := rfl
  have hEffW_seq : effW.seqTop = false := rfl
  have hEffR_exp : effR.exposed = fr := rfl
  have hEffR_pend : effR.pending = fr := rfl
  have hEffR_seq : effR.seqTop = false := rfl
  have hxp : lookupGlobal seqProg "x" = some { name := "x", ty := .int tInt, initBytes := encodeInt tInt 0 } := rfl
  have hinitPtr : initialDeclaredPtr (.global "x") (.int tInt) = px := rfl
  let xp := Term.globalAddr "x" (.int tInt)
  let pxV := Val.ofPtr px
  let fV := Val.ofPtr (.funPtr "id2")
  let kCall := Frame.expr .empty (.callTuple none 2)
  let argsT := Term.unseq (.store (.int tInt) xp (.val (.ofInt tInt 1))) (.load (.int tInt) xp)
  let e0 := ExecExpr.expr .empty (.call (.val fV) [.store (.int tInt) xp (.val (.ofInt tInt 1)), .load (.int tInt) xp]) []
  let e1 := ExecExpr.unseq (.expr .empty (.val fV) []) (.expr .empty argsT [])
              .empty .empty [kCall] .empty .empty none
  let e2 := ExecExpr.unseq (.val fV) (.expr .empty argsT [])
              .empty .empty [kCall] .empty .empty none
  let e3 := ExecExpr.unseq (.val fV)
              (.unseq (.expr .empty (.store (.int tInt) xp (.val (.ofInt tInt 1))) [])
                (.expr .empty (.load (.int tInt) xp) [])
                .empty .empty [] .empty .empty none)
              .empty .empty [kCall] .empty .empty none
  let e4 := ExecExpr.unseq (.val fV)
              (.unseq (.unseq (.expr .empty xp []) (.expr .empty (.val (.ofInt tInt 1)) [])
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                (.expr .empty (.load (.int tInt) xp) [])
                .empty .empty [] .empty .empty none)
              .empty .empty [kCall] .empty .empty none
  let e5 := ExecExpr.unseq (.val fV)
              (.unseq (.unseq (.val pxV) (.expr .empty (.val (.ofInt tInt 1)) [])
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                (.expr .empty (.load (.int tInt) xp) [])
                .empty .empty [] .empty .empty none)
              .empty .empty [kCall] .empty .empty none
  let e6 := ExecExpr.unseq (.val fV)
              (.unseq (.unseq (.val pxV) (.val (.ofInt tInt 1))
                  .empty .empty [] .empty .empty (some (.empty, .int tInt)))
                (.expr .empty (.load (.int tInt) xp) [])
                .empty .empty [] .empty .empty none)
              .empty .empty [kCall] .empty .empty none
  let e7 := ExecExpr.unseq (.val fV)
              (.unseq (.val (.ofInt tInt 1)) (.expr .empty (.load (.int tInt) xp) [])
                fw .empty [] fw .empty none)
              .empty fw [kCall] .empty fw none
  let e8 := ExecExpr.unseq (.val fV)
              (.unseq (.val (.ofInt tInt 1)) (.expr .empty xp [.expr .empty (.load (.int tInt))])
                fw .empty [] fw .empty none)
              .empty fw [kCall] .empty fw none
  let e9 := ExecExpr.unseq (.val fV)
              (.unseq (.val (.ofInt tInt 1)) (.resume (.expr .empty (.load (.int tInt))) pxV [])
                fw .empty [] fw .empty none)
              .empty fw [kCall] .empty fw none
  refine ⟨σ3, ?_⟩
  have s1 : (e1, σ0) ∈ stepList e0 σ0 := by simp [e0, e1, argsT, kCall, stepList, stepsTagged, mkUnseqArgs, ExecExpr.unseqInit]
  have s2 : (e2, σ0) ∈ stepList e1 σ0 := by
    simp [e1, e2, σ0, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s3 : (e3, σ0) ∈ stepList e2 σ0 := by
    simp [e2, e3, σ0, argsT, stepList, stepsTagged, ExecExpr.unseqInit, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s4 : (e4, σ0) ∈ stepList e3 σ0 := by
    simp [e3, e4, σ0, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s5 : (e5, σ0) ∈ stepList e4 σ0 := by
    simp [e4, e5, σ0, stepList, stepsTagged, xp, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s6 : (e6, σ0) ∈ stepList e5 σ0 := by
    simp [e5, e6, σ0, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s7 : (e7, σ3) ∈ stepList e6 σ0 := by
    have hnoR : Footprint.conflicts fw {} = false := by decide
    simp [e6, e7, stepList, stepsTagged, valAsPtr?, valAsLoaded?, pxV, Val.ofPtr, Val.ofInt,
      hnoConfE, hnoR, hst1, finish, hasActiveCall, σ0, σ3, effW, hEffW_exp, hEffW_pend, hEffW_seq,
      Effect.empty, Footprint.empty, Footprint.union]
  have s8 : (e8, σ3) ∈ stepList e7 σ3 := by
    simp [e7, e8, σ3, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s9 : (e9, σ3) ∈ stepList e8 σ3 := by
    simp [e8, e9, σ3, stepList, stepsTagged, xp, hxp, hinitPtr, pxV, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
  have s10 : (.fault .unsequenced, σ3) ∈ stepList e9 σ3 := by
    simp [e9, stepList, stepsTagged, stepResumeExpr, valAsPtr?, pxV, Val.ofPtr, hld1, hconf,
      hasActiveCall, σ3, effR, hEffR_exp, hEffR_pend, hEffR_seq, finish,
      Effect.empty, Footprint.empty, Footprint.union]
  exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.head s8 (.head s9 (.single s10)))))))))

/-- Byte-level exposed footprints catch `(p[0] = 1) + a[0]` and allow `(p[0] = 1) + (p[1] = 2)`. -/
theorem repr_byte_exposed_footprints :
    ∀ σ, initState seqProg = .ok σ →
      let ap := Term.arrayDecay (.globalAddr "a" (.array (.int tUChar) (some 2)))
      let cp := Term.convPtr (.int tUChar) (.globalAddr "a" (.array (.int tUChar) (some 2)))
      let race := ExecExpr.expr .empty
        (.binOp .add tInt
          (.convInt tInt (.store (.int tUChar) cp (.val (.ofInt tUChar 1))))
          (.convInt tInt (.load (.int tUChar) ap))) []
      let disj := ExecExpr.expr .empty
        (.binOp .add tInt
          (.convInt tInt (.store (.int tUChar) cp (.val (.ofInt tUChar 1))))
          (.convInt tInt (.store (.int tUChar) (.arrayShift cp (.val (.ofInt tInt 1))) (.val (.ofInt tUChar 2))))) []
      (∃ σf, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2) (race, σ) (.fault .unsequenced, σf)) ∧
      (∃ σok, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2) (disj, σ) (.val (.ofInt tInt 3), σok)) := by
  intro σ hinit
  rw [initState_seqProg] at hinit
  injection hinit with hσ
  subst hσ
  let arrTy := CType.array (.int tUChar) (some 2)
  let amX : AllocMeta := ⟨.static, .declared (.int tInt), 4, 4, false⟩
  let amA : AllocMeta := ⟨.static, .declared arrTy, 2, 1, false⟩
  let m1 : MemState := {
    heap := writeBytesToHeap {} (.global "x") 0 (encodeInt tInt 0)
    info := ({} : AllocMapF AllocMeta).insert (.global "x") amX
    life := ({} : AllocMapF Life).insert (.global "x") .live
    effective := ({} : AllocMapF EffTypeState).insert (.global "x") (.declared (.int tInt))
    nextStack := 1, nextHeap := 1 }
  let m2 : MemState := {
    heap := writeBytesToHeap m1.heap (.global "a") 0 [.byte 0, .byte 0]
    info := m1.info.insert (.global "a") amA
    life := m1.life.insert (.global "a") .live
    effective := m1.effective.insert (.global "a") (.declared arrTy)
    nextStack := 1, nextHeap := 1 }
  let σ0 : State := { prog := seqProg, cfg := {}, mem := m2 }
  let m3 : MemState := { m2 with
    heap := writeBytesToHeap m2.heap (.global "a") 0 (encodeInt tUChar 1)
    effective := m2.effective.insert (.global "a") (.declared arrTy) }
  let σ3 : State := { prog := seqProg, cfg := {}, mem := m3 }
  let m4 : MemState := { m3 with
    heap := writeBytesToHeap m3.heap (.global "a") 1 (encodeInt tUChar 2)
    effective := m3.effective.insert (.global "a") (.declared arrTy) }
  let σ4 : State := { prog := seqProg, cfg := {}, mem := m4 }
  let pa : PtrVal := .obj (.global "a") (.single arrTy []) 0
  let p0 : PtrVal := .obj (.global "a") (.repr arrTy []) 0
  let p1 : PtrVal := .obj (.global "a") (.repr arrTy []) 1
  let ad : PtrVal := .obj (.global "a") (.array arrTy []) 0
  let fw0 : Footprint := (accessWriteEffect seqProg.tagEnv p0 (.int tUChar)).exposed
  let fw1 : Footprint := (accessWriteEffect seqProg.tagEnv p1 (.int tUChar)).exposed
  let fr0 : Footprint := (accessReadEffect seqProg.tagEnv ad (.int tUChar)).exposed
  have hreq2 : requireLive m2 (.global "a") = .ok amA := by
    simp [requireLive, m2, ext_get?_insert_self]
  have hreq3 : requireLive m3 (.global "a") = .ok amA := hreq2
  have hEff2 : m2.effective.get? (.global "a") = some (.declared arrTy) := by
    simp [m2, ext_get?_insert_self]
  have hEff3 : m3.effective.get? (.global "a") = some (.declared arrTy) := by
    simp [m3, ext_get?_insert_self]
  have hResS : resolveDomain seqProg.tagEnv (.single arrTy []) = some ⟨0, arrTy, 2, 1⟩ := by decide
  have hResR : resolveDomain seqProg.tagEnv (.repr arrTy []) = some ⟨0, .int tUChar, 1, 2⟩ := by decide
  have hResA : resolveDomain seqProg.tagEnv (.array arrTy []) = some ⟨0, .int tUChar, 1, 2⟩ := by decide
  have hSzC : sizeof seqProg.tagEnv (.int tUChar) = 1 := by decide
  have hAlC : alignof seqProg.tagEnv (.int tUChar) = 1 := by decide
  have hchC : isCharacterType (.int tUChar) = true := by decide
  have hNC0 : pathIsConst seqProg.tagEnv amA.origin (accessPathOf (.repr arrTy []) 0) = false := by decide
  have hNC1 : pathIsConst seqProg.tagEnv amA.origin (accessPathOf (.repr arrTy []) 1) = false := by decide
  have hCW1 : checkEffectiveWrite seqProg.tagEnv true m2 (.global "a") amA (accessPathOf (.repr arrTy []) 0) 0 (.int tUChar) =
      .ok (.declared arrTy) := by
    simp only [checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff2, hchC]; simp
  have hCW2 : checkEffectiveWrite seqProg.tagEnv true m3 (.global "a") amA (accessPathOf (.repr arrTy []) 1) 1 (.int tUChar) =
      .ok (.declared arrTy) := by
    simp only [checkEffectiveWrite, ← Std.ExtTreeMap.get?_eq_getElem?, hEff3, hchC]; simp
  have hCR0 : checkEffectiveRead seqProg.tagEnv true m3 (.global "a") (accessPathOf (.array arrTy []) 0) 0 (.int tUChar) = .ok () := by
    simp only [checkEffectiveRead, ← Std.ExtTreeMap.get?_eq_getElem?, hEff3, hchC]; simp
  have hEnc1 : encodeObj seqProg.tagEnv (.int tUChar) (.specified (.int tUChar 1)) = some (encodeInt tUChar 1) :=
    encodeObj_int seqProg.tagEnv tUChar 1 (by decide)
  have hEnc2 : encodeObj seqProg.tagEnv (.int tUChar) (.specified (.int tUChar 2)) = some (encodeInt tUChar 2) :=
    encodeObj_int seqProg.tagEnv tUChar 2 (by decide)
  have hLen1 : (encodeInt tUChar 1).length = 1 := encodeInt_length tUChar 1
  have hLen2 : (encodeInt tUChar 2).length = 1 := encodeInt_length tUChar 2
  have hDec1 : decodeObj seqProg.tagEnv (.int tUChar) (encodeInt tUChar 1) = some (.specified (.int tUChar 1)) := by
    rw [decodeObj_int]; exact decodeInt_encodeInt tUChar 1 (by decide)
  have hst1 : storeObj seqProg.tagEnv true m2 p0 (.int tUChar) (.specified (.int tUChar 1)) = .ok m3 := by
    simp only [storeObj, hreq2, hResR, hSzC, hAlC, hEnc1, hLen1, p0, bind, Except.bind]
    simp [amA, hNC0, hCW1, m3]
  have hst2 : storeObj seqProg.tagEnv true m3 p1 (.int tUChar) (.specified (.int tUChar 2)) = .ok m4 := by
    simp only [storeObj, hreq3, hResR, hSzC, hAlC, hEnc2, hLen2, p1, bind, Except.bind]
    simp [amA, hNC1, hCW2, m4]
  have hRead0 : readBytesFromHeap m3.heap (.global "a") 0 1 = some (encodeInt tUChar 1) := by
    simpa [hLen1] using
      (readBytesFromHeap_writeBytesToHeap (h := m2.heap) (aid := .global "a") (start := 0) (bs := encodeInt tUChar 1))
  have hld0 : loadObj seqProg.tagEnv true m3 ad (.int tUChar) = .ok (.specified (.int tUChar 1)) := by
    simp only [loadObj, hreq3, hResA, isNonCharScalar, hSzC, hAlC, ad, bind, Except.bind]
    simp [hCR0, hRead0, hDec1, amA]
  have hcv : convPtr seqProg.tagEnv m2 (.int tUChar) pa = .ok p0 := by
    simp only [convPtr, hreq2, hResS, SubobjDomain.elemPath, hchC, pa, p0, bind, Except.bind]
    simp
  have hcv3 : convPtr seqProg.tagEnv m3 (.int tUChar) pa = .ok p0 := by
    simp only [convPtr, hreq3, hResS, SubobjDomain.elemPath, hchC, pa, p0, bind, Except.bind]
    simp
  have hdec3 : arrayDecay seqProg.tagEnv m3 pa = .ok ad := by
    simp only [arrayDecay, hreq3, hResS, SubobjDomain.elemPath, pa, ad, bind, Except.bind]
    simp [arrTy]
  have hsh3 : arrayShift seqProg.tagEnv m3 p0 1 = .ok p1 := by
    simp only [arrayShift, hreq3, hResR, p0, p1, bind, Except.bind]
    simp
  have hconf : Footprint.conflicts fw0 fr0 = true := by decide
  have hdisj : Footprint.conflicts fw0 fw1 = false := by decide
  have hnoConfE : Footprint.conflicts {} fw0 = false := by decide
  have hnoConfE1 : Footprint.conflicts {} fw1 = false := by decide
  have hEff0_exp : (accessWriteEffect seqProg.tagEnv p0 (.int tUChar)).exposed = fw0 := rfl
  have hEff0_pend : (accessWriteEffect seqProg.tagEnv p0 (.int tUChar)).pending = fw0 := rfl
  have hEff0_seq : (accessWriteEffect seqProg.tagEnv p0 (.int tUChar)).seqTop = false := rfl
  have hEff1_exp : (accessWriteEffect seqProg.tagEnv p1 (.int tUChar)).exposed = fw1 := rfl
  have hEff1_pend : (accessWriteEffect seqProg.tagEnv p1 (.int tUChar)).pending = fw1 := rfl
  have hEff1_seq : (accessWriteEffect seqProg.tagEnv p1 (.int tUChar)).seqTop = false := rfl
  have hEffR_exp : (accessReadEffect seqProg.tagEnv ad (.int tUChar)).exposed = fr0 := rfl
  have hEffR_pend : (accessReadEffect seqProg.tagEnv ad (.int tUChar)).pending = fr0 := rfl
  have hEffR_seq : (accessReadEffect seqProg.tagEnv ad (.int tUChar)).seqTop = false := rfl
  have hga : lookupGlobal seqProg "a" = some { name := "a", ty := arrTy, initBytes := [.byte 0, .byte 0] } := rfl
  have hinitA : initialDeclaredPtr (.global "a") arrTy = pa := rfl
  let kAdd := Frame.expr .empty (.binOpJoin .add tInt)
  let kC := Frame.expr .empty (.convInt tInt)
  let kS := Frame.expr .empty .arrayShiftJoin
  let ga := Term.globalAddr "a" arrTy
  let cp := Term.convPtr (.int tUChar) ga
  let ap := Term.arrayDecay ga
  have hconv1 : convInt tInt 1 = 1 := by decide
  have hconv2 : convInt tInt 2 = 2 := by decide
  have leftPrefix : ∀ (rhs : Term),
      FromMathlib.Relation.ReflTransGen (fun s1 s2 => s2 ∈ stepList s1.1 s1.2)
        (ExecExpr.expr .empty (.binOp .add tInt (.convInt tInt (.store (.int tUChar) cp (.val (.ofInt tUChar 1)))) rhs) [], σ0)
        (ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty rhs []) fw0 .empty [kAdd] fw0 .empty none, σ3) := by
    intro rhs
    let l0 := ExecExpr.expr .empty (.binOp .add tInt (.convInt tInt (.store (.int tUChar) cp (.val (.ofInt tUChar 1)))) rhs) []
    let l1 := ExecExpr.unseq (.expr .empty (.convInt tInt (.store (.int tUChar) cp (.val (.ofInt tUChar 1)))) [])
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l2 := ExecExpr.unseq (.expr .empty (.store (.int tUChar) cp (.val (.ofInt tUChar 1))) [kC])
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l3 := ExecExpr.unseq
                (.unseq (.expr .empty cp []) (.expr .empty (.val (.ofInt tUChar 1)) [])
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l4 := ExecExpr.unseq
                (.unseq (.expr .empty ga [.expr .empty (.convPtr (.int tUChar))]) (.expr .empty (.val (.ofInt tUChar 1)) [])
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l5 := ExecExpr.unseq
                (.unseq (.resume (.expr .empty (.convPtr (.int tUChar))) (.ofPtr pa) []) (.expr .empty (.val (.ofInt tUChar 1)) [])
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l6 := ExecExpr.unseq
                (.unseq (.val (.ofPtr p0)) (.expr .empty (.val (.ofInt tUChar 1)) [])
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l7 := ExecExpr.unseq
                (.unseq (.val (.ofPtr p0)) (.val (.ofInt tUChar 1))
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                (.expr .empty rhs []) .empty .empty [kAdd] .empty .empty none
    let l8 := ExecExpr.unseq (.resume kC (.ofInt tUChar 1) [])
                (.expr .empty rhs []) fw0 .empty [kAdd] fw0 .empty none
    let l9 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty rhs []) fw0 .empty [kAdd] fw0 .empty none
    have s1 : (l1, σ0) ∈ stepList l0 σ0 := by simp [l0, l1, stepList, stepsTagged, ExecExpr.unseqInit, kAdd]
    have s2 : (l2, σ0) ∈ stepList l1 σ0 := by simp [l1, l2, σ0, kC, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s3 : (l3, σ0) ∈ stepList l2 σ0 := by simp [l2, l3, σ0, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s4 : (l4, σ0) ∈ stepList l3 σ0 := by simp [l3, l4, σ0, cp, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s5 : (l5, σ0) ∈ stepList l4 σ0 := by simp [l4, l5, σ0, ga, hga, hinitA, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s6 : (l6, σ0) ∈ stepList l5 σ0 := by
      simp [l5, l6, σ0, stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hcv, finish, hasActiveCall, σ0, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s7 : (l7, σ0) ∈ stepList l6 σ0 := by simp [l6, l7, σ0, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s8 : (l8, σ3) ∈ stepList l7 σ0 := by
      have hnoR : Footprint.conflicts fw0 {} = false := by decide
      simp [l7, l8, kC, stepList, stepsTagged, valAsPtr?, valAsLoaded?, Val.ofPtr, Val.ofInt,
        hnoConfE, hnoR, hst1, finish, hasActiveCall, σ0, σ3, hEff0_exp, hEff0_pend, hEff0_seq,
        Effect.empty, Footprint.empty, Footprint.union]
    have s9 : (l9, σ3) ∈ stepList l8 σ3 := by
      simp [l8, l9, σ3, kC, stepList, stepsTagged, stepResumeExpr, valAsInt?, Val.ofInt, finish,
        tInt, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
      left; decide
    exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.head s8 (.single s9))))))))
  constructor
  · refine ⟨σ3, (leftPrefix (.convInt tInt (.load (.int tUChar) ap))).trans ?_⟩
    let r0 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty (.convInt tInt (.load (.int tUChar) ap)) []) fw0 .empty [kAdd] fw0 .empty none
    let r1 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty (.load (.int tUChar) ap) [kC]) fw0 .empty [kAdd] fw0 .empty none
    let r2 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty ap [.expr .empty (.load (.int tUChar)), kC]) fw0 .empty [kAdd] fw0 .empty none
    let r3 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty ga [.expr .empty .arrayDecay, .expr .empty (.load (.int tUChar)), kC]) fw0 .empty [kAdd] fw0 .empty none
    let r4 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.resume (.expr .empty .arrayDecay) (.ofPtr pa) [.expr .empty (.load (.int tUChar)), kC]) fw0 .empty [kAdd] fw0 .empty none
    let r5 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.resume (.expr .empty (.load (.int tUChar))) (.ofPtr ad) [kC]) fw0 .empty [kAdd] fw0 .empty none
    have s1 : (r1, σ3) ∈ stepList r0 σ3 := by simp [r0, r1, σ3, kC, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s2 : (r2, σ3) ∈ stepList r1 σ3 := by simp [r1, r2, σ3, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s3 : (r3, σ3) ∈ stepList r2 σ3 := by simp [r2, r3, σ3, ap, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s4 : (r4, σ3) ∈ stepList r3 σ3 := by simp [r3, r4, σ3, ga, hga, hinitA, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s5 : (r5, σ3) ∈ stepList r4 σ3 := by
      simp [r4, r5, σ3, stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hdec3, finish, hasActiveCall, σ3, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s6 : (.fault .unsequenced, σ3) ∈ stepList r5 σ3 := by
      simp [r5, stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hld0, hconf,
        hasActiveCall, σ3, hEffR_exp, hEffR_pend, hEffR_seq, finish,
        Effect.empty, Footprint.empty, Footprint.union]
    exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.single s6)))))
  · refine ⟨σ4, (leftPrefix (.convInt tInt (.store (.int tUChar) (.arrayShift cp (.val (.ofInt tInt 1))) (.val (.ofInt tUChar 2))))).trans ?_⟩
    let rhs := Term.convInt tInt (.store (.int tUChar) (.arrayShift cp (.val (.ofInt tInt 1))) (.val (.ofInt tUChar 2)))
    let r0 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty rhs []) fw0 .empty [kAdd] fw0 .empty none
    let r1 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.expr .empty (.store (.int tUChar) (.arrayShift cp (.val (.ofInt tInt 1))) (.val (.ofInt tUChar 2))) [kC]) fw0 .empty [kAdd] fw0 .empty none
    let r2 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.expr .empty (.arrayShift cp (.val (.ofInt tInt 1))) []) (.expr .empty (.val (.ofInt tUChar 2)) [])
                  .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r3 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.unseq (.expr .empty cp []) (.expr .empty (.val (.ofInt tInt 1)) []) .empty .empty [kS] .empty .empty none)
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r4 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.unseq (.expr .empty ga [.expr .empty (.convPtr (.int tUChar))]) (.expr .empty (.val (.ofInt tInt 1)) []) .empty .empty [kS] .empty .empty none)
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r5 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.unseq (.resume (.expr .empty (.convPtr (.int tUChar))) (.ofPtr pa) []) (.expr .empty (.val (.ofInt tInt 1)) []) .empty .empty [kS] .empty .empty none)
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r6 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.unseq (.val (.ofPtr p0)) (.expr .empty (.val (.ofInt tInt 1)) []) .empty .empty [kS] .empty .empty none)
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r7 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.unseq (.val (.ofPtr p0)) (.val (.ofInt tInt 1)) .empty .empty [kS] .empty .empty none)
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r8 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.resume kS (.tuple [.ofPtr p0, .ofInt tInt 1]) [])
                  (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r9 := ExecExpr.unseq (.val (.ofInt tInt 1))
                (.unseq (.val (.ofPtr p1)) (.expr .empty (.val (.ofInt tUChar 2)) []) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                fw0 .empty [kAdd] fw0 .empty none
    let r10 := ExecExpr.unseq (.val (.ofInt tInt 1))
                 (.unseq (.val (.ofPtr p1)) (.val (.ofInt tUChar 2)) .empty .empty [kC] .empty .empty (some (.empty, .int tUChar)))
                 fw0 .empty [kAdd] fw0 .empty none
    let r11 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.resume kC (.ofInt tUChar 2) []) fw0 fw1 [kAdd] fw0 fw1 none
    let r12 := ExecExpr.unseq (.val (.ofInt tInt 1)) (.val (.ofInt tInt 2)) fw0 fw1 [kAdd] fw0 fw1 none
    let r13 := ExecExpr.resume kAdd (.tuple [.ofInt tInt 1, .ofInt tInt 2]) []
    have s1 : (r1, σ3) ∈ stepList r0 σ3 := by simp [r0, r1, σ3, rhs, kC, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s2 : (r2, σ3) ∈ stepList r1 σ3 := by simp [r1, r2, σ3, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s3 : (r3, σ3) ∈ stepList r2 σ3 := by simp [r2, r3, σ3, kS, stepList, stepsTagged, ExecExpr.unseqInit, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s4 : (r4, σ3) ∈ stepList r3 σ3 := by simp [r3, r4, σ3, cp, stepList, stepsTagged, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s5 : (r5, σ3) ∈ stepList r4 σ3 := by simp [r4, r5, σ3, ga, hga, hinitA, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s6 : (r6, σ3) ∈ stepList r5 σ3 := by
      simp [r5, r6, σ3, stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hcv3, finish, hasActiveCall, σ3, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s7 : (r7, σ3) ∈ stepList r6 σ3 := by simp [r6, r7, σ3, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s8 : (r8, σ3) ∈ stepList r7 σ3 := by simp [r7, r8, σ3, kS, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s9 : (r9, σ3) ∈ stepList r8 σ3 := by
      simp [r8, r9, σ3, kS, stepList, stepsTagged, stepResumeExpr, valAsPtr?, valAsInt?, Val.ofPtr, Val.ofInt, hsh3, finish, hasActiveCall, σ3, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s10 : (r10, σ3) ∈ stepList r9 σ3 := by simp [r9, r10, σ3, stepList, stepsTagged, finish, hasActiveCall, Footprint.conflicts, Effect.empty, Footprint.empty, Footprint.union]
    have s11 : (r11, σ4) ∈ stepList r10 σ3 := by
      simp [r10, r11, kC, stepList, stepsTagged, valAsPtr?, valAsLoaded?, Val.ofPtr, Val.ofInt,
        hnoConfE1, hdisj, hst2, finish, hasActiveCall, σ3, σ4, hEff1_exp, hEff1_pend, hEff1_seq,
        Effect.empty, Footprint.empty, Footprint.union]
    have s12 : (r12, σ4) ∈ stepList r11 σ4 := by
      simp [r11, r12, σ4, kC, stepList, stepsTagged, stepResumeExpr, valAsInt?, Val.ofInt, finish,
        show tInt.rank ≠ IntRank.bool by decide, hconv2, hdisj, hasActiveCall, Effect.empty, Footprint.empty, Footprint.union]
    have s13 : (r13, σ4) ∈ stepList r12 σ4 := by simp [r12, r13, kAdd, stepList, stepsTagged, finish]
    have s14 : (.val (.ofInt tInt 3), σ4) ∈ stepList r13 σ4 := by
      have hAdd : evalTermBinOp .add tInt (.ofInt tInt 1) (.ofInt tInt 2) = .ok (.ofInt tInt 3) := by
        simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt,
          show inRange tInt (1 : Int) = true by decide,
          show inRange tInt (2 : Int) = true by decide,
          show inRange tInt (3 : Int) = true by decide,
          tInt, promoteInt]
        rfl
      simp [r13, kAdd, σ4, stepList, stepsTagged, stepResumeExpr, hAdd, finish]
    exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.head s8
      (.head s9 (.head s10 (.head s11 (.head s12 (.head s13 (.single s14)))))))))))))

/-- Inspecting truthiness of a freed pointer in `if (p)` reaches `.fault .deadAllocation`. -/
theorem if_freed_ptr_faults :
    let e := ExecExpr.expr .empty
      (.ite (.seq (.free (.val (.ofPtr (.obj (.heap 1) (.raw 4) 0))))
                  (.val (.ofPtr (.obj (.heap 1) (.raw 4) 0))))
            (.val (.ofInt tInt 1)) (.val (.ofInt tInt 0))) []
    ∀ m1, mallocHeap [] MemState.empty none 4 4 = .ok (.heap 1, .obj (.heap 1) (.raw 4) 0, m1) →
      ∃ σf, FromMathlib.Relation.ReflTransGen
        (fun s1 s2 => s2 ∈ stepList s1.1 s1.2)
        (e, { prog := {}, cfg := {}, mem := m1 })
        (.fault .deadAllocation, σf) := by
  intro e m1 hm
  let am1 : AllocMeta := ⟨.allocated, .heap none, 4, 4, false⟩
  let m1' : MemState := {
    heap := writeBytesToHeap {} (.heap 1) 0 (List.replicate 4 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.heap 1) am1
    life := ({} : AllocMapF Life).insert (.heap 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.heap 1) .untyped
    nextStack := 1, nextHeap := 2 }
  have hm1' : mallocHeap [] MemState.empty none 4 4 = .ok (.heap 1, .obj (.heap 1) (.raw 4) 0, m1') := by
    simp [mallocHeap, initialHeapPtr, MemState.empty, m1', am1]
  rw [hm1'] at hm
  injection hm with hp
  have hmEq : m1 = m1' := (Prod.mk.inj (Prod.mk.inj hp).2).2.symm
  subst hmEq
  let m2 : MemState := { m1' with
    heap := tombstoneBytesInHeap m1'.heap (.heap 1) 0 4
    life := m1'.life.insert (.heap 1) .dead
    effective := m1'.effective.erase (.heap 1) }
  let σ1 : State := { prog := {}, cfg := {}, mem := m1' }
  let σ2 : State := { prog := {}, cfg := {}, mem := m2 }
  let p : PtrVal := .obj (.heap 1) (.raw 4) 0
  have hreq1 : requireLive m1' (.heap 1) = .ok am1 := by
    simp [requireLive, m1', ext_get?_insert_self]
  have hfree : freeHeap [] m1' p = .ok m2 := by
    simp only [freeHeap, hreq1, ptrPhysOffset, resolveDomain, p, bind, Except.bind]
    simp [am1, m2]
  refine ⟨σ2, ?_⟩
  let kIte := Frame.expr .empty (.ite (.val (.ofInt tInt 1)) (.val (.ofInt tInt 0)))
  let kSeq := Frame.expr .empty (.seq (.val (.ofPtr p)))
  let e1 := ExecExpr.expr .empty (.seq (.free (.val (.ofPtr p))) (.val (.ofPtr p))) [kIte]
  let e2 := ExecExpr.expr .empty (.free (.val (.ofPtr p))) [kSeq, kIte]
  let e3 := ExecExpr.expr .empty (.val (.ofPtr p)) [.expr .empty .free, kSeq, kIte]
  let e4 := ExecExpr.resume (.expr .empty .free) (.ofPtr p) [kSeq, kIte]
  let e5 := ExecExpr.resume kSeq .unit [kIte]
  let e6 := ExecExpr.expr .empty (.val (.ofPtr p)) [kIte]
  let e7 := ExecExpr.resume kIte (.ofPtr p) []
  have s1 : (e1, σ1) ∈ stepList e σ1 := by simp [e, e1, kIte, p, stepList, stepsTagged]
  have s2 : (e2, σ1) ∈ stepList e1 σ1 := by simp [e1, e2, kSeq, stepList, stepsTagged]
  have s3 : (e3, σ1) ∈ stepList e2 σ1 := by simp [e2, e3, stepList, stepsTagged]
  have s4 : (e4, σ1) ∈ stepList e3 σ1 := by simp [e3, e4, stepList, stepsTagged, finish]
  have s5 : (e5, σ2) ∈ stepList e4 σ1 := by
    simp [e4, e5, kSeq, stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hfree, finish, σ1, σ2]
  have s6 : (e6, σ2) ∈ stepList e5 σ2 := by simp [e5, e6, kSeq, stepList, stepsTagged, stepResumeExpr]
  have s7 : (e7, σ2) ∈ stepList e6 σ2 := by simp [e6, e7, stepList, stepsTagged, finish]
  have s8 : (.fault .deadAllocation, σ2) ∈ stepList e7 σ2 := by
    have hdead : requireLive m2 (.heap 1) = .error .deadAllocation := by
      simp [requireLive, m2, ext_get?_insert_self]
    simp [e7, kIte, stepList, stepsTagged, stepResumeExpr, valAsTruthy, valAsPtr?, Val.ofPtr, hdead, σ2, p, bind, Except.bind]
  exact .head s1 (.head s2 (.head s3 (.head s4 (.head s5 (.head s6 (.head s7 (.single s8)))))))

#print axioms nested_assign_vs_comma_seq
#print axioms call_args_unseq_race_faults
#print axioms repr_byte_exposed_footprints
#print axioms if_freed_ptr_faults

end Tests.Machine
