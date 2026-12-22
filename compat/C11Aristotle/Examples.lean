module

public import C11Aristotle.Vocab
public import C11.Iris.Adequacy
public import Tests.Fixtures
public import Examples.SceneMemSafety

@[expose] public section

/-!
# Aristotle Compatibility: End-to-End Compiled-C Acceptance Theorems

1. `ret42_public_spec_holds` and `ret42_adequate`:
   - Lowers `int ret42(void) { return 42; }` via `C11.Frontend.lower` (`rfl`),
   - Proves `ProgramWF` via `lower_ok_wf`,
   - Discharges a contract stated strictly through `C2lean.Public.Vocab (IProp C11S)`
     returned by `mkVocab`,
   - Derives `ret42_adequate` directly from `ret42_public_spec_holds` via `wp_wand`
     and `c11_adequacy_C11S`.
2. `negative_strict_alias_not_adequate`:
   - Lowers `strictAliasBadTU` (`long x = 42; return *(int *)&x;`) via `C11.Frontend.lower`,
   - Initializes `σ₀` via `initState`,
   - Traces the full concrete `ReflTransGen` execution from calling `strict_alias_bad()`
     to `.fault .effectiveType`,
   - Proves `¬ Adequate Iris.Stuckness.NotStuck ...`.
3. `publicMemberShift_array_pair_b`:
   - Verifies that `Pair a[2]` `&a[1].b` (`struct Pair { int a; int b; }`) yields byte offset `12`.
-/

namespace C11Aristotle.Examples

open Iris Iris.BI
open Iris.ProgramLogic
open C11 (CType tInt tLong Program FunDef Config State ExecExpr Val
  Activation FaultReason MemState MemWF MemWF_empty AllocId AllocMeta Life
  EffTypeState MemByte AllocMapF PtrVal SubobjDomain computeStructLayout
  stepList stepsTagged initState finish encodeInt encodeInt_length
  ext_get?_insert_self)
open C11.IrisLogic (C11S C11GS C11IrisGS c11_adequacy_C11S
  wp_call_direct wp_bindParams_nil wp_transfer_block wp_transfer_ret_done
  wp_stmt_ret_some wp_resume_stmt_ret wp_resume_call wp_term_val wp_val)
open C11.Frontend (RawTU lower lower_ok_wf ProgramWF)
open Tests.Fixtures (strictAliasBadTU lower_strictAliasBad_ok)
open C11Aristotle (mkVocab publicMemberShift ptrToPublic valToPublic)

-- Minimal compiled C function: `int ret42(void) { return 42; }`
def ret42TU : RawTU := {
  schema := 2
  target := "x86_64-linux-gnu"
  tags := []
  globals := []
  funs := [{
    id := 0, name := "ret42", retTy := .int tInt
    params := []
    body? := some (.returnStmt (some (.intLit tInt 42)))
  }]
}

def ret42Fun : FunDef := {
  name := "ret42"
  retTy := .int tInt
  params := []
  entry := 1
  blocks := [
    { scopes := [], instr := .ret none },
    { scopes := [], instr := .ret (some (.val (.ofInt tInt 42))) }
  ]
  scopes := []
}

def ret42Prog : Program := {
  tagEnv := []
  globals := []
  funs := [ret42Fun]
}

theorem lower_ret42_eq : lower ret42TU = .ok ret42Prog := rfl
theorem ret42Prog_wf : ProgramWF ret42Prog := lower_ok_wf lower_ret42_eq

def ret42InitState : State := {
  prog := ret42Prog
  cfg := { strictAliasing := true, nondetMalloc := true }
  mem := MemState.empty
}

/-- Contract stated strictly through `C2lean.Public.Vocab (IProp C11S)`. -/
def ret42_public_spec {hlc : HasLC} [G : C11GS hlc C11S] : Prop :=
  let S := mkVocab (G := G)
  (emp : IProp C11S) ⊢ S.wp_ccall "ret42" [] (fun v => iprop(⌜v = .Vloaded (.LVspecified (.OVinteger 42))⌝))

/-- Positive Iris proof discharging `ret42`'s public `Vocab.wp_ccall` contract. -/
theorem ret42_public_spec_holds {hlc : HasLC} [G : C11GS hlc C11S]
    (hp : G.prog = ret42Prog) :
    ret42_public_spec (G := G) := by
  unfold ret42_public_spec
  change (emp : IProp C11S) ⊢ (match C11.lookupFunByName G.prog "ret42" with
    | none => iprop(False)
    | some (_, fdef) =>
      match decodeCallArgs G.prog.tagEnv G.prog.globals (fdef.params.map Prod.snd) [] with
      | none => iprop(False)
      | some vargs =>
        iprop(WP (ExecExpr.resume (.expr Activation.empty (.callFn none (vargs.map C11.Term.val)))
                (.ofPtr (.funPtr "ret42")) [])
              @ Stuckness.NotStuck; ⊤ {{ r, ⌜valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 42))⌝ }}))
  have hlk : C11.lookupFunByName G.prog "ret42" = some (0, ret42Fun) := by
    rw [hp]; rfl
  simp only [hlk, ret42Fun, List.map_nil, decodeCallArgs]
  iintro _
  iapply wp_call_direct (G := G) Activation.empty "ret42" 0 ret42Fun none [] hlk rfl rfl
  iintro !>
  iapply (C11.IrisLogic.wp_step_det_pure (G := G) (e := ExecExpr.bindParams 0 [] [] ret42Fun.entry
    [C11.Frame.call Activation.empty] ret42Fun.constParams)
    (e' := ExecExpr.transfer ⟨some 0, [], []⟩ (.block ret42Fun.entry) [C11.Frame.call Activation.empty])
    rfl (fun _ _ _ => rfl))
  iintro !>
  dsimp only [ret42Fun]
  iapply wp_transfer_block (G := G) _ 1 _ ret42Fun { scopes := [], instr := .ret (some (.val (.ofInt tInt 42))) }
    (by rw [hp]; rfl) rfl rfl
  iintro !>
  iapply wp_stmt_ret_some (G := G) _ 1 _ _ ret42Fun { scopes := [], instr := .ret (some (.val (.ofInt tInt 42))) }
    (by rw [hp]; rfl) rfl rfl
  iintro !>
  iapply wp_term_val (G := G)
  iintro !>
  dsimp only [C11.finish]
  iapply wp_resume_stmt_ret (G := G)
  iintro !>
  iapply wp_transfer_ret_done (G := G) _ _ _ rfl rfl
  iintro !>
  dsimp only [C11.finish]
  iapply wp_resume_call (G := G)
  iintro !>
  dsimp only [C11.finish]
  iapply wp_val (G := G)
  ipureintro
  simp [valToPublic, loadedValToPublic, objValToPublic, Val.ofInt]

/-- Positive end-to-end adequacy theorem derived directly from `ret42_public_spec_holds`
    via `wp_wand` and `c11_adequacy_C11S`. -/
theorem ret42_adequate :
    let e0 : ExecExpr :=
      .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "ret42")) []
    let φ : Val → Prop := fun v => valToPublic ret42Prog.tagEnv v = .Vloaded (.LVspecified (.OVinteger 42))
    adequate Iris.Stuckness.NotStuck e0 ret42InitState (fun v _ => φ v) := by
  apply c11_adequacy_C11S ret42Prog ret42InitState.cfg ret42InitState rfl
  intro G hp _hcfg
  have hspec := ret42_public_spec_holds (G := G) hp
  unfold ret42_public_spec at hspec
  have hlk : C11.lookupFunByName G.prog "ret42" = some (0, ret42Fun) := by
    rw [hp]; rfl
  have hspec' : (emp : IProp C11S) ⊢
      WP (ExecExpr.resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "ret42")) [])
        @ Stuckness.NotStuck; ⊤ {{ r, ⌜valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 42))⌝ }} := by
    change (emp : IProp C11S) ⊢ (match C11.lookupFunByName G.prog "ret42" with
      | none => iprop(False)
      | some (_, fdef) =>
        match decodeCallArgs G.prog.tagEnv G.prog.globals (fdef.params.map Prod.snd) [] with
        | none => iprop(False)
        | some vargs =>
          iprop(WP (ExecExpr.resume (.expr Activation.empty (.callFn none (vargs.map C11.Term.val)))
                  (.ofPtr (.funPtr "ret42")) [])
                @ Stuckness.NotStuck; ⊤ {{ r, ⌜valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 42))⌝ }})) at hspec
    simpa [hlk, ret42Fun, decodeCallArgs] using hspec
  rw [hp] at hspec'
  exact (Iris.BI.Affine.affine (P := C11.IrisLogic.globalsOwn (GF := C11S) ret42Prog)).trans hspec'

/-- Lowering check confirming `strictAliasBadTU` lowers to a well-formed program. -/
theorem negative_strict_alias_lowers_wf :
    ∃ P, lower strictAliasBadTU = .ok P ∧ ProgramWF P := by
  cases h : lower strictAliasBadTU with
  | error _ =>
    have := lower_strictAliasBad_ok
    rw [h] at this
    cases this
  | ok P => exact ⟨P, rfl, lower_ok_wf h⟩

/-- End-to-end refutation of `strictAliasBadTU`: starting from `lower strictAliasBadTU = .ok P`,
    `initState P cfg = .ok σ₀`, and calling `strict_alias_bad()`, the small-step machine
    reaches `.fault .effectiveType`, refuting Iris `adequate`. -/
theorem negative_strict_alias_not_adequate :
    ∀ (P : Program) (cfg : Config) (σ0 : State),
      lower strictAliasBadTU = .ok P →
      cfg.strictAliasing = true →
      initState P cfg = .ok σ0 →
      let e0 : ExecExpr :=
        .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "strict_alias_bad")) []
      ∀ (φ : Val → State → Prop), ¬ adequate Iris.Stuckness.NotStuck e0 σ0 φ := by
  intro P cfg σ0 hlow hstrict hinit e0 φ had
  have hP : P = (match lower strictAliasBadTU with | .ok p => p | .error _ => {}) := by
    rw [hlow]
  let P0 : Program := {
    tagEnv := []
    globals := []
    funs := [{
      name := "strict_alias_bad"
      retTy := .int tInt
      params := []
      entry := 2
      scopes := [{ id := 1, decls := [(10, .int tLong)], constDecls := [] }]
      blocks := [
        { scopes := [], instr := .ret none },
        { scopes := [1], instr := .ret (some (.load (.int tInt) (.convPtr (.int tInt) (.localAddr 10)))) },
        { scopes := [1], instr := .init 10 (.val (.ofInt tLong 42)) 1 }
      ]
      constParams := []
    }]
  }
  have hlow0 : lower strictAliasBadTU = .ok P0 := rfl
  rw [hlow0] at hlow
  injection hlow with hPeq
  subst hPeq
  have hinit0 : initState P0 cfg = .ok { prog := P0, cfg := cfg, mem := MemState.empty } := rfl
  rw [hinit0] at hinit
  injection hinit with hσeq
  subst hσeq
  let σ0' : State := { prog := P0, cfg := cfg, mem := MemState.empty }
  let am1 : AllocMeta := ⟨.automatic, .declared (.int tLong), 8, 8, false⟩
  let m1 : MemState := {
    heap := C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 8 .unspec)
    info := ({} : AllocMapF AllocMeta).insert (.stack 1) am1
    life := ({} : AllocMapF Life).insert (.stack 1) .live
    effective := ({} : AllocMapF EffTypeState).insert (.stack 1) (.declared (.int tLong))
    nextStack := 2, nextHeap := 1 }
  let σ1 : State := { prog := P0, cfg := cfg, mem := m1 }
  let bs42 := encodeInt tLong 42
  let m2 : MemState := { m1 with
    heap := C11.writeBytesToHeap m1.heap (.stack 1) 0 bs42
    effective := m1.effective.insert (.stack 1) (.declared (.int tLong)) }
  let σ2 : State := { prog := P0, cfg := cfg, mem := m2 }
  let a0 : Activation := { fn := some 0, scopes := [], params := [] }
  let a1 : Activation := { fn := some 0, scopes := [⟨1, [(10, .stack 1)]⟩], params := [] }
  let kCall := C11.Frame.call Activation.empty
  let pL : PtrVal := .obj (.stack 1) (.single (.int tLong) []) 0
  let pI : PtrVal := pL
  have hSzL : C11.sizeof [] (.int tLong) = 8 := by decide
  have hAlL : C11.alignof [] (.int tLong) = 8 := by decide
  have hSzI : C11.sizeof [] (.int tInt) = 4 := by decide
  have hAlI : C11.alignof [] (.int tInt) = 4 := by decide
  have hResL : C11.resolveDomain [] (.single (.int tLong) []) = some ⟨0, .int tLong, 8, 1⟩ := by decide
  have hResI : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
  have hncL : C11.isCharacterType (.int tLong) = false := by decide
  have hncI : C11.isCharacterType (.int tInt) = false := by decide
  have hEffL : C11.resolveEffSubobj [] (.int tLong) [] 0 (.int tLong) = true := by decide
  have hEffBad : C11.resolveEffSubobj [] (.int tLong) [] 0 (.int tInt) = false := by decide
  have hreq1 : C11.requireLive m1 (.stack 1) = .ok am1 := by
    simp [C11.requireLive, m1, ext_get?_insert_self]
  have hreq2 : C11.requireLive m2 (.stack 1) = .ok am1 := hreq1
  have hcs1 : C11.createStack [] MemState.empty (.int tLong) false = .ok (.stack 1, pL, m1) := by
    simp [C11.createStack, C11.initialDeclaredPtr, MemState.empty, hSzL, hAlL, pL, m1, am1]
  have hEnc42 : C11.encodeObj [] (.int tLong) (.specified (.int tLong 42)) = some bs42 := by
    simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux, bs42,
      show C11.inRange tLong 42 = true by decide]
  have hLen42 : bs42.length = 8 := encodeInt_length tLong 42
  have hCW : C11.checkEffectiveWrite [] true m1 (.stack 1) am1 [] 0 (.int tLong) =
      .ok (.declared (.int tLong)) := by
    simp [C11.checkEffectiveWrite, m1, ext_get?_insert_self, hncL, hEffL]
  have hst42 : C11.storeObj [] true m1 pL (.int tLong) (.specified (.int tLong 42)) true = .ok m2 := by
    simp only [C11.storeObj, hreq1, hResL, C11.accessPathOf, hSzL, hAlL, hEnc42, hLen42, pL,
      bind, Except.bind]
    simp [am1, hCW, m2]
  have hcvBad : C11.convPtr [] m2 (.int tInt) pL = .ok pI := by
    have hCompat : C11.typesCompatible (.int tLong) (.int tInt) = false := by decide
    have hNe : tLong ≠ tInt := by decide
    have hRPL : C11.resolvePath [] (.int tLong) [] = some (0, .int tLong) := by decide
    simp only [C11.convPtr, hreq2, hResL, hRPL, hSzI, hAlI, hncI, hCompat, pL, pI, bind, Except.bind]
    simp [am1, hNe]
  have hCRBad : C11.checkEffectiveRead [] true m2 (.stack 1) [] 0 (.int tInt) =
      .error .effectiveType := by
    simp [C11.checkEffectiveRead, m2, m1, ext_get?_insert_self, hncI, hEffBad]
  have hldBad : C11.loadObj [] true m2 pI (.int tInt) = .error .effectiveType := by
    simp only [C11.loadObj, hreq2, hResL, C11.accessPathOf, hSzI, hAlI, pI, pL, bind, Except.bind]
    simp [am1, hCRBad]
  let e1 := ExecExpr.bindParams 0 [] [] 2 [kCall] []
  let e2 := ExecExpr.transfer a0 (.block 2) [kCall]
  let e3 := ExecExpr.enterScope a0 1 [(10, .int tLong)] [] (.block 2) [kCall] []
  let e4 := ExecExpr.enterScope a0 1 [] [(10, .stack 1)] (.block 2) [kCall] []
  let e5 := ExecExpr.transfer a1 (.block 2) [kCall]
  let e6 := ExecExpr.stmt a1 2 [kCall]
  let e7 := ExecExpr.expr a1 (.val (.ofInt tLong 42)) [.stmt a1 (.initDecl 10 1), kCall]
  let e8 := ExecExpr.resume (.stmt a1 (.initDecl 10 1)) (.ofInt tLong 42) [kCall]
  let e8t := ExecExpr.transfer a1 (.block 1) [kCall]
  let e9 := ExecExpr.stmt a1 1 [kCall]
  let e10 := ExecExpr.expr a1 (.load (.int tInt) (.convPtr (.int tInt) (.localAddr 10))) [.stmt a1 .ret, kCall]
  let e11 := ExecExpr.expr a1 (.convPtr (.int tInt) (.localAddr 10)) [.expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e12 := ExecExpr.expr a1 (.localAddr 10) [.expr a1 (.convPtr (.int tInt)), .expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e13 := ExecExpr.resume (.expr a1 (.convPtr (.int tInt))) (.ofPtr pL) [.expr a1 (.load (.int tInt)), .stmt a1 .ret, kCall]
  let e14 := ExecExpr.resume (.expr a1 (.load (.int tInt))) (.ofPtr pI) [.stmt a1 .ret, kCall]
  have s1 : (e1, σ0') ∈ stepList e0 σ0' := by
    simp [e0, e1, kCall, σ0', P0, stepList, stepsTagged, C11.stepResumeExpr, C11.lookupFunByName,
      C11.lookupFunByName.go, C11.Effect.empty]
    exact ⟨_, List.mem_singleton_self _⟩
  have s2 : (e2, σ0') ∈ stepList e1 σ0' := by
    simp [e1, e2, a0, stepList, stepsTagged, C11.Effect.empty]
  have s3 : (e3, σ0') ∈ stepList e2 σ0' := by
    simp [e2, e3, a0, σ0', P0, stepList, stepsTagged, C11.Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.lookupScopeDef, C11.Effect.empty]
  have s4 : (e4, σ1) ∈ stepList e3 σ0' := by
    simp [e3, e4, a0, σ0', σ1, P0, stepList, stepsTagged, hcs1, C11.Effect.empty]
  have s5 : (e5, σ1) ∈ stepList e4 σ1 := by
    simp [e4, e5, a0, a1, stepList, stepsTagged, C11.Effect.empty]
  have s6 : (e6, σ1) ∈ stepList e5 σ1 := by
    simp [e5, e6, a1, σ1, P0, stepList, stepsTagged, C11.Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.Effect.empty]
  have s7 : (e7, σ1) ∈ stepList e6 σ1 := by
    simp [e6, e7, a1, σ1, P0, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s8 : (e8, σ1) ∈ stepList e7 σ1 := by
    simp [e7, e8, stepList, stepsTagged, finish, C11.Effect.empty]
  have s9 : (e8t, σ2) ∈ stepList e8 σ1 := by
    have hst42' : C11.storeObj [] cfg.strictAliasing m1 pL (.int tLong) (.specified (.int tLong 42)) true = .ok m2 := by
      rw [hstrict]; exact hst42
    simp only [e8, e8t, stepList, stepsTagged, C11.stepResumeStmt, σ1, σ2]
    change (ExecExpr.transfer a1 (.block 1) [kCall], σ2) ∈
      List.map Prod.snd ((match C11.lookupDeclType P0.funs[0] 10 with
        | some ty =>
          let p := C11.initialDeclaredPtr (.stack 1) ty
          let eff := C11.accessWriteEffect P0.tagEnv p ty
          match C11.storeObj P0.tagEnv cfg.strictAliasing m1 p ty (.specified (.int tLong 42)) true with
          | .ok mem' => [(eff, .transfer a1 (.block 1) [kCall], { σ1 with mem := mem' })]
          | .error f => [(eff, .fault f, σ1)]
        | none => [(.empty, .fault .malformedCore, σ1)]) : List (C11.Effect × ExecExpr × State))
    rw [show C11.lookupDeclType P0.funs[0] 10 = some (.int tLong) from rfl]
    dsimp only
    rw [show C11.initialDeclaredPtr (.stack 1) (.int tLong) = pL from rfl, hst42']
    exact List.mem_map_of_mem (List.mem_singleton_self _)
  have s9t : (e9, σ2) ∈ stepList e8t σ2 := by
    simp [e8t, e9, a1, σ2, P0, stepList, stepsTagged, C11.Activation.scopePath, C11.commonPrefixLen,
      C11.lookupFunById, C11.Effect.empty]
  have s10 : (e10, σ2) ∈ stepList e9 σ2 := by
    simp [e9, e10, a1, σ2, P0, stepList, stepsTagged, C11.lookupFunById, C11.Effect.empty]
  have s11 : (e11, σ2) ∈ stepList e10 σ2 := by
    simp [e10, e11, stepList, stepsTagged, C11.Effect.empty]
  have s12 : (e12, σ2) ∈ stepList e11 σ2 := by
    simp [e11, e12, stepList, stepsTagged, C11.Effect.empty]
  have s13 : (e13, σ2) ∈ stepList e12 σ2 := by
    simp [e12, e13, a1, σ2, P0, stepList, stepsTagged, C11.lookupFunById, C11.lookupSlot,
      C11.lookupDeclType, C11.initialDeclaredPtr, pL, finish, C11.Effect.empty]
    exact ⟨_, List.mem_singleton_self _⟩
  have s14 : (e14, σ2) ∈ stepList e13 σ2 := by
    simp [e13, e14, σ2, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hcvBad, finish, C11.Effect.empty]
    exact ⟨_, List.mem_singleton_self _⟩
  have s15 : (.fault .effectiveType, σ2) ∈ stepList e14 σ2 := by
    simp [e14, σ2, P0, stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
      hstrict, hldBad, C11.Effect.empty]
  have prim_of : ∀ {e e' : ExecExpr} {σ σ' : State},
      (e', σ') ∈ stepList e σ →
      Iris.ProgramLogic.Language.Step ([e], σ) ([] : List Unit) ([e'], σ') := by
    intro e e' σ σ' h
    have hp : Iris.ProgramLogic.PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) := h
    simpa using Iris.ProgramLogic.Language.Step.of_primStep hp (t₁ := []) (t₂ := [])
  have hprim : Iris.ProgramLogic.Language.NSteps 16 ([e0], σ0') ([] : List Unit)
      ([ExecExpr.fault .effectiveType], σ2) :=
    .cons (prim_of s1) <| .cons (prim_of s2) <|
    .cons (prim_of s3) <| .cons (prim_of s4) <|
    .cons (prim_of s5) <| .cons (prim_of s6) <|
    .cons (prim_of s7) <| .cons (prim_of s8) <|
    .cons (prim_of s9) <| .cons (prim_of s9t) <| .cons (prim_of s10) <|
    .cons (prim_of s11) <| .cons (prim_of s12) <|
    .cons (prim_of s13) <| .cons (prim_of s14) <|
    .cons (prim_of s15) <| .refl _
  have hns : Iris.ProgramLogic.PrimStep.NotStuck (ExecExpr.fault .effectiveType, σ2) :=
    had.adequate_not_stuck [ExecExpr.fault .effectiveType] σ2 (ExecExpr.fault .effectiveType) rfl
      ((Iris.ProgramLogic.Language.erasedStep_nSteps _ _).2 ⟨16, [], hprim⟩) (by simp)
  have hstuck : Iris.ProgramLogic.PrimStep.Stuck (ExecExpr.fault .effectiveType, σ2) :=
    C11.fault_stuck .effectiveType σ2
  rcases hns with hv | hred
  · rw [hstuck.1] at hv; cases hv
  · obtain ⟨obs, e', σ', eₜ, hp⟩ := hred
    exact hstuck.2 obs e' σ' eₜ hp

/-- Verify byte-offset pointer arithmetic: for `struct Pair { int a; int b; }; Pair arr[2];`,
    `&arr[1].b` yields physical byte offset `12` (`1 * 8 + 4`). -/
theorem publicMemberShift_array_pair_b :
    let te : C11.TagEnv := [("Pair", computeStructLayout [] [("a", .int tInt), ("b", .int tInt)])]
    let arrTy : CType := .array (.struct "Pair") (some 2)
    let pArr1 : PtrVal := .obj (.stack 1) (.array arrTy []) 1
    publicMemberShift te (.OVpointer (ptrToPublic te pArr1)) "Pair" "b" =
      .OVpointer (.PVloc (.Prov_some (.AllocId_dynamic 2) 12
        (encodeDomain (.single arrTy [.index 1, .field 1])))) := by
  dsimp only
  let arrTy : CType := .array (.struct "Pair") (some 2)
  have hte : [("Pair", computeStructLayout [] [("a", .int tInt), ("b", .int tInt)])] =
      [("Pair", C11.TagDef.structDef
        [⟨"a", .int tInt, 0, false⟩, ⟨"b", .int tInt, 4, false⟩] none 8 4)] := by
    decide
  rw [hte]
  have hd : decodeDomain? (encodeDomain (.array arrTy [])) = some (.array arrTy []) :=
    decode_encode_domain _ (by decide)
  have hres : C11.resolveDomain
      [("Pair", C11.TagDef.structDef
        [⟨"a", .int tInt, 0, false⟩, ⟨"b", .int tInt, 4, false⟩] none 8 4)]
      (.array arrTy []) = some ⟨0, .struct "Pair", 8, 2⟩ := by decide
  have hlk : C11.lookupTag
      [("Pair", C11.TagDef.structDef
        [⟨"a", .int tInt, 0, false⟩, ⟨"b", .int tInt, 4, false⟩] none 8 4)]
      "Pair" = some (C11.TagDef.structDef
        [⟨"a", .int tInt, 0, false⟩, ⟨"b", .int tInt, 4, false⟩] none 8 4) := by decide
  simp only [publicMemberShift, ptrToPublic, allocIdToPublic, hres, hd, hlk, C11.findFieldOrd,
    Int.ofNat_eq_natCast]
  rfl

/-- Scene-graph memory-safety contract stated strictly through `C2lean.Public.Vocab (IProp C11S)`. -/
def scene_mem_safety_public_spec {hlc : HasLC} [G : C11GS hlc C11S] : Prop :=
  let S := mkVocab (G := G)
  (emp : IProp C11S) ⊢ S.wp_ccall "main" [] (fun v =>
    iprop(⌜v = .Vloaded (.LVspecified (.OVinteger 0)) ∨
           v = .Vloaded (.LVspecified (.OVinteger 1)) ∨
           v = .Vloaded (.LVspecified (.OVinteger 2))⌝))

/-- Positive Iris proof bridging `Examples.SceneMemSafety.scene_mem_safety_main_wp` to
    Aristotle's public `Vocab.wp_ccall` interface. -/
theorem scene_mem_safety_public_spec_holds {hlc : HasLC} [G : C11GS hlc C11S]
    (hp : G.prog = Examples.SceneMemSafety.sceneMemSafetyProg) :
    scene_mem_safety_public_spec (G := G) := by
  unfold scene_mem_safety_public_spec
  change (emp : IProp C11S) ⊢ (match C11.lookupFunByName G.prog "main" with
    | none => iprop(False)
    | some (_, fdef) =>
      match decodeCallArgs G.prog.tagEnv G.prog.globals (fdef.params.map Prod.snd) [] with
      | none => iprop(False)
      | some vargs =>
        iprop(WP (ExecExpr.resume (.expr Activation.empty (.callFn none (vargs.map C11.Term.val)))
                (.ofPtr (.funPtr "main")) [])
              @ Stuckness.NotStuck; ⊤ {{ r,
                ⌜valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 0)) ∨
                 valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 1)) ∨
                 valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 2))⌝ }}))
  have hlk : C11.lookupFunByName G.prog "main" = some (8, Examples.SceneMemSafety.sceneMainFun) := by
    rw [hp]; rfl
  simp only [hlk, Examples.SceneMemSafety.sceneMainFun, List.map_nil, decodeCallArgs]
  have hmain := Examples.SceneMemSafety.scene_mem_safety_main_wp (G := G) hp
  unfold Examples.Basic.callMain at hmain
  iintro Hemp
  iapply Iris.wp_wand $$ [Hemp] []
  · iapply hmain $$ Hemp
  · iintro %r %hr
    ipureintro
    rcases hr with rfl | rfl | rfl <;>
      simp [valToPublic, loadedValToPublic, objValToPublic, Val.ofInt]

#print axioms C11Aristotle.publicFrac_zero_none
#print axioms C11Aristotle.decode_encode_allocId
#print axioms C11Aristotle.decode_encode_ctype
#print axioms C11Aristotle.decode_encode_pointer_obj
#print axioms C11Aristotle.decode_encode_loaded_int
#print axioms C11Aristotle.array_shift_commutes
#print axioms C11Aristotle.public_points_to_zero_false
#print axioms C11Aristotle.public_points_to_split_merge
#print axioms C11Aristotle.Examples.lower_ret42_eq
#print axioms C11Aristotle.Examples.ret42Prog_wf
#print axioms C11Aristotle.Examples.ret42_public_spec_holds
#print axioms C11Aristotle.Examples.ret42_adequate
#print axioms C11Aristotle.Examples.negative_strict_alias_lowers_wf
#print axioms C11Aristotle.Examples.negative_strict_alias_not_adequate
#print axioms C11Aristotle.Examples.publicMemberShift_array_pair_b
#print axioms C11Aristotle.Examples.scene_mem_safety_public_spec_holds

end C11Aristotle.Examples
