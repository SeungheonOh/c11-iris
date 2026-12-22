module

public import C11Aristotle.Vocab
public import C11.Iris.Adequacy
public import C11.Iris.Tactics
public import C11.Frontend.Macros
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
   - Lowers `strictAliasBadProg_tu` (`long x = 42; return *(int *)&x;`) via `C11.Frontend.lower`,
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
open C11.Frontend (lower lower_ok_wf ProgramWF)
open C11.Frontend.Macros (wp_enter_fn0 wp_ret_const_val_scope)
open C11Aristotle (mkVocab publicMemberShift ptrToPublic valToPublic)

-- Compiled C programs via real Clang ISO C11 frontend (`#c11_c`).
#c11_c ret42Prog "int ret42(void) { return 42; }"
#c11_c strictAliasBadProg "int strict_alias_bad(void) { long x = 42; return *(int *)&x; }"

abbrev ret42Fun : FunDef := ret42Prog_fn_ret42

theorem lower_ret42_eq : lower ret42Prog_tu = .ok ret42Prog := ret42Prog_lower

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
  simp only [hlk, ret42Fun, ret42Prog_fn_ret42, List.map_nil, decodeCallArgs]
  change (emp : IProp C11S) ⊢ iprop(WP (C11.Frontend.Macros.callFn0 "ret42") @ Stuckness.NotStuck; ⊤ {{ r, ⌜valToPublic G.prog.tagEnv r = .Vloaded (.LVspecified (.OVinteger 42))⌝ }})
  iintro _
  iapply wp_enter_fn0 "ret42" 0 ret42Fun hlk rfl
  iintro !> !>
  c11_pures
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
    simpa [hlk, ret42Fun, ret42Prog_fn_ret42, decodeCallArgs] using hspec
  rw [hp] at hspec'
  exact (Iris.BI.Affine.affine (P := C11.IrisLogic.globalsOwn (GF := C11S) ret42Prog)).trans hspec'

/-- Lowering check confirming `strictAliasBadProg_tu` lowers to a well-formed program. -/
theorem negative_strict_alias_lowers_wf :
    ∃ P, lower strictAliasBadProg_tu = .ok P ∧ ProgramWF P :=
  ⟨strictAliasBadProg, strictAliasBadProg_lower, strictAliasBadProg_wf⟩

/-- End-to-end refutation of `strictAliasBadProg_tu`: starting from
    `lower strictAliasBadProg_tu = .ok P`, `initState P cfg = .ok σ₀`, and calling
    `strict_alias_bad()`, the small-step machine reaches `.fault .effectiveType`,
    refuting Iris `adequate`. -/
theorem negative_strict_alias_not_adequate :
    ∀ (P : Program) (cfg : Config) (σ0 : State),
      lower strictAliasBadProg_tu = .ok P →
      cfg.strictAliasing = true →
      initState P cfg = .ok σ0 →
      let e0 : ExecExpr :=
        .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "strict_alias_bad")) []
      ∀ (φ : Val → State → Prop), ¬ adequate Iris.Stuckness.NotStuck e0 σ0 φ := by
  intro P cfg σ0 hlow hstrict hinit e0 φ
  rw [strictAliasBadProg_lower] at hlow
  injection hlow with hPeq
  subst hPeq
  dsimp only [e0]
  c11_fault_trace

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
  simp only [hlk, Examples.SceneMemSafety.sceneMainFun, Examples.SceneMemSafety.sceneMemSafetyProg_fn_main,
    List.map_nil, decodeCallArgs]
  have hmain := Examples.SceneMemSafety.scene_mem_safety_main_wp (G := G) hp
  unfold Examples.Common.callMain at hmain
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
