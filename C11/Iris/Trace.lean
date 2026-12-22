module

public import C11.Iris.Rules
public import C11.Iris.SimpAttr
public import C11.Frontend.Macros

@[expose] public section

/-!
# Checked Finite-Trace & Memory-Replay Support for `c11_fault_trace`

Provides:
- `traceToFault` / `findFaultTrace` / `traceToFault_nsteps` / `not_adequate_of_trace`
- `prim_of_mem_tac` / `not_adequate_of_nsteps_fault_tac` / `nsteps_append`
- Generalized `readBytesFromHeap_writeBytesToHeap_disjoint`
- `@[c11_trace_simp]` rules for `ExtTreeMap`, `flattenTupleN`, `writeBytesToHeap`,
  `readBytesFromHeap`, and core operational-semantics stepping.
-/

namespace C11.IrisLogic

open Iris.ProgramLogic
open C11 (CType IntType Qualifiers Signedness IntRank tInt tUInt tLong tULong tChar tSChar tUChar tBool
  Program FunDef Block ScopeDef ScopeId DeclId AllocId AllocMeta EffTypeState MemByte
  TagEnv PtrVal ObjVal LoadedVal Val MemState MemWF Config State
  Activation LiveScope Target StmtCont EItem Frame ExecExpr Term FaultReason
  Bound Footprint Effect finish plug
  stepList stepsTagged launchCall sigMatches stepResumeExpr stepResumeStmt
  lookupFunByName lookupFunById lookupScopeDef lookupDeclType lookupSlot lookupSlotInScopes lookupGlobal
  initialDeclaredPtr commonPrefixLen hasActiveCall
  evalTermUnOp evalTermBinOp convInt convPtr valAsPtr? valAsInt? valAsLoaded? valAsTruthy
  createStack allocDeclared requireLive storeObj loadObj
  checkEffectiveWrite checkEffectiveRead resolveEffSubobj effCompatible
  resolveDomain resolvePath accessPathOf isCharacterType isNonCharScalar typesCompatible ptrPhysOffset
  sizeof sizeofInt alignof alignofInt
  encodeObj encodeObjAux decodeObj decodeObjAux typeDepth typeDepthAux
  encodeInt decodeInt encodeNatLE decodeNatLE encodePtr decodePtr inRange intMin intMax
  writeBytesToHeap readBytesFromHeap accessReadEffect accessWriteEffect allocEffect killEffect
  byteRangeKeys effRangeKeys pathIsConst
  ext_get?_insert ext_get?_erase get?_writeBytesToHeap get?_tombstoneBytesInHeap)

/-- Lift a concrete `stepList` transition into an Iris `Language.Step`. -/
theorem prim_of_mem_tac {e e' : ExecExpr} {σ σ' : State}
    (h : (e', σ') ∈ stepList e σ) :
    Language.Step ([e], σ) ([] : List Unit) ([e'], σ') := by
  have hp : PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) := h
  simpa using Language.Step.of_primStep hp (t₁ := []) (t₂ := [])

/-- Refute `adequate NotStuck` from an `NSteps` trace reaching `.fault r`. -/
theorem not_adequate_of_nsteps_fault_tac {e0 : ExecExpr} {σ0 σf : State}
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

/-- Compose two `Language.NSteps` execution segments. -/
theorem nsteps_append {m n : Nat} {ρ0 ρ1 ρ2 : List ExecExpr × State}
    {obs1 obs2 : List Unit}
    (h1 : Language.NSteps m ρ0 obs1 ρ1)
    (h2 : Language.NSteps n ρ1 obs2 ρ2) :
    Language.NSteps (m + n) ρ0 (obs1 ++ obs2) ρ2 := by
  induction h1 with
  | refl ρ => simpa using h2
  | cons hs _ ih =>
    simpa [Nat.succ_add, List.append_assoc] using Language.NSteps.cons hs (ih h2)

/-- Disjointness lemma for reading bytes past a `writeBytesToHeap` call (avoids
    unfolding 48-byte `ExtTreeMap` insertions during trace replay). -/
@[c11_trace_simp] theorem readBytesFromHeap_writeBytesToHeap_disjoint
    {h : C11.ByteHeapF (Option MemByte)} {aid1 aid2 : AllocId} {off1 off2 n : Nat}
    {bs : List MemByte}
    (hdisj : aid1 ≠ aid2 ∨ off1 + n ≤ off2 ∨ off2 + bs.length ≤ off1) :
    readBytesFromHeap (writeBytesToHeap h aid2 off2 bs) aid1 off1 n =
      readBytesFromHeap h aid1 off1 n := by
  induction n generalizing off1 with
  | zero => rfl
  | succ n ih =>
    have hcell : (writeBytesToHeap h aid2 off2 bs).get? ⟨aid1, off1⟩ = h.get? ⟨aid1, off1⟩ := by
      rw [get?_writeBytesToHeap]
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
    simp only [readBytesFromHeap, hcell, ih hdisj']

/-- Follow a list of nondeterministic branch indices to an optional fault reason. -/
def traceToFault (e : ExecExpr) (σ : State) : List Nat → Option FaultReason
  | [] => match e with | .fault r => some r | _ => none
  | idx :: rest =>
    match (stepList e σ)[idx]? with
    | some (e', σ') => traceToFault e' σ' rest
    | none => none

/-- Bounded DFS returning the first fault path found (executable helper for `#eval`). -/
def findFaultTrace (fuel : Nat) (e : ExecExpr) (σ : State) : Option (List Nat × FaultReason) :=
  match e with
  | .fault r => some ([], r)
  | _ =>
    match fuel with
    | 0 => none
    | fuel' + 1 =>
      let rec tryList (idx : Nat) : List (ExecExpr × State) → Option (List Nat × FaultReason)
        | [] => none
        | (e', σ') :: rest =>
          match findFaultTrace fuel' e' σ' with
          | some (path, r) => some (idx :: path, r)
          | none => tryList (idx + 1) rest
      tryList 0 (stepList e σ)

/-- A valid `traceToFault` path induces an `NSteps` execution ending in `.fault r`. -/
theorem traceToFault_nsteps {e : ExecExpr} {σ : State} {path : List Nat} {r : FaultReason}
    (h : traceToFault e σ path = some r) :
    ∃ σf, Language.NSteps path.length ([e], σ) ([] : List Unit) ([ExecExpr.fault r], σf) := by
  induction path generalizing e σ with
  | nil =>
    cases e <;> simp [traceToFault] at h
    subst h
    exact ⟨σ, .refl _⟩
  | cons idx rest ih =>
    simp only [traceToFault] at h
    cases hg : (stepList e σ)[idx]? with
    | none => rw [hg] at h; cases h
    | some p =>
      rw [hg] at h
      obtain ⟨e', σ'⟩ := p
      obtain ⟨σf, hs⟩ := ih h
      refine ⟨σf, ?_⟩
      simpa using Language.NSteps.cons (prim_of_mem_tac (List.mem_of_getElem? hg)) hs

/-- Soundness wrapper: `traceToFault e0 σ0 path = some r` refutes `adequate NotStuck`. -/
theorem not_adequate_of_trace {e0 : ExecExpr} {σ0 : State} {path : List Nat}
    {r : FaultReason} {φ : Val → State → Prop}
    (h : traceToFault e0 σ0 path = some r) :
    ¬ adequate Iris.Stuckness.NotStuck e0 σ0 φ := by
  obtain ⟨σf, hs⟩ := traceToFault_nsteps h
  exact not_adequate_of_nsteps_fault_tac hs

theorem mem_of_stepList_eq_getElem? {e e' : ExecExpr} {σ σ' : State}
    {xs : List (ExecExpr × State)} {idx : Nat}
    (heq : stepList e σ = xs) (hget : xs[idx]? = some (e', σ')) :
    (e', σ') ∈ stepList e σ := by
  rw [heq]; exact List.mem_of_getElem? hget

theorem traceToFault_step_eq {e e' : ExecExpr} {σ σ' : State}
    {idx : Nat} {rest : List Nat} {r : FaultReason}
    (h : (stepList e σ)[idx]? = some (e', σ'))
    (hrest : traceToFault e' σ' rest = some r) :
    traceToFault e σ (idx :: rest) = some r := by
  simp [traceToFault, h, hrest]

@[c11_trace_simp] theorem get?_empty_ext {K V : Type _} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] (k : K) :
    (∅ : Std.ExtTreeMap K V compare).get? k = none := by
  rw [Std.ExtTreeMap.get?_eq_getElem?]
  exact Std.ExtTreeMap.getElem?_empty

@[c11_trace_simp] theorem getElem?_empty_ext {K V : Type _} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] (k : K) :
    (∅ : Std.ExtTreeMap K V compare)[k]? = none :=
  Std.ExtTreeMap.getElem?_empty

@[c11_trace_simp] theorem getElem?_insert_ext {K V : Type _} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] [DecidableEq K] (m : Std.ExtTreeMap K V compare) (k1 k2 : K) (v : V) :
    (m.insert k1 v)[k2]? = if k1 = k2 then some v else m[k2]? := by
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  exact ext_get?_insert m k1 k2 v

@[c11_trace_simp] theorem getElem?_erase_ext {K V : Type _} [Ord K] [Std.TransOrd K]
    [Std.LawfulEqOrd K] [DecidableEq K] (m : Std.ExtTreeMap K V compare) (k1 k2 : K) :
    (m.erase k1)[k2]? = if k1 = k2 then none else m[k2]? := by
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  exact ext_get?_erase m k1 k2

@[c11_trace_simp] theorem getElem?_writeBytesToHeap (h : C11.ByteHeapF (Option MemByte))
    (aid : AllocId) (start : Nat) (bs : List MemByte) (loc : C11.ByteLoc) :
    (writeBytesToHeap h aid start bs)[loc]? =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + bs.length then
        some (some (bs[loc.off - start]!))
      else h[loc]? := by
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  exact get?_writeBytesToHeap h aid start bs loc

@[c11_trace_simp] theorem getElem?_tombstoneBytesInHeap (h : C11.ByteHeapF (Option MemByte))
    (aid : AllocId) (start sz : Nat) (loc : C11.ByteLoc) :
    (C11.tombstoneBytesInHeap h aid start sz)[loc]? =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + sz then
        some none
      else h[loc]? := by
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  exact get?_tombstoneBytesInHeap h aid start sz loc

@[c11_trace_simp] theorem except_bind_ok {ε α β : Type _} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

@[c11_trace_simp] theorem except_bind_error {ε α β : Type _} (e : ε) (f : α → Except ε β) :
    (Except.error e >>= f) = Except.error e := rfl

@[c11_trace_simp] theorem except_pure {ε α : Type _} (x : α) :
    (Pure.pure x : Except ε α) = Except.ok x := rfl

@[c11_trace_simp] theorem list_range_8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl
@[c11_trace_simp] theorem list_range_4 : List.range 4 = [0, 1, 2, 3] := rfl

@[c11_trace_simp] theorem flattenTupleN_0 : C11.flattenTupleN 0 .unit = some [] := rfl
@[c11_trace_simp] theorem flattenTupleN_1 (v : Val) : C11.flattenTupleN 1 v = some [v] := rfl
@[c11_trace_simp] theorem flattenTupleN_2 (v1 v2 : Val) :
    C11.flattenTupleN 2 (.tuple [v1, v2]) = some [v1, v2] := rfl
@[c11_trace_simp] theorem flattenTupleN_succ_succ (n : Nat) (v : Val) (rest : Val) :
    C11.flattenTupleN (n + 2) (.tuple [v, rest]) =
      (C11.flattenTupleN (n + 1) rest).map (v :: ·) := rfl

attribute [c11_trace_simp]
  Std.ExtTreeMap.getElem?_empty Std.ExtTreeMap.getElem?_insert Std.ExtTreeMap.getElem?_erase
  Std.ExtTreeMap.getElem_insert Std.ExtTreeMap.getElem_erase
  ext_get?_insert ext_get?_erase get?_writeBytesToHeap get?_tombstoneBytesInHeap
  C11.readBytesFromHeap_writeBytesToHeap
  stepList stepsTagged launchCall sigMatches stepResumeExpr stepResumeStmt
  finish ExecExpr.unseqInit
  Activation.empty Activation.scopePath commonPrefixLen
  lookupSlot lookupSlotInScopes lookupDeclType lookupScopeDef lookupGlobal
  lookupFunByName.go
  MemState.empty createStack allocDeclared initialDeclaredPtr
  requireLive storeObj loadObj convPtr convInt
  checkEffectiveWrite checkEffectiveRead resolveEffSubobj effCompatible
  resolveDomain resolvePath resolvePath.go accessPathOf pathIsConst pathIsConst.go
  sizeof sizeofInt alignof alignofInt isCharacterType isNonCharScalar typesCompatible ptrPhysOffset
  encodeObj encodeObjAux decodeObj decodeObjAux typeDepth typeDepthAux
  encodeInt decodeInt encodeNatLE decodeNatLE encodePtr decodePtr decodePtrTyped extractBytes
  inRange intMin intMax evalBinOp evalUnOp
  valAsPtr? valAsInt? valAsLoaded? valAsTruthy Val.ofInt Val.ofPtr
  writeBytesToHeap readBytesFromHeap
  accessReadEffect accessWriteEffect allocEffect killEffect
  byteRangeKeys effRangeKeys
  Effect.empty Effect.union Footprint.empty Footprint.union Footprint.conflicts
  hasActiveCall
  tInt tUInt tLong tULong tChar tSChar tUChar tBool qNone
  C11.intWidthBits C11.wrapSigned C11.wrapUnsigned
  C11.flattenTupleN
  C11.Frontend.Macros.callFn0 C11.Frontend.Macros.callFn C11.Frontend.Macros.packArgsTuple

end C11.IrisLogic
