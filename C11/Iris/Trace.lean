module

public import C11.Iris.Rules
public import C11.Iris.Adequacy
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
  encodeArrayAux encodeStructFieldsAux decodeArrayAux decodeStructFieldsAux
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

/-- Apply a single global declaration to `MemState` (matches `initState` when allocation succeeds). -/
def installGlobal (te : TagEnv) (m : MemState) (g : C11.GlobalDef) : MemState :=
  { m with
    heap      := writeBytesToHeap m.heap (.global g.name) 0 (globalInitBytes te g)
    info      := m.info.insert (.global g.name) (globalMeta te g)
    life      := m.life.insert (.global g.name) .live
    effective := m.effective.insert (.global g.name) (.declared g.ty) }

private theorem foldlM_allocGlobals_inv (te : TagEnv) (gs : List C11.GlobalDef)
    (m0 m1 : MemState)
    (h : gs.foldlM (fun m g =>
      allocDeclared te m (.global g.name) .static g.ty
        (if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (.byte 0) else g.initBytes)
        g.readOnly) m0 = .ok m1) :
    m1 = gs.foldl (installGlobal te) m0 := by
  induction gs generalizing m0 with
  | nil =>
    simp only [List.foldlM_nil] at h
    injection h with heq
    exact heq.symm
  | cons g rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at h
    cases hstep : allocDeclared te m0 (.global g.name) .static g.ty
        (if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (.byte 0) else g.initBytes)
        g.readOnly with
    | error e => rw [hstep] at h; cases h
    | ok mMid =>
      rw [hstep] at h
      obtain ⟨_, _, _, hmMid⟩ := allocDeclared_ok_inv hstep
      have hmid : mMid = installGlobal te m0 g := by
        simpa [installGlobal, globalInitBytes, globalMeta] using hmMid
      rw [List.foldl_cons, ← hmid]
      exact ih mMid h

/-- Inversion theorem for `initState` covering arbitrary global declarations while keeping
    `P` atomic. -/
theorem initState_inv {P : Program} {cfg : Config} {σ : State}
    (h : C11.initState P cfg = .ok σ) :
    σ = ⟨P, cfg, P.globals.foldl (installGlobal P.tagEnv) MemState.empty⟩ := by
  unfold C11.initState at h
  simp only [bind, Except.bind] at h
  cases hf : P.globals.foldlM (fun m g =>
    allocDeclared P.tagEnv m (.global g.name) .static g.ty
      (if g.initBytes.isEmpty then List.replicate (sizeof P.tagEnv g.ty) (.byte 0) else g.initBytes)
      g.readOnly) MemState.empty with
  | error e => rw [hf] at h; cases h
  | ok m1 =>
    rw [hf] at h
    simp only [pure, Except.pure, Except.ok.injEq] at h
    rw [← h, foldlM_allocGlobals_inv P.tagEnv P.globals MemState.empty m1 hf]

-- =========================================================================
-- Interval-Based Footprint Evaluation
-- =========================================================================

theorem mem_byteRangeKeys {k : C11.EffectKey} {a : AllocId} {i m : Nat} :
    k ∈ byteRangeKeys a i m ↔ ∃ z, k = .byte ⟨a, z⟩ ∧ i ≤ z ∧ z < i + m := by
  simp only [byteRangeKeys, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨i + d, rfl, Nat.le_add_right _ _, by omega⟩
  · rintro ⟨z, rfl, hlo, hhi⟩
    exact ⟨z - i, by omega, by congr 2; omega⟩

theorem mem_effRangeKeys {k : C11.EffectKey} {a : AllocId} {i m : Nat} :
    k ∈ effRangeKeys a i m ↔ ∃ z, k = .effective ⟨a, z⟩ ∧ i ≤ z ∧ z < i + m := by
  simp only [effRangeKeys, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨d, hd, rfl⟩
    exact ⟨i + d, rfl, Nat.le_add_right _ _, by omega⟩
  · rintro ⟨z, rfl, hlo, hhi⟩
    exact ⟨z - i, by omega, by congr 2; omega⟩

@[c11_trace_simp] theorem byteRangeKeys_any_contains (a b : AllocId) (i m j n : Nat) :
    (byteRangeKeys a i m).any ((byteRangeKeys b j n).contains ·) =
      decide (a = b ∧ max i j < min (i + m) (j + n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, mem_byteRangeKeys]
  constructor
  · rintro ⟨k, ⟨x, rfl, hxi, hxm⟩, ⟨y, heq, hyj, hyn⟩⟩
    cases heq
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hlt⟩
    exact ⟨.byte ⟨a, max i j⟩, ⟨max i j, rfl, by omega, by omega⟩,
      ⟨max i j, rfl, by omega, by omega⟩⟩

@[c11_trace_simp] theorem effRangeKeys_any_contains (a b : AllocId) (i m j n : Nat) :
    (effRangeKeys a i m).any ((effRangeKeys b j n).contains ·) =
      decide (a = b ∧ max i j < min (i + m) (j + n)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.contains_eq_mem, decide_eq_true_eq, mem_effRangeKeys]
  constructor
  · rintro ⟨k, ⟨x, rfl, hxi, hxm⟩, ⟨y, heq, hyj, hyn⟩⟩
    cases heq
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, hlt⟩
    exact ⟨.effective ⟨a, max i j⟩, ⟨max i j, rfl, by omega, by omega⟩,
      ⟨max i j, rfl, by omega, by omega⟩⟩

@[c11_trace_simp] theorem byteRangeKeys_any_eff_contains (a b : AllocId) (i m j n : Nat) :
    (byteRangeKeys a i m).any ((effRangeKeys b j n).contains ·) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [List.any_eq_true, List.contains_iff_mem, mem_byteRangeKeys, mem_effRangeKeys] at h
  obtain ⟨_, ⟨_, rfl, _, _⟩, ⟨_, heq, _, _⟩⟩ := h
  cases heq

@[c11_trace_simp] theorem effRangeKeys_any_byte_contains (a b : AllocId) (i m j n : Nat) :
    (effRangeKeys a i m).any ((byteRangeKeys b j n).contains ·) = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  simp only [List.any_eq_true, List.contains_iff_mem, mem_byteRangeKeys, mem_effRangeKeys] at h
  obtain ⟨_, ⟨_, rfl, _, _⟩, ⟨_, heq, _, _⟩⟩ := h
  cases heq

@[c11_trace_simp] theorem conflicts_empty_l (f : Footprint) :
    Footprint.conflicts Footprint.empty f = false := by
  simp [Footprint.conflicts, Footprint.empty]

@[c11_trace_simp] theorem conflicts_empty_r (f : Footprint) :
    Footprint.conflicts f Footprint.empty = false := by
  simp [Footprint.conflicts, Footprint.empty]

@[c11_trace_simp] theorem conflicts_nil_writes {f1 f2 : Footprint}
    (h1 : f1.writes = []) (h2 : f2.writes = []) :
    Footprint.conflicts f1 f2 = false := by
  simp [Footprint.conflicts, h1, h2]

theorem list_any_or {α : Type _} (xs : List α) (p q : α → Bool) :
    xs.any (fun x => p x || q x) = (xs.any p || xs.any q) := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.any_cons, ih, Bool.or_left_comm, Bool.or_assoc]

@[c11_trace_simp] theorem conflicts_union_l (f g h : Footprint) :
    (f.union g).conflicts h = (f.conflicts h || g.conflicts h) := by
  simp only [Footprint.conflicts, Footprint.union, List.any_append, List.contains_append, list_any_or]
  generalize f.writes.any (fun k => h.reads.contains k) = a
  generalize f.writes.any (fun k => h.writes.contains k) = b
  generalize g.writes.any (fun k => h.reads.contains k) = c
  generalize g.writes.any (fun k => h.writes.contains k) = d
  generalize h.writes.any (fun k => f.reads.contains k) = e
  generalize h.writes.any (fun k => g.reads.contains k) = i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases i <;> rfl

@[c11_trace_simp] theorem conflicts_union_r (f g h : Footprint) :
    f.conflicts (g.union h) = (f.conflicts g || f.conflicts h) := by
  simp only [Footprint.conflicts, Footprint.union, List.any_append, List.contains_append, list_any_or]
  generalize f.writes.any (fun k => g.reads.contains k) = a
  generalize f.writes.any (fun k => h.reads.contains k) = b
  generalize f.writes.any (fun k => g.writes.contains k) = c
  generalize f.writes.any (fun k => h.writes.contains k) = d
  generalize g.writes.any (fun k => f.reads.contains k) = e
  generalize h.writes.any (fun k => f.reads.contains k) = i
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases i <;> rfl

@[c11_trace_simp] theorem list_any_contains_append {α : Type _} [BEq α]
    (xs ys zs : List α) :
    xs.any (fun k => (ys ++ zs).contains k) =
      (xs.any (ys.contains ·) || xs.any (zs.contains ·)) := by
  simp only [List.contains_append, list_any_or]

@[c11_trace_simp] theorem flattenTupleN_0 : C11.flattenTupleN 0 .unit = some [] := rfl
@[c11_trace_simp] theorem flattenTupleN_1 (v : Val) : C11.flattenTupleN 1 v = some [v] := rfl
@[c11_trace_simp] theorem flattenTupleN_2 (v1 v2 : Val) :
    C11.flattenTupleN 2 (.tuple [v1, v2]) = some [v1, v2] := rfl
@[c11_trace_simp] theorem flattenTupleN_succ_succ (n : Nat) (v : Val) (rest : Val) :
    C11.flattenTupleN (n + 2) (.tuple [v, rest]) =
      (C11.flattenTupleN (n + 1) rest).map (v :: ·) := rfl

@[c11_trace_simp] theorem except_bind_ok_c {ε α β : Type _} (x : α) (f : α → Except ε β) :
    (Except.ok x >>= f) = f x := rfl

@[c11_trace_simp] theorem typeDepthAux_int (f : Nat) (te : TagEnv) (τi : IntType) :
    C11.typeDepthAux f te (.int τi) = 1 := by simp [C11.typeDepthAux]
@[c11_trace_simp] theorem typeDepthAux_ptr (f : Nat) (te : TagEnv) (q : Qualifiers) (pt : CType) :
    C11.typeDepthAux f te (.ptr q pt) = 1 := by simp [C11.typeDepthAux]
@[c11_trace_simp] theorem typeDepthAux_byte (f : Nat) (te : TagEnv) :
    C11.typeDepthAux f te .byte = 1 := by simp [C11.typeDepthAux]
@[c11_trace_simp] theorem typeDepthAux_void (f : Nat) (te : TagEnv) :
    C11.typeDepthAux f te .void = 1 := by simp [C11.typeDepthAux]
@[c11_trace_simp] theorem typeDepthAux_array (f : Nat) (te : TagEnv) (elem : CType) (n : Option Nat) :
    C11.typeDepthAux f te (.array elem n) = 1 + C11.typeDepthAux f te elem := by rw [C11.typeDepthAux]
@[c11_trace_simp] theorem typeDepthAux_struct_succ (f : Nat) (te : TagEnv) (tag : String) :
    C11.typeDepthAux (f + 1) te (.struct tag) =
      match lookupTag te tag with
      | some (.structDef fields ..) =>
        1 + fields.foldl (fun acc fd => max acc (C11.typeDepthAux f te fd.ty)) 0
      | _ => 1 := by
  cases h : lookupTag te tag with
  | none => simp [C11.typeDepthAux, h]
  | some td =>
    cases td with
    | structDef fields fam sz al =>
      rw [C11.typeDepthAux]
      · exact fam
      · exact sz
      · exact al
      · exact h
    | unionDef fields sz al => simp [C11.typeDepthAux, h]
@[c11_trace_simp] theorem typeDepthAux_union_succ (f : Nat) (te : TagEnv) (tag : String) :
    C11.typeDepthAux (f + 1) te (.union tag) =
      match lookupTag te tag with
      | some (.unionDef fields ..) =>
        1 + fields.foldl (fun acc (_, ty) => max acc (C11.typeDepthAux f te ty)) 0
      | _ => 1 := by
  cases h : lookupTag te tag with
  | none => simp [C11.typeDepthAux, h]
  | some td =>
    cases td with
    | structDef fields fam sz al => simp [C11.typeDepthAux, h]
    | unionDef fields sz al =>
      rw [C11.typeDepthAux]
      · exact sz
      · exact al
      · exact h
@[c11_trace_simp] theorem list_foldl_nil {α β : Type _} (f : α → β → α) (init : α) :
    List.foldl f init [] = init := rfl
@[c11_trace_simp] theorem list_foldl_cons {α β : Type _} (f : α → β → α) (init : α) (x : β) (xs : List β) :
    List.foldl f init (x :: xs) = List.foldl f (f init x) xs := rfl

attribute [c11_trace_simp]
  Std.ExtTreeMap.getElem?_empty Std.ExtTreeMap.getElem?_insert Std.ExtTreeMap.getElem?_erase
  Std.ExtTreeMap.getElem_insert Std.ExtTreeMap.getElem_erase
  ext_get?_insert ext_get?_erase get?_writeBytesToHeap get?_tombstoneBytesInHeap
  C11.writeBytesToHeap_nil C11.tombstoneBytesInHeap_zero C11.readBytesFromHeap_zero
  C11.readBytesFromHeap_writeBytesToHeap C11.readBytesFromHeap_writeBytesToHeap_len
  C11.readBytesFromHeap_writeBytesToHeap_inside
  C11.readBytesFromHeap_tombstone_disjoint C11.readBytesFromHeap_tombstone_hit
  C11.encodeInt_length C11.decodeInt_encodeInt
  C11.encodePtr_length C11.decodePtr_encodePtr C11.decodePtrTyped_encodePtr
  C11.encodeObj_int C11.decodeObj_int C11.encodeObj_ptr C11.decodeObj_ptr
  List.length_replicate List.take_replicate List.drop_replicate List.getElem?_replicate
  List.take_append_of_le_length List.drop_append_of_le_length List.take_left List.drop_left
  List.any_append List.any_nil List.any_cons List.contains_append
  List.findIdx?_nil List.findIdx?_cons
  stepList stepsTagged launchCall sigMatches stepResumeExpr stepResumeStmt
  watchMonitor mkUnseqArgs finish ExecExpr.unseqInit
  Activation.empty Activation.scopePath commonPrefixLen
  lookupSlot lookupSlotInScopes lookupDeclType lookupScopeDef lookupGlobal
  lookupFunByName.go
  MemState.empty createStack allocDeclared initialDeclaredPtr initialHeapPtr
  mallocHeap freeHeap killStack memcpyBytes memmoveBytes copyEffFor
  requireLive storeObj loadObj convPtr convInt
  memberShift arrayDecay arrayShift ptrDiff ptrCmp directSiblings evalOrderOp
  SubobjDomain.elemPath findFieldOrd
  evalTermUnOp evalTermBinOp
  checkEffectiveWrite checkEffectiveRead resolveEffSubobj effCompatible
  resolveDomain resolvePath resolvePath.go accessPathOf pathIsConst pathIsConst.go
  lookupTag lookupField lookupFieldInList lookupUnionField alignUp arrayElemType?
  sizeof sizeofInt alignof alignofInt isCharacterType isNonCharScalar typesCompatible ptrPhysOffset
  rangesOverlap allocMatchesDuration
  encodeObj encodeObjAux decodeObj decodeObjAux typeDepth typeDepthAux
  encodeArrayAux encodeStructFieldsAux decodeArrayAux decodeStructFieldsAux
  _root_.List.foldl _root_.Nat.max _root_.Max.max
  encodeNatLE decodeNatLE extractBytes
  inRange intMin intMax intMod promoteInt rankOrder usualArithConv evalBinOp evalUnOp
  valAsPtr? valAsInt? valAsLoaded? valAsTruthy Val.ofInt Val.ofPtr
  accessReadEffect accessWriteEffect allocEffect killEffect copyEffect
  Bound.allowed Bound.all Bound.none Bound.readOnly Bound.union
  Effect.empty Effect.union Footprint.empty Footprint.union Footprint.conflicts
  hasActiveCall
  tInt tUInt tLong tULong tShort tUShort tLLong tULLong tSize tPtrdiff
  tIntptr tUintptr tInt8 tUint8 tInt16 tUint16 tInt32 tUint32 tInt64 tUint64
  tChar tSChar tUChar tBool qNone
  CType.voidPtr CType.ptrOf CType.intTy CType.uintTy CType.longTy CType.sizeTy
  CType.charTy CType.ucharTy CType.boolTy
  C11.intWidthBits C11.wrapSigned C11.wrapUnsigned
  C11.flattenTupleN
  C11.Frontend.Macros.callFn0 C11.Frontend.Macros.callFn C11.Frontend.Macros.packArgsTuple
  installGlobal globalMeta globalInitBytes

end C11.IrisLogic
