module

public import C11.Iris.Tactics.Core
public import C11.Iris.Trace

@[expose] public section

/-!
# `c11_fault_trace` — General Kernel-Checked UB Counterexample Engine

Provides bounded, kernel-checked reachability of `ExecExpr.fault r` from any
concrete or equationally specified initial state:
- Keeps `writeBytesToHeap`, `tombstoneBytesInHeap`, and `List.replicate` folded
  (erasing `List.reduceReplicate` from trace simprocs) and evaluates
  `readBytesFromHeap` via range-read, overlap, and tombstone lemmas.
- Supports programs with arbitrary globals via `initState_inv`, opaque
  `obtain ⟨m0, hm0⟩` / record-update / `let`-bound heaps via projected local
  equations, and symbolic/partially constrained `Config` flags.
- Reuses `c11ProgExt` lookup lemmas (with first-match semantics and negative
  lookups) while keeping `P` atomic inside `σ.prog`.
- Separates bounded guided search (immediate `.fault` priority, deterministic
  chaining, visited-state deduplication, fair branching) from checked replay.
- Validates `NotStuck`, constructs equalities via `mkCheckedDefEq`, detects
  partially normalized successor lists, enforces exact explicit path semantics,
  and emits structured diagnostics.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta

-- =========================================================================
-- Checked Equality Helpers
-- =========================================================================

/-- Construct a kernel-checked equality proof `lhs = rhs` by verifying `isDefEq`. -/
def mkCheckedDefEq (lhs rhs : Expr) : MetaM Expr := do
  let lhs ← instantiateMVars lhs
  let rhs ← instantiateMVars rhs
  unless ← isDefEq lhs rhs do
    throwError "c11_fault_trace: failed to verify definitional equality:\n  {lhs}\nvs\n  {rhs}"
  let eqTy ← mkEq lhs rhs
  return mkExpectedPropHint (← mkEqRefl rhs) eqTy

/-- Evaluate a closed `Nat` expression to a literal when possible (handles raw literals too). -/
partial def evalNatLit? (e : Expr) : MetaM (Option Nat) := do
  let e := (← instantiateMVars e).consumeMData
  if let some n := e.rawNatLit? then return some n
  if let some n := e.nat? then return some n
  if e.hasFVar || e.hasExprMVar then return none
  let eW ← withTransparency .default (whnf e)
  if let some n := eW.rawNatLit? then return some n
  if let some n := eW.nat? then return some n
  if eW.isAppOfArity ``Nat.add 2 then
    if let (some a, some b) := (← evalNatLit? (eW.getArg! 0), ← evalNatLit? (eW.getArg! 1)) then
      return some (a + b)
  if eW.isAppOfArity ``Nat.sub 2 then
    if let (some a, some b) := (← evalNatLit? (eW.getArg! 0), ← evalNatLit? (eW.getArg! 1)) then
      return some (a - b)
  if eW.isAppOfArity ``Nat.mul 2 then
    if let (some a, some b) := (← evalNatLit? (eW.getArg! 0), ← evalNatLit? (eW.getArg! 1)) then
      return some (a * b)
  return none

/-- Prove `bs.length = n` symbolically WITHOUT expanding `List.replicate` or codecs. -/
partial def evalBytesLen? (bs : Expr) : MetaM (Option (Nat × Expr)) := do
  let bs := (← instantiateMVars bs).consumeMData
  -- `List.replicate n x`
  if bs.isAppOfArity ``List.replicate 3 then
    let some n ← evalNatLit? (bs.getArg! 1) | return none
    let pf ← mkAppOptM ``List.length_replicate #[some (bs.getArg! 0), some (bs.getArg! 1), some (bs.getArg! 2)]
    return some (n, pf)
  -- `C11.encodeInt τi v`
  if bs.isAppOfArity ``C11.encodeInt 2 then
    let τi := bs.getArg! 0
    let v := bs.getArg! 1
    let szE ← mkAppM ``C11.sizeofInt #[τi]
    let some n ← evalNatLit? szE | return none
    let pf1 ← mkAppM ``C11.encodeInt_length #[τi, v]
    let pf2 ← mkCheckedDefEq szE (mkNatLit n)
    return some (n, ← mkEqTrans pf1 pf2)
  -- `C11.encodePtr p`
  if bs.isAppOfArity ``C11.encodePtr 1 then
    let p := bs.getArg! 0
    let pf ← mkAppM ``C11.encodePtr_length #[p]
    return some (8, pf)
  -- `List.nil`
  if bs.isAppOf ``List.nil then
    let pf ← mkEqRefl (mkNatLit 0)
    let lenE ← mkAppM ``List.length #[bs]
    let eqPf ← mkCheckedDefEq lenE (mkNatLit 0)
    let _ := pf
    return some (0, eqPf)
  -- `List.cons x xs`
  if bs.isAppOfArity ``List.cons 3 then
    let some (nRest, pfRest) ← evalBytesLen? (bs.getArg! 2) | return none
    let _lenE ← mkAppM ``List.length #[bs]
    let rhs := mkNatLit (nRest + 1)
    let pfCons ← mkAppOptM ``List.length_cons #[some (bs.getArg! 0), some (bs.getArg! 1), some (bs.getArg! 2)]
    let pfAdd ← mkAppM ``congrArg #[← withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (← mkAppM ``Nat.add #[k, mkNatLit 1]), pfRest]
    let pfArith ← mkCheckedDefEq (← mkAppM ``Nat.add #[mkNatLit nRest, mkNatLit 1]) rhs
    return some (nRest + 1, ← mkEqTrans (← mkEqTrans pfCons pfAdd) pfArith)
  -- `xs ++ ys`
  if bs.isAppOfArity ``HAppend.hAppend 6 then
    let some (n1, pf1) ← evalBytesLen? (bs.getArg! 4) | return none
    let some (n2, pf2) ← evalBytesLen? (bs.getArg! 5) | return none
    let pfApp ← mkAppM ``List.length_append #[bs.getArg! 4, bs.getArg! 5]
    let pfSum ← mkCongr (← mkCongrArg (mkConst ``Nat.add) pf1) pf2
    let pfArith ← mkCheckedDefEq (← mkAppM ``Nat.add #[mkNatLit n1, mkNatLit n2]) (mkNatLit (n1 + n2))
    return some (n1 + n2, ← mkEqTrans (← mkEqTrans pfApp pfSum) pfArith)
  -- `bs.take k` / `bs.drop k`
  if bs.isAppOfArity ``List.take 3 then
    let some k ← evalNatLit? (bs.getArg! 1) | return none
    let some (n, pfN) ← evalBytesLen? (bs.getArg! 2) | return none
    let pfT ← mkAppM ``List.length_take #[bs.getArg! 1, bs.getArg! 2]
    let minE ← mkAppM ``Min.min #[bs.getArg! 1, ← mkAppM ``List.length #[bs.getArg! 2]]
    let pfMin ← mkAppM ``congrArg #[← withLocalDeclD `m (mkConst ``Nat) fun m => do mkLambdaFVars #[m] (← mkAppM ``Min.min #[bs.getArg! 1, m]), pfN]
    let pfArith ← mkCheckedDefEq (← mkAppM ``Min.min #[bs.getArg! 1, mkNatLit n]) (mkNatLit (Nat.min k n))
    let _ := minE
    return some (Nat.min k n, ← mkEqTrans (← mkEqTrans pfT pfMin) pfArith)
  if bs.isAppOfArity ``List.drop 3 then
    let some k ← evalNatLit? (bs.getArg! 1) | return none
    let some (n, pfN) ← evalBytesLen? (bs.getArg! 2) | return none
    let pfD ← mkAppM ``List.length_drop #[bs.getArg! 1, bs.getArg! 2]
    let pfSub ← mkAppM ``congrArg #[← withLocalDeclD `m (mkConst ``Nat) fun m => do mkLambdaFVars #[m] (← mkAppM ``Nat.sub #[m, bs.getArg! 1]), pfN]
    let pfArith ← mkCheckedDefEq (← mkAppM ``Nat.sub #[mkNatLit n, bs.getArg! 1]) (mkNatLit (n - k))
    return some (n - k, ← mkEqTrans (← mkEqTrans pfD pfSub) pfArith)
  -- Local `let` / def fallback if small closed expression
  if !bs.hasFVar && !bs.hasExprMVar then
    let bsW ← whnfHead bs
    if bsW != bs then
      return ← evalBytesLen? bsW
  return none

/-- Prove a closed `Prop` using `decide`, verifying `decide prop` actually reduces to `true`
    before constructing `of_decide_eq_true` (prevents ill-typed proofs on false props). -/
def proveClosedDecide? (prop : Expr) : MetaM (Option Expr) := do
  let prop ← instantiateMVars prop
  if prop.hasFVar || prop.hasExprMVar then return none
  try
    let inst ← synthInstance (← mkAppM ``Decidable #[prop])
    let decE ← mkAppOptM ``decide #[some prop, some inst]
    let decW ← withTransparency .default (whnf decE)
    unless decW.isConstOf ``Bool.true do return none
    let trueE := mkConst ``Bool.true
    let pf ← mkAppOptM ``of_decide_eq_true #[some prop, some inst, some (← mkEqRefl trueE)]
    if ← isDefEq (← inferType pf) prop then
      return some pf
    return none
  catch _ =>
    return none

/-- Check whether two closed `AllocId` expressions are equal or provably distinct. -/
def compareAllocId? (a1 a2 : Expr) : MetaM (Option (Bool × Expr)) := do
  let a1 ← instantiateMVars a1
  let a2 ← instantiateMVars a2
  let s ← saveState
  try
    if ← withTransparency .reducible (isDefEq a1 a2) then
      let pf ← mkCheckedDefEq a1 a2
      return some (true, pf)
    restoreState s
  catch _ =>
    restoreState s
  if a1.hasFVar || a2.hasFVar || a1.hasExprMVar || a2.hasExprMVar then
    return none
  if let some pf ← proveClosedDecide? (← mkEq a1 a2) then
    return some (true, pf)
  if let some pf ← proveClosedDecide? (← mkAppM ``Ne #[a1, a2]) then
    return some (false, pf)
  return none

-- =========================================================================
-- Custom Trace Simprocs (Folded Heap, Leaf Codec, Strict-Ok, Neg Lookups)
-- =========================================================================

/-- Keep `writeBytesToHeap` and `tombstoneBytesInHeap` completely folded while answering
    `readBytesFromHeap` queries directly via our verified range/overlap/tombstone lemmas. -/
def readBytesFromHeapSimproc (e : Expr) : SimpM Simp.Step := do
  let e := e.consumeMData
  unless e.isAppOfArity ``C11.readBytesFromHeap 4 do return .continue
  let h := e.getArg! 0
  let aid1 := e.getArg! 1
  let off1E := e.getArg! 2
  let nE := e.getArg! 3
  let some n ← evalNatLit? nE | return .continue
  if n == 0 then
    let pf ← mkAppM ``C11.readBytesFromHeap_zero #[h, aid1, off1E]
    let nilBytes := mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.MemByte)
    let rhs ← mkAppM ``Option.some #[nilBytes]
    return .done { expr := rhs, proof? := some pf }
  let hC := h.consumeMData
  -- Outermost `writeBytesToHeap hPrev aid2 off2 bs`
  if hC.isAppOfArity ``C11.writeBytesToHeap 4 then
    let hPrev := hC.getArg! 0
    let aid2 := hC.getArg! 1
    let off2E := hC.getArg! 2
    let bs := hC.getArg! 3
    let some off1 ← evalNatLit? off1E | return .continue
    let some off2 ← evalNatLit? off2E | return .continue
    let some (bsLen, hLenPf) ← evalBytesLen? bs | return .continue
    let some (sameAid, aidPf) ← compareAllocId? aid1 aid2 | return .continue
    if !sameAid then
      let disj ← mkAppOptM ``Or.inl #[none, none, some aidPf]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_disjoint'
        #[some hPrev, some aid1, some aid2, some off1E, some off2E, some nE, some bs, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if bsLen == 0 then
      let h0 ← mkCheckedDefEq (← mkAppM ``List.length #[bs]) (mkNatLit 0)
      let disj1 ← mkAppOptM ``Or.inr #[none, none, some h0]
      let disj2 ← mkAppOptM ``Or.inr #[none, none, some disj1]
      let disj3 ← mkAppOptM ``Or.inr #[none, none, some disj2]
      let _ := disj3
      let pf ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_disjoint'
        #[some hPrev, some aid1, some aid2, some off1E, some off2E, some nE, some bs,
          some (← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some h0])])])]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if off1 + n ≤ off2 then
      let some hle ← proveClosedDecide? (← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off1E, nE], off2E])
        | return .continue
      let disj ← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inl #[none, none, some hle])]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_disjoint'
        #[some hPrev, some aid1, some aid2, some off1E, some off2E, some nE, some bs, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if off2 + bsLen ≤ off1 then
      let lhsLe ← mkAppM ``Nat.add #[off2E, ← mkAppM ``List.length #[bs]]
      let hleNat ← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off2E, mkNatLit bsLen], off1E]
      let some hlePf ← proveClosedDecide? hleNat | return .continue
      let hgeEq ← mkAppM ``congrArg #[← withLocalDeclD `m (mkConst ``Nat) fun m => do mkLambdaFVars #[m] (← mkAppM ``Nat.add #[off2E, m]), hLenPf]
      let hge ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[← withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (← mkAppM ``LE.le #[k, off1E]), hgeEq], hlePf]
      let _ := lhsLe
      let disj ← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inl #[none, none, some hge])])]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_disjoint'
        #[some hPrev, some aid1, some aid2, some off1E, some off2E, some nE, some bs, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    -- Exact match (`off1 = off2 ∧ n = bsLen`)
    if off1 == off2 && n == bsLen then
      let hEq ← mkAppM ``Eq.trans #[← mkCheckedDefEq nE (mkNatLit bsLen), ← mkEqSymm hLenPf]
      let hOff ← mkCheckedDefEq off1E off2E
      let hRead := ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_len
        #[some hPrev, some aid2, some off2E, some nE, some bs, some hEq]
      let fAO ← withLocalDeclD `a (mkConst ``C11.AllocId) fun a => do
        withLocalDeclD `o (mkConst ``Nat) fun o => do
          mkLambdaFVars #[a, o] (← mkAppM ``C11.readBytesFromHeap #[hC, a, o, nE])
      let pfCongr ← mkCongr (← mkCongrArg fAO aidPf) hOff
      let pf ← mkEqTrans pfCongr hRead
      let rhs ← mkAppM ``Option.some #[bs]
      return .visit { expr := rhs, proof? := some pf }
    -- Contained inside (`off2 ≤ off1 ∧ off1 + n ≤ off2 + bsLen`)
    if off2 ≤ off1 && off1 + n ≤ off2 + bsLen then
      let some hlo ← proveClosedDecide? (← mkAppM ``LE.le #[off2E, off1E]) | return .continue
      let some hhiNat ← proveClosedDecide? (← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off1E, nE], ← mkAppM ``Nat.add #[off2E, mkNatLit bsLen]])
        | return .continue
      let hhiEq ← mkAppM ``congrArg #[← withLocalDeclD `m (mkConst ``Nat) fun m => do mkLambdaFVars #[m] (← mkAppM ``Nat.add #[off2E, m]), hLenPf]
      let hhi ← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[← withLocalDeclD `k (mkConst ``Nat) fun k => do mkLambdaFVars #[k] (← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off1E, nE], k]), hhiEq], hhiNat]
      let hIns ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_inside
        #[some hPrev, some aid2, some off2E, some off1E, some nE, some bs, some hlo, some hhi]
      let pf ← mkAppM ``Eq.trans #[
        ← mkAppM ``congrArg #[← withLocalDeclD `a (mkConst ``C11.AllocId) fun a => do mkLambdaFVars #[a] (← mkAppM ``C11.readBytesFromHeap #[hC, a, off1E, nE]), aidPf],
        hIns]
      let dropE ← mkAppM ``List.drop #[← mkAppM ``Nat.sub #[off1E, off2E], bs]
      let takeE ← mkAppM ``List.take #[nE, dropE]
      let rhs ← mkAppM ``Option.some #[takeE]
      return .visit { expr := rhs, proof? := some pf }
    -- Partial overlap (`L < U`)
    let L := Nat.max off1 off2
    let U := Nat.min (off1 + n) (off2 + bsLen)
    if L < U then
      let LE := mkNatLit L
      let UE := mkNatLit U
      let hL ← mkCheckedDefEq LE (← mkAppM ``Max.max #[off1E, off2E])
      let hUEq1 ← mkAppM ``congrArg #[← withLocalDeclD `m (mkConst ``Nat) fun m => do mkLambdaFVars #[m] (← mkAppM ``Min.min #[← mkAppM ``Nat.add #[off1E, nE], ← mkAppM ``Nat.add #[off2E, m]]), hLenPf]
      let hUEq2 ← mkCheckedDefEq UE (← mkAppM ``Min.min #[← mkAppM ``Nat.add #[off1E, nE], ← mkAppM ``Nat.add #[off2E, mkNatLit bsLen]])
      let hU ← mkEqTrans hUEq2 (← mkEqSymm hUEq1)
      let some hHit ← proveClosedDecide? (← mkAppM ``LT.lt #[LE, UE]) | return .continue
      let hOv ← mkAppOptM ``C11.readBytesFromHeap_writeBytesToHeap_overlap
        #[some hPrev, some aid2, some off2E, some off1E, some nE, some LE, some UE, some bs, some hL, some hU, some hHit]
      let pf ← mkAppM ``Eq.trans #[
        ← mkAppM ``congrArg #[← withLocalDeclD `a (mkConst ``C11.AllocId) fun a => do mkLambdaFVars #[a] (← mkAppM ``C11.readBytesFromHeap #[hC, a, off1E, nE]), aidPf],
        hOv]
      let leftLen := mkNatLit (L - off1)
      let rightLen := mkNatLit (off1 + n - U)
      let midDrop := mkNatLit (L - off2)
      let midTake := mkNatLit (U - L)
      let leftCall ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid2, off1E, leftLen]
      let rightCall ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid2, UE, rightLen]
      let midSlice ← mkAppM ``List.take #[midTake, ← mkAppM ``List.drop #[midDrop, bs]]
      let byteListTy ← mkAppM ``List #[mkConst ``C11.MemByte]
      let rhs ← withLocalDeclD `xs byteListTy fun xs => do
        let inner ← withLocalDeclD `ys byteListTy fun ys => do
          let app2 ← mkAppM ``HAppend.hAppend #[midSlice, ys]
          let app1 ← mkAppM ``HAppend.hAppend #[xs, app2]
          mkLambdaFVars #[ys] app1
        let mapped ← mkAppM ``Option.map #[inner, rightCall]
        let lam ← mkLambdaFVars #[xs] mapped
        mkAppM ``Option.bind #[leftCall, lam]
      return .visit { expr := rhs, proof? := some pf }
    return .continue
  -- Outermost `tombstoneBytesInHeap hPrev aid2 off2 k`
  if hC.isAppOfArity ``C11.tombstoneBytesInHeap 4 then
    let hPrev := hC.getArg! 0
    let aid2 := hC.getArg! 1
    let off2E := hC.getArg! 2
    let kE := hC.getArg! 3
    let some off1 ← evalNatLit? off1E | return .continue
    let some off2 ← evalNatLit? off2E | return .continue
    let some k ← evalNatLit? kE | return .continue
    let some (sameAid, aidPf) ← compareAllocId? aid1 aid2 | return .continue
    if !sameAid then
      let disj ← mkAppOptM ``Or.inl #[none, none, some aidPf]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_tombstone_disjoint
        #[some hPrev, some aid1, some aid2, some off2E, some off1E, some nE, some kE, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if k == 0 then
      let h0 ← mkCheckedDefEq kE (mkNatLit 0)
      let disj ← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some h0])])]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_tombstone_disjoint
        #[some hPrev, some aid1, some aid2, some off2E, some off1E, some nE, some kE, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if off1 + n ≤ off2 then
      let some hle ← proveClosedDecide? (← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off1E, nE], off2E]) | return .continue
      let disj ← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inl #[none, none, some hle])]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_tombstone_disjoint
        #[some hPrev, some aid1, some aid2, some off2E, some off1E, some nE, some kE, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if off2 + k ≤ off1 then
      let some hge ← proveClosedDecide? (← mkAppM ``LE.le #[← mkAppM ``Nat.add #[off2E, kE], off1E]) | return .continue
      let disj ← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inr #[none, none, some (← mkAppOptM ``Or.inl #[none, none, some hge])])]
      let pf ← mkAppOptM ``C11.readBytesFromHeap_tombstone_disjoint
        #[some hPrev, some aid1, some aid2, some off2E, some off1E, some nE, some kE, some disj]
      let rhs ← mkAppM ``C11.readBytesFromHeap #[hPrev, aid1, off1E, nE]
      return .visit { expr := rhs, proof? := some pf }
    if Nat.max off1 off2 < Nat.min (off1 + n) (off2 + k) then
      let some hhit ← proveClosedDecide? (← mkAppM ``LT.lt #[
        ← mkAppM ``Max.max #[off1E, off2E],
        ← mkAppM ``Min.min #[← mkAppM ``Nat.add #[off1E, nE], ← mkAppM ``Nat.add #[off2E, kE]]])
        | return .continue
      let hHitPf ← mkAppOptM ``C11.readBytesFromHeap_tombstone_hit
        #[some hPrev, some aid2, some off2E, some off1E, some nE, some kE, some hhit]
      let pf ← mkAppM ``Eq.trans #[
        ← mkAppM ``congrArg #[← withLocalDeclD `a (mkConst ``C11.AllocId) fun a => do mkLambdaFVars #[a] (← mkAppM ``C11.readBytesFromHeap #[hC, a, off1E, nE]), aidPf],
        hHitPf]
      let optTy ← mkAppM ``List #[mkConst ``C11.MemByte]
      let rhs := mkApp (mkConst ``Option.none [.zero]) optTy
      return .done { expr := rhs, proof? := some pf }
    return .continue
  -- Fallback: concrete empty/insert/erase map — unfold one step of `readBytesFromHeap`.
  if hC.isAppOf ``EmptyCollection.emptyCollection || hC.isAppOf ``Std.ExtTreeMap.empty ||
     hC.isAppOf ``Std.ExtTreeMap.insert || hC.isAppOf ``Std.ExtTreeMap.erase then
    if let some eq ← unfoldDefinition? e then
      let pf ← mkCheckedDefEq e eq
      return .visit { expr := eq, proof? := some pf }
  return .continue

/-- Targeted leaf codec reduction when round-trip lemmas (`decodeInt_encodeInt`,
    `decodePtrTyped_encodePtr`) did not already fire (e.g., reading `.unspec`, zero-init
    bytes, or strict-aliasing punning). Never runs globally on heap terms! -/
def decodeLeafSimproc (e : Expr) : SimpM Simp.Step := do
  let e := e.consumeMData
  if !(e.isAppOfArity ``C11.decodeInt 2 || e.isAppOfArity ``C11.decodePtrTyped 2) then
    return .continue
  if e.hasFVar || e.hasExprMVar then return .continue
  try
    let rhs ← withTransparency .default (whnf e)
    if rhs.isAppOf ``Option.some || rhs.isAppOf ``Option.none then
      let pf ← withTransparency .default (mkCheckedDefEq e rhs)
      return .done { expr := rhs, proof? := some pf }
    return .continue
  catch _ =>
    return .continue

/-- Preserve symbolic `strictAliasing` when `strict = true` already succeeds! -/
def checkEffStrictSimproc (e : Expr) : SimpM Simp.Step := do
  let e := e.consumeMData
  if e.isAppOfArity ``C11.checkEffectiveRead 7 then
    let strict := e.getArg! 1
    if strict.isConstOf ``Bool.true || strict.isConstOf ``Bool.false then return .continue
    let args := e.getAppArgs
    let trueCall := mkAppN (mkConst ``C11.checkEffectiveRead) (args.set! 1 (mkConst ``Bool.true))
    let res ← withTransparency .default (Simp.simp trueCall)
    let rhs := res.expr.consumeMData
    if rhs.isAppOfArity ``Except.ok 3 then
      let pfTrue ← res.getProof
      let pf ← mkAppOptM ``C11.checkEffectiveRead_of_strict_ok
        #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!, some args[6]!, some pfTrue]
      return .done { expr := rhs, proof? := some pf }
    return .continue
  if e.isAppOfArity ``C11.checkEffectiveWrite 8 then
    let strict := e.getArg! 1
    if strict.isConstOf ``Bool.true || strict.isConstOf ``Bool.false then return .continue
    let args := e.getAppArgs
    let trueCall := mkAppN (mkConst ``C11.checkEffectiveWrite) (args.set! 1 (mkConst ``Bool.true))
    let res ← withTransparency .default (Simp.simp trueCall)
    let rhs := res.expr.consumeMData
    if rhs.isAppOfArity ``Except.ok 3 then
      let eff' := rhs.getArg! 2
      let pfTrue ← res.getProof
      let pf ← mkAppOptM ``C11.checkEffectiveWrite_of_strict_ok
        #[some args[0]!, some args[1]!, some args[2]!, some args[3]!, some args[4]!, some args[5]!, some args[6]!, some args[7]!, some eff', some pfTrue]
      return .done { expr := rhs, proof? := some pf }
    return .continue
  return .continue

/-- On-demand atomic program lookup for missing/negative function lookups too. -/
def lookupFunOnDemandSimproc (e : Expr) : SimpM Simp.Step := do
  let e := e.consumeMData
  if e.isAppOfArity ``C11.lookupFunByName 2 then
    let prog := e.getArg! 0
    let name := e.getArg! 1
    if prog.hasFVar || name.hasFVar then return .continue
    let rhs ← withTransparency .default (whnf e)
    if rhs.isAppOf ``Option.some || rhs.isAppOf ``Option.none then
      let pf ← withTransparency .default (mkCheckedDefEq e rhs)
      return .done { expr := rhs, proof? := some pf }
    return .continue
  if e.isAppOfArity ``C11.lookupFunById 2 then
    let prog := e.getArg! 0
    let fid := e.getArg! 1
    if prog.hasFVar || fid.hasFVar then return .continue
    let rhs ← withTransparency .default (whnf e)
    if rhs.isAppOf ``Option.some || rhs.isAppOf ``Option.none then
      let pf ← withTransparency .default (mkCheckedDefEq e rhs)
      return .done { expr := rhs, proof? := some pf }
    return .continue
  return .continue

/-- Build trace-specific simprocs: erases `List.reduceReplicate` to keep allocations compact! -/
def buildTraceSimprocs : MetaM Simprocs := do
  let mut sp ← Simp.getSimprocs
  sp := sp.erase ``List.reduceReplicate
  let addProc (s : Simprocs) (name : Name) (proc : Simp.Simproc) (declName : Name) (arity : Nat) :
      Simprocs :=
    let keys : Array SimpTheoremKey :=
      #[DiscrTree.Key.const declName arity] ++ Array.replicate arity DiscrTree.Key.star
    s.addCore keys name true (.inl proc)
  let s1 := addProc sp `c11_readBytes_simproc (fun e => withTransparency .default (readBytesFromHeapSimproc e)) ``C11.readBytesFromHeap 4
  let s2 := addProc s1 `c11_decodeLeaf_simproc decodeLeafSimproc ``C11.decodeInt 2
  let s3 := addProc s2 `c11_decodePtrLeaf_simproc decodeLeafSimproc ``C11.decodePtrTyped 2
  let s4 := addProc s3 `c11_checkEffRead_simproc checkEffStrictSimproc ``C11.checkEffectiveRead 7
  let s5 := addProc s4 `c11_checkEffWrite_simproc checkEffStrictSimproc ``C11.checkEffectiveWrite 8
  let s6 := addProc s5 `c11_lookupFunByName_simproc lookupFunOnDemandSimproc ``C11.lookupFunByName 2
  let s7 := addProc s6 `c11_lookupFunById_simproc lookupFunOnDemandSimproc ``C11.lookupFunById 2
  return s7

-- =========================================================================
-- Program Lookup Lemmas (reuses `c11ProgExt`, respects first-match semantics)
-- =========================================================================

structure ProgTraceLemmas where
  prog : Expr
  tagEnvEq : Expr
  globalsEq : Expr
  funByNameEqs : Array Expr
  funByIdEqs : Array Expr

def buildProgTraceLemmas (prog : Expr) : MetaM ProgTraceLemmas := do
  let env ← getEnv
  -- Try `c11ProgExt` first when `prog` is a registered `#c11_c` / `#c11_load_c` constant
  let tagEnv ← whnf (← mkAppM ``C11.Program.tagEnv #[prog])
  let tagEnvEq ← mkCheckedDefEq (← mkAppM ``C11.Program.tagEnv #[prog]) tagEnv
  let globals ← whnf (← mkAppM ``C11.Program.globals #[prog])
  let globalsEq ← mkCheckedDefEq (← mkAppM ``C11.Program.globals #[prog]) globals
  let mut funByNameEqs : Array Expr := #[]
  let mut funByIdEqs : Array Expr := #[]
  let mut seenNames : Std.HashSet String := {}
  if let .const pName _ := prog.consumeMData then
    if let some info := C11.Frontend.Macros.Meta.findC11ProgInfo? env pName then
      for fi in info.funs do
        let nameE := mkStrLit fi.funName
        let fidE := mkNatLit fi.funIdx
        let fnConstE := mkConst fi.fnConst
        let fdef ← whnf fnConstE
        let pair ← mkAppM ``Prod.mk #[fidE, fdef]
        let somePair ← mkAppM ``Option.some #[pair]
        if !seenNames.contains fi.funName then
          seenNames := seenNames.insert fi.funName
          let pf := mkConst fi.lookupThm
          let fnEqPf ← mkCheckedDefEq fnConstE fdef
          if ← isDefEq (← inferType pf) (← mkEq (← mkAppM ``C11.lookupFunByName #[prog, nameE])
              (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fidE, fnConstE]])) then
            let fullPf ← mkEqTrans pf (← mkCongrArg (← withLocalDeclD `f (mkConst ``C11.FunDef) fun f => do
              mkLambdaFVars #[f] (← mkAppM ``Option.some #[← mkAppM ``Prod.mk #[fidE, f]])) fnEqPf)
            funByNameEqs := funByNameEqs.push fullPf
          else
            let s ← saveState
            try
              funByNameEqs := funByNameEqs.push (← mkCheckedDefEq (← mkAppM ``C11.lookupFunByName #[prog, nameE]) somePair)
            catch _ => restoreState s
        let pfId := mkConst fi.byIdThm
        let someFdef ← mkAppM ``Option.some #[fdef]
        if ← isDefEq (← inferType pfId) (← mkEq (← mkAppM ``C11.lookupFunById #[prog, fidE])
            (← mkAppM ``Option.some #[fnConstE])) then
          let fnEqPf ← mkCheckedDefEq fnConstE fdef
          let fullPf ← mkEqTrans pfId (← mkCongrArg (← withLocalDeclD `f (mkConst ``C11.FunDef) fun f => do
            mkLambdaFVars #[f] (← mkAppM ``Option.some #[f])) fnEqPf)
          funByIdEqs := funByIdEqs.push fullPf
        else
          let s ← saveState
          try
            funByIdEqs := funByIdEqs.push (← mkCheckedDefEq (← mkAppM ``C11.lookupFunById #[prog, fidE]) someFdef)
          catch _ => restoreState s
      return { prog, tagEnvEq, globalsEq, funByNameEqs, funByIdEqs }
  -- Generic fallback for manual `Program` definitions
  let funs ← whnf (← mkAppM ``C11.Program.funs #[prog])
  let mut cur := funs
  let mut idx : Nat := 0
  while cur.isAppOfArity ``List.cons 3 do
    let fdef ← whnf (cur.getArg! 1)
    let name ← whnf (← mkAppM ``C11.FunDef.name #[fdef])
    let fidExpr := mkNatLit idx
    let nameKey := match name.consumeMData with
      | .lit (.strVal s) => some s
      | _ => none
    -- Respect first-match semantics for duplicate function names!
    let isFirst := match nameKey with
      | some s => !seenNames.contains s
      | none => true
    if isFirst then
      if let some s := nameKey then seenNames := seenNames.insert s
      let pair ← mkAppM ``Prod.mk #[fidExpr, fdef]
      let somePair ← mkAppM ``Option.some #[pair]
      let lhsName ← mkAppM ``C11.lookupFunByName #[prog, name]
      let s ← saveState
      try
        let pf ← mkCheckedDefEq lhsName somePair
        funByNameEqs := funByNameEqs.push pf
      catch _ =>
        restoreState s
    let someFdef ← mkAppM ``Option.some #[fdef]
    let lhsId ← mkAppM ``C11.lookupFunById #[prog, fidExpr]
    let s ← saveState
    try
      let pf ← mkCheckedDefEq lhsId someFdef
      funByIdEqs := funByIdEqs.push pf
    catch _ =>
      restoreState s
    cur := cur.getArg! 2
    idx := idx + 1
  return { prog, tagEnvEq, globalsEq, funByNameEqs, funByIdEqs }

-- =========================================================================
-- Local State/Heap/Config Equations (including `obtain ⟨m0, hm0⟩` & projections)
-- =========================================================================

def isTraceEqType (ty : Expr) : Bool :=
  let head := ty.consumeMData.getAppFn.constName?
  head == some ``C11.State || head == some ``C11.MemState ||
  head == some ``C11.Program || head == some ``C11.Config ||
  head == some ``C11.AllocMeta || head == some ``C11.PtrVal ||
  head == some ``C11.CType || head == some ``C11.TagEnv ||
  head == some ``C11.ByteHeapF || head == some ``C11.AllocMapF ||
  head == some ``Bool ||
  (ty.consumeMData.isAppOfArity ``List 1 && (ty.getArg! 0).isConstOf ``C11.MemByte)

def isTraceObsLhs (lhs : Expr) : Bool :=
  let l := lhs.consumeMData
  l.isAppOf ``C11.Config.strictAliasing ||
  l.isAppOf ``C11.Config.nondetMalloc ||
  l.isAppOf ``C11.State.prog ||
  l.isAppOf ``C11.State.cfg ||
  l.isAppOf ``C11.State.mem ||
  l.isAppOf ``C11.MemState.heap ||
  l.isAppOf ``C11.MemState.info ||
  l.isAppOf ``C11.MemState.life ||
  l.isAppOf ``C11.MemState.effective ||
  l.isAppOf ``C11.MemState.nextStack ||
  l.isAppOf ``C11.MemState.nextHeap ||
  l.isAppOf ``C11.requireLive ||
  l.isAppOf ``C11.readBytesFromHeap ||
  l.isAppOf ``C11.resolveDomain ||
  l.isAppOf ``Std.ExtTreeMap.get? ||
  l.isAppOf ``GetElem?.getElem?

/-- Add projected field equalities (`m.heap = ...`, `m.info = ...`, `m.life = ...`, etc.)
    so `m.life` resolves without exposing or duplicating `m.heap`. -/
def addMemStateProjectionEqs (ts : SimpTheorems) (fvar rhs pf : Expr) (counter : IO.Ref Nat) :
    MetaM SimpTheorems := do
  let mut out := ts
  let projs : List Name := [``C11.MemState.heap, ``C11.MemState.info, ``C11.MemState.life,
    ``C11.MemState.effective, ``C11.MemState.nextStack, ``C11.MemState.nextHeap]
  for projName in projs do
    try
      let pLhs ← mkAppM projName #[fvar]
      let pRhsRaw ← mkAppM projName #[rhs]
      -- Simplify only the projection on `{ mPrev with ... }` / `MemState.mk ...` (never unfold inner heap)
      let pRhs := match rhs.consumeMData with
        | .app .. =>
          if rhs.isAppOfArity ``C11.MemState.mk 6 then
            match projName with
            | ``C11.MemState.heap => rhs.getArg! 0
            | ``C11.MemState.info => rhs.getArg! 1
            | ``C11.MemState.life => rhs.getArg! 2
            | ``C11.MemState.effective => rhs.getArg! 3
            | ``C11.MemState.nextHeap => rhs.getArg! 4
            | _ => rhs.getArg! 5
          else pRhsRaw
        | _ => pRhsRaw
      let _ := pLhs
      let pfProj ← mkAppM ``congrArg #[mkConst projName, pf]
      let pfNorm ←
        if pRhs != pRhsRaw then
          mkEqTrans pfProj (← mkCheckedDefEq pRhsRaw pRhs)
        else
          pure pfProj
      let i ← counter.get; counter.set (i + 1)
      out ← out.add (.other (Name.mkNum `_c11_mp i)) #[] pfNorm
    catch _ => pure ()
  return out

/-- Build the static `Simp.Context` ONCE for an entire fault trace replay. -/
def buildTraceSimpCtx (progLemmas : ProgTraceLemmas) : MetaM Simp.Context := do
  let mut thms : SimpTheorems ←
    match ← Meta.getSimpExtension? `c11_trace_simp with
    | some ext => ext.getTheorems
    | none => getSimpTheorems
  let counter ← IO.mkRef (0 : Nat)
  let addEq (ts : SimpTheorems) (pf : Expr) : MetaM SimpTheorems := do
    let i ← counter.get; counter.set (i + 1)
    ts.add (.other (Name.mkNum `_c11_pl i)) #[] pf
  thms ← addEq thms progLemmas.tagEnvEq
  thms ← addEq thms progLemmas.globalsEq
  for pf in progLemmas.funByNameEqs do
    thms ← addEq thms pf
  for pf in progLemmas.funByIdEqs do
    thms ← addEq thms pf
  -- Collect local state, heap, config, and observation equations in BOTH orientations
  let lctx ← getLCtx
  let mut memEqs : Array (Expr × Expr × Expr) := #[]
  let mut seenFVars : Std.HashSet FVarId := {}
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (α, lhs, rhs) := ty.eq? then
      let lhs := lhs.consumeMData
      let rhs := rhs.consumeMData
      if isTraceObsLhs lhs then
        thms ← thms.add (.fvar decl.fvarId) #[] decl.toExpr
        continue
      if isTraceObsLhs rhs then
        let pfSym ← mkEqSymm decl.toExpr
        thms ← addEq thms pfSym
        continue
      if isTraceEqType α then
        -- Orient FVar -> non-FVar (or FVar -> Expr without self-reference)
        if lhs.isFVar && !(rhs.containsFVar lhs.fvarId!) && !seenFVars.contains lhs.fvarId! then
          seenFVars := seenFVars.insert lhs.fvarId!
          if α.isConstOf ``C11.MemState && rhs.isAppOfArity ``C11.MemState.mk 6 then
            memEqs := memEqs.push (lhs, rhs, decl.toExpr)
          else
            thms ← thms.add (.fvar decl.fvarId) #[] decl.toExpr
        else if rhs.isFVar && !(lhs.containsFVar rhs.fvarId!) && !seenFVars.contains rhs.fvarId! then
          seenFVars := seenFVars.insert rhs.fvarId!
          let pfSym ← mkEqSymm decl.toExpr
          if α.isConstOf ``C11.MemState && lhs.isAppOfArity ``C11.MemState.mk 6 then
            memEqs := memEqs.push (rhs, lhs, pfSym)
          else
            thms ← addEq thms pfSym
  -- Also include `let`-bound trace definitions (e.g., `let P0 := prog`, `let σ3 := ...`,
  -- `let bs1L := encodeInt ...`, `let amRB := ...`, `let pRB0 := ...`) while keeping `Program`
  -- constants and `writeBytesToHeap`/`List.replicate` folded!
  for decl in lctx do
    if decl.isImplementationDetail then continue
    if let some val := decl.value? then
      let ty ← instantiateMVars decl.type
      if isTraceEqType ty && !seenFVars.contains decl.fvarId then
        seenFVars := seenFVars.insert decl.fvarId
        let eqPf ← mkCheckedDefEq decl.toExpr val
        if ty.isConstOf ``C11.MemState && val.isAppOfArity ``C11.MemState.mk 6 then
          memEqs := memEqs.push (decl.toExpr, val, eqPf)
        else
          thms ← addEq thms eqPf
  -- Emit projected equalities for `MemState` record chains (avoids duplicating `heap`!)
  for (fvar, rhs, pf) in memEqs do
    thms ← addMemStateProjectionEqs thms fvar rhs pf counter
  let defaultThms ← getSimpTheorems
  Simp.mkContext
    (config := { decide := true, failIfUnchanged := false })
    (simpTheorems := #[defaultThms, thms])
    (congrTheorems := ← getSimpCongrTheorems)

-- =========================================================================
-- Normalized Successor Extraction (never silently truncates blocked tails!)
-- =========================================================================

structure NormalizedSuccessors where
  entries   : Array (Expr × Expr)
  remainder : Expr
  complete  : Bool
  equality  : Expr
  deriving Inhabited

/-- Reduce `stepList e σ` to a `NormalizedSuccessors` record with completeness flag. -/
def simpStepListCached (ctx : Simp.Context) (simprocs : Simprocs) (e σ : Expr) :
    MetaM NormalizedSuccessors := do
  let stepCall ← mkAppM ``C11.stepList #[e, σ]
  let (res, _) ← Meta.simp stepCall ctx (simprocs := #[simprocs])
  let pf ← res.getProof
  let rhs := res.expr.consumeMData
  let mut items : Array (Expr × Expr) := #[]
  let mut cur := rhs
  while cur.isAppOfArity ``List.cons 3 do
    let pair := cur.getArg! 1
    let pW ← whnf pair
    if pW.isAppOfArity ``Prod.mk 4 then
      items := items.push (pW.getArg! 2, pW.getArg! 3)
    else
      break
    cur := cur.getArg! 2
  let complete := cur.isAppOf ``List.nil
  return { entries := items, remainder := cur, complete, equality := pf }

-- =========================================================================
-- Structured Diagnostics
-- =========================================================================

inductive TraceFail where
  | unsupportedGoal (msg : MessageData)
  | fuelExhausted (step : Nat) (expr : Expr)
  | stateBudgetExhausted (explored : Nat) (expr : Expr)
  | cannotNormalize (step : Nat) (rhs : Expr)
  | badBranch (step : Nat) (idx : Nat) (len : Nat)
  | incompletePath (step : Nat) (expr : Expr)
  | trailingChoices (step : Nat) (rest : List Nat) (expr : Expr)
  | noFault (step : Nat) (expr : Expr)
  | proofConstructionFailed (msg : MessageData)

def formatTraceFail : TraceFail → MessageData
  | .unsupportedGoal msg => msg
  | .fuelExhausted st e => m!"trace fuel exhausted at step {st}; remaining expression:\n{e}"
  | .stateBudgetExhausted n e => m!"trace search budget exhausted after exploring {n} state(s); last expression:\n{e}"
  | .cannotNormalize st rhs => m!"cannot normalize `stepList` at step {st}; residual term:\n{rhs}"
  | .badBranch st idx len => m!"requested successor {idx} does not exist at step {st} (only {len} successor(s))"
  | .incompletePath st e => m!"explicit branch path ended at step {st} before reaching a fault; expression:\n{e}"
  | .trailingChoices st rest e => m!"reached fault at step {st} with unused trailing branch index(es): {rest}; fault expression:\n{e}"
  | .noFault st e => m!"trace completed at step {st} without reaching a fault; expression:\n{e}"
  | .proofConstructionFailed msg => m!"proof construction failed: {msg}"

-- =========================================================================
-- Guided Bounded Search & Kernel-Checked Proof Replay
-- =========================================================================

/-- State key for deduplicating equivalent `(e, σ)` nodes during search. -/
def stateKey (e σ : Expr) : String :=
  s!"{e.hash}:{σ.hash}:{toString (e.approxDepth)}:{toString (σ.approxDepth)}"

/-- Build a kernel-checked `Language.NSteps` certificate along an explicit branch path. -/
partial def replayFaultPath (ctx : Simp.Context) (simprocs : Simprocs)
    (e σ : Expr) (choices : List Nat) (step : Nat) :
    MetaM (Except TraceFail (Nat × Expr × Expr)) := do
  let eW ← whnfHead e
  if eW.isAppOfArity ``C11.ExecExpr.fault 1 then
    if !choices.isEmpty then
      return .error (.trailingChoices step choices eW)
    let nilExec := mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.ExecExpr)
    let singleton := mkAppN (mkConst ``List.cons [.zero]) #[mkConst ``C11.ExecExpr, eW, nilExec]
    let pair ← mkAppM ``Prod.mk #[singleton, σ]
    let reflPf ← mkAppM ``Iris.ProgramLogic.Language.NSteps.refl #[pair]
    return .ok (0, σ, reflPf)
  match choices with
  | [] =>
    return .error (.incompletePath step eW)
  | idx :: rest =>
    let norm ← simpStepListCached ctx simprocs e σ
    if idx ≥ norm.entries.size then
      if norm.complete then
        if norm.entries.isEmpty then
          return .error (.noFault step eW)
        return .error (.badBranch step idx norm.entries.size)
      return .error (.cannotNormalize step norm.remainder)
    let (e', σ') := norm.entries[idx]!
    match ← replayFaultPath ctx simprocs e' σ' rest (step + 1) with
    | .error err => return .error err
    | .ok (nRest, σf, hRest) =>
      let pair ← mkAppM ``Prod.mk #[e', σ']
      let somePair ← mkAppM ``Option.some #[pair]
      let eqTy ← inferType norm.equality
      let some (_, _, rhs) := eqTy.eq?
        | throwError "expected equality proof from simpStepListCached"
      let getExpr ← mkAppM ``GetElem?.getElem? #[rhs, mkNatLit idx]
      let hGet ← mkCheckedDefEq getExpr somePair
      let hMem := mkAppN (mkConst ``C11.IrisLogic.mem_of_stepList_eq_getElem?)
        #[e, e', σ, σ', rhs, mkNatLit idx, norm.equality, hGet]
      let hStep ← mkAppM ``C11.IrisLogic.prim_of_mem_tac #[hMem]
      let hCons ← mkAppM ``Iris.ProgramLogic.Language.NSteps.cons #[hStep, hRest]
      return .ok (nRest + 1, σf, hCons)

/-- Build a kernel-checked `Language.NSteps` proof directly from cached transition edges
    (zero re-simplification!). -/
def buildNStepsFromEdges (edges : Array (Expr × Expr × Nat × NormalizedSuccessors))
    (eFinal σFinal : Expr) : MetaM (Nat × Expr × Expr) := do
  let eW ← whnfHead eFinal
  let nilExec := mkApp (mkConst ``List.nil [.zero]) (mkConst ``C11.ExecExpr)
  let singleton := mkAppN (mkConst ``List.cons [.zero]) #[mkConst ``C11.ExecExpr, eW, nilExec]
  let pairF ← mkAppM ``Prod.mk #[singleton, σFinal]
  let mut curPf ← mkAppM ``Iris.ProgramLogic.Language.NSteps.refl #[pairF]
  let mut curE := eW
  let mut curS := σFinal
  let mut count : Nat := 0
  let mut i := edges.size
  while i > 0 do
    i := i - 1
    let (e, σ, idx, norm) := edges[i]!
    let pair ← mkAppM ``Prod.mk #[curE, curS]
    let somePair ← mkAppM ``Option.some #[pair]
    let eqTy ← inferType norm.equality
    let some (_, _, rhs) := eqTy.eq?
      | throwError "expected equality proof from simpStepListCached"
    let getExpr ← mkAppM ``GetElem?.getElem? #[rhs, mkNatLit idx]
    let hGet ← mkCheckedDefEq getExpr somePair
    let hMem := mkAppN (mkConst ``C11.IrisLogic.mem_of_stepList_eq_getElem?)
      #[e, curE, σ, curS, rhs, mkNatLit idx, norm.equality, hGet]
    let hStep ← mkAppM ``C11.IrisLogic.prim_of_mem_tac #[hMem]
    curPf ← mkAppM ``Iris.ProgramLogic.Language.NSteps.cons #[hStep, curPf]
    curE := e
    curS := σ
    count := count + 1
  return (count, σFinal, curPf)

/-- Cached 3-tier bounded fault search returning a certified `(n, σf, NSteps)` proof:
    - Tier 1: Left-first greedy (`O(fuel)`), immediately taking any `.fault` successor.
    - Tier 2: Right-first greedy (`O(fuel)`), catching `nondetMalloc` fresh-alloc and
      divergent-left `spin() + 1/0` in linear time.
    - Tier 3: Bounded DFS with backtracking and visited-state deduplication (`maxNodes`),
      reusing the shared `NormalizedSuccessors` cache so no `(e, σ)` is simplified twice. -/
def searchFaultNSteps (ctx : Simp.Context) (simprocs : Simprocs)
    (e0 σ0 : Expr) (fuel : Nat) (maxNodes : Nat := 256) :
    MetaM (Except TraceFail (Nat × Expr × Expr)) := do
  let cacheRef ← IO.mkRef ({} : Std.HashMap String NormalizedSuccessors)
  let getSuccs (e σ : Expr) : MetaM NormalizedSuccessors := do
    let k := stateKey e σ
    if let some cached := (← cacheRef.get).get? k then
      return cached
    let norm ← simpStepListCached ctx simprocs e σ
    cacheRef.modify (·.insert k norm)
    return norm
  let findFaultIdx (norm : NormalizedSuccessors) : MetaM (Option Nat) := do
    for i in [0:norm.entries.size] do
      let succE ← whnfHead (norm.entries[i]!.1)
      if succE.isAppOfArity ``C11.ExecExpr.fault 1 then
        return some i
    return none
  let runGreedy (pickRight : Bool) : MetaM (Except TraceFail (Nat × Expr × Expr)) := do
    let mut edges : Array (Expr × Expr × Nat × NormalizedSuccessors) := #[]
    let mut curE := e0
    let mut curS := σ0
    let mut visited : Std.HashSet String := {}
    let mut depth : Nat := 0
    while true do
      let eW ← whnfHead curE
      if eW.isAppOfArity ``C11.ExecExpr.fault 1 then
        return .ok (← buildNStepsFromEdges edges eW curS)
      if depth ≥ fuel then
        return .error (.fuelExhausted depth eW)
      let k := stateKey eW curS
      if visited.contains k then
        return .error (.noFault depth eW)
      visited := visited.insert k
      let norm ← getSuccs curE curS
      if norm.entries.isEmpty then
        if norm.complete then
          return .error (.noFault depth eW)
        return .error (.cannotNormalize depth norm.remainder)
      if let some fi ← findFaultIdx norm then
        let (fE, fS) := norm.entries[fi]!
        edges := edges.push (curE, curS, fi, norm)
        return .ok (← buildNStepsFromEdges edges fE fS)
      let idx := if pickRight then norm.entries.size - 1 else 0
      let (nextE, nextS) := norm.entries[idx]!
      edges := edges.push (curE, curS, idx, norm)
      curE := nextE
      curS := nextS
      depth := depth + 1
    return .error (.noFault depth curE)
  -- Tier 1: Left-first greedy (`O(fuel)`)
  match ← runGreedy false with
  | .ok res => return .ok res
  | .error e1 =>
    -- Tier 2: Right-first greedy (`O(fuel)`, e.g. `nondetMalloc` fresh branch / `spin() + 1/0`)
    match ← runGreedy true with
    | .ok res => return .ok res
    | .error e2 =>
      -- Tier 3: Bounded DFS with backtracking and min-depth visited-state deduplication
      let exploredRef ← IO.mkRef (0 : Nat)
      let visitedRef ← IO.mkRef ({} : Std.HashMap String Nat)
      let lastErrRef ← IO.mkRef e1
      let _ := e2
      let rec dfs (e σ : Expr) (depth : Nat)
          (edges : Array (Expr × Expr × Nat × NormalizedSuccessors)) :
          MetaM (Option (Nat × Expr × Expr)) := do
        let eW ← whnfHead e
        if eW.isAppOfArity ``C11.ExecExpr.fault 1 then
          return some (← buildNStepsFromEdges edges eW σ)
        let k := stateKey eW σ
        if let some prevDepth := (← visitedRef.get)[k]? then
          if prevDepth ≤ depth then return none
        let exp ← exploredRef.get
        if exp ≥ maxNodes then
          lastErrRef.set (.stateBudgetExhausted exp eW)
          return none
        visitedRef.modify (·.insert k depth)
        exploredRef.set (exp + 1)
        if depth ≥ fuel then
          lastErrRef.set (.fuelExhausted depth eW)
          return none
        let norm ← getSuccs e σ
        if norm.entries.isEmpty then
          if norm.complete then
            lastErrRef.set (.noFault depth eW)
          else
            lastErrRef.set (.cannotNormalize depth norm.remainder)
          return none
        if let some fi ← findFaultIdx norm then
          let (fE, fS) := norm.entries[fi]!
          return some (← buildNStepsFromEdges (edges.push (e, σ, fi, norm)) fE fS)
        if !norm.complete then
          lastErrRef.set (.cannotNormalize depth norm.remainder)
        for i in [0:norm.entries.size] do
          let (e', σ') := norm.entries[i]!
          if let some res ← dfs e' σ' (depth + 1) (edges.push (e, σ, i, norm)) then
            return some res
        return none
      match ← dfs e0 σ0 0 #[] with
      | some res => return .ok res
      | none => return .error (← lastErrRef.get)

-- =========================================================================
-- Goal Parsing & Initialization Elimination
-- =========================================================================

/-- Introduce `∀`-quantifiers structurally without a fixed cap, stopping before `¬ adequate ...`. -/
def introUntilNot : TacticM Unit := do
  while true do
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    if t0.isAppOfArity ``Not 1 then break
    if t0.isForall then
      let (_, g1) ← g0.intro1
      replaceMainGoal [g1]
    else if t0.isLet then
      let (_, g1) ← g0.intro1
      replaceMainGoal [g1]
    else
      let tW ← g0.withContext do whnf t0
      if tW.isAppOfArity ``Not 1 then break
      if tW.isForall then
        let (_, g1) ← g0.intro1
        replaceMainGoal [g1]
      else
        break

/-- Parse and strictly validate `¬ adequate NotStuck e0 σ0 φ` over `C11`. -/
def parseFaultGoal? (g0 : MVarId) : MetaM (Except TraceFail (Expr × Expr × Expr)) := do
  let t0 ← instantiateMVars (← g0.getType)
  let tW ← if t0.isAppOfArity ``Not 1 then pure t0 else g0.withContext do whnf t0
  unless tW.isAppOfArity ``Not 1 do
    return .error (.unsupportedGoal m!"c11_fault_trace: expected goal `¬ adequate NotStuck e0 σ0 φ`, got:\n{tW}")
  let inner := (tW.getArg! 0).consumeMData
  unless inner.isAppOf ``Iris.ProgramLogic.adequate && inner.getAppArgs.size ≥ 9 do
    return .error (.unsupportedGoal m!"c11_fault_trace: expected `adequate` inside negation, got:\n{inner}")
  let args := inner.getAppArgs
  -- Validate stuckness is `Iris.Stuckness.NotStuck`!
  let s := args[5]!
  let sW ← g0.withContext do whnf s
  unless sW.isConstOf ``Iris.Stuckness.NotStuck do
    return .error (.unsupportedGoal m!"c11_fault_trace: only `Stuckness.NotStuck` is supported, got:\n{sW}")
  let e0 := args[6]!
  let σ0 := args[7]!
  let φ := args[8]!
  return .ok (e0, σ0, φ)

/-- Rewrite and eliminate the `initState P cfg = .ok σ0` (or reversed) hypothesis matching
    the goal's `σ0`, keeping `P` atomic. -/
def elimInitStateHyps : TacticM Unit := do
  let g0 ← getMainGoal
  let goalσ? ← match ← parseFaultGoal? g0 with
    | .ok (_, σg, _) => pure (some σg)
    | .error _ => pure none
  let found? ← g0.withContext do
    let lctx ← getLCtx
    let mut fallback : Option (FVarId × Expr × Expr × Expr × Bool) := none
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        let lhs := lhs.consumeMData
        let rhs := rhs.consumeMData
        let cand? :=
          if lhs.isAppOfArity ``C11.initState 2 && rhs.isAppOfArity ``Except.ok 3 then
            some (decl.fvarId, lhs.getArg! 0, lhs.getArg! 1, rhs.getArg! 2, false)
          else if rhs.isAppOfArity ``C11.initState 2 && lhs.isAppOfArity ``Except.ok 3 then
            some (decl.fvarId, rhs.getArg! 0, rhs.getArg! 1, lhs.getArg! 2, true)
          else none
        if let some cand@(_, _, _, σc, _) := cand? then
          if let some σg := goalσ? then
            if ← withTransparency .reducible (isDefEq σc σg) then
              return some cand
          else if fallback.isNone then
            fallback := some cand
    return fallback
  let some (hinitId, prog, cfg, σ0, isReversed) := found? | return ()
  let hinitInvPf ← g0.withContext do
    let hpf ← if isReversed then mkEqSymm (mkFVar hinitId) else pure (mkFVar hinitId)
    mkAppOptM ``C11.IrisLogic.initState_inv #[some prog, some cfg, some σ0, some hpf]
  let g1 ← g0.assert `_c11_σeq (← g0.withContext do inferType hinitInvPf) hinitInvPf
  let (σeqFVar, g2) ← g1.intro1
  let σeqId := mkIdent (← g2.withContext do σeqFVar.getUserName)
  replaceMainGoal [g2]
  if σ0.isFVar then
    try
      evalTactic (← `(tactic| subst $σeqId:ident))
    catch _ =>
      try evalTactic (← `(tactic| rw [$σeqId:ident])) catch _ => pure ()
  else
    try evalTactic (← `(tactic| rw [$σeqId:ident])) catch _ => pure ()

/-- Attempt to close the current main goal `¬ adequate NotStuck e0 σ0 φ`. -/
def tryCloseFaultGoal (fuel : Nat) (choices : Option (List Nat)) : TacticM (Except TraceFail Unit) := do
  let g0 ← getMainGoal
  match ← parseFaultGoal? g0 with
  | .error err => return .error err
  | .ok (e0, σ0, φ) =>
    let s ← saveState
    try
      let σ0W ← g0.withContext do whnf σ0
      let unwrapLetProg (p0 : Expr) : MetaM Expr := do
        let mut cur := (← instantiateMVars p0).consumeMData
        for _ in [0:8] do
          if cur.isFVar then
            if let some decl := (← getLCtx).find? cur.fvarId! then
              if let some v := decl.value? then
                cur := (← instantiateMVars v).consumeMData
                continue
          if cur.isAppOf ``C11.State.prog then
            let sArg := cur.getArg! 0
            if sArg.isFVar then
              if let some decl := (← getLCtx).find? sArg.fvarId! then
                if let some sv := decl.value? then
                  let sv := sv.consumeMData
                  if sv.isAppOfArity ``C11.State.mk 3 then
                    cur := sv.getArg! 0
                    continue
          break
        return cur
      let prog ←
        if σ0W.isAppOfArity ``C11.State.mk 3 then
          g0.withContext do unwrapLetProg (σ0W.getArg! 0)
        else
          g0.withContext do
            let p ← mkAppM ``C11.State.prog #[σ0]
            -- Try to resolve `σ0.prog` via local eqs first so `P` stays atomic
            let mut found := p
            for decl in ← getLCtx do
              if decl.isImplementationDetail then continue
              let ty ← instantiateMVars decl.type
              if let some (_, lhs, rhs) := ty.eq? then
                if ← withTransparency .reducible (isDefEq lhs p) then
                  found := rhs; break
                if ← withTransparency .reducible (isDefEq rhs p) then
                  found := lhs; break
            unwrapLetProg found
      let progLemmas ← g0.withContext do buildProgTraceLemmas prog
      let ctx ← g0.withContext do buildTraceSimpCtx progLemmas
      let simprocs ← buildTraceSimprocs
      let traceRes ← g0.withContext do
        match choices with
        | some cs => replayFaultPath ctx simprocs e0 σ0 cs 0
        | none => searchFaultNSteps ctx simprocs e0 σ0 fuel
      match traceRes with
      | .error err =>
        restoreState s
        return .error err
      | .ok (_, _, hNSteps) =>
        let pf ← g0.withContext do
          mkAppOptM ``C11.IrisLogic.not_adequate_of_nsteps_fault_tac
            #[none, none, none, none, none, some φ, some hNSteps]
        let pfTy ← g0.withContext do inferType pf
        let gTy ← g0.getType
        unless ← (g0.withContext do isDefEq pfTy gTy) do
          restoreState s
          return .error (.proofConstructionFailed m!"inferred type:\n{pfTy}\ndoes not match goal:\n{gTy}")
        g0.assign pf
        setGoals (← getGoals).tail!
        return .ok ()
    catch ex =>
      restoreState s
      return .error (.proofConstructionFailed ex.toMessageData)

syntax "c11_fault_trace" : tactic
syntax "c11_fault_trace" " [" term,* "]" : tactic
syntax "c11_fault_trace" "with_fuel" num : tactic

def elabFaultTrace (fuel : Nat) (choices : Option (List Nat)) : TacticM Unit := do
  introUntilNot
  elimInitStateHyps
  let g0 ← getMainGoal
  match ← parseFaultGoal? g0 with
  | .error err => throwError "{formatTraceFail err}"
  | .ok (_, σ0, _) =>
    match ← tryCloseFaultGoal fuel choices with
    | .ok () => return ()
    | .error firstErr =>
      -- Do NOT case-split `cfg` on explicit path errors, fuel exhaustion, or unsupported goals!
      let shouldSplitCfg :=
        match firstErr with
        | .cannotNormalize .. | .noFault .. | .stateBudgetExhausted .. => choices.isNone
        | _ => false
      unless shouldSplitCfg do
        g0.withContext do
          throwError "c11_fault_trace: {formatTraceFail firstErr}"
      let extractCfgSplitVar? (e : Expr) : Option (FVarId × Option Nat) :=
        let e := e.consumeMData
        if e.isFVar then some (e.fvarId!, none)
        else if e.isAppOfArity ``C11.Config.strictAliasing 1 &&
            (e.getArg! 0).consumeMData.isFVar then
          some ((e.getArg! 0).consumeMData.fvarId!, some 0)
        else if e.isAppOfArity ``C11.Config.nondetMalloc 1 &&
            (e.getArg! 0).consumeMData.isFVar then
          some ((e.getArg! 0).consumeMData.fvarId!, some 1)
        else none
      let splitFVarIds (gs0 : List MVarId) (fvs : List (FVarId × Option Nat)) : TacticM (List MVarId) := do
        let mut cur := gs0
        let mut seen : List (FVarId × Option Nat) := []
        for (fv, fieldIdx?) in fvs do
          if seen.contains (fv, fieldIdx?) then continue
          seen := (fv, fieldIdx?) :: seen
          let mut next : List MVarId := []
          for mg in cur do
            let hasFv ← mg.withContext do
              let lctx ← getLCtx
              return lctx.contains fv
            if !hasFv then
              next := next ++ [mg]
            else
              let isCfg ← mg.withContext do
                let fty ← whnf (← inferType (mkFVar fv))
                return fty.isConstOf ``C11.Config
              let subs ← mg.cases fv
              if isCfg then
                let idx := fieldIdx?.getD 0
                for cs in subs do
                  if idx < cs.fields.size && cs.fields[idx]!.isFVar then
                    let saSubs ← cs.mvarId.cases cs.fields[idx]!.fvarId!
                    next := next ++ saSubs.toList.map (·.mvarId)
                  else
                    next := next ++ [cs.mvarId]
              else
                next := next ++ subs.toList.map (·.mvarId)
          cur := next
        return cur
      let cfgExpr ← g0.withContext do whnf (← mkAppM ``C11.State.cfg #[σ0])
      let restGoals := (← getGoals).tail!
      let sSplit ← saveState
      setGoals [g0]
      let mut subgoals : List MVarId := []
      if let some fv := extractCfgSplitVar? cfgExpr then
        subgoals ← splitFVarIds [g0] [fv]
      else if cfgExpr.isAppOfArity ``C11.Config.mk 2 then
        let sa := (cfgExpr.getArg! 0).consumeMData
        let nm := (cfgExpr.getArg! 1).consumeMData
        let fvs := (extractCfgSplitVar? sa).toList ++ (extractCfgSplitVar? nm).toList
        if fvs.isEmpty then
          restoreState sSplit
          g0.withContext do
            throwError "c11_fault_trace: {formatTraceFail firstErr}"
        subgoals ← splitFVarIds [g0] fvs
      else
        restoreState sSplit
        g0.withContext do
          throwError "c11_fault_trace: {formatTraceFail firstErr}"
      let mut remaining : List MVarId := []
      let mut lastErr := firstErr
      for sg in subgoals do
        setGoals [sg]
        try evalTactic (← `(tactic| (dsimp only at *; simp_all; try contradiction))) catch _ => pure ()
        for g' in (← getGoals) do
          setGoals [g']
          match ← tryCloseFaultGoal fuel choices with
          | .ok () => continue
          | .error e1 =>
            lastErr := e1
            let extraFv? : Option FVarId ← (do
              match ← parseFaultGoal? g' with
              | .error _ => return none
              | .ok (_, σ', _) =>
                g'.withContext do
                  let cfg' ← mkAppM ``C11.State.cfg #[σ']
                  let saE ← whnf (← mkAppM ``C11.Config.strictAliasing #[cfg'])
                  if saE.isFVar then return some saE.fvarId!
                  let nmE ← whnf (← mkAppM ``C11.Config.nondetMalloc #[cfg'])
                  if nmE.isFVar then return some nmE.fvarId!
                  return none)
            match extraFv? with
            | none => remaining := remaining ++ [g']
            | some extraFv =>
              try
                let extraSubs ← g'.cases extraFv
                for ns in extraSubs do
                  setGoals [ns.mvarId]
                  try evalTactic (← `(tactic| (dsimp only at *; simp_all; try contradiction))) catch _ => pure ()
                  for ng' in (← getGoals) do
                    setGoals [ng']
                    match ← tryCloseFaultGoal fuel choices with
                    | .ok () => pure ()
                    | .error e2 =>
                      lastErr := e2
                      remaining := remaining ++ [ng']
              catch _ =>
                remaining := remaining ++ [g']
      if remaining.isEmpty then
        setGoals restGoals
      else
        restoreState sSplit
        throwError "c11_fault_trace: {formatTraceFail lastErr}"

elab_rules : tactic
  | `(tactic| c11_fault_trace) => elabFaultTrace 128 none
  | `(tactic| c11_fault_trace with_fuel $n:num) => elabFaultTrace n.getNat none
  | `(tactic| c11_fault_trace [ $idxs,* ]) => do
    let mut ns : List Nat := []
    for stx in idxs.getElems do
      let some k := stx.raw.isNatLit?
        | throwErrorAt stx "c11_fault_trace: branch index must be a natural number literal"
      ns := ns ++ [k]
    elabFaultTrace (ns.length + 1) (some ns)

end

end C11.IrisLogic
