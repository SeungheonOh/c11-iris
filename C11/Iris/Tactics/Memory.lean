module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step

@[expose] public section

/-!
# Memory, Heap, and Layout Tactics for C11 + Iris

Provides:
- `c11_load [h]` — locates `PointsTo`, `WritablePointsTo`, `Writable`, or `Var`
  in the Iris context (preserving hypothesis name) and steps `load` for both `WP`
  and read-only `WPΔ` (validating constructors and effect bounds).
- `c11_store [h]` — locates full (`q = 1`) `WritablePointsTo` or `Writable`
  (checking `isDefEq τi τi'`, `q = 1`, and `storeJoin` shape) and steps `store`.
- `c11_malloc` — wraps `wp_malloc_obj`, cleanly splitting into `null` and `success` branches.
- `c11_free` — handles `wp_free_null` and bundled `Freeable` via `wp_free_obj`.
-/

namespace C11.IrisLogic

public meta section

open Lean Elab Tactic Meta Qq Iris Iris.ProofMode

/-- Core implementation of `c11_load` supporting `PointsTo`, `WritablePointsTo`,
    `Writable`, and `Var`. -/
def elabC11Load (hName? : Option Name) : TacticM Unit := do
  runC11Wp `c11_load fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let (isWPΔ, δ?, E, eRaw, Φ, wpFnInstS?) := match kind with
      | .wp wpFn instWp s E e Φ => (false, none, E, e, Φ, some (wpFn, instWp, s))
      | .wpΔ δ E e Φ => (true, some δ, E, e, Φ, none)
    if isWPΔ then
      let δW ← whnf δ?.get!
      unless ← isDefEq δW (mkConst ``C11.Bound.readOnly) do
        throwIPMError "expected `Bound.readOnly` in `WPΔ` load, got {δW}"
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.resume 3 do
      throwIPMError "expected `ExecExpr.resume (Frame.expr _ (EItem.load _)) v ks`, got {e}"
    let k ← whnf (e.getArg! 0)
    unless k.isAppOfArity ``C11.Frame.expr 2 do
      throwIPMError "expected `Frame.expr` frame, got {k}"
    let a := k.getArg! 0
    let ei ← whnf (k.getArg! 1)
    unless ei.isAppOfArity ``C11.EItem.load 1 do
      throwIPMError "expected `EItem.load` redex, got {ei}"
    let τ := ei.getArg! 0
    let vPtr := e.getArg! 1
    let ks := e.getArg! 2
    let some p ← extractPtrVal? vPtr
      | throwIPMError "load address is not a concrete pointer value: {vPtr}"
    let found ← hyps.removeG false fun name vid pBool ty => do
      if let some target := hName? then
        if name != target then return none
      match ← matchSpatialRes? G p τ false ty with
      | some view => return some (name, vid, pBool, view)
      | none => return none
    let some ⟨(name, vid, pBool, view), eΔ'', hyps'', _, out', _, _, pfSplit⟩ := found
      | throwIPMError m!"cannot find `PointsTo`/`WritablePointsTo`/`Writable`/`Var` for pointer {p} and type {τ}"
    let lv := match view with
      | .pointsTo _ _ _ lv | .writablePointsTo _ _ _ lv | .writable _ lv | .var _ lv => lv
    let τW ← whnf τ
    let isInt := τW.isAppOfArity ``C11.CType.int 1
    let isPtr := τW.isAppOfArity ``C11.CType.ptr 2
    unless isInt || isPtr do
      throwIPMError "unsupported load type {τW} (expected `int` or `ptr`)"
    let lvW ← whnf lv
    unless lvW.isAppOfArity ``C11.LoadedVal.specified 1 do
      throwIPMError "loaded value is not `.specified _`: {lvW}"
    let ovW ← whnf (lvW.getArg! 0)
    if isInt then
      unless ovW.isAppOfArity ``C11.ObjVal.int 2 do
        throwIPMError "expected `ObjVal.int` inside loaded value, got {ovW}"
    else
      unless ovW.isAppOfArity ``C11.ObjVal.ptr 1 do
        throwIPMError "expected `ObjVal.ptr` inside loaded value, got {ovW}"
    let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
    let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi name vid pBool out'
    let ruleExpr ← (do
      match view with
      | .pointsTo am Eeff q _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_int) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_ptr) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_int) #[GF, hlc, G, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_ptr) #[GF, hlc, G, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
      | .writablePointsTo am Eeff q _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_wpt_int) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_wpt_ptr) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_wpt_int) #[GF, hlc, G, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_wpt_ptr) #[GF, hlc, G, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
      | .writable place _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_writable_int) #[GF, hlc, G, s, E, Φ, a, place, τW.getArg! 0, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_writable_ptr) #[GF, hlc, G, s, E, Φ, a, place, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_writable_int) #[GF, hlc, G, E, Φ, a, place, τW.getArg! 0, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_writable_ptr) #[GF, hlc, G, E, Φ, a, place, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks]
      | .var slot _ =>
        let htyPf ← mkEqRefl τ
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_var_int) #[GF, hlc, G, s, E, Φ, a, slot, τW.getArg! 0, ovW.getArg! 1, ks, htyPf]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_var_ptr) #[GF, hlc, G, s, E, Φ, a, slot, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks, htyPf]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_var_int) #[GF, hlc, G, E, Φ, a, slot, τW.getArg! 0, ovW.getArg! 1, ks, htyPf]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_var_ptr) #[GF, hlc, G, E, Φ, a, slot, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks, htyPf])
    let loadedVal ← mkAppM ``C11.Val.loaded #[lv]
    let eNext ← mkAppM ``C11.finish #[loadedVal, ks]
    let nextGoal : Q(IProp $GF) ←
      if isWPΔ then
        let δ := δ?.get!
        pure (mkAppN (mkConst ``C11.IrisLogic.WPΔ) #[GF, hlc, G, δ, E, eNext, Φ])
      else
        let (wpFn, instWp, s) := wpFnInstS?.get!
        pure (mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ])
    let pfCont ← addBIGoal hypsCont nextGoal
    let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
    let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
    let fullPf :=
      if isWPΔ then
        let δ := δ?.get!
        mkAppN (mkConst ``C11.IrisLogic.tac_c11_wpΔ_load_gen)
          #[GF, hlc, G, E, Φ, δ, ehyps, eΔ'', eΔ''', out', eRaw, eNext, ruleExpr, pfSplit, pfLater, pfCont']
      else
        let (_, _, s) := wpFnInstS?.get!
        mkAppN (mkConst ``C11.IrisLogic.tac_c11_load_gen)
          #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', out', eRaw, eNext, ruleExpr, pfSplit, pfLater, pfCont']
    mvar.assign fullPf
  runC11Norm

/-- Automatically locate `PointsTo`/`WritablePointsTo`/`Writable`/`Var` for the current `load` redex and step it. -/
syntax "c11_load" (colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| c11_load) => elabC11Load none
  | `(tactic| c11_load $h:ident) => elabC11Load (some h.getId)

/-- Core implementation of `c11_store` supporting `WritablePointsTo` (with `q = 1` check)
    and `Writable` (zero `StoreOK` side-condition goals!). -/
def elabC11Store (hName? : Option Name) : TacticM Unit := do
  runC11Wp `c11_store fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let .wp wpFn instWp s E eRaw Φ := kind
      | throwIPMError "`c11_store` requires a `WP` goal (stores are not allowed under read-only `WPΔ`)"
    let e ← whnfHead eRaw
    let (isUnseq, a, τ, vPtr, vVal, ks, hl?, hr?, pl?, pr?) ← (do
      if e.isAppOfArity ``C11.ExecExpr.unseq 8 then
        let l ← whnfHead (e.getArg! 0)
        let r ← whnfHead (e.getArg! 1)
        unless l.isAppOfArity ``C11.ExecExpr.val 1 && r.isAppOfArity ``C11.ExecExpr.val 1 do
          throwIPMError "expected value operands in `unseq` store, got {l}, {r}"
        let stTgt ← whnf (e.getArg! 7)
        unless stTgt.isAppOfArity ``Option.some 2 do
          throwIPMError "`unseq` has no store target"
        let pair ← whnf (stTgt.getArg! 1)
        unless pair.isAppOfArity ``Prod.mk 4 do
          throwIPMError "malformed store target {pair}"
        return (true, pair.getArg! 2, pair.getArg! 3, l.getArg! 0, r.getArg! 0, e.getArg! 4,
          some (e.getArg! 2), some (e.getArg! 3), some (e.getArg! 5), some (e.getArg! 6))
      else if e.isAppOfArity ``C11.ExecExpr.resume 3 then
        let k ← whnf (e.getArg! 0)
        unless k.isAppOfArity ``C11.Frame.expr 2 do
          throwIPMError "expected `Frame.expr` frame in store"
        let ei ← whnf (k.getArg! 1)
        unless ei.isAppOfArity ``C11.EItem.storeJoin 2 do
          throwIPMError "expected `EItem.storeJoin` redex, got {ei}"
        let histW ← whnf (ei.getArg! 1)
        unless ← isDefEq histW (mkConst ``C11.Footprint.empty) do
          throwIPMError "expected empty history footprint in `storeJoin`, got {histW}"
        let vTup ← whnf (e.getArg! 1)
        unless vTup.isAppOfArity ``C11.Val.tuple 1 do
          throwIPMError "expected `Val.tuple [p, v]` in `storeJoin`, got {vTup}"
        let vs ← whnf (vTup.getArg! 0)
        unless vs.isAppOfArity ``List.cons 3 do
          throwIPMError "expected 2-element tuple in `storeJoin`"
        let vPtr := vs.getArg! 1
        let vs2 ← whnf (vs.getArg! 2)
        unless vs2.isAppOfArity ``List.cons 3 do
          throwIPMError "expected 2-element tuple in `storeJoin`"
        let vs3 ← whnf (vs2.getArg! 2)
        unless vs3.isAppOf ``List.nil do
          throwIPMError "expected exactly 2 elements in `storeJoin` tuple"
        let vVal := vs2.getArg! 1
        return (false, k.getArg! 0, ei.getArg! 0, vPtr, vVal, e.getArg! 2, none, none, none, none)
      else
        throwIPMError "expected `unseq` store or `resume (storeJoin ...)` redex, got {e}")
    let some p ← extractPtrVal? vPtr
      | throwIPMError "store address is not a concrete pointer value: {vPtr}"
    -- Search Iris context for full (`q = 1`) `WritablePointsTo` or `Writable`
    let found ← hyps.removeG false fun name vid pBool ty => do
      if let some target := hName? then
        if name != target then return none
      if isTrue pBool then return none
      match ← matchSpatialRes? G p τ true ty with
      | some view@(.writablePointsTo ..) => return some (name, vid, view)
      | some view@(.writable ..) => return some (name, vid, view)
      | _ => return none
    let some ⟨(name, vid, view), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := found
      | throwIPMError m!"cannot find full (`q = 1`) `Writable` or `WritablePointsTo` for pointer {p} and type {τ}"
    let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
    let τW ← whnf τ
    let (isInt, newLv, intArgs?, ptrArgs?) ← (do
      if τW.isAppOfArity ``C11.CType.int 1 then
        let τi := τW.getArg! 0
        let some (τi', n) ← extractIntVal? vVal
          | throwIPMError "store value is not a concrete int value: {vVal}"
        unless ← isDefEq τi τi' do
          throwIPMError "store integer type mismatch: target has {τi}, value has {τi'}"
        let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        return (true, lv, some (τi, n), none)
      else if τW.isAppOfArity ``C11.CType.ptr 2 then
        let qual := τW.getArg! 0
        let pt := τW.getArg! 1
        let some tgt ← extractPtrVal? vVal
          | throwIPMError "store value is not a concrete pointer value: {vVal}"
        let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        return (false, lv, none, some (qual, pt, tgt))
      else
        throwIPMError "unsupported store type {τW} (expected `int` or `ptr`)")
    let newHyp : Q(IProp $GF) ← match view with
      | .writablePointsTo am Eeff _ _ =>
        pure (mkAppN (mkConst ``C11.IrisLogic.WritablePointsTo) #[GF, hlc, G, am, Eeff, p, τ, q(1 : Qp), newLv])
      | .writable place _ =>
        pure (mkAppN (mkConst ``C11.IrisLogic.Writable) #[GF, hlc, G, place, τ, newLv])
      | _ => throwIPMError "internal error: unexpected view in store"
    let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi name vid q(false) newHyp
    let loadedVal ← mkAppM ``C11.Val.loaded #[newLv]
    let eNext ← mkAppM ``C11.finish #[loadedVal, ks]
    let nextGoal : Q(IProp $GF) := mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ]
    let pfCont ← addBIGoal hypsCont nextGoal
    let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
    let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
    let solveOrGoal (m : Expr) : ProofModeM Unit := do
      let ty ← instantiateMVars (← inferType m)
      if let some pf ← proveDecide? ty then
        m.mvarId!.assign pf
        return ()
      let s ← saveState
      try
        let saved ← getGoals
        setGoals [m.mvarId!]
        evalTactic (← `(tactic| first
          | assumption
          | exact C11.IrisLogic.conflicts_empty_l _
          | exact C11.IrisLogic.declared_storeEff
          | (exact C11.IrisLogic.declared_notConst (by assumption))
          | (apply C11.IrisLogic.declared_notConst; rfl)
          | (simp only [c11_simp, C11.Footprint.conflicts, C11.Footprint.union, C11.Footprint.empty, List.nil_append, List.append_nil, List.any_nil, List.contains_nil, Bool.false_or, Bool.or_false]; first | decide | done)
          | (simp [C11.Footprint.conflicts, C11.Footprint.union, C11.Footprint.empty]; done)
          | (c11_arith; done)))
        let rem ← getGoals
        setGoals saved
        if rem.isEmpty then return ()
        restoreState s
      catch _ =>
        restoreState s
      addMVarGoal m.mvarId!
    let (lemName, prefixArgs) :=
      match view with
      | .writable place oldV =>
        if isUnseq then
          let hl := hl?.get!; let hr := hr?.get!; let pl := pl?.get!; let pr := pr?.get!
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_writable_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, τi, oldV, nVal, hl, hr, pl, pr, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_writable_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, qual, pt, tgt, oldV, hl, hr, pl, pr, ks])
        else
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_writable_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, τi, oldV, nVal, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_writable_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, qual, pt, tgt, oldV, ks])
      | .writablePointsTo am Eeff _ oldV =>
        if isUnseq then
          let hl := hl?.get!; let hr := hr?.get!; let pl := pl?.get!; let pr := pr?.get!
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, τi, oldV, nVal, hl, hr, pl, pr, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, tgt, qual, pt, oldV, hl, hr, pl, pr, ks])
        else
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, τi, oldV, nVal, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, tgt, qual, pt, oldV, ks])
      | _ => (``C11.IrisLogic.tac_c11_store_compat_int, #[])
    let applied := mkAppN (mkConst lemName) prefixArgs
    let remTy ← inferType applied
    let (sideMvars, _, _) ← forallMetaTelescope remTy
    let nSide := sideMvars.size
    sideMvars[nSide - 3]!.mvarId!.assign pfSplit
    sideMvars[nSide - 2]!.mvarId!.assign pfLater
    sideMvars[nSide - 1]!.mvarId!.assign pfCont'
    for i in [0:nSide - 3] do
      solveOrGoal sideMvars[i]!
    mvar.assign (mkAppN applied sideMvars)
  runC11Norm

/-- Automatically locate full `Writable` or `WritablePointsTo` for the current `store` redex and step it. -/
syntax "c11_store" (colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| c11_store) => elabC11Store none
  | `(tactic| c11_store $h:ident) => elabC11Store (some h.getId)

/-- Invoke `wp_malloc_obj`, cleanly splitting into the `null` and `success` branches. -/
macro "c11_malloc" : tactic =>
  `(tactic| (
    iapply C11.IrisLogic.wp_malloc_obj _ _ _ _ _
      (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith)
    iintro !>
    isplit))

/-- Free a heap pointer using `wp_free_null` or `wp_free_obj` (consuming `Freeable`). -/
macro "c11_free" h:specPat : tactic =>
  `(tactic| (
    first
    | (iapply C11.IrisLogic.wp_free_null; iintro !>; c11_norm)
    | (iapply C11.IrisLogic.wp_free_obj $$ $h; iintro !>; c11_norm)))

end

end C11.IrisLogic
