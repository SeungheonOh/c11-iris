module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step
public import C11.Iris.Tactics.Eval
public import C11.Iris.Tactics.Memory
public import C11.Iris.Tactics.Unseq

@[expose] public section

/-!
# Control-Flow, Variable-Lifecycle & Forward Symbolic Execution Tactics

Provides:
- `c11_bind_params [h1, ...]` / `c11_enter_fn` — binds function parameters into
  concrete-slot `Var` hypotheses (supporting mutable & `const` parameters) and
  enters the entry block with zero `hd*`/`ht*`/`hro*` boilerplate.
- `c11_alloc_locals [h1, ...]` — allocates scope declarations into concrete-slot
  `VarRaw` hypotheses.
- `c11_init [as H]` — locates `VarRaw` via `resolveFunLookupMeta?` and runs
  `wp_resume_initDecl_var`, upgrading `VarRaw` → `Var` in place.
- `c11_open_var H [as [Hl, Hw]]` / `c11_close_var Hl Hw as H` — splits/merges
  mutable `Var` ↔ `SlotLife ∗ Writable`.
- `c11_pop_scope` — pops departing scope's `Var`/`VarRaw` hypotheses.
- `c11_return` — pops remaining scopes/params and resumes the caller.
- `c11_loop <I>` — ergonomic single-header loop wrapper over `wp_header`.
- `c11_forward [fuel]` — bounded, cycle-safe straight-line symbolic executor
  that stops cleanly at symbolic branches, `malloc`, calls, loops, or missing ownership.
-/

namespace C11.IrisLogic

section ControlTacHelpers

open Iris Iris.BI Iris.ProgramLogic
open C11 (Activation ScopeId DeclId AllocId LiveScope Target Frame FunDef ExecExpr Val LoadedVal
  lookupFunById commonPrefixLen)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem tac_c11_pop_var {Δ Δ'' : IProp GF}
    (a : Activation) (sid : ScopeId) (sl : Slot)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (v : LoadedVal)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (sl.did, sl.aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes)
    (hsplit : Δ ⊢ Δ'' ∗ Var (GF := GF) sl v)
    (hcont : Δ'' ⊢ ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  iintro HΔ
  ihave ⟨HΔ'', Hvar⟩ := hsplit $$ HΔ
  iapply wp_transfer_pop_var a sid sl restSlots restScopes dst ks fdef targetScopes v hfn hscopes htgt hgt $$ Hvar
  iapply hcont $$ HΔ''

theorem tac_c11_pop_raw {Δ Δ'' : IProp GF}
    (a : Activation) (sid : ScopeId) (sl : Slot)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (sl.did, sl.aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes)
    (hsplit : Δ ⊢ Δ'' ∗ VarRaw (GF := GF) sl)
    (hcont : Δ'' ⊢ ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  iintro HΔ
  ihave ⟨HΔ'', Hraw⟩ := hsplit $$ HΔ
  iapply wp_transfer_pop_raw a sid sl restSlots restScopes dst ks fdef targetScopes hfn hscopes htgt hgt $$ Hraw
  iapply hcont $$ HΔ''

theorem tac_c11_pop_slot_fb {Δ Δ1 Δ'' : IProp GF}
    (a : Activation) (sid : ScopeId) (sl : Slot) (am : AllocMeta) (Eeff : C11.EffTypeState)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (hsz_pos : am.size > 0)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (sl.did, sl.aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes)
    (hsplit1 : Δ ⊢ Δ1 ∗ FullBlock (GF := GF) sl.aid am Eeff)
    (hsplit2 : Δ1 ⊢ Δ'' ∗ SlotLife (GF := GF) sl)
    (hcont : Δ'' ⊢ ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  iintro HΔ
  ihave ⟨HΔ1, Hfb⟩ := hsplit1 $$ HΔ
  ihave ⟨HΔ'', Hl⟩ := hsplit2 $$ HΔ1
  iapply wp_transfer_pop_slot a sid sl.did sl.aid restSlots restScopes dst ks fdef targetScopes
    sl.ty am Eeff hsz_pos hfn hscopes htgt hgt $$ [Hl] Hfb
  · iapply slotLife_to_stackAlloc $$ Hl
  · iapply hcont $$ HΔ''

theorem tac_c11_ret_var {Δ Δ'' : IProp GF}
    (a : Activation) (sl : Slot)
    (restParams : List (DeclId × AllocId)) (v : Val) (ks : List Frame)
    (fdef : FunDef) (lv : LoadedVal)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = [])
    (hparams : a.params = (sl.did, sl.aid) :: restParams)
    (hsplit : Δ ⊢ Δ'' ∗ Var (GF := GF) sl lv)
    (hcont : Δ'' ⊢ ▷ WP (ExecExpr.transfer { a with params := restParams } (.ret v) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.transfer a (.ret v) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  ihave ⟨HΔ'', Hvar⟩ := hsplit $$ HΔ
  iapply wp_transfer_ret_var a sl restParams v ks fdef lv hfn hscopes hparams $$ Hvar
  iapply hcont $$ HΔ''

theorem tac_c11_init_var {Δ Δ'' Δ''' : IProp GF}
    (a : Activation) (sl : Slot) (next : BlockId) (fdef : FunDef)
    (lv : LoadedVal) (newBs : List C11.MemByte) (ks : List Frame)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a sl.did = some sl.aid)
    (hty : C11.lookupDeclType fdef sl.did = some sl.ty)
    (henc : C11.encodeObj G.prog.tagEnv sl.ty lv = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv sl.ty)
    (hrep : C11.Represents G.prog.tagEnv sl.ty newBs lv)
    (hsplit : Δ ⊣⊢ Δ'' ∗ VarRaw (GF := GF) sl)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Var (GF := GF) sl lv ⊢ WP (ExecExpr.transfer a (.block next) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.stmt a (.initDecl sl.did next)) (.loaded lv) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ'', Hraw⟩
  iapply wp_resume_initDecl_var a sl next fdef lv newBs ks hfn hslot hty henc hlen_new hrep $$ Hraw
  have h1 : Δ'' ⊢ ▷ (Var (GF := GF) sl lv -∗ WP (ExecExpr.transfer a (.block next) ks) @ s; E {{ Φ }}) :=
    hlater.trans (later_mono (wand_intro hcont))
  iapply h1 $$ HΔ''

theorem tac_c11_open_var {Δ Δ' Q : IProp GF} (sl : Slot) (v : LoadedVal)
    (hro : sl.ro = false)
    (hsplit : Δ ⊣⊢ Δ' ∗ Var (GF := GF) sl v)
    (hcont : (Δ' ∗ SlotLife (GF := GF) sl) ∗ Writable (sl.place G.prog.tagEnv) sl.ty v ⊢ Q) :
    Δ ⊢ Q := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hv⟩
  icases (var_open_writable (GF := GF) hro).mp $$ Hv with ⟨Hl, Hw⟩
  iapply hcont
  iframe HΔ' Hl Hw

theorem tac_c11_close_var {Δ Δ' Q : IProp GF} (sl : Slot) (v : LoadedVal)
    (hro : sl.ro = false)
    (hsplit : Δ ⊣⊢ Δ' ∗ (SlotLife (GF := GF) sl ∗ Writable (sl.place G.prog.tagEnv) sl.ty v))
    (hcont : Δ' ∗ Var (GF := GF) sl v ⊢ Q) :
    Δ ⊢ Q := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hl, Hw⟩
  iapply hcont
  iframe HΔ'
  iapply (var_open_writable (GF := GF) hro).mpr
  iframe Hl Hw

end ControlTacHelpers

public meta section

open Lean Elab Tactic Meta Qq Iris Iris.ProofMode

/-- Derive a fresh `AllocId` name and `Var`/`VarRaw` name for a `DeclId` expression. -/
def mkSlotNames (prefixStr : String) (didE : Expr) (userName? : Option Name) : MetaM (Name × Name) := do
  let didW ← whnf didE
  let suffix := match didW.rawNatLit? with
    | some n => toString n
    | none => "x"
  let aidName ← mkFreshUserName (Name.mkSimple s!"aid_{suffix}")
  let hName ← match userName? with
    | some n => pure n
    | none => mkFreshUserName (Name.mkSimple s!"{prefixStr}_{suffix}")
  return (aidName, hName)

/-- Core implementation of `c11_bind_params` using `wp_bindParams_cons_slot`. -/
def elabC11BindParams (userNames : Array Name) : TacticM Unit := do
  let mut idx := 0
  while true do
    stripLaters
    let g0 ← getMainGoal
    let some (didE, constParamsE, remIsNil) ← g0.withContext do
      let t0 ← instantiateMVars (← g0.getType)
      let some irisG := parseIrisGoal? t0 | return none
      let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
      let e ← whnfHead eRaw
      unless e.isAppOfArity ``C11.ExecExpr.bindParams 6 do return none
      let rem ← whnf (e.getArg! 1)
      if rem.isAppOf ``List.nil then
        return some (mkNatLit 0, e.getArg! 5, true)
      unless rem.isAppOfArity ``List.cons 3 do return none
      let hd ← whnf (rem.getArg! 1)
      unless hd.isAppOfArity ``Prod.mk 4 do return none
      return some (hd.getArg! 2, e.getArg! 5, false)
      | break
    if remIsNil then
      evalTactic (← `(tactic| (iapply C11.IrisLogic.wp_bindParams_nil_any; iintro !>; c11_norm)))
      break
    let roStx ← g0.withContext do
      let roE ← whnf (← mkAppM ``List.contains #[constParamsE, didE])
      if roE.isConstOf ``Bool.true then `(true) else `(false)
    let userName? := if idx < userNames.size then some userNames[idx]! else none
    let (aidName, hName) ← g0.withContext do mkSlotNames "Hvar" didE userName?
    let aidId := mkIdent aidName
    let hId := mkIdent hName
    evalTactic (← `(tactic| (
      iapply C11.IrisLogic.wp_bindParams_cons_slot
        _ _ _ _ _ _ _ _ _ _ _ $roStx
        (by first | rfl | (simp only [c11_simp]; rfl))
        (by c11_arith)
        (by first | exact C11.IrisLogic.encodeObj_int_ok _ _ _ (by c11_arith)
                  | exact C11.IrisLogic.encodeObj_ptr_ok _ _ _ _
                  | (simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux]; done))
        (by c11_arith)
        (by first | exact C11.IrisLogic.represents_int_ok _ _ _ (by c11_arith)
                  | exact C11.IrisLogic.represents_ptr_ok _ _ _ _ (by c11_arith)
                  | c11_arith)
        (by first | rfl | decide)
      iintro !> %$aidId:ident $hId:ident
      c11_norm)))
    idx := idx + 1

/-- Core implementation of `c11_alloc_locals` using `wp_enterScope_cons_slot`. -/
def elabC11AllocLocals (userNames : Array Name) : TacticM Unit := do
  let mut idx := 0
  while true do
    stripLaters
    let g0 ← getMainGoal
    let some (didE, constDeclsE, remIsNil) ← g0.withContext do
      let t0 ← instantiateMVars (← g0.getType)
      let some irisG := parseIrisGoal? t0 | return none
      let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
      let e ← whnfHead eRaw
      unless e.isAppOfArity ``C11.ExecExpr.enterScope 7 do return none
      let rem ← whnf (e.getArg! 2)
      if rem.isAppOf ``List.nil then
        return some (mkNatLit 0, e.getArg! 6, true)
      unless rem.isAppOfArity ``List.cons 3 do return none
      let hd ← whnf (rem.getArg! 1)
      unless hd.isAppOfArity ``Prod.mk 4 do return none
      return some (hd.getArg! 2, e.getArg! 6, false)
      | break
    if remIsNil then
      let constDeclsStx ← g0.withContext do Term.exprToSyntax constDeclsE
      evalTactic (← `(tactic| (iapply C11.IrisLogic.wp_enterScope_nil _ _ _ _ _ $constDeclsStx; iintro !>; c11_norm)))
      break
    let roStx ← g0.withContext do
      let roE ← whnf (← mkAppM ``List.contains #[constDeclsE, didE])
      if roE.isConstOf ``Bool.true then `(true) else `(false)
    let userName? := if idx < userNames.size then some userNames[idx]! else none
    let (aidName, hName) ← g0.withContext do mkSlotNames "Hraw" didE userName?
    let aidId := mkIdent aidName
    let hId := mkIdent hName
    evalTactic (← `(tactic| (
      iapply C11.IrisLogic.wp_enterScope_cons_slot _ _ _ _ _ _ _ _ $roStx (by c11_arith) _ (by first | rfl | decide)
      iintro !> %$aidId:ident $hId:ident
      c11_norm)))
    idx := idx + 1

/-- Bind all remaining `bindParams` entries into concrete-slot `Var` hypotheses. -/
syntax "c11_bind_params" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| c11_bind_params) => elabC11BindParams #[]
  | `(tactic| c11_bind_params [$hs,*]) => elabC11BindParams (hs.getElems.map (·.getId))

/-- Allocate all remaining `enterScope` declarations into concrete-slot `VarRaw` hypotheses. -/
syntax "c11_alloc_locals" (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| c11_alloc_locals) => elabC11AllocLocals #[]
  | `(tactic| c11_alloc_locals [$hs,*]) => elabC11AllocLocals (hs.getElems.map (·.getId))

/-- Enter a function: bind all parameters, step CFG entry, and allocate initial scope locals. -/
syntax "c11_enter_fn" (" [" ident,* "]")? (" [" ident,* "]")? : tactic
elab_rules : tactic
  | `(tactic| c11_enter_fn) => do
    evalTactic (← `(tactic| (c11_norm; try c11_bind_params; try c11_cfg; try c11_alloc_locals; try c11_cfg)))
  | `(tactic| c11_enter_fn [$ps,*]) => do
    evalTactic (← `(tactic| (c11_norm; try c11_bind_params [$ps,*]; try c11_cfg; try c11_alloc_locals; try c11_cfg)))
  | `(tactic| c11_enter_fn [$ps,*] [$ls,*]) => do
    evalTactic (← `(tactic| (c11_norm; try c11_bind_params [$ps,*]; try c11_cfg; try c11_alloc_locals [$ls,*]; try c11_cfg)))

/-- Core implementation of `c11_init` upgrading `VarRaw` to `Var` via `tac_c11_init_var`. -/
def elabC11Init (asName? : Option Name) : TacticM Unit := do
  runC11Wp `c11_init fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let .wp wpFn instWp sWp E eRaw Φ := kind
      | throwIPMError "c11_init requires a `WP` goal"
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.resume 3 do
      throwIPMError m!"c11_init: expected `resume (initDecl did next) v ks`, got {e}"
    let k ← whnf (e.getArg! 0)
    unless k.isAppOfArity ``C11.Frame.stmt 2 do
      throwIPMError m!"c11_init: expected `Frame.stmt`, got {k}"
    let a := k.getArg! 0
    let sk ← whnf (k.getArg! 1)
    unless sk.isAppOfArity ``C11.StmtCont.initDecl 2 do
      throwIPMError m!"c11_init: expected `StmtCont.initDecl`, got {sk}"
    let did := sk.getArg! 0
    let next := sk.getArg! 1
    let vRaw := e.getArg! 1
    let ks := e.getArg! 2
    let some (fdef, hfn) ← resolveFnPair? G a
      | throwIPMError "c11_init: cannot resolve function lookup for current activation"
    let slotOpt ← whnf (← mkAppM ``C11.lookupSlot #[a, did])
    unless slotOpt.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_init: `lookupSlot a {did}` did not reduce to `some aid`, got {slotOpt}"
    let aid := slotOpt.getArg! 1
    let found ← hyps.removeG false fun name vid pBool ty => do
      if isTrue pBool then return none
      let tyW := ty.consumeMData
      if tyW.isAppOfArity ``C11.IrisLogic.VarRaw 4 then
        let sl := tyW.getArg! 3
        let slAid ← whnf (← mkProjection sl `aid)
        if ← isDefEq slAid aid then
          return some (name, vid, sl)
      return none
    let some ⟨(oldName, vid, sl), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := found
      | throwIPMError m!"c11_init: cannot find `VarRaw` for ({did}, {aid})"
    let slTy ← whnf (← mkProjection sl `ty)
    let (lv, newBs, isInt, intArgs?, ptrArgs?) ← (do
      if slTy.isAppOfArity ``C11.CType.int 1 then
        let τi := slTy.getArg! 0
        let some (τi', n) ← extractIntVal? vRaw
          | throwIPMError m!"c11_init: initializer is not a concrete int value: {vRaw}"
        unless ← isDefEq τi τi' do
          throwIPMError m!"c11_init: int type mismatch ({τi} vs {τi'})"
        let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        let bs ← mkAppM ``C11.encodeInt #[τi, n]
        return (lv, bs, true, some (τi, n), none)
      else if slTy.isAppOfArity ``C11.CType.ptr 2 then
        let qual := slTy.getArg! 0
        let pt := slTy.getArg! 1
        let some tgt ← extractPtrVal? vRaw
          | throwIPMError m!"c11_init: initializer is not a concrete pointer value: {vRaw}"
        let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        let bs ← mkAppM ``C11.encodePtr #[tgt]
        return (lv, bs, false, none, some (qual, pt, tgt))
      else
        throwIPMError m!"c11_init: unsupported local type {slTy}")
    let gTy ← whnf (← inferType G)
    let gTyArgs := gTy.getAppArgs
    let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
    let te ← mkAppM ``C11.Program.tagEnv #[gProg]
    let hslot ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.lookupSlot #[a, ← mkProjection sl `did]) (← mkAppM ``Option.some #[← mkProjection sl `aid]))
    solveEvalSideOrGoal hslot
    let hty ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.lookupDeclType #[fdef, ← mkProjection sl `did]) (← mkAppM ``Option.some #[← mkProjection sl `ty]))
    solveEvalSideOrGoal hty
    let henc ← if isInt then
        let (τi, n) := intArgs?.get!
        applyWithSides ``C11.IrisLogic.encodeObj_int_ok #[some te, some τi, some n]
      else
        let (qual, pt, tgt) := ptrArgs?.get!
        mkAppOptM ``C11.IrisLogic.encodeObj_ptr_ok #[some te, some qual, some pt, some tgt]
    let hlenTy ← mkEq (← mkAppM ``List.length #[newBs]) (← mkAppM ``C11.sizeof #[te, slTy])
    let hlen ← mkFreshExprMVar hlenTy
    solveEvalSideOrGoal hlen
    let hrep ← if isInt then
        let (τi, n) := intArgs?.get!
        applyWithSides ``C11.IrisLogic.represents_int_ok #[some te, some τi, some n]
      else
        let (qual, pt, tgt) := ptrArgs?.get!
        let hsz ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.sizeof #[te, slTy]) (mkNatLit 8))
        solveEvalSideOrGoal hsz
        mkAppOptM ``C11.IrisLogic.represents_ptr_ok #[some te, some qual, some pt, some tgt, some hsz]
    let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
    let newName : Name := match asName? with
      | some n => n
      | none =>
        let s := oldName.toString
        if s.startsWith "Hraw" then
          Name.mkSimple ("Hvar" ++ s.drop 4)
        else
          oldName
    let newHyp : Q(IProp $GF) ← pure (mkAppN (mkConst ``C11.IrisLogic.Var) #[GF, hlc, G, sl, lv])
    let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi newName vid q(false) newHyp
    let tgtBlock ← mkAppM ``C11.Target.block #[next]
    let eNext ← mkAppM ``C11.ExecExpr.transfer #[a, tgtBlock, ks]
    let ipropGF ← mkAppM ``Iris.IProp #[GF]
    let nextGoal : Q(IProp $GF) :=
      mkAppN wpFn #[ipropGF, mkConst ``C11.ExecExpr, mkConst ``C11.Val,
        mkConst ``Iris.Stuckness, instWp, sWp, E, eNext, Φ]
    let pfCont ← addBIGoal hypsCont nextGoal
    let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
    let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
    let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_init_var
      #[some GF, some hlc, some G, some sWp, some E, some Φ, some ehyps, some eΔ'', some eΔ''',
        some a, some sl, some next, some fdef, some lv, some newBs, some ks,
        some hfn, some hslot, some hty, some henc, some hlen, some hrep,
        some pfSplit, some pfLater, some pfCont']
    mvar.assign pf
  runC11Norm

/-- Initialize a local `VarRaw` declaration into `Var` in place. -/
syntax "c11_init" (" as " ident)? : tactic
elab_rules : tactic
  | `(tactic| c11_init) => elabC11Init none
  | `(tactic| c11_init as $h:ident) => elabC11Init (some h.getId)

/-- Open a mutable `Var sl v` into `SlotLife sl` and `Writable (sl.place ...) sl.ty v`. -/
syntax "c11_open_var " ident " as " "[" ident ", " ident "]" : tactic
elab_rules : tactic
  | `(tactic| c11_open_var $hv:ident as [$hl:ident, $hw:ident]) => do
    ProofModeM.runTactic `c11_open_var fun mvar {u, prop, bi, e := ehyps, hyps, goal, ..} => do
      let .defEq _ ← isLevelDefEqQ u 0 | throwIPMError "expected IProp"
      let ~q(IProp $GF) := prop | throwIPMError "expected IProp"
      let ~q(UPred.instBIUPred) := bi | throwIPMError "expected UPred.instBIUPred"
      let found ← hyps.removeG false fun name _ pBool ty => do
        if name != hv.getId then return none
        if isTrue pBool then return none
        let tyW := ty.consumeMData
        if tyW.isAppOfArity ``C11.IrisLogic.Var 5 then
          let args := tyW.getAppArgs
          return some (args[1]!, args[2]!, args[3]!, args[4]!)
        return none
      let some ⟨(hlc, G, sl, v), eΔ', hyps', _, _, _, _, pfSplit⟩ := found
        | throwIPMError m!"c11_open_var: hypothesis `{hv.getId}` is not a `Var`"
      let slRo ← whnf (← mkAppM ``C11.IrisLogic.Slot.ro #[sl])
      let hroPf ←
        if ← isDefEq slRo (mkConst ``Bool.false) then
          mkEqRefl (mkConst ``Bool.false)
        else
          let hroTy ← mkEq slRo (mkConst ``Bool.false)
          let mut found? : Option Expr := none
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let dty ← instantiateMVars decl.type
            if ← withTransparency .reducible (isDefEq dty hroTy) then
              found? := some decl.toExpr; break
            if let some (_, dl, dr) := dty.eq? then
              if (← isDefEq dr slRo) && (← isDefEq dl (mkConst ``Bool.false)) then
                found? := some (← mkEqSymm decl.toExpr); break
          match found? with
          | some pf => pure pf
          | none => throwIPMError m!"c11_open_var: variable slot `{sl}` is read-only (`const`) or `sl.ro = false` is not in scope"
      let gTy ← whnf (← inferType G)
      let gTyArgs := gTy.getAppArgs
      let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
      let te ← mkAppM ``C11.Program.tagEnv #[gProg]
      let place ← whnf (← mkAppM ``C11.IrisLogic.Slot.place #[sl, te])
      let slTy ← whnf (← mkAppM ``C11.IrisLogic.Slot.ty #[sl])
      let lifeHyp : Q(IProp $GF) ← pure (mkAppN (mkConst ``C11.IrisLogic.SlotLife) #[GF, hlc, G, sl])
      let wrHyp : Q(IProp $GF) ← pure (mkAppN (mkConst ``C11.IrisLogic.Writable) #[GF, hlc, G, place, slTy, v])
      let vid1 ← mkFreshIVarId false
      let vid2 ← mkFreshIVarId false
      let ⟨_, hyps1, pfAdd1⟩ := hyps'.add bi hl.getId vid1 q(false) lifeHyp
      let ⟨_, hyps2, pfAdd2⟩ := hyps1.add bi hw.getId vid2 q(false) wrHyp
      let mCont ← addBIGoal hyps2 goal
      let pfAdd1Mp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd1]
      let pfAdd2Mp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd2]
      let pfWrRfl ← mkAppOptM ``Iris.BI.BIBase.Entails.rfl #[none, none, some wrHyp]
      let pfCongr ← mkAppM ``Iris.BI.sep_mono #[pfAdd1Mp, pfWrRfl]
      let pfStep1 ← mkAppM ``Iris.BI.Entails.trans #[pfAdd2Mp, mCont]
      let pfStep2 ← mkAppM ``Iris.BI.Entails.trans #[pfCongr, pfStep1]
      let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_open_var
        #[some GF, some hlc, some G, some ehyps, some eΔ', some goal, some sl, some v,
          some hroPf, some pfSplit, some pfStep2]
      mvar.assign pf
    runC11Norm

/-- Close `SlotLife sl` and `Writable (sl.place ...) sl.ty v` back into `Var sl v`. -/
syntax "c11_close_var " ident ident " as " ident : tactic
elab_rules : tactic
  | `(tactic| c11_close_var $hl:ident $hw:ident as $hv:ident) => do
    ProofModeM.runTactic `c11_close_var fun mvar {u, prop, bi, e := ehyps, hyps, goal, ..} => do
      let .defEq _ ← isLevelDefEqQ u 0 | throwIPMError "expected IProp"
      let ~q(IProp $GF) := prop | throwIPMError "expected IProp"
      let ~q(UPred.instBIUPred) := bi | throwIPMError "expected UPred.instBIUPred"
      let found1 ← hyps.removeG false fun name _ pBool ty => do
        if name != hl.getId then return none
        if isTrue pBool then return none
        let tyW := ty.consumeMData
        if tyW.isAppOfArity ``C11.IrisLogic.SlotLife 4 then
          let args := tyW.getAppArgs
          return some (args[1]!, args[2]!, args[3]!)
        return none
      let some ⟨(hlc, G, sl), eΔ1, hyps1, _, outLife, _, _, pfSplit1⟩ := found1
        | throwIPMError m!"c11_close_var: hypothesis `{hl.getId}` is not a `SlotLife`"
      let found2 ← hyps1.removeG false fun name _ pBool ty => do
        if name != hw.getId then return none
        if isTrue pBool then return none
        let tyW := ty.consumeMData
        if tyW.isAppOfArity ``C11.IrisLogic.Writable 6 then
          let args := tyW.getAppArgs
          return some args[5]!
        return none
      let some ⟨v, eΔ2, hyps2, _, outWr, _, _, pfSplit2⟩ := found2
        | throwIPMError m!"c11_close_var: hypothesis `{hw.getId}` is not a `Writable`"
      let slRo ← whnf (← mkAppM ``C11.IrisLogic.Slot.ro #[sl])
      let hroPf ←
        if ← isDefEq slRo (mkConst ``Bool.false) then
          mkEqRefl (mkConst ``Bool.false)
        else
          let hroTy ← mkEq slRo (mkConst ``Bool.false)
          let mut found? : Option Expr := none
          for decl in ← getLCtx do
            if decl.isImplementationDetail then continue
            let dty ← instantiateMVars decl.type
            if ← withTransparency .reducible (isDefEq dty hroTy) then
              found? := some decl.toExpr; break
            if let some (_, dl, dr) := dty.eq? then
              if (← isDefEq dr slRo) && (← isDefEq dl (mkConst ``Bool.false)) then
                found? := some (← mkEqSymm decl.toExpr); break
          match found? with
          | some pf => pure pf
          | none => throwIPMError m!"c11_close_var: variable slot `{sl}` is read-only (`const`) or `sl.ro = false` is not in scope"
      let pfBoth ← mkAppOptM ``C11.IrisLogic.bi_split_append
        #[some GF, some ehyps, some eΔ1, some eΔ2, some outLife, some outWr,
          some pfSplit1, some pfSplit2]
      let varHyp : Q(IProp $GF) ← pure (mkAppN (mkConst ``C11.IrisLogic.Var) #[GF, hlc, G, sl, v])
      let vid ← mkFreshIVarId false
      let ⟨_, hypsCont, pfAdd⟩ := hyps2.add bi hv.getId vid q(false) varHyp
      let pfCont ← addBIGoal hypsCont goal
      let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd], pfCont]
      let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_close_var
        #[some GF, some hlc, some G, some ehyps, some eΔ2, some goal, some sl, some v,
          some hroPf, some pfBoth, some pfCont']
      mvar.assign pf
    runC11Norm

/-- Ergonomic single-header loop rule over `wp_header_ks` / `wp_header` (works inside callees too!). -/
syntax "c11_loop " term : tactic
elab_rules : tactic
  | `(tactic| c11_loop $inv:term) => do
    evalTactic (← `(tactic| (first
      | iapply (C11.IrisLogic.wp_header _ _ $inv)
      | iapply (C11.IrisLogic.wp_header_ks _ _ _ $inv))))

/-- Match a `Var sl lv` or `VarRaw sl` spatial hypothesis against `(did, aid)`. -/
def matchSlotRes? (_did aid : Expr) (ty : Expr) : MetaM (Option (Bool × Expr × Option Expr)) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``C11.IrisLogic.Var 5 then
    let sl := ty.getArg! 3
    let lv := ty.getArg! 4
    let slAid ← whnf (← mkProjection sl `aid)
    if ← isDefEq slAid aid then
      return some (false, sl, some lv)
    return none
  else if ty.isAppOfArity ``C11.IrisLogic.VarRaw 4 then
    let sl := ty.getArg! 3
    let slAid ← whnf (← mkProjection sl `aid)
    if ← isDefEq slAid aid then
      return some (true, sl, none)
    return none
  return none

/-- Solve a pure side condition of `tac_c11_pop_*` / `tac_c11_ret_var`. -/
def solveControlSide? (m : Expr) : TacticM Bool := do
  let ty ← instantiateMVars (← inferType m)
  if let some pf ← proveDecide? ty then
    m.mvarId!.assign pf
    return true
  let s ← saveState
  try
    let saved ← getGoals
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| first
      | assumption
      | rfl
      | (simp only [*, c11_simp, C11.Activation.scopePath, C11.commonPrefixLen, List.length_cons, List.length_nil, List.map_cons, List.map_nil]; first | rfl | decide | omega | done)
      | (simp [C11.Activation.scopePath, C11.commonPrefixLen]; first | decide | omega | done)))
    let rem ← getGoals
    setGoals saved
    if rem.isEmpty then return true
    restoreState s
    return false
  catch _ =>
    restoreState s
    return false

/-- Match a `SlotLife sl` spatial hypothesis against `aid`. -/
def matchSlotLife? (aid : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``C11.IrisLogic.SlotLife 4 then
    let sl := ty.getArg! 3
    let slAid ← whnf (← mkProjection sl `aid)
    if ← isDefEq slAid aid then
      return some sl
  return none

/-- Match a `FullBlock aid am Eeff` spatial hypothesis against `aid`. -/
def matchFullBlock? (aid : Expr) (ty : Expr) : MetaM (Option (Expr × Expr)) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``C11.IrisLogic.FullBlock 6 then
    let fbAid := ty.getArg! 3
    if ← isDefEq fbAid aid then
      return some (ty.getArg! 4, ty.getArg! 5)
  return none

/-- Pop one slot (`Var`, `VarRaw`, or `(SlotLife, FullBlock)`) from the top scope of `ExecExpr.transfer a dst ks`. -/
def elabC11PopSlot : TacticM Bool := do
  stripLaters
  let g0 ← getMainGoal
  let some (did, aid, G, a) ← g0.withContext do
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | return none
    let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.transfer 3 do return none
    let a ← whnf (e.getArg! 0)
    let scopes ← whnf (← mkProjection a `scopes)
    unless scopes.isAppOfArity ``List.cons 3 do return none
    let topScope ← whnf (scopes.getArg! 1)
    let slots ← whnf (← mkProjection topScope `slots)
    unless slots.isAppOfArity ``List.cons 3 do return none
    let pair ← whnf (slots.getArg! 1)
    unless pair.isAppOfArity ``Prod.mk 4 do return none
    let some G ← extractC11GSFromGoal? irisG.goal | return none
    return some (pair.getArg! 2, pair.getArg! 3, G, a)
    | return false
  withFunLookup G a do
    let s ← saveState
    try
      runC11Wp `c11_pop_scope fun mvar {bi := _bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
        let .wp wpFn instWp sWp E eW Φ := kind
          | throwIPMError "expected `WP` goal"
        let eW' ← whnfHead eW
        let aW ← whnf (eW'.getArg! 0)
        let dstW := eW'.getArg! 1
        let ksW := eW'.getArg! 2
        let found ← hyps.removeG false fun _name _vid _pBool ty =>
          matchSlotRes? did aid ty
        let scopesW ← whnf (← mkProjection aW `scopes)
        let topScopeW ← whnf (scopesW.getArg! 1)
        let restScopesW := scopesW.getArg! 2
        let sidW ← mkProjection topScopeW `id
        let slotsW ← whnf (← mkProjection topScopeW `slots)
        let restSlotsW := slotsW.getArg! 2
        let aNext ← mkAppM ``C11.Activation.mk
          #[← mkProjection aW `fn,
            ← mkAppM ``List.cons #[← mkAppM ``C11.LiveScope.mk #[sidW, restSlotsW], restScopesW],
            ← mkProjection aW `params]
        let eNext ← mkAppM ``C11.ExecExpr.transfer #[aNext, dstW, ksW]
        let wpNext : Q(IProp $GF) :=
          mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val,
            mkConst ``Iris.Stuckness, instWp, sWp, E, eNext, Φ]
        let laterGoal : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.later #[wpNext]
        let solvePopSides := fun (sl : Expr) => do
          let fdef ← mkFreshExprMVar (mkConst ``C11.FunDef)
          let targetScopes ← mkFreshExprMVar (mkApp (mkConst ``List [Level.zero]) (mkConst ``C11.ScopeId))
          let hfnTy ← mkEq
            (← mkAppM ``Option.bind #[← mkProjection aW `fn, mkApp (mkConst ``C11.lookupFunById) (← mkAppOptM ``C11.IrisLogic.C11GS.prog #[some hlc, some GF, some G])])
            (← mkAppM ``Option.some #[fdef])
          let hfn ← mkFreshExprMVar hfnTy
          unless ← solveControlSide? hfn do throwIPMError "could not solve hfn"
          let hscopesTy ← mkEq (← mkProjection aW `scopes)
            (← mkAppM ``List.cons
              #[← mkAppM ``C11.LiveScope.mk #[sidW, ← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[← mkProjection sl `did, ← mkProjection sl `aid], restSlotsW]],
                restScopesW])
          let hscopes ← mkFreshExprMVar hscopesTy
          unless ← solveControlSide? hscopes do throwIPMError "could not solve hscopes"
          let htgt ← mkFreshExprMVar (← do
            let optList := mkApp (mkConst ``Option [Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``C11.ScopeId))
            let motive := Expr.lam `_t (mkConst ``C11.Target) optList .default
            let blockCase ← withLocalDeclD `pc (mkConst ``C11.BlockId) fun pc => do
              let blk ← mkAppM ``getElem? #[← mkProjection fdef `blocks, pc]
              let sc ← mkAppM ``Option.map #[mkConst ``C11.Block.scopes, blk]
              mkLambdaFVars #[pc] sc
            let retCase := Expr.lam `_v (mkConst ``C11.Val)
              (mkApp (mkApp (mkConst ``Option.some [Level.zero]) (mkApp (mkConst ``List [Level.zero]) (mkConst ``C11.ScopeId)))
                (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.ScopeId))) .default
            let matchExpr := mkAppN (mkConst ``C11.Target.casesOn [Level.succ Level.zero]) #[motive, dstW, blockCase, retCase]
            mkEq matchExpr (← mkAppM ``Option.some #[targetScopes]))
          unless ← solveControlSide? htgt do throwIPMError "could not solve htgt"
          let hgtTy ← mkAppM ``GT.gt
            #[← mkAppM ``List.length #[← mkProjection aW `scopes],
              ← mkAppM ``C11.commonPrefixLen #[← mkAppM ``C11.Activation.scopePath #[aW], targetScopes]]
          let hgt ← mkFreshExprMVar hgtTy
          unless ← solveControlSide? hgt do throwIPMError "could not solve hgt"
          return (fdef, targetScopes, hfn, hscopes, htgt, hgt)
        match found with
        | some ⟨(isRaw, sl, lv?), eΔ'', hyps'', _, _, _, _, pfSplit⟩ =>
          let pfCont ← addBIGoal hyps'' laterGoal
          let (fdef, targetScopes, hfn, hscopes, htgt, hgt) ← solvePopSides sl
          let pfSplitMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfSplit]
          let pf ← if isRaw then
            mkAppOptM ``C11.IrisLogic.tac_c11_pop_raw
              #[some GF, some hlc, some G, some sWp, some E, some Φ, some ehyps, some eΔ'',
                some aW, some sidW, some sl, some restSlotsW, some restScopesW, some dstW, some ksW,
                some fdef, some targetScopes, some hfn, some hscopes, some htgt, some hgt,
                some pfSplitMp, some pfCont]
          else
            mkAppOptM ``C11.IrisLogic.tac_c11_pop_var
              #[some GF, some hlc, some G, some sWp, some E, some Φ, some ehyps, some eΔ'',
                some aW, some sidW, some sl, some restSlotsW, some restScopesW, some dstW, some ksW,
                some fdef, some targetScopes, some lv?.get!, some hfn, some hscopes, some htgt, some hgt,
                some pfSplitMp, some pfCont]
          mvar.assign pf
        | none =>
          -- Fallback: pop `(SlotLife sl, FullBlock sl.aid am Eeff)` via `wp_transfer_pop_slot`.
          let some ⟨(am, Eeff), eΔ1, hyps1, _, _, _, _, pfSplit1⟩ ←
              hyps.removeG false fun _name _vid _pBool ty => matchFullBlock? aid ty
            | throwIPMError m!"cannot find `Var`/`VarRaw` or `(SlotLife, FullBlock)` for slot ({did}, {aid})"
          let some ⟨sl, eΔ2, hyps2, _, _, _, _, pfSplit2⟩ ←
              hyps1.removeG false fun _name _vid _pBool ty => matchSlotLife? aid ty
            | throwIPMError m!"cannot find `SlotLife` for slot ({did}, {aid})"
          let pfCont ← addBIGoal hyps2 laterGoal
          let (fdef, targetScopes, hfn, hscopes, htgt, hgt) ← solvePopSides sl
          let hszPosTy ← mkAppM ``GT.gt #[← mkProjection am `size, mkNatLit 0]
          let hszPos ← mkFreshExprMVar hszPosTy
          unless ← solveControlSide? hszPos do
            let saved ← getGoals
            setGoals [hszPos.mvarId!]
            let ok ← tryTac (← `(tactic| c11_arith))
            setGoals saved
            unless ok do throwIPMError "could not prove `am.size > 0` for `FullBlock` slot pop"
          let pfS1 ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfSplit1]
          let pfS2 ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfSplit2]
          let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_pop_slot_fb
            #[some GF, some hlc, some G, some sWp, some E, some Φ, some ehyps, some eΔ1, some eΔ2,
              some aW, some sidW, some sl, some am, some Eeff, some restSlotsW, some restScopesW,
              some dstW, some ksW, some fdef, some targetScopes, some hszPos,
              some hfn, some hscopes, some htgt, some hgt, some pfS1, some pfS2, some pfCont]
          mvar.assign pf
      stripLaters
      let _ ← tryTac (← `(tactic| c11_norm))
      return true
    catch _ =>
      restoreState s
      return false

/-- Release one parameter (`Var`) from `ExecExpr.transfer a (.ret v) ks`. -/
def elabC11RetParam : TacticM Bool := do
  stripLaters
  let g0 ← getMainGoal
  let some (did, aid, G, a) ← g0.withContext do
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | return none
    let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.transfer 3 do return none
    let dst ← whnf (e.getArg! 1)
    unless dst.isAppOfArity ``C11.Target.ret 1 do return none
    let a ← whnf (e.getArg! 0)
    let scopes ← whnf (← mkProjection a `scopes)
    unless scopes.isAppOf ``List.nil do return none
    let params ← whnf (← mkProjection a `params)
    unless params.isAppOfArity ``List.cons 3 do return none
    let pair ← whnf (params.getArg! 1)
    unless pair.isAppOfArity ``Prod.mk 4 do return none
    let some G ← extractC11GSFromGoal? irisG.goal | return none
    return some (pair.getArg! 2, pair.getArg! 3, G, a)
    | return false
  withFunLookup G a do
    let s ← saveState
    try
      runC11Wp `c11_return fun mvar {bi := _bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
        let .wp wpFn instWp sWp E eW Φ := kind
          | throwIPMError "expected `WP` goal"
        let eW' ← whnfHead eW
        let aW ← whnf (eW'.getArg! 0)
        let dstW ← whnf (eW'.getArg! 1)
        let vW := dstW.getArg! 0
        let ksW := eW'.getArg! 2
        let found ← hyps.removeG false fun _name _vid _pBool ty => do
          match ← matchSlotRes? did aid ty with
          | some (false, sl, some lv) => return some (sl, lv)
          | _ => return none
        let some ⟨(sl, lv), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := found
          | throwIPMError m!"cannot find `Var` for parameter ({did}, {aid})"
        let paramsW ← whnf (← mkProjection aW `params)
        let restParamsW := paramsW.getArg! 2
        let aNext ← mkAppM ``C11.Activation.mk
          #[← mkProjection aW `fn, ← mkProjection aW `scopes, restParamsW]
        let eNext ← mkAppM ``C11.ExecExpr.transfer #[aNext, dstW, ksW]
        let wpNext : Q(IProp $GF) :=
          mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val,
            mkConst ``Iris.Stuckness, instWp, sWp, E, eNext, Φ]
        let laterGoal : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.later #[wpNext]
        let pfCont ← addBIGoal hyps'' laterGoal
        let fdef ← mkFreshExprMVar (mkConst ``C11.FunDef)
        let hfnTy ← mkEq
          (← mkAppM ``Option.bind #[← mkProjection aW `fn, mkApp (mkConst ``C11.lookupFunById) (← mkAppOptM ``C11.IrisLogic.C11GS.prog #[some hlc, some GF, some G])])
          (← mkAppM ``Option.some #[fdef])
        let hfn ← mkFreshExprMVar hfnTy
        unless ← solveControlSide? hfn do throwIPMError "could not solve hfn"
        let hscopesTy ← mkEq (← mkProjection aW `scopes) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.LiveScope))
        let hscopes ← mkFreshExprMVar hscopesTy
        unless ← solveControlSide? hscopes do throwIPMError "could not solve hscopes"
        let hparamsTy ← mkEq (← mkProjection aW `params)
          (← mkAppM ``List.cons #[← mkAppM ``Prod.mk #[← mkProjection sl `did, ← mkProjection sl `aid], restParamsW])
        let hparams ← mkFreshExprMVar hparamsTy
        unless ← solveControlSide? hparams do throwIPMError "could not solve hparams"
        let pfSplitMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfSplit]
        let pf ← mkAppOptM ``C11.IrisLogic.tac_c11_ret_var
          #[some GF, some hlc, some G, some sWp, some E, some Φ, some ehyps, some eΔ'',
            some aW, some sl, some restParamsW, some vW, some ksW, some fdef, some lv,
            some hfn, some hscopes, some hparams, some pfSplitMp, some pfCont]
        mvar.assign pf
      stripLaters
      let _ ← tryTac (← `(tactic| c11_norm))
      return true
    catch _ =>
      restoreState s
      return false

/-- Pop all slots and close the top departing scope of `ExecExpr.transfer a dst ks`. -/
syntax "c11_pop_scope" : tactic
elab_rules : tactic
  | `(tactic| c11_pop_scope) => do
    let mut didAny := false
    while true do
      if ← elabC11PopSlot then
        didAny := true
        continue
      stripLaters
      if ← tryTac (← `(tactic| c11_cfg_step)) then
        didAny := true
      break
    unless didAny do
      throwError "c11_pop_scope: could not pop any slots or close the top scope"

/-- Return from a function: step `ret`, pop all remaining scopes and parameter `Var`s,
    and finish `wp_transfer_ret_done`. -/
syntax "c11_return" : tactic
elab_rules : tactic
  | `(tactic| c11_return) => do
    let _ ← tryTac (← `(tactic| c11_norm))
    let _ ← tryTac (← `(tactic| c11_step))
    let mut didAny := false
    while true do
      stripLaters
      if ← elabC11PopSlot then
        didAny := true
        continue
      if ← elabC11RetParam then
        didAny := true
        continue
      let g0 ← getMainGoal
      let some e ← g0.withContext do
        let t0 ← instantiateMVars (← g0.getType)
        let some irisG := parseIrisGoal? t0 | return none
        let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return none
        return some (← whnfHead eRaw)
        | break
      if e.isAppOfArity ``C11.ExecExpr.transfer 3 then
        if ← tryTac (← `(tactic| c11_cfg_step)) then
          didAny := true
          continue
      else if e.isAppOfArity ``C11.ExecExpr.resume 3 then
        let k ← whnf (e.getArg! 0)
        if k.isAppOf ``C11.Frame.stmt then
          if ← tryTac (← `(tactic| c11_step)) then
            didAny := true
            continue
      break
    let _ ← tryTac (← `(tactic| c11_norm))
    let _ := didAny

/-- Extract a cycle-detection key `(fn?, pc?, scopesLen)` from a `WP` expression. -/
def cfgKey? (e : Expr) : MetaM (Option String) := do
  let e ← whnfHead e
  match e.getAppFn.constName? with
  | some ``C11.ExecExpr.stmt =>
    let a ← whnf (e.getArg! 0)
    let pc ← whnf (e.getArg! 1)
    return some s!"stmt:{a.dbgToString}:{pc.dbgToString}"
  | _ => return none

/-- Bounded, cycle-safe straight-line symbolic executor.
    Steps pure/CFG transitions, loads, and stores, stopping cleanly on symbolic
    branches, `malloc`, function calls, loops (revisited `stmt`), or missing ownership. -/
def elabC11Forward (fuel : Nat) : TacticM Unit := do
  let mut visited : Array String := #[]
  for _ in [0:fuel] do
    let gs ← getGoals
    if gs.isEmpty then break
    stripLaters
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | break
    let ge := irisG.goal.consumeMData
    let some (_, _, _, _, eRaw, _) := parseWpApp? ge
      | do
        if ge.isAppOfArity ``C11.IrisLogic.WPΔ 7 then
          if ← tryTac (← `(tactic| c11_step)) then continue
          if ← tryTac (← `(tactic| c11_load)) then continue
          if ← tryTac (← `(tactic| c11_val)) then break
        break
    let e ← whnfHead eRaw
    -- Cycle guard at `stmt` nodes
    if let some key ← cfgKey? e then
      if visited.contains key then break
      visited := visited.push key
    -- Stop at value / fault / malloc / call
    if e.isAppOfArity ``C11.ExecExpr.val 1 then
      let _ ← tryTac (← `(tactic| c11_val))
      break
    if e.isAppOfArity ``C11.ExecExpr.fault 1 then break
    if e.isAppOfArity ``C11.ExecExpr.expr 3 then
      let term ← whnf (e.getArg! 1)
      if term.isAppOf ``C11.Term.malloc || term.isAppOf ``C11.Term.call then break
    if e.isAppOfArity ``C11.ExecExpr.resume 3 then
      let k ← whnf (e.getArg! 0)
      if k.isAppOfArity ``C11.Frame.stmt 2 then
        let sk ← whnf (k.getArg! 1)
        -- Stop at non-concrete branches
        if sk.isAppOf ``C11.StmtCont.branch then
          let ok ← tryTac (← `(tactic| c11_step))
          if ok then continue else break
      if k.isAppOfArity ``C11.Frame.expr 2 then
        let ei ← whnf (k.getArg! 1)
        if ei.isAppOf ``C11.EItem.callFn || ei.isAppOf ``C11.EItem.callTuple || ei.isAppOf ``C11.EItem.free then
          break
    -- Step in deterministic priority order (try whole-expression `c11_eval` / `c11_store`
    -- BEFORE `c11_step` so shared reads and first `VarRaw` stores don't split and stall!)
    if e.isAppOfArity ``C11.ExecExpr.expr 3 then
      if ← tryTac (← `(tactic| c11_eval)) then continue
      let term ← whnf (e.getArg! 1)
      if term.isAppOf ``C11.Term.store then
        if ← tryTac (← `(tactic| c11_store)) then continue
    if ← tryTac (← `(tactic| c11_step)) then continue
    if ← tryTac (← `(tactic| c11_load)) then continue
    if ← tryTac (← `(tactic| c11_store)) then continue
    if ← tryTac (← `(tactic| c11_init)) then continue
    break

syntax "c11_forward" (colGt num)? : tactic
elab_rules : tactic
  | `(tactic| c11_forward) => elabC11Forward 64
  | `(tactic| c11_forward $n:num) => elabC11Forward n.getNat

end

end C11.IrisLogic
