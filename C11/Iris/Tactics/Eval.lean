module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step

@[expose] public section

/-!
# Compositional Read-Only Expression Evaluator (`c11_eval`) for C11 + Iris

Provides:
- Fractional half-share borrowing (`borrowReadResource?`, `borrowLiveWitness?`)
  using `bi_borrow_half`, so reading a variable/field/array element or borrowing
  a liveness witness NEVER destroys the resource in the Iris context. Multiple
  reads of the same cell (`p->x + p->y`, `rb->head + rb->count`,
  `n->references = n->references + 1`, `total = total + a[k]`) compose freely
  and recombine automatically back to the exact original context via `pfBi.mpr`.
- Full support for `val`, `localAddr`, `load` (from `PointsTo`, `WritablePointsTo`,
  `Writable`, `WritableFrac`, `Var`, `VarFrac`, `Slice`, `ArraySliceFrom`, `ArraySlice`),
  `memberShift`, `arrayDecay`, `arrayShift`, `ptrCmp`, `convPtr`, `binOp`
  (incl. signed/unsigned `.add`/`.sub`/`.mul`/`.div`/`.rem` and in-range unsigned
  simplification), `unOp` (incl. `!p` on `NULL` and live object pointers), and
  `convInt` (with concrete / in-range reduction).
- `c11_eval` — evaluates any read-only head expression in `WP (ExecExpr.expr a t ks)`
  in a single tactic step, restoring all ownership hypotheses unchanged.
-/

namespace C11.IrisLogic

section EvalTacHelpers

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType IntType Qualifiers BinOp UnOp AllocMeta EffTypeState
  PtrVal LoadedVal Val Activation Frame ExecExpr Term Bound finish)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem wpΔ_ro_load_pt_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (Ψ : Val → IProp GF) :
    PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    (PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗ Ψ (.ofInt τi n)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.int τi))) (.ofPtr p) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_int a am Eeff p τi q n [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_pt_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (q : Qp) (Ψ : Val → IProp GF) :
    PointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    (PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_ptr a am Eeff p tgt qual pt q [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_wpt_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (Ψ : Val → IProp GF) :
    WritablePointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    (WritablePointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗ Ψ (.ofInt τi n)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.int τi))) (.ofPtr p) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_wpt_int a am Eeff p τi q n [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_wpt_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (q : Qp) (Ψ : Val → IProp GF) :
    WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    (WritablePointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_wpt_ptr a am Eeff p tgt qual pt q [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_writable_int (a : Activation) (x : Place) (τi : IntType) (n : Int)
    (Ψ : Val → IProp GF) :
    Writable (GF := GF) x (.int τi) (.specified (.int τi n)) -∗
    (Writable x (.int τi) (.specified (.int τi n)) -∗ Ψ (.ofInt τi n)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.int τi))) (.ofPtr x.ptr) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_writable_int a x τi n [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_writable_ptr (a : Activation) (x : Place) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (Ψ : Val → IProp GF) :
    Writable (GF := GF) x (.ptr qual pt) (.specified (.ptr tgt)) -∗
    (Writable x (.ptr qual pt) (.specified (.ptr tgt)) -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr x.ptr) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_writable_ptr a x qual pt tgt [] $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_var_int (a : Activation) (sl : Slot) (τi : IntType) (n : Int)
    (hty : sl.ty = .int τi) (Ψ : Val → IProp GF) :
    Var (GF := GF) sl (.specified (.int τi n)) -∗
    (Var sl (.specified (.int τi n)) -∗ Ψ (.ofInt τi n)) -∗
    WPΔ (GF := GF) Bound.readOnly E
      (.resume (.expr a (.load (.int τi))) (.ofPtr (C11.initialDeclaredPtr sl.aid (.int τi))) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_var_int a sl τi n [] hty $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem wpΔ_ro_load_var_ptr (a : Activation) (sl : Slot) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (hty : sl.ty = .ptr qual pt) (Ψ : Val → IProp GF) :
    Var (GF := GF) sl (.specified (.ptr tgt)) -∗
    (Var sl (.specified (.ptr tgt)) -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E
      (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr (C11.initialDeclaredPtr sl.aid (.ptr qual pt))) []) Ψ := by
  iintro H Hc
  iapply wpΔ_load_var_ptr a sl qual pt tgt [] hty $$ H
  iintro !> H'
  c11_norm
  iapply wpΔ_val
  iapply Hc $$ H'

theorem tac_roEval_binOp (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 R2 : IProp GF)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v')
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 R2) :
    ⊢ ROEval (GF := GF) E a (.binOp op τi e1 e2) v' iprop(R1 ∗ R2) := by
  iintro HR
  iapply roEval_binOp a op τi e1 e2 v1 v2 v' R1 R2 heval $$ [] [] HR
  · iapply h1
  · iapply h2

theorem tac_roEval_binOp_emp_l (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R2 : IProp GF)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v')
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 emp)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 R2) :
    ⊢ ROEval (GF := GF) E a (.binOp op τi e1 e2) v' R2 := by
  iintro HR
  iapply roEval_binOp_emp_l a op τi e1 e2 v1 v2 v' R2 heval $$ [] [] HR
  · iapply h1
  · iapply h2

theorem tac_roEval_binOp_emp_r (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 : IProp GF)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v')
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 emp) :
    ⊢ ROEval (GF := GF) E a (.binOp op τi e1 e2) v' R1 := by
  iintro HR
  iapply roEval_binOp_emp_r a op τi e1 e2 v1 v2 v' R1 heval $$ [] [] HR
  · iapply h1
  · iapply h2

theorem tac_roEval_binOp_emp_both (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v')
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 emp)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 emp) :
    ⊢ ROEval (GF := GF) E a (.binOp op τi e1 e2) v' emp := by
  iintro HR
  iapply roEval_binOp_emp_both a op τi e1 e2 v1 v2 v' heval $$ [] [] HR
  · iapply h1
  · iapply h2

theorem notStuck_le (s : Iris.Stuckness) : Iris.Stuckness.NotStuck ≤ s := by
  cases s with
  | NotStuck => exact Std.IsPreorder.le_refl _
  | MaybeStuck => exact Iris.Stuckness.le_MaybeStuck

/-- Evaluate a read-only expression `t` in `WP (ExecExpr.expr a t ks)` for any stuckness `s`,
    restoring the exact original Iris context `Δ` via `hbi : Δ ⊣⊢ Δ' ∗ R`. -/
theorem tac_c11_eval {s : Iris.Stuckness} {Δ Δ' R : IProp GF}
    (a : Activation) (t : Term) (w : Val) (ks : List Frame)
    (hbi : Δ ⊣⊢ Δ' ∗ R)
    (hro : ⊢ ROEval (GF := GF) E a t w R)
    (hcont : Δ ⊢ WP (finish w ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.expr a t ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a t [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  icases hbi.mp $$ HΔ with ⟨HΔ', HR⟩
  iapply wp_expr_ro a t []
  iapply wpΔ_wand $$ [HR] [HΔ']
  · iapply hro $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    rw [show finish v [] = .val v from rfl]
    iapply wp_val
    iapply hcont
    iapply hbi.mpr
    iframe HΔ' HR'

/-- Variant of `tac_c11_eval` when `R` is already `emp`, avoiding any splitting. -/
theorem tac_c11_eval_emp {s : Iris.Stuckness} {Δ : IProp GF}
    (a : Activation) (t : Term) (w : Val) (ks : List Frame)
    (hro : ⊢ ROEval (GF := GF) E a t w emp)
    (hcont : Δ ⊢ WP (finish w ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.expr a t ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a t [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  iapply wp_expr_ro a t []
  iapply wpΔ_wand $$ [] [HΔ]
  · iapply hro; itrivial
  · iintro %v ⟨%hv, _⟩
    subst hv
    rw [show finish v [] = .val v from rfl]
    iapply wp_val
    iapply hcont $$ HΔ

/-- Returns `true` if `ps` terminates at a flexible-array-member element. -/
def pathHitsFam (te : C11.TagEnv) : CType → C11.ObjPath → Bool
  | _, [] => false
  | .struct tag, .field ord :: rest =>
    match C11.lookupTag te tag with
    | some (.structDef fields fam _ _) =>
      match fields[ord]? with
      | some fd => pathHitsFam te fd.ty rest
      | none =>
        match fam, rest with
        | some _, [.index _] => true
        | _, _ => false
    | _ => false
  | .union tag, .field ord :: rest =>
    match C11.lookupTag te tag with
    | some (.unionDef fields _ _) =>
      match fields[ord]? with
      | some (_, fty) => pathHitsFam te fty rest
      | none => false
    | _ => false
  | .array elem (some _), .index _ :: rest => pathHitsFam te elem rest
  | _, _ => false

/-- Appending an in-bounds array index step to a resolved non-FAM array path advances
    the byte offset by `idx * sizeof te elemTy` without case-splitting on `idx`. -/
theorem resolvePath_go_append_index (te : C11.TagEnv) (baseOff : Nat) (elemTy : CType)
    (len idx : Nat) (hidx : idx < len) :
    ∀ (off : Nat) (cur : CType) (ps : C11.ObjPath),
      pathHitsFam te cur ps = false →
      C11.resolvePath.go te off cur ps = some (baseOff, .array elemTy (some len)) →
      C11.resolvePath.go te off cur (ps ++ [.index idx]) =
        some (baseOff + idx * C11.sizeof te elemTy, elemTy)
  | off, cur, [], _, h => by
    simp only [C11.resolvePath.go, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [C11.resolvePath.go, hidx]
  | off, cur, .field ord :: rest, hnf, h => by
    cases cur
    case struct tag =>
      simp only [C11.resolvePath.go, List.cons_append] at h ⊢
      simp only [pathHitsFam] at hnf
      cases hlk : C11.lookupTag te tag with
      | none => simp [hlk] at h
      | some td =>
        cases td with
        | unionDef _ _ _ => simp [hlk] at h
        | structDef fields fam sz al =>
          simp only [hlk] at h hnf ⊢
          cases hfd : fields[ord]? with
          | some fd =>
            simp only [hfd] at h hnf ⊢
            exact resolvePath_go_append_index te baseOff elemTy len idx hidx
              (off + fd.offset) fd.ty rest hnf h
          | none =>
            simp only [hfd] at h hnf ⊢
            cases fam with
            | none => simp at h
            | some f =>
              rcases f with ⟨fn, fty, foff⟩
              by_cases ho : (ord == fields.length) = true
              · simp only [ho, ↓reduceIte] at h ⊢
                cases rest with
                | nil =>
                  simp only [Option.some.injEq, Prod.mk.injEq] at h
                  have hty := h.2
                  simp at hty
                | cons s rs =>
                  cases s with
                  | field _ => simp at h
                  | index i =>
                    cases rs with
                    | nil => simp at hnf
                    | cons _ _ => simp at h
              · simp [ho] at h
    case union tag =>
      simp only [C11.resolvePath.go, List.cons_append] at h ⊢
      simp only [pathHitsFam] at hnf
      cases hlk : C11.lookupTag te tag with
      | none => simp [hlk] at h
      | some td =>
        cases td with
        | structDef _ _ _ _ => simp [hlk] at h
        | unionDef fields sz al =>
          simp only [hlk] at h hnf ⊢
          cases hfd : fields[ord]? with
          | none => simp [hfd] at h
          | some p =>
            simp only [hfd] at h hnf ⊢
            exact resolvePath_go_append_index te baseOff elemTy len idx hidx
              off p.2 rest hnf h
    all_goals simp [C11.resolvePath.go] at h
  | off, cur, .index i :: rest, hnf, h => by
    cases cur
    case array elem n =>
      simp only [C11.resolvePath.go, List.cons_append] at h ⊢
      cases n with
      | none => simp at h
      | some n =>
        simp only [pathHitsFam] at hnf
        by_cases hi : i < n
        · simp only [hi, ↓reduceIte] at h ⊢
          exact resolvePath_go_append_index te baseOff elemTy len idx hidx
            (off + i * C11.sizeof te elem) elem rest hnf h
        · simp [hi] at h
    all_goals simp [C11.resolvePath.go] at h

theorem resolvePath_append_index (te : C11.TagEnv) (root : CType) (basePath : C11.ObjPath)
    (baseOff : Nat) (elemTy : CType) (len idx : Nat)
    (hnf : pathHitsFam te root basePath = false)
    (hres : C11.resolvePath te root basePath = some (baseOff, .array elemTy (some len)))
    (hidx : idx < len) :
    C11.resolvePath te root (basePath ++ [.index idx]) =
      some (baseOff + idx * C11.sizeof te elemTy, elemTy) :=
  resolvePath_go_append_index te baseOff elemTy len idx hidx 0 root basePath hnf hres

/-- Parametric `ptrCmp` lemma comparing an object pointer to itself. -/
theorem ptrCmp_same_obj_ok {te te' : C11.TagEnv} {aid : C11.AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : C11.DomainInfo} {op : BinOp}
    (hte : te = te')
    (hdom : C11.resolveDomain te' dom = some di)
    (hle : idx ≤ di.count)
    (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp te m op (.obj aid dom idx) (.obj aid dom idx) =
        .ok (if op == .eq then 1 else 0) := by
  intro m hreq
  subst hte
  have hpo : C11.ptrPhysOffset te (.obj aid dom idx) = some (aid, di.base + idx * di.stride) := by
    simp [C11.ptrPhysOffset, hdom, show ¬ (idx > di.count) by omega]
  rcases hop with rfl | rfl <;>
    simp [C11.ptrCmp, hreq, hpo, bind, Except.bind]

end EvalTacHelpers

public meta section

open Lean Elab Tactic Meta Qq Iris Iris.ProofMode

/-- Result of recursively synthesizing `ROEval E a term val res` from an Iris context. -/
structure ROEvalResult {u : Level} {prop : Q(Type u)}
    (GF : Q(BundledGFunctors.{0, 0, 0}))
    (bi : Q(BI $prop)) (ehyps : Q($prop)) where
  val   : Expr
  res   : Q(IProp $GF)
  isEmp : Bool
  pfRO  : Expr
  eΔ'   : Q($prop)
  hyps' : Hyps bi eΔ'
  pfBi  : Expr

/-- Fast, recursion-safe local hypothesis matcher that never unfolds `C11.inRange` / `intMax`. -/
def findMatchingHyp? (ty : Expr) : MetaM (Option Expr) := do
  let ty ← instantiateMVars ty
  let lctx ← getLCtx
  -- Pass 1: reducible match (instant, never unfolds defs like `tULong` / `inRange` / `intMax`)
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let s ← saveState
    try
      let dty ← instantiateMVars decl.type
      if ← withTransparency .reducible (isDefEq dty ty) then
        return some decl.toExpr
      restoreState s
    catch _ =>
      restoreState s
  -- Pass 2: structural `C11.inRange τi n = true` match (compares args directly without unfolding `inRange`)
  if let some (_, lhs, rhs) := ty.eq? then
    let lhsW := lhs.consumeMData
    let rhsW := rhs.consumeMData
    if lhsW.isAppOfArity ``C11.inRange 2 && rhsW.isConstOf ``Bool.true then
      let τi := lhsW.getArg! 0
      let n := lhsW.getArg! 1
      for decl in lctx do
        if decl.isImplementationDetail then continue
        let dty ← instantiateMVars decl.type
        if let some (_, dlhs, drhs) := dty.eq? then
          let dlhsW := dlhs.consumeMData
          let drhsW := drhs.consumeMData
          if dlhsW.isAppOfArity ``C11.inRange 2 && drhsW.isConstOf ``Bool.true then
            let s ← saveState
            try
              if (← isDefEq (dlhsW.getArg! 0) τi) && (← isDefEq (dlhsW.getArg! 1) n) then
                return some decl.toExpr
              restoreState s
            catch _ =>
              restoreState s
      return none
  -- Pass 3: head-filtered default match, strictly skipping hypotheses mentioning `C11.inRange`
  let hasInRange := (ty.find? (·.isConstOf ``C11.inRange)).isSome
  if hasInRange then return none
  let tyHead := ty.getAppFn.constName?
  let eqArgHead := match ty.eq? with
    | some (α, _, _) => α.getAppFn.constName?
    | none => none
  for decl in lctx do
    if decl.isImplementationDetail then continue
    let dty ← instantiateMVars decl.type
    if dty.getAppFn.constName? != tyHead then continue
    if let some (dα, _, _) := dty.eq? then
      if dα.getAppFn.constName? != eqArgHead then continue
    if (dty.find? (·.isConstOf ``C11.inRange)).isSome then continue
    let s ← saveState
    try
      if ← isDefEq dty ty then
        return some decl.toExpr
      restoreState s
    catch _ =>
      restoreState s
  return none

/-- Non-committing side-condition solver. Returns `some pf` on success and leaves
    no pending goals and no polluted state on failure. Guarded against symbolic
    `C11.inRange` recursion explosion. -/
partial def trySolveSide? (ty : Expr) : ProofModeM (Option Expr) := do
  let ty ← instantiateMVars ty
  let hasSymInRange := ty.hasFVar && (ty.find? (·.isConstOf ``C11.inRange)).isSome
  -- Step 0: fast safe local hypothesis match (never unfolds `inRange`/`intMax`)
  if let some pf ← findMatchingHyp? ty then
    return some pf
  -- Step 1: closed concrete props only (avoid unfolding symbolic `inRange tULong` / `2^64`)
  if !ty.hasFVar then
    if let some pf ← proveDecide? ty then
      return some pf
  -- Step 2: stop before default tactics on symbolic `inRange`
  if hasSymInRange then
    return none
  if ty.isAppOfArity ``Or 2 then
    let lhs := ty.getArg! 0
    let rhs := ty.getArg! 1
    if let some pf ← trySolveSide? lhs then
      return some (← mkAppOptM ``Or.inl #[some lhs, some rhs, some pf])
    if let some pf ← trySolveSide? rhs then
      return some (← mkAppOptM ``Or.inr #[some lhs, some rhs, some pf])
    return none
  let isSimpleProp := ty.isEq || ty.isAppOf ``Ne || ty.isAppOf ``LT.lt ||
    ty.isAppOf ``LE.le || ty.isAppOf ``GT.gt || ty.isAppOf ``GE.ge
  if !isSimpleProp then
    return none
  -- Pass 1: fast definitional/arithmetic solvers (NO raw `assumption`)
  let s1 ← saveState
  try
    let m ← mkFreshExprMVar ty
    let saved ← getGoals
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| first
      | rfl
      | decide
      | omega
      | (simp only [Int.ofNat_eq_natCast]; omega)
      | (simp only [C11.encodeInt_length, C11.encodePtr_length, List.length_replicate,
           C11.sizeof, C11.sizeofInt];
         first | rfl | decide | omega)
      | (c11_arith; done)))
    let rem ← getGoals
    setGoals saved
    if rem.isEmpty then
      let pf ← instantiateMVars m
      if !pf.hasExprMVar then
        return some pf
    restoreState s1
  catch _ =>
    restoreState s1
  -- Pass 2: guarded simp pass for simple relational goals (`am.size` / `am.origin` / `am.readOnly`)
  let s2 ← saveState
  try
    let m2 ← mkFreshExprMVar ty
    let saved2 ← getGoals
    setGoals [m2.mvarId!]
    evalTactic (← `(tactic| (
      simp only [C11.encodeInt_length, C11.encodePtr_length, List.length_replicate,
        C11.resolvePath, C11.resolvePath.go, List.nil_append, List.cons_append,
        C11.sizeof, C11.sizeofInt, C11.alignof, C11.alignofInt, C11.lookupTag,
        C11.pathIsConst, C11.pathIsConst.go, C11.isCharacterType, C11.accessPathOf,
        *, ↓reduceIte, eq_true, Nat.zero_add]
      first | rfl | decide | omega | (simp only [Int.ofNat_eq_natCast]; omega) | (c11_arith; done))))
    let rem2 ← getGoals
    setGoals saved2
    if rem2.isEmpty then
      let pf ← instantiateMVars m2
      if !pf.hasExprMVar then
        return some pf
    restoreState s2
  catch _ =>
    restoreState s2
  return none

/-- Solve a pure side-condition metavariable during `ROEval` synthesis,
    falling back to `addMVarGoal` if unsolved (e.g. symbolic `inRange` conditions). -/
def solveEvalSideOrGoal (m : Expr) : ProofModeM Unit := do
  let ty ← instantiateMVars (← inferType m)
  if let some pf ← trySolveSide? ty then
    m.mvarId!.assign pf
    return ()
  addMVarGoal m.mvarId!

/-- Apply a theorem constant to known arguments and discharge any leading `Prop`
    side-condition binders via `solveEvalSideOrGoal`, leaving trailing data binders
    such as `∀ (m : MemState), ...` intact in the resulting proof term. -/
def applyWithSides (constName : Name) (args : Array (Option Expr)) : ProofModeM Expr := do
  let mut applied ← mkAppOptM constName args
  while true do
    let remTy ← whnfForall (← inferType applied)
    match remTy with
    | .forallE _ dom _ _ =>
      if ← isProp dom then
        let m ← mkFreshExprMVar dom .syntheticOpaque
        solveEvalSideOrGoal m
        applied := mkApp applied m
      else
        break
    | _ => break
  return applied

/-- Resolve `(fdef, hfn)` from `resolveFunLookupMeta?` if available. -/
def resolveFnPair? (G a : Expr) : MetaM (Option (Expr × Expr)) := do
  let some hfn ← resolveFunLookupMeta? G a | return none
  let ty ← instantiateMVars (← inferType hfn)
  let some (_, _, rhs) := ty.eq? | return none
  unless rhs.isAppOfArity ``Option.some 2 do return none
  return some (rhs.getArg! 1, hfn)

/-- Extract `G.prog` and `G.prog.tagEnv` expressions from a `C11GS` term `G`. -/
def mkGProgTagEnv (G : Expr) : MetaM (Expr × Expr) := do
  let gTy ← whnf (← inferType G)
  let gTyArgs := gTy.getAppArgs
  let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
  let te ← mkAppM ``C11.Program.tagEnv #[gProg]
  return (gProg, te)

/-- Resolve `(teConcrete, htag : G.prog.tagEnv = teConcrete)` from local hypotheses. -/
def resolveTagEnvEq? (G : Expr) : MetaM (Option (Expr × Expr)) := do
  let (gProg, te) ← mkGProgTagEnv G
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (eqTy, lhs, rhs) := ty.eq? then
      let eqTyW := eqTy.consumeMData
      if eqTyW.isConstOf ``C11.TagEnv then
        if ← isDefEq lhs te then
          return some (rhs, decl.toExpr)
      else if eqTyW.isConstOf ``C11.Program then
        if ← isDefEq lhs gProg then
          let rhsTe ← mkAppM ``C11.Program.tagEnv #[rhs]
          let rhsTe' ← whnf rhsTe
          let pf ← mkAppM ``congrArg #[mkConst ``C11.Program.tagEnv, decl.toExpr]
          return some (rhsTe', pf)
  return some (te, ← mkEqRefl te)

/-- Extract `(aid, dom, idx)` from `PtrVal.obj`, `initialDeclaredPtr`, or `initialHeapPtr`. -/
def extractObjPtr? (p : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let p ← instantiateMVars p
  let pW ← whnf p
  if pW.isAppOfArity ``C11.PtrVal.obj 3 then
    return some (pW.getArg! 0, pW.getArg! 1, pW.getArg! 2)
  return none

/-- Combine two `ROEvalResult` bi-entailments cleanly without accumulating `emp`. -/
def combineROBi {u : Level} {prop : Q(Type u)} {GF : Q(BundledGFunctors.{0, 0, 0})}
    {bi : Q(BI $prop)} {ehyps : Q($prop)}
    (r1 : ROEvalResult GF bi ehyps) (r2 : ROEvalResult GF bi r1.eΔ') :
    MetaM (ROEvalResult GF bi ehyps) := do
  if r1.isEmp && r2.isEmp then
    return { r1 with pfRO := r1.pfRO }
  else if r1.isEmp then
    return { val := r2.val, res := r2.res, isEmp := false, pfRO := r2.pfRO,
             eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi := r2.pfBi }
  else if r2.isEmp then
    return { val := r1.val, res := r1.res, isEmp := false, pfRO := r1.pfRO,
             eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi := r1.pfBi }
  else
    let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
    let pfBoth ← mkAppOptM ``C11.IrisLogic.bi_split_append
      #[some GF, some ehyps, some r1.eΔ', some r2.eΔ', some r1.res, some r2.res,
        some r1.pfBi, some r2.pfBi]
    return { val := r2.val, res := both, isEmp := false, pfRO := r2.pfRO,
             eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi := pfBoth }

/-- Always combine two bi-entailments `(e0 ⊣⊢ e1 ∗ R1)` and `(e1 ⊣⊢ e2 ∗ R2)` into
    `e0 ⊣⊢ e2 ∗ (R1 ∗ R2)`. -/
def appendBi (GF e0 e1 e2 R1 R2 pf1 pf2 : Expr) : MetaM Expr :=
  mkAppOptM ``C11.IrisLogic.bi_split_append
    #[some GF, some e0, some e1, some e2, some R1, some R2, some pf1, some pf2]

/-- Describe how to split any readable C11 Iris resource into `(Hkeep, Hloan, pfHalf)`. -/
def splitHalfInfo? (GF hlc G : Expr) (ty : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let tyW := ty.consumeMData
  let (_, te) ← mkGProgTagEnv G
  let mkHalf (q : Expr) : MetaM Expr := mkAppM ``Qp.half #[q]
  let oneQp : MetaM Expr := mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
  if tyW.isAppOf ``C11.IrisLogic.PointsTo then
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    let am := args[3]!; let eff := args[4]!; let p := args[5]!; let τ := args[6]!
    let q := args[7]!; let lv := args[8]!
    let qh ← mkHalf q
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.pt_split_half
      #[some GF, some hlc, some G, some am, some eff, some p, some τ, some q, some lv]
    return some (pt, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.WritablePointsTo then
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    let am := args[3]!; let eff := args[4]!; let p := args[5]!; let τ := args[6]!
    let q := args[7]!; let lv := args[8]!
    let qh ← mkHalf q
    let wpt := mkAppN (mkConst ``C11.IrisLogic.WritablePointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.wpt_split_half
      #[some GF, some hlc, some G, some am, some eff, some p, some τ, some q, some lv]
    return some (wpt, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.Writable then
    let args := tyW.getAppArgs
    if args.size < 6 then return none
    let x := args[3]!; let τ := args[4]!; let lv := args[5]!
    let qh ← mkHalf (← oneQp)
    let wf := mkAppN (mkConst ``C11.IrisLogic.WritableFrac) #[GF, hlc, G, x, τ, qh, lv]
    let am ← mkAppM ``C11.IrisLogic.Place.am #[x]
    let eff ← mkAppM ``C11.IrisLogic.Place.eff #[x]
    let p ← mkAppM ``C11.IrisLogic.Place.ptr #[x]
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.writable_split_half
      #[some GF, some hlc, some G, some x, some τ, some lv]
    return some (wf, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.WritableFrac then
    let args := tyW.getAppArgs
    if args.size < 7 then return none
    let x := args[3]!; let τ := args[4]!; let q := args[5]!; let lv := args[6]!
    let qh ← mkHalf q
    let wf := mkAppN (mkConst ``C11.IrisLogic.WritableFrac) #[GF, hlc, G, x, τ, qh, lv]
    let am ← mkAppM ``C11.IrisLogic.Place.am #[x]
    let eff ← mkAppM ``C11.IrisLogic.Place.eff #[x]
    let p ← mkAppM ``C11.IrisLogic.Place.ptr #[x]
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.writableFrac_split_half
      #[some GF, some hlc, some G, some x, some τ, some q, some lv]
    return some (wf, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.Var then
    let args := tyW.getAppArgs
    if args.size < 5 then return none
    let sl := args[3]!; let lv := args[4]!
    let qh ← mkHalf (← oneQp)
    let vf := mkAppN (mkConst ``C11.IrisLogic.VarFrac) #[GF, hlc, G, sl, qh, lv]
    let x ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
    let am ← mkAppM ``C11.IrisLogic.Place.am #[x]
    let eff ← mkAppM ``C11.IrisLogic.Place.eff #[x]
    let p ← mkAppM ``C11.IrisLogic.Place.ptr #[x]
    let τ ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.var_split_half
      #[some GF, some hlc, some G, some sl, some lv]
    return some (vf, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.VarFrac then
    let args := tyW.getAppArgs
    if args.size < 6 then return none
    let sl := args[3]!; let q := args[4]!; let lv := args[5]!
    let qh ← mkHalf q
    let vf := mkAppN (mkConst ``C11.IrisLogic.VarFrac) #[GF, hlc, G, sl, qh, lv]
    let x ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
    let am ← mkAppM ``C11.IrisLogic.Place.am #[x]
    let eff ← mkAppM ``C11.IrisLogic.Place.eff #[x]
    let p ← mkAppM ``C11.IrisLogic.Place.ptr #[x]
    let τ ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
    let pt := mkAppN (mkConst ``C11.IrisLogic.PointsTo) #[GF, hlc, G, am, eff, p, τ, qh, lv]
    let pf ← mkAppOptM ``C11.IrisLogic.varFrac_split_half
      #[some GF, some hlc, some G, some sl, some q, some lv]
    return some (vf, pt, pf)
  else if tyW.isAppOf ``C11.IrisLogic.Slice then
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    let aid := args[3]!; let off := args[4]!; let q := args[5]!
    let am := args[6]!; let eff := args[7]!; let bs := args[8]!
    let qh ← mkHalf q
    let sl := mkAppN (mkConst ``C11.IrisLogic.Slice) #[GF, hlc, G, aid, off, qh, am, eff, bs]
    let pf ← mkAppOptM ``C11.IrisLogic.slice_split_half
      #[some GF, some hlc, some G, some aid, some off, some q, some am, some eff, some bs]
    return some (sl, sl, pf)
  else if tyW.isAppOf ``C11.IrisLogic.ArraySliceFrom then
    let args := tyW.getAppArgs
    if args.size < 13 then return none
    let aid := args[3]!; let am := args[4]!; let eff := args[5]!
    let baseOff := args[6]!; let stride := args[7]!; let q := args[8]!
    let enc := args[9]!; let arr := args[10]!; let start := args[11]!; let len := args[12]!
    let qh ← mkHalf q
    let asf := mkAppN (mkConst ``C11.IrisLogic.ArraySliceFrom)
      #[GF, hlc, G, aid, am, eff, baseOff, stride, qh, enc, arr, start, len]
    let pf ← mkAppOptM ``C11.IrisLogic.arraySliceFrom_split_half
      #[some GF, some hlc, some G, some aid, some am, some eff, some baseOff, some stride,
        some q, some enc, some arr, some start, some len]
    return some (asf, asf, pf)
  else if tyW.isAppOf ``C11.IrisLogic.ArraySlice then
    let args := tyW.getAppArgs
    if args.size < 12 then return none
    let aid := args[3]!; let am := args[4]!; let eff := args[5]!
    let baseOff := args[6]!; let stride := args[7]!; let q := args[8]!
    let enc := args[9]!; let len := args[10]!; let arr := args[11]!
    let qh ← mkHalf q
    let asf := mkAppN (mkConst ``C11.IrisLogic.ArraySlice)
      #[GF, hlc, G, aid, am, eff, baseOff, stride, qh, enc, len, arr]
    let pf ← mkAppOptM ``C11.IrisLogic.arraySlice_split_half
      #[some GF, some hlc, some G, some aid, some am, some eff, some baseOff, some stride,
        some q, some enc, some len, some arr]
    return some (asf, asf, pf)
  else
    return none

/-- Helper: prove `validTypedAccess` directly (returning `Option Expr` cleanly). -/
def proveVTADirect? (G am eff p τ aid off : Expr) : ProofModeM (Option Expr) := do
  let (_, te) ← mkGProgTagEnv G
  let goalTy ← mkAppM ``C11.IrisLogic.validTypedAccess #[te, am, eff, p, τ, aid, off]
  if let some pf ← trySolveSide? goalTy then
    return some pf
  let some (teC, htag) ← resolveTagEnvEq? G | return none
  let some (_, dom, idx) ← extractObjPtr? p | return none
  let domW ← whnf dom
  let effW ← whnf eff
  let heff? : Option (Expr × Expr) ← (do
    let mkOr (r : Expr) (which : Nat) : MetaM Expr := do
      let d ← mkEq eff (← mkAppM ``C11.EffTypeState.declared #[r])
      let p ← mkEq eff (← mkAppM ``C11.EffTypeState.planned #[r])
      let s ← mkEq eff (← mkAppM ``C11.EffTypeState.established #[r])
      let ps ← mkAppM ``Or #[p, s]
      let refl ← mkEqRefl eff
      match which with
      | 0 => mkAppOptM ``Or.inl #[some d, some ps, some refl]
      | 1 => mkAppOptM ``Or.inr #[some d, some ps, some (← mkAppOptM ``Or.inl #[some p, some s, some refl])]
      | _ => mkAppOptM ``Or.inr #[some d, some ps, some (← mkAppOptM ``Or.inr #[some p, some s, some refl])]
    if effW.isAppOfArity ``C11.EffTypeState.declared 1 then
      let r := effW.getArg! 0
      return some (r, ← mkOr r 0)
    else if effW.isAppOfArity ``C11.EffTypeState.planned 1 then
      let r := effW.getArg! 0
      return some (r, ← mkOr r 1)
    else if effW.isAppOfArity ``C11.EffTypeState.established 1 then
      let r := effW.getArg! 0
      return some (r, ← mkOr r 2)
    else return none)
  let some (root, heffPf) := heff? | return none
  let wrapTagEq (corePf : Expr) : MetaM Expr := do
    let fam ← withLocalDeclD `_t (mkConst ``C11.TagEnv) fun t => do
      mkLambdaFVars #[t] (← mkAppM ``C11.IrisLogic.validTypedAccess #[t, am, eff, p, τ, aid, off])
    mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[fam, htag], corePf]
  if domW.isAppOfArity ``C11.SubobjDomain.single 2 then
    let path := domW.getArg! 1
    let rp ← mkAppM ``C11.resolvePath #[teC, root, path]
    let rpW ← whnf rp
    unless rpW.isAppOfArity ``Option.some 2 do return none
    let pair ← whnf (rpW.getArg! 1)
    let offC := pair.getArg! 2
    let ftyC := pair.getArg! 3
    unless (← isDefEq offC off) && (← isDefEq ftyC τ) do return none
    let hres ← mkEqRefl rpW
    let esz ← whnf (← mkAppM ``C11.sizeof #[teC, τ])
    let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[esz, mkNatLit 0]) | return none
    let some hfit ← trySolveSide? (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[off, esz], ← mkAppM ``C11.AllocMeta.size #[am]]) | return none
    let eal ← whnf (← mkAppM ``Max.max #[mkNatLit 1, ← mkAppM ``C11.alignof #[teC, τ]])
    let some hal ← trySolveSide? (← mkEq (← mkAppM ``HMod.hMod #[off, eal]) (mkNatLit 0)) | return none
    let corePf ← mkAppOptM ``C11.IrisLogic.validTypedAccess_subobj
      #[some teC, some aid, some am, some eff, some root, some τ, some path, some off,
        some heffPf, some hres, some hszPos, some hfit, some hal]
    return some (← wrapTagEq corePf)
  else if domW.isAppOfArity ``C11.SubobjDomain.array 2 then
    let basePath := domW.getArg! 1
    let rp ← mkAppM ``C11.resolvePath #[teC, root, basePath]
    let rpW ← whnf rp
    unless rpW.isAppOfArity ``Option.some 2 do return none
    let pair ← whnf (rpW.getArg! 1)
    let baseOff := pair.getArg! 2
    let arrTy ← whnf (pair.getArg! 3)
    unless arrTy.isAppOfArity ``C11.CType.array 2 do return none
    let elemTy := arrTy.getArg! 0
    let lenOpt ← whnf (arrTy.getArg! 1)
    unless lenOpt.isAppOfArity ``Option.some 2 do return none
    let len := lenOpt.getArg! 1
    unless ← isDefEq elemTy τ do return none
    let esz ← whnf (← mkAppM ``C11.sizeof #[teC, τ])
    let offComp ← mkAppM ``HAdd.hAdd #[baseOff, ← mkAppM ``HMul.hMul #[idx, esz]]
    unless ← isDefEq offComp off do return none
    let hres ← mkEqRefl rpW
    let some hlt ← trySolveSide? (← mkAppM ``LT.lt #[idx, len]) | return none
    let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[esz, mkNatLit 0]) | return none
    let some hfit ← trySolveSide? (← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offComp, esz], ← mkAppM ``C11.AllocMeta.size #[am]]) | return none
    let eal ← whnf (← mkAppM ``Max.max #[mkNatLit 1, ← mkAppM ``C11.alignof #[teC, τ]])
    let some hal ← trySolveSide? (← mkEq (← mkAppM ``HMod.hMod #[offComp, eal]) (mkNatLit 0)) | return none
    let some hnf ← trySolveSide? (← mkEq (← mkAppM ``C11.IrisLogic.pathHitsFam #[teC, root, basePath]) (mkConst ``Bool.false)) | return none
    let hstep ← mkAppOptM ``C11.IrisLogic.resolvePath_append_index
      #[some teC, some root, some basePath, some baseOff, some τ, some len, some idx, some hnf, some hres, some hlt]
    let corePf ← mkAppOptM ``C11.IrisLogic.validTypedAccess_array_elem
      #[some teC, some aid, some am, some eff, some root, some τ, some basePath,
        some baseOff, some len, some idx, some heffPf, some hres, some hlt, some hszPos,
        some hfit, some hal, some hstep]
    return some (← wrapTagEq corePf)
  else if domW.isAppOfArity ``C11.SubobjDomain.raw 1 && (← isDefEq idx (mkNatLit 0)) && (← isDefEq off (mkNatLit 0)) then
    let sz := domW.getArg! 0
    let hEffRaw? ← (do
      let pTy ← mkEq eff (← mkAppM ``C11.EffTypeState.planned #[τ])
      let eTy ← mkEq eff (← mkAppM ``C11.EffTypeState.established #[τ])
      if effW.isAppOfArity ``C11.EffTypeState.planned 1 then
        if ← isDefEq (effW.getArg! 0) τ then
          return some (← mkAppOptM ``Or.inl #[some pTy, some eTy, some (← mkEqRefl eff)])
        else return none
      else if effW.isAppOfArity ``C11.EffTypeState.established 1 then
        if ← isDefEq (effW.getArg! 0) τ then
          return some (← mkAppOptM ``Or.inr #[some pTy, some eTy, some (← mkEqRefl eff)])
        else return none
      else return none)
    let some hEffRaw := hEffRaw? | return none
    let some hszEq ← trySolveSide? (← mkEq (← mkAppM ``C11.sizeof #[teC, τ]) sz) | return none
    let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[sz, mkNatLit 0]) | return none
    let some hfit ← trySolveSide? (← mkAppM ``LE.le #[sz, ← mkAppM ``C11.AllocMeta.size #[am]]) | return none
    let corePf ← mkAppOptM ``C11.IrisLogic.validTypedAccess_raw
      #[some teC, some aid, some am, some eff, some sz, some τ,
        some hEffRaw, some hszEq, some hszPos, some hfit]
    return some (← wrapTagEq corePf)
  else return none

def unwrapLetFVars (e : Expr) (fuel : Nat := 16) : MetaM Expr := do
  let mut cur := e.consumeMData
  let lctx ← getLCtx
  for _ in [:fuel] do
    if !cur.isFVar then break
    let some decl := lctx.find? cur.fvarId! | break
    let some v := decl.value? | break
    cur := (← instantiateMVars v).consumeMData
  return cur

/-- Borrow a half-share read resource for `(p, τ)` from `hyps`, leaving the remaining
    half-share in `hyps'`. Returns `(wVal, res, pfLoad, eΔ', hyps', pfBorrow)`. -/
def borrowReadResource? {u : Level} {prop : Q(Type u)}
    (GF : Q(BundledGFunctors.{0, 0, 0})) (hlc : Q(HasLC)) (G : Q(C11GS $hlc $GF))
    (E a p τ : Expr)
    (bi : Q(BI $prop)) (ehyps : Q($prop)) (hyps : Hyps bi ehyps) :
    ProofModeM (Option (Expr × Q(IProp $GF) × Expr × Σ (eΔ' : Q($prop)), Hyps bi eΔ' × Expr)) := do
  let τW ← whnf τ
  let isInt := τW.isAppOfArity ``C11.CType.int 1
  let isPtr := τW.isAppOfArity ``C11.CType.ptr 2
  unless isInt || isPtr do return none
  -- 1. Try `PointsTo`, `WritablePointsTo`, `Writable`, `WritableFrac`, `Var`, `VarFrac`
  let foundPt ← hyps.removeG false fun name vid pBool ty => do
    let tyW := ty.consumeMData
    let matched? ← (do
      if tyW.isAppOf ``C11.IrisLogic.PointsTo then
        let args := tyW.getAppArgs
        if args.size ≥ 9 && (← isDefEq args[5]! p) && (← isDefEq args[6]! τ) then
          return some (args[3]!, args[4]!, args[7]!, args[8]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.WritablePointsTo then
        let args := tyW.getAppArgs
        if args.size ≥ 9 && (← isDefEq args[5]! p) && (← isDefEq args[6]! τ) then
          return some (args[3]!, args[4]!, args[7]!, args[8]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.Writable then
        let args := tyW.getAppArgs
        if args.size ≥ 6 then
          let place := args[3]!
          if (← isDefEq (← mkAppM ``C11.IrisLogic.Place.ptr #[place]) p) && (← isDefEq args[4]! τ) then
            let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
            return some (← mkAppM ``C11.IrisLogic.Place.am #[place], ← mkAppM ``C11.IrisLogic.Place.eff #[place], one, args[5]!)
        return none
      else if tyW.isAppOf ``C11.IrisLogic.WritableFrac then
        let args := tyW.getAppArgs
        if args.size ≥ 7 then
          let place := args[3]!
          if (← isDefEq (← mkAppM ``C11.IrisLogic.Place.ptr #[place]) p) && (← isDefEq args[4]! τ) then
            return some (← mkAppM ``C11.IrisLogic.Place.am #[place], ← mkAppM ``C11.IrisLogic.Place.eff #[place], args[5]!, args[6]!)
        return none
      else if tyW.isAppOf ``C11.IrisLogic.Var then
        let args := tyW.getAppArgs
        if args.size ≥ 5 then
          let sl := args[3]!
          let slTy ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
          let slAid ← mkAppM ``C11.IrisLogic.Slot.aid #[sl]
          let slPtr ← mkAppM ``C11.initialDeclaredPtr #[slAid, τ]
          if (← isDefEq slTy τ) && (← isDefEq slPtr p) then
            let (_, te) ← mkGProgTagEnv G
            let place ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
            let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
            return some (← mkAppM ``C11.IrisLogic.Place.am #[place], ← mkAppM ``C11.IrisLogic.Place.eff #[place], one, args[4]!)
        return none
      else if tyW.isAppOf ``C11.IrisLogic.VarFrac then
        let args := tyW.getAppArgs
        if args.size ≥ 6 then
          let sl := args[3]!
          let slTy ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
          let slAid ← mkAppM ``C11.IrisLogic.Slot.aid #[sl]
          let slPtr ← mkAppM ``C11.initialDeclaredPtr #[slAid, τ]
          if (← isDefEq slTy τ) && (← isDefEq slPtr p) then
            let (_, te) ← mkGProgTagEnv G
            let place ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
            return some (← mkAppM ``C11.IrisLogic.Place.am #[place], ← mkAppM ``C11.IrisLogic.Place.eff #[place], args[4]!, args[5]!)
        return none
      else return none)
    let some (am, eff, q, lv) := matched? | return none
    let lvW ← whnf lv
    unless lvW.isAppOfArity ``C11.LoadedVal.specified 1 do return none
    let ovW ← whnf (lvW.getArg! 0)
    if isInt && !ovW.isAppOfArity ``C11.ObjVal.int 2 then return none
    if isPtr && !ovW.isAppOfArity ``C11.ObjVal.ptr 1 then return none
    return some (name, vid, pBool, ty, am, eff, q, ovW)
  if let some ⟨(name, vid, pBool, origTy, am, eff, q, ovW), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundPt then
    let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
    let hKeepQ : Q(IProp $GF) ← pure hKeep
    let hLoanQ : Q(IProp $GF) ← pure hLoan
    let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
    let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
      #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
        some pfRem, some pfHalf, some pfAdd]
    let qh ← mkAppM ``Qp.half #[q]
    let (wVal, pfLoad) ← if isInt then do
        let τi := τW.getArg! 0
        let n := ovW.getArg! 1
        let w ← mkAppM ``C11.Val.ofInt #[τi, n]
        let hl ← mkAppOptM ``C11.IrisLogic.wpΔ_ro_load_pt_int
          #[some GF, some hlc, some G, some E, some a, some am, some eff, some p, some τi, some qh, some n]
        pure (w, hl)
      else do
        let qual := τW.getArg! 0
        let pt := τW.getArg! 1
        let tgt := ovW.getArg! 0
        let w ← mkAppM ``C11.Val.ofPtr #[tgt]
        let hl ← mkAppOptM ``C11.IrisLogic.wpΔ_ro_load_pt_ptr
          #[some GF, some hlc, some G, some E, some a, some am, some eff, some p, some tgt, some qual, some pt, some qh]
        pure (w, hl)
    return some (wVal, hLoanQ, pfLoad, ⟨eΔnext, hypsNext, pfBorrow⟩)
  -- 2. Try `Slice aid off q am eff bs`
  if let some (aid, _, _) ← extractObjPtr? p then
    let foundSl ← hyps.removeG false fun name vid pBool ty => do
      let tyW := ty.consumeMData
      unless tyW.isAppOf ``C11.IrisLogic.Slice do return none
      let args := tyW.getAppArgs
      if args.size < 9 then return none
      unless ← isDefEq args[3]! aid do return none
      let off := args[4]!; let q := args[5]!; let am := args[6]!; let eff := args[7]!; let bs := args[8]!
      let bs0 ← unwrapLetFVars bs
      let valInfo? : Option (Expr × Option Expr) ← (do
        if isInt then
          if bs0.isAppOfArity ``C11.encodeInt 2 then
            if ← isDefEq (bs0.getArg! 0) (τW.getArg! 0) then
              return some (bs0.getArg! 1, none)
          let bsW ← whnf bs
          if bsW.isAppOfArity ``C11.encodeInt 2 then
            if ← isDefEq (bsW.getArg! 0) (τW.getArg! 0) then
              return some (bsW.getArg! 1, none)
          return none
        else
          if bs0.isAppOfArity ``C11.encodePtr 1 then
            return some (bs0.getArg! 0, none)
          let zeroU8 ← mkAppOptM ``OfNat.ofNat #[mkConst ``UInt8, mkRawNatLit 0, none]
          let null8 ← mkAppM ``List.replicate #[mkNatLit 8, ← mkAppM ``C11.MemByte.byte #[zeroU8]]
          if bs0.isAppOfArity ``List.replicate 3 then
            let n8 ← whnf (bs0.getArg! 1)
            let b0 ← whnf (bs0.getArg! 2)
            if (← isDefEq n8 (mkNatLit 8)) && b0.isAppOfArity ``C11.MemByte.byte 1 then
              if ← isDefEq (b0.getArg! 0) zeroU8 then
                return some (mkConst ``C11.PtrVal.null, some null8)
          let bsW ← whnf bs
          if bsW.isAppOfArity ``C11.encodePtr 1 then
            return some (bsW.getArg! 0, none)
          if ← isDefEq bs null8 then
            return some (mkConst ``C11.PtrVal.null, some null8)
          return none)
      let some (valE, nullBs?) := valInfo? | return none
      let some hvta ← proveVTADirect? G am eff p τ aid off | return none
      return some (name, vid, pBool, ty, off, q, am, eff, bs, valE, hvta, nullBs?)
    if let some ⟨(name, vid, pBool, origTy, off, q, am, eff, bs, valE, hvta, nullBs?), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundSl then
      let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
      let hKeepQ : Q(IProp $GF) ← pure hKeep
      let hLoanQ : Q(IProp $GF) ← pure hLoan
      let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
      let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
        #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
          some pfRem, some pfHalf, some pfAdd]
      let qh ← mkAppM ``Qp.half #[q]
      let ipropGF ← mkAppM ``Iris.IProp #[GF]
      let psiTy ← mkArrow (mkConst ``C11.Val) ipropGF
      if isInt then
        let τi := τW.getArg! 0
        let hirM ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.inRange #[τi, valE]) (mkConst ``Bool.true))
        solveEvalSideOrGoal hirM
        let w ← mkAppM ``C11.Val.ofInt #[τi, valE]
        let hl ← withLocalDeclD `Ψ psiTy fun ψ => do
          let body ← mkAppOptM ``C11.IrisLogic.wpΔ_ro_load_slice_int
            #[some GF, some hlc, some G, some E, some a, some aid, some off, some qh, some am, some eff,
              some p, some τi, some valE, some ψ, some hvta, some hirM]
          mkLambdaFVars #[ψ] body
        return some (w, hLoanQ, hl, ⟨eΔnext, hypsNext, pfBorrow⟩)
      else
        let qual := τW.getArg! 0
        let pt := τW.getArg! 1
        let (_, te) ← mkGProgTagEnv G
        let hlenTy ← mkEq (← mkAppM ``List.length #[bs]) (← mkAppM ``C11.sizeof #[te, τ])
        let some hlen ← trySolveSide? hlenTy | return none
        let ov ← mkAppM ``C11.ObjVal.ptr #[valE]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        let hrepTy ← mkAppM ``C11.Represents #[te, τ, bs, lv]
        let hrep? ← (do
          if let some null8 := nullBs? then
            if let some hsz8 ← trySolveSide? (← mkEq (← mkAppM ``C11.sizeof #[te, τ]) (mkNatLit 8)) then
              if ← isDefEq bs null8 then
                let eqTy ← mkEq bs null8
                let hbsPf := mkExpectedPropHint (← mkEqRefl null8) eqTy
                return some (← mkAppM ``C11.IrisLogic.represents_ptr_null_zeros_eq #[te, qual, pt, bs, hbsPf, hsz8])
              return some (← mkAppM ``C11.IrisLogic.represents_ptr_null_zeros #[te, qual, pt, hsz8])
          if let some r ← trySolveSide? hrepTy then return some r
          let encP ← mkAppM ``C11.encodePtr #[valE]
          if ← isDefEq bs encP then
            try
              if let some hsz8 ← trySolveSide? (← mkEq (← mkAppM ``C11.sizeof #[te, τ]) (mkNatLit 8)) then
                return some (← mkAppM ``C11.IrisLogic.represents_ptr_ok #[te, qual, pt, valE, hsz8])
              return none
            catch _ => return none
          return none)
        let some hrep := hrep? | return none
        let w ← mkAppM ``C11.Val.ofPtr #[valE]
        let hl ← withLocalDeclD `Ψ psiTy fun ψ => do
          let body ← mkAppOptM ``C11.IrisLogic.wpΔ_ro_load_slice_ptr_eq
            #[some GF, some hlc, some G, some E, some a, some aid, some off, some qh, some am, some eff,
              some p, some valE, some qual, some pt, some bs, some ψ, some hvta, some hlen, some hrep]
          mkLambdaFVars #[ψ] body
        return some (w, hLoanQ, hl, ⟨eΔnext, hypsNext, pfBorrow⟩)
  -- 3. Try `ArraySliceFrom` / `ArraySlice` for integer array element loads
  if isInt then
    if let some (aid, dom, idx) ← extractObjPtr? p then
      let domW ← whnf dom
      let tryArr :=
        domW.isAppOfArity ``C11.SubobjDomain.array 2 ||
        !(domW.isAppOf ``C11.SubobjDomain.single || domW.isAppOf ``C11.SubobjDomain.raw)
      if tryArr then
        let τi := τW.getArg! 0
        let foundArr ← hyps.removeG false fun name vid pBool ty => do
          let tyW := ty.consumeMData
          let parsed? ← (do
            if tyW.isAppOf ``C11.IrisLogic.ArraySliceFrom then
              let args := tyW.getAppArgs
              if args.size < 13 then return none
              return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!, args[12]!)
            else if tyW.isAppOf ``C11.IrisLogic.ArraySlice then
              let args := tyW.getAppArgs
              if args.size < 12 then return none
              return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[11]!, mkNatLit 0, args[10]!)
            else return none)
          let some (aAid, am, eff, baseOff, stride, q, enc, arr, start, len) := parsed? | return none
          unless ← isDefEq aAid aid do return none
          let enc0 ← unwrapLetFVars enc
          let encMatch0 ← (do
            if enc0.isAppOfArity ``C11.encodeInt 1 then
              isDefEq (enc0.getArg! 0) τi
            else pure false)
          unless encMatch0 do
            let encW ← whnf enc
            let encMatchW ← (do
              if encW.isAppOfArity ``C11.encodeInt 1 then
                isDefEq (encW.getArg! 0) τi
              else pure false)
            unless encMatchW do
              return none
          let some hlo ← trySolveSide? (← mkAppM ``LE.le #[start, idx]) | return none
          let some hhi ← trySolveSide? (← mkAppM ``LT.lt #[idx, ← mkAppM ``HAdd.hAdd #[start, len]]) | return none
          let mulOff ← mkAppM ``HMul.hMul #[idx, stride]
          let elemOff ← mkAppM ``HAdd.hAdd #[baseOff, mulOff]
          let hvta? ← (do
            if let some pf ← proveVTADirect? G am eff p τ aid elemOff then
              return some pf
            if ← isDefEq baseOff (mkNatLit 0) then
              if let some pf0 ← proveVTADirect? G am eff p τ aid mulOff then
                let (_, te) ← mkGProgTagEnv G
                let fam ← withLocalDeclD `_o (mkConst ``Nat) fun o => do
                  mkLambdaFVars #[o] (← mkAppM ``C11.IrisLogic.validTypedAccess #[te, am, eff, p, τ, aid, o])
                let hzero ← mkAppM ``Nat.zero_add #[mulOff]
                return some (← mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[fam, hzero], pf0])
            return none)
          let some hvta := hvta? | return none
          let valE := mkApp arr idx
          return some (name, vid, pBool, ty, am, eff, baseOff, stride, q, arr, start, len, valE, hlo, hhi, hvta)
        if let some ⟨(name, vid, pBool, origTy, am, eff, baseOff, stride, q, arr, start, len, valE, hlo, hhi, hvta), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundArr then
          let hirM ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.inRange #[τi, valE]) (mkConst ``Bool.true))
          solveEvalSideOrGoal hirM
          let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
          let hKeepQ : Q(IProp $GF) ← pure hKeep
          let hLoanQ : Q(IProp $GF) ← pure hLoan
          let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
          let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
            #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
              some pfRem, some pfHalf, some pfAdd]
          let qh ← mkAppM ``Qp.half #[q]
          let w ← mkAppM ``C11.Val.ofInt #[τi, valE]
          let ipropGF ← mkAppM ``Iris.IProp #[GF]
          let psiTy ← mkArrow (mkConst ``C11.Val) ipropGF
          let hl ← withLocalDeclD `Ψ psiTy fun ψ => do
            let body ← mkAppOptM ``C11.IrisLogic.wpΔ_ro_load_arraySlice_int
              #[some GF, some hlc, some G, some E, some a, some aid, some am, some eff,
                some baseOff, some stride, some qh, some τi, some arr, some start, some len,
                some idx, some p, some ψ, some hlo, some hhi, some hvta, some hirM]
            mkLambdaFVars #[ψ] body
          return some (w, hLoanQ, hl, ⟨eΔnext, hypsNext, pfBorrow⟩)
  return none

/-- Borrow a half-share `LiveStep aid am W` witness from any live resource for `aid` in `hyps`. -/
def borrowLiveWitness? {u : Level} {prop : Q(Type u)}
    (GF : Q(BundledGFunctors.{0, 0, 0})) (hlc : Q(HasLC)) (G : Q(C11GS $hlc $GF))
    (aid : Expr)
    (bi : Q(BI $prop)) (ehyps : Q($prop)) (hyps : Hyps bi ehyps) :
    ProofModeM (Option (Expr × Q(IProp $GF) × Expr × Σ (eΔ' : Q($prop)), Hyps bi eΔ' × Expr)) := do
  -- Priority 1: `Slice`
  let foundSl ← hyps.removeG false fun name vid pBool ty => do
    let tyW := ty.consumeMData
    unless tyW.isAppOf ``C11.IrisLogic.Slice do return none
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    unless ← isDefEq args[3]! aid do return none
    let bs := args[8]!
    let some hne ← trySolveSide? (← mkAppM ``GT.gt #[← mkAppM ``List.length #[bs], mkNatLit 0]) | return none
    return some (name, vid, pBool, ty, args[4]!, args[5]!, args[6]!, args[7]!, bs, hne)
  if let some ⟨(name, vid, pBool, origTy, off, q, am, eff, bs, hne), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundSl then
    let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
    let hKeepQ : Q(IProp $GF) ← pure hKeep
    let hLoanQ : Q(IProp $GF) ← pure hLoan
    let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
    let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
      #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
        some pfRem, some pfHalf, some pfAdd]
    let qh ← mkAppM ``Qp.half #[q]
    let hlive ← mkAppOptM ``C11.IrisLogic.liveStep_slice
      #[some GF, some hlc, some G, some aid, some off, some qh, some am, some eff, some bs, some hne]
    return some (am, hLoanQ, hlive, ⟨eΔnext, hypsNext, pfBorrow⟩)
  -- Priority 2: `PointsTo` / `WritablePointsTo` / `Writable` / `WritableFrac` / `Var` / `VarFrac`
  let foundPt ← hyps.removeG false fun name vid pBool ty => do
    let tyW := ty.consumeMData
    let (_, te) ← mkGProgTagEnv G
    let parsed? ← (do
      if tyW.isAppOf ``C11.IrisLogic.PointsTo then
        let args := tyW.getAppArgs
        if args.size ≥ 9 then return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.WritablePointsTo then
        let args := tyW.getAppArgs
        if args.size ≥ 9 then return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.Writable then
        let args := tyW.getAppArgs
        if args.size ≥ 6 then
          let x := args[3]!
          let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
          return some (← mkAppM ``C11.IrisLogic.Place.am #[x], ← mkAppM ``C11.IrisLogic.Place.eff #[x], ← mkAppM ``C11.IrisLogic.Place.ptr #[x], args[4]!, one, args[5]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.WritableFrac then
        let args := tyW.getAppArgs
        if args.size ≥ 7 then
          let x := args[3]!
          return some (← mkAppM ``C11.IrisLogic.Place.am #[x], ← mkAppM ``C11.IrisLogic.Place.eff #[x], ← mkAppM ``C11.IrisLogic.Place.ptr #[x], args[4]!, args[5]!, args[6]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.Var then
        let args := tyW.getAppArgs
        if args.size ≥ 5 then
          let sl := args[3]!
          let x ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
          let τ ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
          let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
          return some (← mkAppM ``C11.IrisLogic.Place.am #[x], ← mkAppM ``C11.IrisLogic.Place.eff #[x], ← mkAppM ``C11.IrisLogic.Place.ptr #[x], τ, one, args[4]!)
        else return none
      else if tyW.isAppOf ``C11.IrisLogic.VarFrac then
        let args := tyW.getAppArgs
        if args.size ≥ 6 then
          let sl := args[3]!
          let x ← mkAppM ``C11.IrisLogic.Slot.place #[sl, te]
          let τ ← mkAppM ``C11.IrisLogic.Slot.ty #[sl]
          return some (← mkAppM ``C11.IrisLogic.Place.am #[x], ← mkAppM ``C11.IrisLogic.Place.eff #[x], ← mkAppM ``C11.IrisLogic.Place.ptr #[x], τ, args[4]!, args[5]!)
        else return none
      else return none)
    let some (am, eff, p, τ, q, lv) := parsed? | return none
    let some (pAid, dom, idx) ← extractObjPtr? p | return none
    unless ← isDefEq pAid aid do return none
    return some (name, vid, pBool, ty, am, eff, dom, idx, τ, q, lv)
  if let some ⟨(name, vid, pBool, origTy, am, eff, dom, idx, τ, q, lv), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundPt then
    let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
    let hKeepQ : Q(IProp $GF) ← pure hKeep
    let hLoanQ : Q(IProp $GF) ← pure hLoan
    let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
    let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
      #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
        some pfRem, some pfHalf, some pfAdd]
    let qh ← mkAppM ``Qp.half #[q]
    let hlive ← mkAppOptM ``C11.IrisLogic.liveStep_pt
      #[some GF, some hlc, some G, some aid, some dom, some idx, some am, some eff, some τ, some qh, some lv]
    return some (am, hLoanQ, hlive, ⟨eΔnext, hypsNext, pfBorrow⟩)
  -- Priority 3: `ArraySliceFrom` / `ArraySlice`
  let foundArr ← hyps.removeG false fun name vid pBool ty => do
    let tyW := ty.consumeMData
    let parsed? ← (do
      if tyW.isAppOf ``C11.IrisLogic.ArraySliceFrom then
        let args := tyW.getAppArgs
        if args.size < 13 then return none
        return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[10]!, args[11]!, args[12]!)
      else if tyW.isAppOf ``C11.IrisLogic.ArraySlice then
        let args := tyW.getAppArgs
        if args.size < 12 then return none
        return some (args[3]!, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!, args[9]!, args[11]!, mkNatLit 0, args[10]!)
      else return none)
    let some (aAid, am, eff, baseOff, stride, q, enc, arr, start, len) := parsed? | return none
    unless ← isDefEq aAid aid do return none
    let some hpos ← trySolveSide? (← mkAppM ``GT.gt #[len, mkNatLit 0]) | return none
    let firstBs := mkApp enc (mkApp arr start)
    let some hne ← trySolveSide? (← mkAppM ``GT.gt #[← mkAppM ``List.length #[firstBs], mkNatLit 0]) | return none
    return some (name, vid, pBool, ty, am, eff, baseOff, stride, q, enc, arr, start, len, hpos, hne)
  if let some ⟨(name, vid, pBool, origTy, am, eff, baseOff, stride, q, enc, arr, start, len, hpos, hne), eΔrem, hypsRem, _, _, _, _, pfRem⟩ := foundArr then
    let some (hKeep, hLoan, pfHalf) ← splitHalfInfo? GF hlc G origTy | return none
    let hKeepQ : Q(IProp $GF) ← pure hKeep
    let hLoanQ : Q(IProp $GF) ← pure hLoan
    let ⟨eΔnext, hypsNext, pfAdd⟩ := hypsRem.add bi name vid pBool hKeepQ
    let pfBorrow ← mkAppOptM ``C11.IrisLogic.bi_borrow_half
      #[some GF, some ehyps, some eΔrem, some eΔnext, some origTy, some hKeepQ, some hLoanQ,
        some pfRem, some pfHalf, some pfAdd]
    let qh ← mkAppM ``Qp.half #[q]
    let hlive ← mkAppOptM ``C11.IrisLogic.liveStep_arraySlice
      #[some GF, some hlc, some G, some aid, some am, some eff, some baseOff, some stride,
        some qh, some enc, some arr, some start, some len, some hpos, some hne]
    return some (am, hLoanQ, hlive, ⟨eΔnext, hypsNext, pfBorrow⟩)
  return none

/-- Scan local hypotheses for `∀ m, C11.requireLive m aid = .ok am → lhs = .ok rhs`
    matching `expectedLhs`. Returns `(rhs, decl.toExpr)` without mutating metavariables. -/
def findLocalLiveEqOk? (aid am expectedLhs : Expr) : MetaM (Option (Expr × Expr)) := do
  let mStateTy := mkConst ``C11.MemState
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    let matched? ← withoutModifyingState do
      try
        forallTelescope ty fun xs body => do
          if xs.size != 2 then return none
          let m := xs[0]!
          unless ← isDefEq (← inferType m) mStateTy do return none
          let okMeta := mkAppN (mkConst ``Except.ok [.zero, .zero])
            #[mkConst ``C11.FaultReason, mkConst ``C11.AllocMeta, am]
          let reqExpected ← mkEq (← mkAppM ``C11.requireLive #[m, aid]) okMeta
          unless ← isDefEq (← inferType xs[1]!) reqExpected do return none
          let some (_, lhs, rhs) := body.eq? | return none
          unless rhs.isAppOfArity ``Except.ok 3 do return none
          let lhsWithM := expectedLhs.replace fun e =>
            if e.isBVar && e.bvarIdx! == 0 then some m else none
          let lhsW := lhs.consumeMData
          let expW := lhsWithM.consumeMData
          if lhsW.getAppFn.constName? != expW.getAppFn.constName? then return none
          let lArgs := lhsW.getAppArgs
          let eArgs := expW.getAppArgs
          if lArgs.size != eArgs.size then return none
          for i in [0:lArgs.size] do
            unless ← isDefEq lArgs[i]! eArgs[i]! do return none
          return some (rhs.getArg! 2, decl.toExpr)
      catch _ => return none
    if matched?.isSome then return matched?
  return none

/-- Synthesize `(v', heval : evalTermBinOp op τi v1 v2 = .ok v')`. -/
def synthEvalBinOp? (op τi v1 v2 : Expr) : ProofModeM (Option (Expr × Expr)) := do
  let targetLhs ← mkAppM ``C11.evalTermBinOp #[op, τi, v1, v2]
  -- 1. Local hypothesis (structural arg match — never unfolds `evalTermBinOp`)
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let ty ← instantiateMVars decl.type
    if let some (_, lhs, rhs) := ty.eq? then
      let lhsW := lhs.consumeMData
      if rhs.isAppOfArity ``Except.ok 3 && lhsW.isAppOfArity ``C11.evalTermBinOp 4 then
        let s ← saveState
        try
          if (← isDefEq (lhsW.getArg! 0) op) &&
             (← isDefEq (lhsW.getArg! 1) τi) &&
             (← isDefEq (lhsW.getArg! 2) v1) &&
             (← isDefEq (lhsW.getArg! 3) v2) then
            return some (rhs.getArg! 2, decl.toExpr)
          restoreState s
        catch _ =>
          restoreState s
  -- 2. Try symbolic integer lemmas first for arithmetic/comparisons (keeps `tInt` and
  --    expressions clean, e.g. `0 + 4`), and fall back to concrete reduction for
  --    closed terms (e.g. `6 & 3` → `2`).
  let tryConcrete? : ProofModeM (Option (Expr × Expr)) := do
    if targetLhs.hasFVar then return none
    let red ← withTransparency .default (whnf targetLhs)
    unless red.isAppOfArity ``Except.ok 3 do return none
    let vRaw := red.getArg! 2
    let vClean ← (do
      if let some (τOut, nOut) ← extractIntVal? vRaw then
        let tIntE := mkConst ``C11.tInt
        let τClean ←
          if ← isDefEq τOut τi then pure τi
          else if ← isDefEq τOut tIntE then pure tIntE
          else withTransparency .default (whnf τOut)
        let nRed ← withTransparency .default (Lean.Meta.reduce nOut (skipTypes := true) (skipProofs := true))
        let nClean :=
          match nRed with
          | .app (.const ``Int.ofNat _) natE =>
            match natE.nat? with
            | some k => mkAppN (mkConst ``OfNat.ofNat [.zero]) #[mkConst ``Int, mkRawNatLit k, mkApp (mkConst ``instOfNat) (mkRawNatLit k)]
            | none => nRed
          | _ => nRed
        mkAppM ``C11.Val.ofInt #[τClean, nClean]
      else
        pure vRaw)
    let okClean := mkAppN (mkConst ``Except.ok [.zero, .zero])
      #[mkConst ``C11.FaultReason, mkConst ``C11.Val, vClean]
    if ← isDefEq targetLhs okClean then
      return some (vClean, ← mkEqRefl okClean)
    else
      return some (vRaw, ← mkEqRefl red)
  let opW ← whnf op
  let opName := opW.getAppFn.constName?
  let isBitOrShift :=
    opName == some ``C11.BinOp.bitAnd || opName == some ``C11.BinOp.bitOr ||
    opName == some ``C11.BinOp.bitXor || opName == some ``C11.BinOp.shl ||
    opName == some ``C11.BinOp.shr
  if isBitOrShift then
    if let some res ← tryConcrete? then return some res
  -- 3. Symbolic integer lemmas (shifts allow differing operand types per C11 §6.5.7!)
  let some (τ1, n1) ← extractIntVal? v1 | return (← tryConcrete?)
  let some (τ2, n2) ← extractIntVal? v2 | return (← tryConcrete?)
  let isShift := opName == some ``C11.BinOp.shl || opName == some ``C11.BinOp.shr
  unless ← isDefEq τ1 τi do return (← tryConcrete?)
  if !isShift then
    unless ← isDefEq τ2 τi do return (← tryConcrete?)
  let signedness ← whnf (← mkProjection τi `signedness)
  let isSigned := signedness.isConstOf ``C11.Signedness.signed
  let isUnsigned := signedness.isConstOf ``C11.Signedness.unsigned
  let tIntE := mkConst ``C11.tInt
  let mkResVal (tyE nE : Expr) : MetaM Expr :=
    mkAppM ``C11.Val.ofInt #[tyE, nE]
  let tryUnsignedInRange (inRangeLem wrapLem : Name) (resE : Expr) : ProofModeM (Expr × Expr) := do
    let hrTy ← mkEq (← mkAppM ``C11.inRange #[τi, resE]) (mkConst ``Bool.true)
    if let some hrPf ← trySolveSide? hrTy then
      let hsTy ← mkEq (← mkProjection τi `signedness) (mkConst ``C11.Signedness.unsigned)
      let hpTy ← mkEq (← mkAppM ``C11.promoteInt #[τi]) τi
      let haTy ← mkEq (← mkAppM ``C11.inRange #[τi, n1]) (mkConst ``Bool.true)
      let hbTy ← mkEq (← mkAppM ``C11.inRange #[τi, n2]) (mkConst ``Bool.true)
      if let (some hs, some hp, some ha, some hb) :=
          (← trySolveSide? hsTy, ← trySolveSide? hpTy, ← trySolveSide? haTy, ← trySolveSide? hbTy) then
        let pf ← mkAppOptM inRangeLem #[some τi, some n1, some n2, some hs, some hp, some ha, some hb, some hrPf]
        return (← mkResVal τi resE, pf)
    let bits ← mkAppM ``C11.intWidthBits #[τi]
    let wrapped ← mkAppM ``C11.wrapUnsigned #[bits, resE]
    let pf ← applyWithSides wrapLem #[some τi, some n1, some n2]
    return (← mkResVal τi wrapped, pf)
  match opName with
  | some ``C11.BinOp.add =>
    let sumE ← mkAppM ``HAdd.hAdd #[n1, n2]
    if isSigned then
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_add_signed
        #[some τi, some n1, some n2]
      return some (← mkResVal τi sumE, pf)
    else if isUnsigned then
      return some (← tryUnsignedInRange ``C11.IrisLogic.evalTermBinOp_add_unsigned_inRange
        ``C11.IrisLogic.evalTermBinOp_add_unsigned sumE)
    else return none
  | some ``C11.BinOp.sub =>
    let diffE ← mkAppM ``HSub.hSub #[n1, n2]
    if isSigned then
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_sub_signed
        #[some τi, some n1, some n2]
      return some (← mkResVal τi diffE, pf)
    else if isUnsigned then
      return some (← tryUnsignedInRange ``C11.IrisLogic.evalTermBinOp_sub_unsigned_inRange
        ``C11.IrisLogic.evalTermBinOp_sub_unsigned diffE)
    else return none
  | some ``C11.BinOp.mul =>
    let prodE ← mkAppM ``HMul.hMul #[n1, n2]
    if isSigned then
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_mul_signed
        #[some τi, some n1, some n2]
      return some (← mkResVal τi prodE, pf)
    else if isUnsigned then
      return some (← tryUnsignedInRange ``C11.IrisLogic.evalTermBinOp_mul_unsigned_inRange
        ``C11.IrisLogic.evalTermBinOp_mul_unsigned prodE)
    else return none
  | some ``C11.BinOp.rem =>
    if isUnsigned then
      let remE ← mkAppM ``HMod.hMod #[n1, n2]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_rem_unsigned
        #[some τi, some n1, some n2]
      return some (← mkResVal τi remE, pf)
    else if isSigned then
      let remE ← mkAppM ``Int.tmod #[n1, n2]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_rem_signed
        #[some τi, some n1, some n2]
      return some (← mkResVal τi remE, pf)
    else return none
  | some ``C11.BinOp.div =>
    if isUnsigned then
      let divE ← mkAppM ``HDiv.hDiv #[n1, n2]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_div_unsigned
        #[some τi, some n1, some n2]
      return some (← mkResVal τi divE, pf)
    else if isSigned then
      let divE ← mkAppM ``Int.tdiv #[n1, n2]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_div_signed
        #[some τi, some n1, some n2]
      return some (← mkResVal τi divE, pf)
    else return none
  | some ``C11.BinOp.shl =>
    let bits ← mkAppM ``C11.intWidthBits #[τi]
    let pow ← mkAppM ``HPow.hPow #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 2, none], ← mkAppM ``Int.toNat #[n2]]
    let raw ← mkAppM ``HMul.hMul #[n1, pow]
    if isUnsigned then
      let wrapped ← mkAppM ``C11.wrapUnsigned #[bits, raw]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_shl_unsigned #[some τi, some τ2, some n1, some n2]
      return some (← mkResVal τi wrapped, pf)
    else if isSigned then
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_shl_signed #[some τi, some τ2, some n1, some n2]
      return some (← mkResVal τi raw, pf)
    else return none
  | some ``C11.BinOp.shr =>
    if isUnsigned then
      let bits ← mkAppM ``C11.intWidthBits #[τi]
      let shifted ← mkAppM ``HShiftRight.hShiftRight
        #[← mkAppM ``Int.toNat #[← mkAppM ``C11.wrapUnsigned #[bits, n1]], ← mkAppM ``Int.toNat #[n2]]
      let shiftedI ← mkAppM ``Int.ofNat #[shifted]
      let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_shr_unsigned #[some τi, some τ2, some n1, some n2]
      return some (← mkResVal τi shiftedI, pf)
    else if isSigned then
      let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
      let twoI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 2, none]
      let denom ← mkAppM ``HPow.hPow #[twoI, ← mkAppM ``Int.toNat #[n2]]
      let tdivE ← mkAppM ``Int.tdiv #[n1, denom]
      if let some _ ← trySolveSide? (← mkAppM ``LE.le #[zeroI, n1]) then
        let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_shr_signed_nonneg
          #[some τi, some τ2, some n1, some n2]
        return some (← mkResVal τi tdivE, pf)
      else
        let fdivE ← mkAppM ``Int.fdiv #[n1, denom]
        let condE ← mkAppM ``LT.lt #[n1, zeroI]
        let resE ← mkAppM ``ite #[condE, fdivE, tdivE]
        let pf ← applyWithSides ``C11.IrisLogic.evalTermBinOp_shr_signed #[some τi, some τ2, some n1, some n2]
        return some (← mkResVal τi resE, pf)
    else return none
  | some ``C11.BinOp.bitAnd | some ``C11.BinOp.bitOr | some ``C11.BinOp.bitXor =>
    let (lemName, bvOp) := match opName with
      | some ``C11.BinOp.bitAnd => (``C11.IrisLogic.evalTermBinOp_bitAnd_ok, ``HAnd.hAnd)
      | some ``C11.BinOp.bitOr  => (``C11.IrisLogic.evalTermBinOp_bitOr_ok, ``HOr.hOr)
      | _                       => (``C11.IrisLogic.evalTermBinOp_bitXor_ok, ``HXor.hXor)
    let bits ← mkAppM ``C11.intWidthBits #[τi]
    let va ← mkAppM ``BitVec.ofNat #[bits, ← mkAppM ``Int.toNat #[← mkAppM ``C11.wrapUnsigned #[bits, n1]]]
    let vb ← mkAppM ``BitVec.ofNat #[bits, ← mkAppM ``Int.toNat #[← mkAppM ``C11.wrapUnsigned #[bits, n2]]]
    let resNat ← mkAppM ``BitVec.toNat #[← mkAppM bvOp #[va, vb]]
    let resI ← mkAppM ``C11.convInt #[τi, ← mkAppM ``Int.ofNat #[resNat]]
    let pf ← applyWithSides lemName #[some τi, some n1, some n2]
    return some (← mkResVal τi resI, pf)
  | some ``C11.BinOp.eq | some ``C11.BinOp.ne
  | some ``C11.BinOp.lt | some ``C11.BinOp.le
  | some ``C11.BinOp.gt | some ``C11.BinOp.ge =>
    let (lemName, mkProp) := match opName with
      | some ``C11.BinOp.eq => (``C11.IrisLogic.evalTermBinOp_eq_int, fun a b => mkEq a b)
      | some ``C11.BinOp.ne => (``C11.IrisLogic.evalTermBinOp_ne_int, fun a b => mkAppM ``Ne #[a, b])
      | some ``C11.BinOp.lt => (``C11.IrisLogic.evalTermBinOp_lt_int, fun a b => mkAppM ``LT.lt #[a, b])
      | some ``C11.BinOp.le => (``C11.IrisLogic.evalTermBinOp_le_int, fun a b => mkAppM ``LE.le #[a, b])
      | some ``C11.BinOp.gt => (``C11.IrisLogic.evalTermBinOp_gt_int, fun a b => mkAppM ``GT.gt #[a, b])
      | _                    => (``C11.IrisLogic.evalTermBinOp_ge_int, fun a b => mkAppM ``GE.ge #[a, b])
    let pExpr ← mkProp n1 n2
    let oneI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]
    let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
    let resI ← mkAppM ``ite #[pExpr, oneI, zeroI]
    let pf ← applyWithSides lemName #[some τi, some n1, some n2]
    return some (← mkResVal tIntE resI, pf)
  | _ => return none

/-- Recursively synthesize `ROEval E a term w R` from the Iris context `hyps`,
    using fractional borrowing so resources stay intact for repeated reads & stores. -/
partial def synthROEval {u : Level} {prop : Q(Type u)}
    (GF : Q(BundledGFunctors.{0, 0, 0})) (hlc : Q(HasLC)) (G : Q(C11GS $hlc $GF))
    (E a : Expr) (hfn? : Option (Expr × Expr))
    (bi : Q(BI $prop)) (ehyps : Q($prop)) (hyps : Hyps bi ehyps)
    (term : Expr) : ProofModeM (ROEvalResult GF bi ehyps) := do
  let tW ← whnf term
  let mkEmp : MetaM (Q(IProp $GF)) := do
    let ipropGF ← mkAppM ``Iris.IProp #[GF]
    mkAppOptM ``Iris.BI.BIBase.emp #[some ipropGF, none]
  let (_, te) ← mkGProgTagEnv G
  match tW.getAppFn.constName? with
  | some ``C11.Term.val =>
    let v := tW.getArg! 0
    let empE ← mkEmp
    let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_val
      #[some GF, some hlc, some G, some E, some a, some v, some empE]
    let pfBi ← mkAppOptM ``C11.IrisLogic.bi_split_emp #[some GF, some ehyps]
    return { val := v, res := empE, isEmp := true, pfRO, eΔ' := ehyps, hyps' := hyps, pfBi }

  | some ``C11.Term.localAddr =>
    let did := tW.getArg! 0
    let some (fdef, hfn) := hfn?
      | throwIPMError m!"c11_eval: cannot resolve function lookup for `localAddr {did}`"
    let slotOpt ← whnf (← mkAppM ``C11.lookupSlot #[a, did])
    unless slotOpt.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: `lookupSlot a {did}` did not reduce to `some aid`, got {slotOpt}"
    let aid := slotOpt.getArg! 1
    let tyOpt ← whnf (← mkAppM ``C11.lookupDeclType #[fdef, did])
    unless tyOpt.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: `lookupDeclType fdef {did}` did not reduce to `some ty`, got {tyOpt}"
    let ty := tyOpt.getArg! 1
    let hslot ← mkEqRefl slotOpt
    let hty ← mkEqRefl tyOpt
    let p ← mkAppM ``C11.initialDeclaredPtr #[aid, ty]
    let v ← mkAppM ``C11.Val.ofPtr #[p]
    let empE ← mkEmp
    let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_localAddr
      #[some GF, some hlc, some G, some E, some a, some did, some fdef, some aid, some ty,
        some empE, some hfn, some hslot, some hty]
    let pfBi ← mkAppOptM ``C11.IrisLogic.bi_split_emp #[some GF, some ehyps]
    return { val := v, res := empE, isEmp := true, pfRO, eΔ' := ehyps, hyps' := hyps, pfBi }

  | some ``C11.Term.load =>
    let τ := tW.getArg! 0
    let ep := tW.getArg! 1
    let rEp ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let some p ← extractPtrVal? rEp.val
      | throwIPMError m!"c11_eval: load address did not evaluate to a concrete pointer: {rEp.val}"
    let some (wVal, rCell, pfLoad, ⟨eΔ2, hyps2, pfBorrow⟩) ←
        borrowReadResource? GF hlc G E a p τ bi rEp.eΔ' rEp.hyps'
      | throwIPMError m!"c11_eval: cannot find readable `PointsTo`/`Writable*`/`Var*`/`Slice`/`ArraySlice` for pointer {p} and type {τ}"
    if rEp.isEmp then
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_load_compose_emp
        #[some GF, some hlc, some G, some E, some a, some τ, some ep, some p, some wVal,
          some rCell, some rEp.pfRO, some pfLoad]
      return { val := wVal, res := rCell, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
    else
      let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, rCell]
      let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res rCell rEp.pfBi pfBorrow
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_load_compose
        #[some GF, some hlc, some G, some E, some a, some τ, some ep, some p, some wVal,
          some rEp.res, some rCell, some rEp.pfRO, some pfLoad]
      return { val := wVal, res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }

  | some ``C11.Term.memberShift =>
    let ep := tW.getArg! 0
    let tag := tW.getArg! 1
    let fld := tW.getArg! 2
    let rEp ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let some p ← extractPtrVal? rEp.val
      | throwIPMError m!"c11_eval: memberShift base did not evaluate to a pointer: {rEp.val}"
    let some (aid, dom, idx) ← extractObjPtr? p
      | throwIPMError m!"c11_eval: memberShift base is not an object pointer: {p}"
    let some (am, wRes, hlive, ⟨eΔ2, hyps2, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi rEp.eΔ' rEp.hyps'
      | throwIPMError m!"c11_eval: cannot find live witness for allocation {aid} in memberShift"
    -- First check for a local parametric `memberShift` lemma (e.g. `rb_shifts_ok`, `node_valid_memberShift`)
    let msLhs := mkAppN (mkConst ``C11.memberShift) #[te, mkBVar 0, p, tag, fld]
    if let some (p', hms) ← findLocalLiveEqOk? aid am msLhs then
      let v' ← mkAppM ``C11.Val.ofPtr #[p']
      if rEp.isEmp then
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_memberShift_emp
          #[some GF, some hlc, some G, some E, some a, some ep, some tag, some fld,
            some p, some p', some aid, some am, some wRes, some hlive, some hms, some rEp.pfRO]
        return { val := v', res := wRes, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
      else
        let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, wRes]
        let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res wRes rEp.pfBi pfBorrow
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_memberShift
          #[some GF, some hlc, some G, some E, some a, some ep, some tag, some fld,
            some p, some p', some aid, some am, some rEp.res, some wRes, some hlive, some hms, some rEp.pfRO]
        return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: memberShift needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
    let domW ← whnf domRes
    unless domW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: memberShift `resolveDomain` failed for {dom}"
    let di := domW.getArg! 1
    let epRes ← mkAppM ``C11.SubobjDomain.elemPath #[dom, idx]
    let epW ← whnf epRes
    unless epW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: memberShift `elemPath` failed for {dom}, {idx}"
    let pair ← (do
      let epRaw := epW.getArg! 1
      let epRawW ← whnf epRaw
      if epRawW.isAppOfArity ``Prod.mk 4 then
        return (epRawW.getArg! 2, epRawW.getArg! 3)
      else
        throwIPMError m!"c11_eval: arrayDecay `elemPath` returned unexpected pair {epRawW}")
    let root := pair.1
    let epath := pair.2
    let diCount ← whnf (← mkProjection di `count)
    let some hlt ← trySolveSide? (← mkAppM ``LT.lt #[idx, diCount])
      | throwIPMError m!"c11_eval: memberShift index out of bounds"
    let diElem ← whnf (← mkProjection di `elem)
    let helem ← mkEqRefl diElem
    let ltRes ← mkAppM ``C11.lookupTag #[teC, tag]
    let ltW ← whnf ltRes
    unless ltW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: memberShift `lookupTag` failed for {tag}"
    let tagDef ← whnf (ltW.getArg! 1)
    let (ord, hms, newPath) ← (do
      if tagDef.isAppOfArity ``C11.TagDef.structDef 4 then
        let fields := tagDef.getArg! 0
        let fam := tagDef.getArg! 1
        let sz := tagDef.getArg! 2
        let al := tagDef.getArg! 3
        let foRes ← mkAppM ``C11.findFieldOrd #[fields, fld, mkNatLit 0]
        let foW ← whnf foRes
        unless foW.isAppOfArity ``Option.some 2 do
          throwIPMError m!"c11_eval: memberShift field {fld} not found in struct {tag}"
        let foPair ← whnf (foW.getArg! 1)
        let ord ← whnf (foPair.getArg! 2)
        let fdef := foPair.getArg! 3
        let hdom ← mkEqRefl domRes
        let hep ← mkEqRefl epRes
        let htagLookup ← mkEqRefl ltRes
        let hord ← mkEqRefl foRes
        let hms ← mkAppOptM ``C11.IrisLogic.memberShift_ok_of_lookup
          #[some te, some teC, some aid, some am, some dom, some idx, some di, some root, some epath,
            some tag, some fld, some fields, some fam, some sz, some al, some ord, some fdef,
            some htag, some hdom, some hep, some hlt, some helem, some htagLookup, some hord]
        let fieldStep ← mkAppM ``C11.PathStep.field #[ord]
        let newPath ← whnf (← mkAppM ``List.append #[epath, ← mkAppM ``List.cons #[fieldStep, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)]])
        return (ord, hms, newPath)
      else if tagDef.isAppOfArity ``C11.TagDef.unionDef 3 then
        let fields := tagDef.getArg! 0
        let sz := tagDef.getArg! 1
        let al := tagDef.getArg! 2
        let pred ← withLocalDeclD `f (← mkAppM ``Prod #[mkConst ``String, mkConst ``C11.CType]) fun f => do
          mkLambdaFVars #[f] (← mkAppM ``BEq.beq #[← mkAppM ``Prod.fst #[f], fld])
        let fiRes ← mkAppM ``List.findIdx? #[pred, fields]
        let fiW ← whnf fiRes
        unless fiW.isAppOfArity ``Option.some 2 do
          throwIPMError m!"c11_eval: memberShift field {fld} not found in union {tag}"
        let ord ← whnf (fiW.getArg! 1)
        let hdom ← mkEqRefl domRes
        let hep ← mkEqRefl epRes
        let htagLookup ← mkEqRefl ltRes
        let hord ← mkEqRefl fiRes
        let hms ← mkAppOptM ``C11.IrisLogic.memberShift_union_ok_of_lookup
          #[some te, some teC, some aid, some am, some dom, some idx, some di, some root, some epath,
            some tag, some fld, some fields, some sz, some al, some ord,
            some htag, some hdom, some hep, some hlt, some helem, some htagLookup, some hord]
        let fieldStep ← mkAppM ``C11.PathStep.field #[ord]
        let newPath ← whnf (← mkAppM ``List.append #[epath, ← mkAppM ``List.cons #[fieldStep, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)]])
        return (ord, hms, newPath)
      else
        throwIPMError m!"c11_eval: memberShift target {tag} is neither struct nor union")
    let _ := ord
    let newDom ← mkAppM ``C11.SubobjDomain.single #[root, newPath]
    let p' ← mkAppM ``C11.PtrVal.obj #[aid, newDom, mkNatLit 0]
    let v' ← mkAppM ``C11.Val.ofPtr #[p']
    if rEp.isEmp then
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_memberShift_emp
        #[some GF, some hlc, some G, some E, some a, some ep, some tag, some fld,
          some p, some p', some aid, some am, some wRes, some hlive, some hms, some rEp.pfRO]
      return { val := v', res := wRes, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
    else
      let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, wRes]
      let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res wRes rEp.pfBi pfBorrow
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_memberShift
        #[some GF, some hlc, some G, some E, some a, some ep, some tag, some fld,
          some p, some p', some aid, some am, some rEp.res, some wRes, some hlive, some hms, some rEp.pfRO]
      return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }

  | some ``C11.Term.arrayDecay =>
    let ep := tW.getArg! 0
    let rEp ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let some p ← extractPtrVal? rEp.val
      | throwIPMError m!"c11_eval: arrayDecay base did not evaluate to a pointer: {rEp.val}"
    let some (aid, dom, idx) ← extractObjPtr? p
      | throwIPMError m!"c11_eval: arrayDecay base is not an object pointer: {p}"
    let some (am, wRes, hlive, ⟨eΔ2, hyps2, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi rEp.eΔ' rEp.hyps'
      | throwIPMError m!"c11_eval: cannot find live witness for allocation {aid} in arrayDecay"
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: arrayDecay needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
    let domW ← whnf domRes
    unless domW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: arrayDecay `resolveDomain` failed for {dom}"
    let di := domW.getArg! 1
    let epRes ← mkAppM ``C11.SubobjDomain.elemPath #[dom, idx]
    let epW ← whnf epRes
    unless epW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: arrayDecay `elemPath` failed for {dom}, {idx}"
    let pair ← (do
      let epRaw := epW.getArg! 1
      let epRawW ← whnf epRaw
      if epRawW.isAppOfArity ``Prod.mk 4 then
        return (epRawW.getArg! 2, epRawW.getArg! 3)
      else
        throwIPMError m!"c11_eval: arrayDecay `elemPath` returned unexpected pair {epRawW}")
    let root := pair.1
    let epath := pair.2
    let diCount ← whnf (← mkProjection di `count)
    let some hlt ← trySolveSide? (← mkAppM ``LT.lt #[idx, diCount])
      | throwIPMError m!"c11_eval: arrayDecay index out of bounds"
    let diElem ← whnf (← mkProjection di `elem)
    unless diElem.isAppOfArity ``C11.CType.array 2 do
      throwIPMError m!"c11_eval: arrayDecay element is not an array: {diElem}"
    let elemTy := diElem.getArg! 0
    let lenOpt ← whnf (diElem.getArg! 1)
    unless lenOpt.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: arrayDecay array has no static length"
    let len := lenOpt.getArg! 1
    let hdom ← mkEqRefl domRes
    let hep ← mkEqRefl epRes
    let helem ← mkEqRefl diElem
    let had ← mkAppOptM ``C11.IrisLogic.arrayDecay_ok_of_domain
      #[some te, some teC, some aid, some am, some dom, some idx, some di,
        some root, some elemTy, some epath, some len,
        some htag, some hdom, some hep, some hlt, some helem]
    let newDom ← mkAppM ``C11.SubobjDomain.array #[root, epath]
    let p' ← mkAppM ``C11.PtrVal.obj #[aid, newDom, mkNatLit 0]
    let v' ← mkAppM ``C11.Val.ofPtr #[p']
    if rEp.isEmp then
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_arrayDecay_emp
        #[some GF, some hlc, some G, some E, some a, some ep,
          some p, some p', some aid, some am, some wRes, some hlive, some had, some rEp.pfRO]
      return { val := v', res := wRes, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
    else
      let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, wRes]
      let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res wRes rEp.pfBi pfBorrow
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_arrayDecay
        #[some GF, some hlc, some G, some E, some a, some ep,
          some p, some p', some aid, some am, some rEp.res, some wRes, some hlive, some had, some rEp.pfRO]
      return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }

  | some ``C11.Term.arrayShift =>
    let ep := tW.getArg! 0
    let ei := tW.getArg! 1
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let r2 ← synthROEval GF hlc G E a hfn? bi r1.eΔ' r1.hyps' ei
    let some p ← extractPtrVal? r1.val
      | throwIPMError m!"c11_eval: arrayShift base did not evaluate to a pointer: {r1.val}"
    let some (aid, dom, idx) ← extractObjPtr? p
      | throwIPMError m!"c11_eval: arrayShift base is not an object pointer: {p}"
    let some (τi, delta) ← extractIntVal? r2.val
      | throwIPMError m!"c11_eval: arrayShift index did not evaluate to an int: {r2.val}"
    let some (am, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi r2.eΔ' r2.hyps'
      | throwIPMError m!"c11_eval: cannot find live witness for allocation {aid} in arrayShift"
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: arrayShift needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
    let domW ← whnf domRes
    let (di, hdom) ← (do
      if domW.isAppOfArity ``Option.some 2 then
        return (domW.getArg! 1, ← mkEqRefl domRes)
      let some teRaw ← (do
        let gTy ← whnf (← inferType G)
        let gTyArgs := gTy.getAppArgs
        let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
        return some (← mkAppM ``C11.Program.tagEnv #[gProg])) | throwIPMError "unreachable"
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let dty ← instantiateMVars decl.type
        if let some (_, lhs, rhs) := dty.eq? then
          let lhsW := lhs.consumeMData
          let rhsW := rhs.consumeMData
          if lhsW.isAppOfArity ``C11.resolveDomain 2 && rhsW.isAppOfArity ``Option.some 2 then
            let s ← saveState
            try
              let okDom ← isDefEq (lhsW.getArg! 1) dom
              let okTe := (← isDefEq (lhsW.getArg! 0) teRaw) || (← isDefEq (lhsW.getArg! 0) teC)
              if okDom && okTe then
                let diFound := rhsW.getArg! 1
                let hdomPf ←
                  if ← isDefEq (lhsW.getArg! 0) teC then
                    pure decl.toExpr
                  else
                    mkEqTrans (← mkCongrFun (← mkCongrArg (mkConst ``C11.resolveDomain) (← mkEqSymm htag)) dom) decl.toExpr
                return (diFound, hdomPf)
              restoreState s
            catch _ =>
              restoreState s
      throwIPMError m!"c11_eval: arrayShift `resolveDomain` failed for {dom}")
    let idxInt ← mkAppM ``Int.ofNat #[idx]
    let sumInt ← mkAppM ``HAdd.hAdd #[idxInt, delta]
    let diCount ← whnf (← mkProjection di `count)
    let diCountInt ← mkAppM ``Int.ofNat #[diCount]
    -- Compute clean `newIdx : Nat` when `idx = 0` and `delta = Int.ofNat k`, or concrete
    let newIdx ← (do
      let deltaW ← whnf delta
      let idxW ← whnf idx
      if (← isDefEq idxW (mkNatLit 0)) && deltaW.isAppOfArity ``Int.ofNat 1 then
        pure (deltaW.getArg! 0)
      else
        let sW ← whnf sumInt
        if sW.isAppOfArity ``Int.ofNat 1 then
          pure (sW.getArg! 0)
        else
          mkAppM ``Int.toNat #[sumInt])
    let hloM ← mkFreshExprMVar (← mkAppM ``LE.le #[← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none], sumInt])
    solveEvalSideOrGoal hloM
    let hhiM ← mkFreshExprMVar (← mkAppM ``LE.le #[sumInt, diCountInt])
    solveEvalSideOrGoal hhiM
    let hnewM ← mkFreshExprMVar (← mkEq sumInt (← mkAppM ``Int.ofNat #[newIdx]))
    solveEvalSideOrGoal hnewM
    let has ← mkAppOptM ``C11.IrisLogic.arrayShift_ok_of_domain
      #[some te, some teC, some aid, some am, some dom, some idx, some newIdx, some delta, some di,
        some htag, some hdom, some hloM, some hhiM, some hnewM]
    let p' ← mkAppM ``C11.PtrVal.obj #[aid, dom, newIdx]
    let v' ← mkAppM ``C11.Val.ofPtr #[p']
    let r12Res : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
    let pf12 ← appendBi GF ehyps r1.eΔ' r2.eΔ' r1.res r2.res r1.pfBi r2.pfBi
    let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
    let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
    let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_arrayShift
      #[some GF, some hlc, some G, some E, some a, some ep, some ei,
        some p, some p', some τi, some delta, some aid, some am,
        some r1.res, some r2.res, some wRes, some hlive, some has, some r1.pfRO, some r2.pfRO]
    return { val := v', res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }

  | some ``C11.Term.convPtr =>
    let tgtElem := tW.getArg! 0
    let ep := tW.getArg! 1
    let rEp ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let some p ← extractPtrVal? rEp.val
      | throwIPMError m!"c11_eval: convPtr operand did not evaluate to a pointer: {rEp.val}"
    let pW ← whnf p
    if pW.isConstOf ``C11.PtrVal.null then
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_convPtr_null
        #[some GF, some hlc, some G, some E, some a, some tgtElem, some ep, some rEp.res, some rEp.pfRO]
      return { rEp with pfRO }
    let some (aid, dom, idx) ← extractObjPtr? p
      | throwIPMError m!"c11_eval: convPtr operand is not null or an object pointer: {p}"
    let some (am, wRes, hlive, ⟨eΔ2, hyps2, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi rEp.eΔ' rEp.hyps'
      | throwIPMError m!"c11_eval: cannot find live witness for allocation {aid} in convPtr"
    -- First check for a local parametric `convPtr` lemma (e.g. `hcvH`)
    let convLhs := mkAppN (mkConst ``C11.convPtr) #[te, mkBVar 0, tgtElem, p]
    if let some (p', hcv) ← findLocalLiveEqOk? aid am convLhs then
      let v' ← mkAppM ``C11.Val.ofPtr #[p']
      if rEp.isEmp then
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_convPtr_live_emp
          #[some GF, some hlc, some G, some E, some a, some tgtElem, some ep,
            some p, some p', some aid, some am, some wRes, some hlive, some hcv, some rEp.pfRO]
        return { val := v', res := wRes, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
      else
        let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, wRes]
        let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res wRes rEp.pfBi pfBorrow
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_convPtr_live
          #[some GF, some hlc, some G, some E, some a, some tgtElem, some ep,
            some p, some p', some aid, some am, some rEp.res, some wRes, some hlive, some hcv, some rEp.pfRO]
        return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: convPtr needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let domW ← whnf dom
    let tgtW ← whnf tgtElem
    let (p', hcv) ← (do
      if domW.isAppOfArity ``C11.SubobjDomain.raw 1 && (← isDefEq idx (mkNatLit 0)) then
        let sz := domW.getArg! 0
        let hszEq ← trySolveSide? (← mkEq (← mkAppM ``C11.sizeof #[teC, tgtElem]) sz)
        let hszPos ← trySolveSide? (← mkAppM ``GT.gt #[sz, mkNatLit 0])
        let hchar ← trySolveSide? (← mkEq (← mkAppM ``C11.isCharacterType #[tgtElem]) (mkConst ``Bool.false))
        if let (some e1, some e2, some e3) := (hszEq, hszPos, hchar) then
          let pf ← mkAppOptM ``C11.IrisLogic.convPtr_raw_single_of_domain
            #[some te, some teC, some aid, some am, some sz, some tgtElem, some htag, some e1, some e2, some e3]
          let pNew ← mkAppM ``C11.PtrVal.obj #[aid, ← mkAppM ``C11.SubobjDomain.single #[tgtElem, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)], mkNatLit 0]
          return (pNew, pf)
      if domW.isAppOfArity ``C11.SubobjDomain.single 2 && (← isDefEq idx (mkNatLit 0)) then
        let root := domW.getArg! 0
        let path := domW.getArg! 1
        let rp ← mkAppM ``C11.resolvePath #[teC, root, path]
        let rpW ← whnf rp
        if rpW.isAppOfArity ``Option.some 2 then
          let pair ← whnf (rpW.getArg! 1)
          let off := pair.getArg! 2
          let curTy ← whnf (pair.getArg! 3)
          let hres ← mkEqRefl rp
          let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[← mkAppM ``C11.sizeof #[teC, curTy], mkNatLit 0])
            | throwIPMError m!"c11_eval: convPtr sizeof not positive"
          if tgtW.isConstOf ``C11.CType.void && curTy.isAppOfArity ``C11.CType.struct 1 then
            let stTag := curTy.getArg! 0
            let ltRes ← mkAppM ``C11.lookupTag #[teC, stTag]
            let ltW ← whnf ltRes
            if ltW.isAppOfArity ``Option.some 2 then
              let sd ← whnf (ltW.getArg! 1)
              if sd.isAppOfArity ``C11.TagDef.structDef 4 then
                let fields := sd.getArg! 0
                let fam := sd.getArg! 1
                let ssz := sd.getArg! 2
                let sal := sd.getArg! 3
                let htagL ← mkEqRefl ltRes
                let hstayTy ← (do
                  let fw ← whnf fields
                  if fw.isAppOfArity ``List.cons 3 then
                    let f0 := fw.getArg! 1
                    let f0Ty ← mkProjection f0 `ty
                    mkAppM ``And #[← mkAppM ``Ne #[f0Ty, mkConst ``C11.CType.void],
                      ← mkEq (← mkAppM ``C11.typesCompatible #[f0Ty, mkConst ``C11.CType.void]) (mkConst ``Bool.false)]
                  else pure (mkConst ``True))
                if let some hstay ← trySolveSide? hstayTy then
                  let pf ← mkAppOptM ``C11.IrisLogic.convPtr_single_void_struct_of_domain
                    #[some te, some teC, some aid, some am, some root, some path, some off, some stTag,
                      some fields, some fam, some ssz, some sal, some htag, some hres, some hszPos, some htagL, some hstay]
                  return (p, pf)
          if tgtW.isConstOf ``C11.CType.void && !curTy.isAppOfArity ``C11.CType.struct 1 then
            let hnsTy ← withLocalDeclD `tag (mkConst ``String) fun tag => do
              mkForallFVars #[tag] (← mkAppM ``Ne #[curTy, ← mkAppM ``C11.CType.struct #[tag]])
            let hns? ← (do
              let s ← saveState
              try
                let m ← mkFreshExprMVar hnsTy
                let saved ← getGoals
                setGoals [m.mvarId!]
                evalTactic (← `(tactic| (intro _t _h; cases _h)))
                let rem ← getGoals
                setGoals saved
                if rem.isEmpty then
                  let pf ← instantiateMVars m
                  if !pf.hasExprMVar then return some pf
                restoreState s; return none
              catch _ =>
                restoreState s; return none)
            if let some hns := hns? then
              let pf ← mkAppOptM ``C11.IrisLogic.convPtr_single_void_nonstruct_of_domain
                #[some te, some teC, some aid, some am, some root, some path, some off, some curTy,
                  some htag, some hres, some hszPos, some hns]
              return (p, pf)
          let hchar? ← trySolveSide? (← mkEq (← mkAppM ``C11.isCharacterType #[tgtElem]) (mkConst ``Bool.false))
          let hal? ← trySolveSide? (← mkEq (← mkAppM ``HMod.hMod #[off, ← mkAppM ``Max.max #[mkNatLit 1, ← mkAppM ``C11.alignof #[teC, tgtElem]]]) (mkNatLit 0))
          let hcmp? ← trySolveSide? (← mkAppM ``Or #[← mkEq curTy tgtElem, ← mkEq (← mkAppM ``C11.typesCompatible #[curTy, tgtElem]) (mkConst ``Bool.true)])
          if let (some hc, some ha, some hcp) := (hchar?, hal?, hcmp?) then
            let pf ← mkAppOptM ``C11.IrisLogic.convPtr_single_compat_of_domain
              #[some te, some teC, some aid, some am, some root, some path, some off, some curTy, some tgtElem,
                some htag, some hres, some hszPos, some hc, some ha, some hcp]
            return (p, pf)
      if domW.isAppOfArity ``C11.SubobjDomain.array 2 then
        let root := domW.getArg! 0
        let path := domW.getArg! 1
        let rp ← mkAppM ``C11.resolvePath #[teC, root, path]
        let rpW ← whnf rp
        if rpW.isAppOfArity ``Option.some 2 then
          let pair ← whnf (rpW.getArg! 1)
          let baseOff := pair.getArg! 2
          let arrTy ← whnf (pair.getArg! 3)
          if arrTy.isAppOfArity ``C11.CType.array 2 then
            let elemTy := arrTy.getArg! 0
            let lenOpt ← whnf (arrTy.getArg! 1)
            if lenOpt.isAppOfArity ``Option.some 2 then
              let len := lenOpt.getArg! 1
              let hres ← mkEqRefl rp
              let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[← mkAppM ``C11.sizeof #[teC, elemTy], mkNatLit 0])
                | throwIPMError m!"c11_eval: convPtr array element sizeof not positive"
              let some hle ← trySolveSide? (← mkAppM ``LE.le #[idx, len])
                | throwIPMError m!"c11_eval: convPtr array index out of bounds"
              if tgtW.isConstOf ``C11.CType.void then
                let pf ← mkAppOptM ``C11.IrisLogic.convPtr_array_void_of_domain
                  #[some te, some teC, some aid, some am, some root, some elemTy, some path,
                    some baseOff, some len, some idx, some htag, some hres, some hszPos, some hle]
                return (p, pf)
              let hchar? ← trySolveSide? (← mkEq (← mkAppM ``C11.isCharacterType #[tgtElem]) (mkConst ``Bool.false))
              let offE ← mkAppM ``HAdd.hAdd #[baseOff, ← mkAppM ``HMul.hMul #[idx, ← mkAppM ``C11.sizeof #[teC, elemTy]]]
              let hal? ← trySolveSide? (← mkEq (← mkAppM ``HMod.hMod #[offE, ← mkAppM ``Max.max #[mkNatLit 1, ← mkAppM ``C11.alignof #[teC, tgtElem]]]) (mkNatLit 0))
              if let (some hc, some ha) := (hchar?, hal?) then
                let pf ← mkAppOptM ``C11.IrisLogic.convPtr_array_compat_of_domain
                  #[some te, some teC, some aid, some am, some root, some elemTy, some tgtElem, some path,
                    some baseOff, some len, some idx, some htag, some hres, some hszPos, some hle, some hc, some ha]
                return (p, pf)
      throwIPMError m!"c11_eval: unsupported convPtr from {p} to {tgtElem}")
    let v' ← mkAppM ``C11.Val.ofPtr #[p']
    if rEp.isEmp then
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_convPtr_live_emp
        #[some GF, some hlc, some G, some E, some a, some tgtElem, some ep,
          some p, some p', some aid, some am, some wRes, some hlive, some hcv, some rEp.pfRO]
      return { val := v', res := wRes, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi := pfBorrow }
    else
      let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[rEp.res, wRes]
      let pfBi ← appendBi GF ehyps rEp.eΔ' eΔ2 rEp.res wRes rEp.pfBi pfBorrow
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_convPtr_live
        #[some GF, some hlc, some G, some E, some a, some tgtElem, some ep,
          some p, some p', some aid, some am, some rEp.res, some wRes, some hlive, some hcv, some rEp.pfRO]
      return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }

  | some ``C11.Term.ptrDiff =>
    let e1 := tW.getArg! 0
    let e2 := tW.getArg! 1
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e1
    let r2 ← synthROEval GF hlc G E a hfn? bi r1.eΔ' r1.hyps' e2
    let some p1 ← extractPtrVal? r1.val
      | throwIPMError m!"c11_eval: ptrDiff lhs is not a pointer: {r1.val}"
    let some p2 ← extractPtrVal? r2.val
      | throwIPMError m!"c11_eval: ptrDiff rhs is not a pointer: {r2.val}"
    let some (aid1, dom1, idx1) ← extractObjPtr? p1
      | throwIPMError m!"c11_eval: ptrDiff lhs is not an object pointer: {p1}"
    let some (aid2, dom2, idx2) ← extractObjPtr? p2
      | throwIPMError m!"c11_eval: ptrDiff rhs is not an object pointer: {p2}"
    unless (← isDefEq aid1 aid2) && (← isDefEq dom1 dom2) do
      throwIPMError m!"c11_eval: ptrDiff requires pointers into the same allocation and domain"
    let some (am, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid1 bi r2.eΔ' r2.hyps'
      | throwIPMError m!"c11_eval: cannot find live witness for {aid1} in ptrDiff"
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: ptrDiff needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let domRes ← mkAppM ``C11.resolveDomain #[teC, dom1]
    let domW ← whnf domRes
    unless domW.isAppOfArity ``Option.some 2 do
      throwIPMError m!"c11_eval: ptrDiff `resolveDomain` failed for {dom1}"
    let di := domW.getArg! 1
    let hdom ← mkEqRefl domRes
    let hdiff ← applyWithSides ``C11.IrisLogic.ptrDiff_same_domain_ok
      #[some te, some teC, some aid1, some am, some dom1, some idx1, some idx2, some di, some htag, some hdom]
    let idx1I ← mkAppM ``Int.ofNat #[idx1]
    let idx2I ← mkAppM ``Int.ofNat #[idx2]
    let diffRaw ← mkAppM ``HSub.hSub #[idx1I, idx2I]
    let diffRed ← whnf diffRaw
    let resI := if !diffRed.hasFVar then diffRed else diffRaw
    let v' ← mkAppM ``C11.Val.ofInt #[mkConst ``C11.tPtrdiff, resI]
    let r12Res : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
    let pf12 ← appendBi GF ehyps r1.eΔ' r2.eΔ' r1.res r2.res r1.pfBi r2.pfBi
    let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
    let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
    let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrDiff_live1
      #[some GF, some hlc, some G, some E, some a, some e1, some e2,
        some p1, some p2, some resI, some aid1, some am,
        some r1.res, some r2.res, some wRes, some hlive, some hdiff, some r1.pfRO, some r2.pfRO]
    return { val := v', res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }

  | some ``C11.Term.ptrCmp =>
    let op := tW.getArg! 0
    let e1 := tW.getArg! 1
    let e2 := tW.getArg! 2
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e1
    let r2 ← synthROEval GF hlc G E a hfn? bi r1.eΔ' r1.hyps' e2
    let some p1 ← extractPtrVal? r1.val
      | throwIPMError m!"c11_eval: ptrCmp lhs is not a pointer: {r1.val}"
    let some p2 ← extractPtrVal? r2.val
      | throwIPMError m!"c11_eval: ptrCmp rhs is not a pointer: {r2.val}"
    let p1W ← whnf p1
    let p2W ← whnf p2
    let opW ← whnf op
    let isEq := opW.isConstOf ``C11.BinOp.eq
    let isNe := opW.isConstOf ``C11.BinOp.ne
    let isLt := opW.isConstOf ``C11.BinOp.lt
    let isLe := opW.isConstOf ``C11.BinOp.le
    let isGt := opW.isConstOf ``C11.BinOp.gt
    let isGe := opW.isConstOf ``C11.BinOp.ge
    let isRel := isLt || isLe || isGt || isGe
    let oneI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]
    let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
    let mkCmpVal (resI : Expr) : MetaM Expr := mkAppM ``C11.Val.ofInt #[mkConst ``C11.tInt, resI]
    if isRel then
      let some (aid1, dom1, idx1) ← extractObjPtr? p1
        | throwIPMError m!"c11_eval: relational ptrCmp lhs is not an object pointer: {p1}"
      let some (aid2, dom2, idx2) ← extractObjPtr? p2
        | throwIPMError m!"c11_eval: relational ptrCmp rhs is not an object pointer: {p2}"
      unless (← isDefEq aid1 aid2) && (← isDefEq dom1 dom2) do
        throwIPMError m!"c11_eval: relational ptrCmp requires pointers into the same allocation and domain"
      let some (am1, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid1 bi r2.eΔ' r2.hyps'
        | throwIPMError m!"c11_eval: cannot find live witness for {aid1} in ptrCmp"
      let some (teC, htag) ← resolveTagEnvEq? G
        | throwIPMError m!"c11_eval: ptrCmp needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
      let domRes ← mkAppM ``C11.resolveDomain #[teC, dom1]
      let domW ← whnf domRes
      unless domW.isAppOfArity ``Option.some 2 do throwIPMError m!"c11_eval: ptrCmp resolveDomain failed"
      let di := domW.getArg! 1
      let diCount ← whnf (← mkProjection di `count)
      let some hle1 ← trySolveSide? (← mkAppM ``LE.le #[idx1, diCount])
        | throwIPMError m!"c11_eval: ptrCmp lhs index out of bounds"
      let some hle2 ← trySolveSide? (← mkAppM ``LE.le #[idx2, diCount])
        | throwIPMError m!"c11_eval: ptrCmp rhs index out of bounds"
      let idx1I ← mkAppM ``Int.ofNat #[idx1]
      let idx2I ← mkAppM ``Int.ofNat #[idx2]
      let evLhs ← mkAppM ``C11.evalOrderOp #[op, idx1I, idx2I]
      let evRed ← whnf evLhs
      let (resI, hev) ← (do
        if evRed.isAppOfArity ``Except.ok 3 then
          let r := evRed.getArg! 2
          pure (r, ← mkEqRefl evRed)
        else
          let mkProp ←
            if isLt then mkAppM ``LT.lt #[idx1I, idx2I]
            else if isLe then mkAppM ``LE.le #[idx1I, idx2I]
            else if isGt then mkAppM ``GT.gt #[idx1I, idx2I]
            else mkAppM ``GE.ge #[idx1I, idx2I]
          let resExpr ← (do
            if let some _ ← trySolveSide? mkProp then pure oneI
            else
              let negProp ← mkAppM ``Not #[mkProp]
              if let some _ ← trySolveSide? negProp then pure zeroI
              else mkAppM ``ite #[mkProp, oneI, zeroI])
          let okTy ← mkEq evLhs (← mkAppOptM ``Except.ok #[some (mkConst ``C11.FaultReason), some (mkConst ``Int), some resExpr])
          let some hevPf ← trySolveSide? okTy
            | throwIPMError m!"c11_eval: cannot prove `evalOrderOp` for relational ptrCmp"
          pure (resExpr, hevPf))
      let pLt ← mkEq op (mkConst ``C11.BinOp.lt)
      let pLe ← mkEq op (mkConst ``C11.BinOp.le)
      let pGt ← mkEq op (mkConst ``C11.BinOp.gt)
      let pGe ← mkEq op (mkConst ``C11.BinOp.ge)
      let pGtGe ← mkAppM ``Or #[pGt, pGe]
      let pLeGtGe ← mkAppM ``Or #[pLe, pGtGe]
      let reflOp ← mkEqRefl op
      let hrel ←
        if isLt then mkAppOptM ``Or.inl #[some pLt, some pLeGtGe, some reflOp]
        else if isLe then mkAppOptM ``Or.inr #[some pLt, some pLeGtGe, some (← mkAppOptM ``Or.inl #[some pLe, some pGtGe, some reflOp])]
        else if isGt then mkAppOptM ``Or.inr #[some pLt, some pLeGtGe, some (← mkAppOptM ``Or.inr #[some pLe, some pGtGe, some (← mkAppOptM ``Or.inl #[some pGt, some pGe, some reflOp])])]
        else mkAppOptM ``Or.inr #[some pLt, some pLeGtGe, some (← mkAppOptM ``Or.inr #[some pLe, some pGtGe, some (← mkAppOptM ``Or.inr #[some pGt, some pGe, some reflOp])])]
      let hdom ← mkEqRefl domRes
      let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_rel_same_domain_ok
        #[some te, some teC, some aid1, some am1, some dom1, some idx1, some idx2, some di, some op, some resI,
          some htag, some hdom, some hle1, some hle2, some hrel, some hev]
      let r12Res : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
      let pf12 ← appendBi GF ehyps r1.eΔ' r2.eΔ' r1.res r2.res r1.pfBi r2.pfBi
      let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
      let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
      let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
        #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
          some p1, some p2, some resI, some aid1, some am1,
          some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
      return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
    let pEq ← mkEq op (mkConst ``C11.BinOp.eq)
    let pNe ← mkEq op (mkConst ``C11.BinOp.ne)
    let mkOpOr ← if isEq then mkAppOptM ``Or.inl #[some pEq, some pNe, some (← mkEqRefl op)]
      else if isNe then mkAppOptM ``Or.inr #[some pEq, some pNe, some (← mkEqRefl op)]
      else throwIPMError m!"c11_eval: unsupported ptrCmp op {opW}"
    -- Case 1: NULL vs NULL (preserves arbitrary operand resources `r1.res` and `r2.res`)
    if p1W.isConstOf ``C11.PtrVal.null && p2W.isConstOf ``C11.PtrVal.null then
      let resI := if isEq then oneI else zeroI
      let hcmp ← withLocalDeclD `m (mkConst ``C11.MemState) fun m => do
        mkLambdaFVars #[m] (← mkEqRefl (← mkAppM ``C11.ptrCmp #[te, m, op, p1, p2]))
      if r2.isEmp then
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_pure
          #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
            some p1, some p2, some resI, some r1.res, some hcmp, some r1.pfRO, some r2.pfRO]
        return { val := ← mkCmpVal resI, res := r1.res, isEmp := r1.isEmp, pfRO, eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi := r1.pfBi }
      else
        let r12Res : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
        let pf12 ← appendBi GF ehyps r1.eΔ' r2.eΔ' r1.res r2.res r1.pfBi r2.pfBi
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_pure2
          #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
            some p1, some p2, some resI, some r1.res, some r2.res, some hcmp, some r1.pfRO, some r2.pfRO]
        return { val := ← mkCmpVal resI, res := r12Res, isEmp := false, pfRO, eΔ' := r2.eΔ', hyps' := r2.hyps', pfBi := pf12 }
    let some (teC, htag) ← resolveTagEnvEq? G
      | throwIPMError m!"c11_eval: ptrCmp needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
    let r12Res : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, r2.res]
    let pf12 ← appendBi GF ehyps r1.eΔ' r2.eΔ' r1.res r2.res r1.pfBi r2.pfBi
    -- Case 2: obj vs NULL
    if p2W.isConstOf ``C11.PtrVal.null then
      if let some (aid, dom, idx) ← extractObjPtr? p1 then
        let some (am, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi r2.eΔ' r2.hyps'
          | throwIPMError m!"c11_eval: cannot find live witness for {aid} in ptrCmp"
        let cmpLhs := mkAppN (mkConst ``C11.ptrCmp) #[te, mkBVar 0, op, p1, p2]
        if let some (resI, hcmp) ← findLocalLiveEqOk? aid am cmpLhs then
          let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
          let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
            #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
              some p1, some p2, some resI, some aid, some am,
              some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
          return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
        let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
        let domW ← whnf domRes
        unless domW.isAppOfArity ``Option.some 2 do throwIPMError m!"c11_eval: ptrCmp resolveDomain failed"
        let di := domW.getArg! 1
        let diCount ← whnf (← mkProjection di `count)
        let some hle ← trySolveSide? (← mkAppM ``LE.le #[idx, diCount])
          | throwIPMError m!"c11_eval: ptrCmp index out of bounds"
        let hdom ← mkEqRefl domRes
        let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_obj_null_ok
          #[some te, some teC, some aid, some am, some dom, some idx, some di, some op,
            some htag, some hdom, some hle, some mkOpOr]
        let resI ← whnf (← mkAppM ``ite #[← mkEq (← mkAppM ``BEq.beq #[op, mkConst ``C11.BinOp.ne]) (mkConst ``Bool.true), oneI, zeroI])
        let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
        let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
          #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
            some p1, some p2, some resI, some aid, some am,
            some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
        return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
    -- Case 3: NULL vs obj
    if p1W.isConstOf ``C11.PtrVal.null then
      if let some (aid, dom, idx) ← extractObjPtr? p2 then
        let some (am, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi r2.eΔ' r2.hyps'
          | throwIPMError m!"c11_eval: cannot find live witness for {aid} in ptrCmp"
        let cmpLhs := mkAppN (mkConst ``C11.ptrCmp) #[te, mkBVar 0, op, p1, p2]
        if let some (resI, hcmp) ← findLocalLiveEqOk? aid am cmpLhs then
          let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
          let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
            #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
              some p1, some p2, some resI, some aid, some am,
              some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
          return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
        let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
        let domW ← whnf domRes
        unless domW.isAppOfArity ``Option.some 2 do throwIPMError m!"c11_eval: ptrCmp resolveDomain failed"
        let di := domW.getArg! 1
        let diCount ← whnf (← mkProjection di `count)
        let some hle ← trySolveSide? (← mkAppM ``LE.le #[idx, diCount])
          | throwIPMError m!"c11_eval: ptrCmp index out of bounds"
        let hdom ← mkEqRefl domRes
        let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_null_obj_ok
          #[some te, some teC, some aid, some am, some dom, some idx, some di, some op,
            some htag, some hdom, some hle, some mkOpOr]
        let resI ← whnf (← mkAppM ``ite #[← mkEq (← mkAppM ``BEq.beq #[op, mkConst ``C11.BinOp.ne]) (mkConst ``Bool.true), oneI, zeroI])
        let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
        let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
          #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
            some p1, some p2, some resI, some aid, some am,
            some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
        return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
    -- Case 4a: same object pointer (`p == p`)
    if let (some (aid1, dom1, idx1), some (aid2, dom2, idx2)) := (← extractObjPtr? p1, ← extractObjPtr? p2) then
      if (← isDefEq aid1 aid2) && (← isDefEq dom1 dom2) && (← isDefEq idx1 idx2) then
        let some (am1, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid1 bi r2.eΔ' r2.hyps'
          | throwIPMError m!"c11_eval: cannot find live witness for {aid1} in ptrCmp"
        let cmpLhs := mkAppN (mkConst ``C11.ptrCmp) #[te, mkBVar 0, op, p1, p2]
        if let some (resI, hcmp) ← findLocalLiveEqOk? aid1 am1 cmpLhs then
          let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
          let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
            #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
              some p1, some p2, some resI, some aid1, some am1,
              some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
          return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
        let domRes ← mkAppM ``C11.resolveDomain #[teC, dom1]
        let domW ← whnf domRes
        unless domW.isAppOfArity ``Option.some 2 do throwIPMError m!"c11_eval: ptrCmp resolveDomain failed"
        let di := domW.getArg! 1
        let diCount ← whnf (← mkProjection di `count)
        let some hle ← trySolveSide? (← mkAppM ``LE.le #[idx1, diCount])
          | throwIPMError m!"c11_eval: ptrCmp index out of bounds"
        let hdom ← mkEqRefl domRes
        let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_same_obj_ok
          #[some te, some teC, some aid1, some am1, some dom1, some idx1, some di, some op,
            some htag, some hdom, some hle, some mkOpOr]
        let resI ← whnf (← mkAppM ``ite #[← mkEq (← mkAppM ``BEq.beq #[op, mkConst ``C11.BinOp.eq]) (mkConst ``Bool.true), oneI, zeroI])
        let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
        let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
        let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
          #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
            some p1, some p2, some resI, some aid1, some am1,
            some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
        return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
    -- Case 4a': same allocation & domain, provably distinct indices (`p != p + 1`)
    if let (some (aid1, dom1, idx1), some (aid2, dom2, idx2)) := (← extractObjPtr? p1, ← extractObjPtr? p2) then
      if (← isDefEq aid1 aid2) && (← isDefEq dom1 dom2) then
        if let some hne ← trySolveSide? (← mkAppM ``Ne #[idx1, idx2]) then
          let some (am1, wRes, hlive, ⟨eΔ3, hyps3, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid1 bi r2.eΔ' r2.hyps'
            | throwIPMError m!"c11_eval: cannot find live witness for {aid1} in ptrCmp"
          let domRes ← mkAppM ``C11.resolveDomain #[teC, dom1]
          let domW ← whnf domRes
          unless domW.isAppOfArity ``Option.some 2 do throwIPMError m!"c11_eval: ptrCmp resolveDomain failed"
          let di := domW.getArg! 1
          let diCount ← whnf (← mkProjection di `count)
          let diStride ← whnf (← mkProjection di `stride)
          let some hstride ← trySolveSide? (← mkAppM ``GT.gt #[diStride, mkNatLit 0])
            | throwIPMError m!"c11_eval: ptrCmp stride not positive"
          let some hle1 ← trySolveSide? (← mkAppM ``LE.le #[idx1, diCount])
            | throwIPMError m!"c11_eval: ptrCmp lhs index out of bounds"
          let some hle2 ← trySolveSide? (← mkAppM ``LE.le #[idx2, diCount])
            | throwIPMError m!"c11_eval: ptrCmp rhs index out of bounds"
          let hdom ← mkEqRefl domRes
          let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_same_domain_diff_idx_ok
            #[some te, some teC, some aid1, some am1, some dom1, some idx1, some idx2, some di, some op,
              some htag, some hdom, some hstride, some hne, some hle1, some hle2, some mkOpOr]
          let resI ← whnf (← mkAppM ``ite #[← mkEq (← mkAppM ``BEq.beq #[op, mkConst ``C11.BinOp.ne]) (mkConst ``Bool.true), oneI, zeroI])
          let pf123 ← appendBi GF ehyps r2.eΔ' eΔ3 r12Res wRes pf12 pfBorrow
          let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, wRes]
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live1
            #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
              some p1, some p2, some resI, some aid1, some am1,
              some r1.res, some r2.res, some wRes, some hlive, some hcmp, some r1.pfRO, some r2.pfRO]
          return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ3, hyps' := hyps3, pfBi := pf123 }
    -- Case 4b: obj vs obj with distinct allocations
    if let (some (aid1, dom1, idx1), some (aid2, dom2, idx2)) := (← extractObjPtr? p1, ← extractObjPtr? p2) then
      if let some hne ← trySolveSide? (← mkAppM ``Ne #[aid1, aid2]) then
        let some (am1, w1, hlive1, ⟨eΔ3, hyps3, pfB1⟩) ← borrowLiveWitness? GF hlc G aid1 bi r2.eΔ' r2.hyps'
          | throwIPMError m!"c11_eval: cannot find live witness for {aid1} in ptrCmp"
        let some (am2, w2, hlive2, ⟨eΔ4, hyps4, pfB2⟩) ← borrowLiveWitness? GF hlc G aid2 bi eΔ3 hyps3
          | throwIPMError m!"c11_eval: cannot find live witness for {aid2} in ptrCmp"
        let d1Res ← mkAppM ``C11.resolveDomain #[teC, dom1]
        let d2Res ← mkAppM ``C11.resolveDomain #[teC, dom2]
        let d1W ← whnf d1Res
        let d2W ← whnf d2Res
        if d1W.isAppOfArity ``Option.some 2 && d2W.isAppOfArity ``Option.some 2 then
          let di1 := d1W.getArg! 1
          let di2 := d2W.getArg! 1
          let some hle1 ← trySolveSide? (← mkAppM ``LE.le #[idx1, ← whnf (← mkProjection di1 `count)])
            | throwIPMError m!"c11_eval: ptrCmp lhs index out of bounds"
          let some hle2 ← trySolveSide? (← mkAppM ``LE.le #[idx2, ← whnf (← mkProjection di2 `count)])
            | throwIPMError m!"c11_eval: ptrCmp rhs index out of bounds"
          let hcmp ← mkAppOptM ``C11.IrisLogic.ptrCmp_diff_aid_ok
            #[some te, some teC, some aid1, some aid2, some am1, some am2,
              some dom1, some dom2, some idx1, some idx2, some di1, some di2, some op,
              some htag, some hne, some (← mkEqRefl d1Res), some (← mkEqRefl d2Res),
              some hle1, some hle2, some mkOpOr]
          let resI ← whnf (← mkAppM ``ite #[← mkEq (← mkAppM ``BEq.beq #[op, mkConst ``C11.BinOp.ne]) (mkConst ``Bool.true), oneI, zeroI])
          let w12 : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[w1, w2]
          let pfW12 ← appendBi GF r2.eΔ' eΔ3 eΔ4 w1 w2 pfB1 pfB2
          let pfAll ← appendBi GF ehyps r2.eΔ' eΔ4 r12Res w12 pf12 pfW12
          let allRes : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r12Res, w12]
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_ptrCmp_live2
            #[some GF, some hlc, some G, some E, some a, some op, some e1, some e2,
              some p1, some p2, some resI, some aid1, some aid2, some am1, some am2,
              some r1.res, some r2.res, some w1, some w2, some hlive1, some hlive2,
              some hcmp, some r1.pfRO, some r2.pfRO]
          return { val := ← mkCmpVal resI, res := allRes, isEmp := false, pfRO, eΔ' := eΔ4, hyps' := hyps4, pfBi := pfAll }
    throwIPMError m!"c11_eval: unsupported ptrCmp operands {p1} and {p2}"

  | some ``C11.Term.binOp =>
    let op := tW.getArg! 0
    let τi := tW.getArg! 1
    let e1 := tW.getArg! 2
    let e2 := tW.getArg! 3
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e1
    let r2 ← synthROEval GF hlc G E a hfn? bi r1.eΔ' r1.hyps' e2
    let some (v', heval) ← synthEvalBinOp? op τi r1.val r2.val
      | throwIPMError m!"c11_eval: cannot prove `evalTermBinOp {op} {τi} {r1.val} {r2.val} = .ok _`"
    let comb ← combineROBi r1 r2
    let pfRO' ← if r1.isEmp && r2.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_roEval_binOp_emp_both
          #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1, some e2,
            some r1.val, some r2.val, some v', some heval, some r1.pfRO, some r2.pfRO]
      else if r1.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_roEval_binOp_emp_l
          #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1, some e2,
            some r1.val, some r2.val, some v', some r2.res, some heval, some r1.pfRO, some r2.pfRO]
      else if r2.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_roEval_binOp_emp_r
          #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1, some e2,
            some r1.val, some r2.val, some v', some r1.res, some heval, some r1.pfRO, some r2.pfRO]
      else
        mkAppOptM ``C11.IrisLogic.tac_roEval_binOp
          #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1, some e2,
            some r1.val, some r2.val, some v', some r1.res, some r2.res, some heval, some r1.pfRO, some r2.pfRO]
    return { comb with val := v', pfRO := pfRO' }

  | some ``C11.Term.unOp =>
    let op := tW.getArg! 0
    let τi := tW.getArg! 1
    let e1 := tW.getArg! 2
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e1
    let opW ← whnf op
    -- `!p` for NULL and live object pointers
    if opW.getAppFn.constName? == some ``C11.UnOp.logNot then
      if let some ptr ← extractPtrVal? r1.val then
        let ptrW ← whnf ptr
        if ptrW.isConstOf ``C11.PtrVal.null then
          let oneI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]
          let v' ← mkAppM ``C11.Val.ofInt #[mkConst ``C11.tInt, oneI]
          let heval ← withLocalDeclD `m (mkConst ``C11.MemState) fun m => do
            let body ← mkAppOptM ``C11.IrisLogic.evalTermUnOp_logNot_null
              #[some te, some m, some τi]
            mkLambdaFVars #[m] body
          let lem ← mkAppOptM ``C11.IrisLogic.roEval_unOp
            #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1,
              some r1.val, some v', some r1.res, some heval]
          let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r1.pfRO, lem]
          return { r1 with val := v', pfRO }
        else if let some (aid, dom, idx) ← extractObjPtr? ptr then
          let some (am, wRes, hlive, ⟨eΔ2, hyps2, pfBorrow⟩) ← borrowLiveWitness? GF hlc G aid bi r1.eΔ' r1.hyps'
            | throwIPMError m!"c11_eval: cannot find live witness for {aid} in `!p`"
          let some (teC, htag) ← resolveTagEnvEq? G
            | throwIPMError m!"c11_eval: `!p` on live pointer needs a local `G.prog = P` or `G.prog.tagEnv = te` hypothesis"
          let domRes ← mkAppM ``C11.resolveDomain #[teC, dom]
          let domW ← whnf domRes
          unless domW.isAppOfArity ``Option.some 2 do
            throwIPMError m!"c11_eval: `!p` resolveDomain failed for {dom}"
          let di := domW.getArg! 1
          let some hle ← trySolveSide? (← mkAppM ``LE.le #[idx, ← whnf (← mkProjection di `count)])
            | throwIPMError m!"c11_eval: `!p` index out of bounds"
          let htruth ← mkAppOptM ``C11.IrisLogic.valAsTruthy_obj_of_domain
            #[some te, some teC, some aid, some am, some dom, some idx, some di,
              some htag, some (← mkEqRefl domRes), some hle]
          let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
          let v' ← mkAppM ``C11.Val.ofInt #[mkConst ``C11.tInt, zeroI]
          let both : Q(IProp $GF) ← mkAppM ``Iris.BI.BIBase.sep #[r1.res, wRes]
          let pfBi ← appendBi GF ehyps r1.eΔ' eΔ2 r1.res wRes r1.pfBi pfBorrow
          let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_unOp_logNot_live
            #[some GF, some hlc, some G, some E, some a, some τi, some e1,
              some ptr, some aid, some am, some r1.res, some wRes, some hlive, some htruth, some r1.pfRO]
          return { val := v', res := both, isEmp := false, pfRO, eΔ' := eΔ2, hyps' := hyps2, pfBi }
    let some (τ1, n1) ← extractIntVal? r1.val
      | throwIPMError m!"c11_eval: unOp operand is not an integer: {r1.val}"
    -- `!n` accepts any integer operand type `τ1` (ignoring the annotation `τi`)
    if opW.getAppFn.constName? == some ``C11.UnOp.logNot then
      let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
      let oneI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]
      let condE ← mkEq (← mkAppM ``BEq.beq #[n1, zeroI]) (mkConst ``Bool.true)
      let resE ← mkAppM ``ite #[condE, oneI, zeroI]
      let v' ← mkAppM ``C11.Val.ofInt #[mkConst ``C11.tInt, resE]
      let heval ← mkAppM ``C11.IrisLogic.evalTermUnOp_logNot_int_all #[te, τi, τ1, n1]
      let lem ← mkAppOptM ``C11.IrisLogic.roEval_unOp
        #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1,
          some r1.val, some v', some r1.res, some heval]
      let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r1.pfRO, lem]
      return { val := v', res := r1.res, isEmp := r1.isEmp, pfRO, eΔ' := r1.eΔ', hyps' := r1.hyps', pfBi := r1.pfBi }
    unless ← isDefEq τ1 τi do
      throwIPMError m!"c11_eval: unOp type mismatch ({τ1} vs {τi})"
    let promTy ← whnf (← mkAppM ``C11.promoteInt #[τi])
    let promSigned ← whnf (← mkProjection promTy `signedness)
    let promIsUnsigned := promSigned.isConstOf ``C11.Signedness.unsigned
    let (v', heval) ← match opW.getAppFn.constName? with
      | some ``C11.UnOp.neg =>
        if promIsUnsigned then
          let bits ← mkAppM ``C11.intWidthBits #[promTy]
          let resE ← mkAppM ``C11.wrapUnsigned #[bits, ← mkAppM ``Neg.neg #[n1]]
          let v' ← mkAppM ``C11.Val.ofInt #[promTy, resE]
          let pf ← applyWithSides ``C11.IrisLogic.evalTermUnOp_neg_unsigned_all #[some te, some τi, some n1]
          pure (v', pf)
        else
          let negE ← mkAppM ``Neg.neg #[n1]
          let v' ← mkAppM ``C11.Val.ofInt #[promTy, negE]
          let pf ← applyWithSides ``C11.IrisLogic.evalTermUnOp_neg_signed_all #[some te, some τi, some n1]
          pure (v', pf)
      | some ``C11.UnOp.plus =>
        let resE ← mkAppM ``C11.convInt #[promTy, n1]
        let v' ← mkAppM ``C11.Val.ofInt #[promTy, resE]
        let pf ← applyWithSides ``C11.IrisLogic.evalTermUnOp_plus_all #[some te, some τi, some n1]
        pure (v', pf)
      | some ``C11.UnOp.bitNot =>
        let bits ← mkAppM ``C11.intWidthBits #[promTy]
        let u ← mkAppM ``Int.toNat #[← mkAppM ``C11.wrapUnsigned #[bits, n1]]
        let resNat ← mkAppM ``BitVec.toNat #[← mkAppM ``BitVec.not #[← mkAppM ``BitVec.ofNat #[bits, u]]]
        let resE ← mkAppM ``C11.convInt #[promTy, ← mkAppM ``Int.ofNat #[resNat]]
        let v' ← mkAppM ``C11.Val.ofInt #[promTy, resE]
        let pf ← applyWithSides ``C11.IrisLogic.evalTermUnOp_bitNot_all #[some te, some τi, some n1]
        pure (v', pf)
      | _ => throwIPMError m!"c11_eval: unsupported unary operator {opW}"
    let lem ← mkAppOptM ``C11.IrisLogic.roEval_unOp
      #[some GF, some hlc, some G, some E, some a, some op, some τi, some e1,
        some r1.val, some v', some r1.res, some heval]
    let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r1.pfRO, lem]
    return { val := v', res := r1.res, isEmp := r1.isEmp, pfRO, eΔ' := r1.eΔ', hyps' := r1.hyps', pfBi := r1.pfBi }

  | some ``C11.Term.globalAddr =>
    let name := tW.getArg! 0
    let ty := tW.getArg! 1
    let (_, _, _) := (bi, ehyps, hyps)
    let (gProg, _) ← mkGProgTagEnv G
    let lgRes ← mkAppM ``C11.lookupGlobal #[gProg, name]
    let mut hg? : Option (Expr × Expr) := none
    for decl in ← getLCtx do
      if decl.isImplementationDetail then continue
      let dty ← instantiateMVars decl.type
      if let some (_, dl, dr) := dty.eq? then
        if dr.isAppOfArity ``Option.some 2 && (← isDefEq dl lgRes) then
          hg? := some (dr.getArg! 1, decl.toExpr); break
    if hg?.isNone then
      let lgW ← whnf lgRes
      if lgW.isAppOfArity ``Option.some 2 then
        hg? := some (lgW.getArg! 1, ← mkEqRefl lgRes)
    if hg?.isNone then
      for decl in ← getLCtx do
        if decl.isImplementationDetail then continue
        let dty ← instantiateMVars decl.type
        if let some (eqTy, lhs, rhs) := dty.eq? then
          if eqTy.consumeMData.isConstOf ``C11.Program && (← isDefEq lhs gProg) then
            let rhsLg ← mkAppM ``C11.lookupGlobal #[rhs, name]
            let rhsLgW ← whnf rhsLg
            if rhsLgW.isAppOfArity ``Option.some 2 then
              let fam ← withLocalDeclD `_p (mkConst ``C11.Program) fun p => do
                mkLambdaFVars #[p] (← mkAppM ``C11.lookupGlobal #[p, name])
              let pf ← mkAppM ``Eq.trans #[← mkAppM ``congrArg #[fam, decl.toExpr], ← mkEqRefl rhsLgW]
              hg? := some (rhsLgW.getArg! 1, pf)
              break
    let some (gDef, hgPf) := hg?
      | throwIPMError m!"c11_eval: cannot resolve `lookupGlobal` for {name}"
    let aid ← mkAppM ``C11.AllocId.global #[name]
    let p ← mkAppM ``C11.initialDeclaredPtr #[aid, ty]
    let v' ← mkAppM ``C11.Val.ofPtr #[p]
    let empE ← mkEmp
    let pfRO ← mkAppOptM ``C11.IrisLogic.roEval_globalAddr
      #[some GF, some hlc, some G, some E, some a, some name, some ty, some empE, some gDef, some hgPf]
    let pfBi ← mkAppOptM ``C11.IrisLogic.bi_split_emp #[some GF, some ehyps]
    return { val := v', res := empE, isEmp := true, pfRO, eΔ' := ehyps, hyps' := hyps, pfBi }

  | some ``C11.Term.convInt =>
    let dst := tW.getArg! 0
    let e1 := tW.getArg! 1
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps e1
    let some (src, n) ← extractIntVal? r1.val
      | throwIPMError m!"c11_eval: convInt operand is not an integer: {r1.val}"
    let dstRank ← whnf (← mkProjection dst `rank)
    if dstRank.isConstOf ``C11.IntRank.bool then
      let zeroI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 0, none]
      let oneI ← mkAppOptM ``OfNat.ofNat #[mkConst ``Int, mkRawNatLit 1, none]
      let condE ← mkEq (← mkAppM ``BEq.beq #[n, zeroI]) (mkConst ``Bool.true)
      let resE ← mkAppM ``ite #[condE, zeroI, oneI]
      let v' ← mkAppM ``C11.Val.ofInt #[dst, resE]
      let hbPf ← mkEqRefl dstRank
      let lem ← mkAppOptM ``C11.IrisLogic.roEval_convInt_bool_int
        #[some GF, some hlc, some G, some E, some a, some dst, some src, some e1, some n,
          some r1.res, some hbPf]
      let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r1.pfRO, lem]
      return { val := v', res := r1.res, isEmp := r1.isEmp, pfRO, eΔ' := r1.eΔ', hyps' := r1.hyps', pfBi := r1.pfBi }
    let hnbTy ← mkAppM ``Ne #[← mkProjection dst `rank, mkConst ``C11.IntRank.bool]
    let hnbM ← mkFreshExprMVar hnbTy
    solveEvalSideOrGoal hnbM
    let convN ← mkAppM ``C11.convInt #[dst, n]
    -- Try in-range identity first (keeps `(size_t)8` as `8`, `(size_t)k` as `k`!)
    let (cleanN, hconv?) ← (do
      let hrTy ← mkEq (← mkAppM ``C11.inRange #[dst, n]) (mkConst ``Bool.true)
      if let some hrPf ← trySolveSide? hrTy then
        let hEq ← mkAppOptM ``C11.IrisLogic.convInt_eq_of_inRange #[some dst, some n, some hnbM, some hrPf]
        return (n, some hEq)
      -- Otherwise check concrete reduction
      let red ← whnf convN
      if red != convN && !red.hasFVar then
        let hEq ← mkEqRefl red
        return (red, some hEq)
      return (convN, none))
    let v' ← mkAppM ``C11.Val.ofInt #[dst, cleanN]
    let lem ← match hconv? with
      | some hEq =>
        mkAppOptM ``C11.IrisLogic.roEval_convInt_eq
          #[some GF, some hlc, some G, some E, some a, some dst, some src, some e1, some n, some cleanN,
            some r1.res, some hnbM, some hEq]
      | none =>
        mkAppOptM ``C11.IrisLogic.roEval_convInt
          #[some GF, some hlc, some G, some E, some a, some dst, some src, some e1, some n,
            some r1.res, some hnbM]
    let pfRO ← mkAppM ``Iris.BI.Entails.trans #[r1.pfRO, lem]
    return { val := v', res := r1.res, isEmp := r1.isEmp, pfRO, eΔ' := r1.eΔ', hyps' := r1.hyps', pfBi := r1.pfBi }

  | _ =>
    throwIPMError m!"c11_eval: unsupported read-only term {tW}"

/-- Core implementation of `c11_eval`. -/
def elabC11Eval : TacticM Unit := do
  runC11Wp `c11_eval fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let .wp wpFn instWp s E eRaw Φ := kind
      | throwIPMError "c11_eval requires a `WP` goal"
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.expr 3 do
      throwIPMError m!"c11_eval: expected `ExecExpr.expr a t ks`, got {e}"
    let a := e.getArg! 0
    let t := e.getArg! 1
    let ks := e.getArg! 2
    let hfn? ← resolveFnPair? G a
    let r ← synthROEval GF hlc G E a hfn? bi ehyps hyps t
    let eNext ← mkAppM ``C11.finish #[r.val, ks]
    let nextGoal : Q(IProp $GF) :=
      mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val,
        mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ]
    let pfCont ← addBIGoal hyps nextGoal
    let pf ← if r.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_c11_eval_emp
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps,
            some a, some t, some r.val, some ks, some r.pfRO, some pfCont]
      else
        mkAppOptM ``C11.IrisLogic.tac_c11_eval
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps, some r.eΔ', some r.res,
            some a, some t, some r.val, some ks, some r.pfBi, some r.pfRO, some pfCont]
    mvar.assign pf
  runC11Norm

/-- Evaluate a read-only expression head (`val`, `localAddr`, `load`, `memberShift`,
    `arrayDecay`, `arrayShift`, `ptrCmp`, `convPtr`, `binOp`, `unOp`, `convInt`)
    in `WP (ExecExpr.expr a t ks)` while restoring all ownership hypotheses intact. -/
syntax "c11_eval" : tactic
elab_rules : tactic
  | `(tactic| c11_eval) => elabC11Eval

end

end C11.IrisLogic
