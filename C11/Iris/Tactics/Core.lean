module

public import C11.Iris.SimpAttr
public import C11.Iris.Rules
public import C11.Iris.Adequacy
public import C11.Iris.Resources
public import C11.Iris.Notation
public import C11.Iris.Variables
public import C11.Iris.Layout
public import C11.Iris.ReadOnly
public import C11.Iris.Calls
public import C11.Iris.Control
public import C11.Iris.Trace
public import C11.Frontend.Macros
public import Iris.ProofMode
public meta import Lean
public meta import Qq
public meta import Iris.ProofMode
public meta import C11.Frontend.Macros

@[expose] public section

/-!
# Core Support for Modular C11 + Iris Tactics

Provides:
- `@[c11_simp]` normalization set and `c11_norm` (with constructor-specific
  `finish_nil` / `finish_cons` lemmas to avoid stuck `match ks` terms).
- Core stepping, unseq, scope-entry, and load/store bridge theorems
  (including `Writable`, `VarPts`, and `Var` bridges).
- Meta infrastructure (`C11WpGoal`, `runC11Wp`, `whnfHead`, `stripLaters`,
  `resolveFunLookup?` backed by `c11ProgExt`, and unified `findSpatialResource`
  across `PointsTo`, `WritablePointsTo`, `Writable`, `VarPts`, `Var`).
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open C11 (CType IntType Qualifiers tInt tUInt tLong tULong tChar tSChar tUChar tBool
  Program FunDef Block ScopeDef ScopeId DeclId AllocId AllocMeta EffTypeState MemByte
  TagEnv PtrVal ObjVal LoadedVal Val MemState Config State
  Activation LiveScope Target StmtCont EItem Frame ExecExpr Term FaultReason
  Bound Footprint Effect finish plug
  stepList stepsTagged lookupFunByName lookupFunById lookupScopeDef lookupDeclType lookupSlot
  initialDeclaredPtr commonPrefixLen hasActiveCall
  evalTermUnOp evalTermBinOp convInt convPtr valAsPtr? valAsInt? valAsLoaded? valAsTruthy
  encodeObj encodeInt encodePtr inRange sizeof sizeofInt alignof
  accessPathOf pathIsConst checkEffectiveWrite resolveDomain accessWriteEffect
  Represents)

-- =========================================================================
-- Section 1: `@[c11_simp]` Normalization Set & `c11_norm`
-- =========================================================================

@[c11_simp] theorem c11_qNone_eq : ({} : Qualifiers) = C11.qNone := rfl
@[c11_simp] theorem c11_tInt_eq :
    ({ signedness := .signed, rank := .int, isPlainChar := false } : IntType) = tInt := rfl
@[c11_simp] theorem c11_tUInt_eq :
    ({ signedness := .unsigned, rank := .int, isPlainChar := false } : IntType) = tUInt := rfl
@[c11_simp] theorem c11_tLong_eq :
    ({ signedness := .signed, rank := .long, isPlainChar := false } : IntType) = tLong := rfl
@[c11_simp] theorem c11_tULong_eq :
    ({ signedness := .unsigned, rank := .long, isPlainChar := false } : IntType) = tULong := rfl
@[c11_simp] theorem c11_tChar_eq :
    ({ signedness := .signed, rank := .char, isPlainChar := true } : IntType) = tChar := rfl
@[c11_simp] theorem c11_tSChar_eq :
    ({ signedness := .signed, rank := .char, isPlainChar := false } : IntType) = tSChar := rfl
@[c11_simp] theorem c11_tUChar_eq :
    ({ signedness := .unsigned, rank := .char, isPlainChar := false } : IntType) = tUChar := rfl
@[c11_simp] theorem c11_tBool_eq :
    ({ signedness := .unsigned, rank := .bool, isPlainChar := false } : IntType) = tBool := rfl
@[c11_simp] theorem c11_loaded_ofInt (ti : IntType) (n : Int) :
    Val.loaded (.specified (.int ti n)) = Val.ofInt ti n := rfl
@[c11_simp] theorem c11_loaded_ofPtr (p : PtrVal) :
    Val.loaded (.specified (.ptr p)) = Val.ofPtr p := rfl

@[c11_simp] theorem finish_nil (v : Val) : finish v [] = .val v := rfl
@[c11_simp] theorem finish_cons (v : Val) (k : Frame) (ks : List Frame) :
    finish v (k :: ks) = .resume k v ks := rfl

/-- `Footprint.conflicts` is always `false` when the left footprint has no writes
    and no reads (even for a symbolic right footprint). -/
@[c11_simp] theorem conflicts_empty_l (f : Footprint) :
    Footprint.conflicts { reads := [], writes := [] } f = false := by
  simp [Footprint.conflicts]

attribute [c11_simp]
  plug plugList
  plugList_expr plugList_stmt plugList_bindParams plugList_unseq
  ExecExpr.unseqInit
  List.nil_append List.cons_append List.append_nil List.append_assoc
  C11.encodeInt_length C11.encodePtr_length C11.decodeInt_encodeInt C11.decodePtr_encodePtr
  C11.encodeObj_int C11.encodeObj_ptr
  Activation.scopePath commonPrefixLen
  Effect.empty Footprint.empty Footprint.union hasActiveCall
  bound_readOnly_union

/-- Normalize C11 continuations, Clang-quoted types/values, and footprints.
    Uses constructor-specific `finish_nil` / `finish_cons` rather than unfolding `finish`. -/
macro "c11_norm" : tactic => `(tactic| try simp only [c11_simp])

-- =========================================================================
-- Section 2: Tactic Support Theorems (WP, WPΔ, Unseq, Load, Store)
-- =========================================================================

section SupportTheorems

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Plug a list of continuation frames around a `resume` expression. -/
theorem plugList_resume (ks : List Frame) (k0 : Frame) (v : Val) :
    plugList ks (.resume k0 v []) = .resume k0 v ks := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.resume k0 v acc) = .resume k0 v (acc ++ ls) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

/-- Plug a list of continuation frames around a `transfer` expression. -/
theorem plugList_transfer (ks : List Frame) (a : Activation) (dst : Target) :
    plugList ks (.transfer a dst []) = .transfer a dst ks := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.transfer a dst acc) = .transfer a dst (acc ++ ls) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

/-- Step left operand `.expr a1 (.val v1) []` to `.val v1` inside `.unseq` when right is `.val v2`. -/
theorem wp_unseq_expr_val_l (a1 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ WP (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.unseq (.expr a1 (.val v1) []) (.val v2) hl hr ks pl pr st?) @ s; E {{ Φ }} := by
  refine wp_step_det_pure rfl fun σ _ _ => ?_
  cases hl; cases hr; cases pl; cases pr
  simp [stepList, stepsTagged, hasActiveCall, Footprint.union, Footprint.empty,
    Effect.empty, finish, hno]

/-- Step right operand `.expr a2 (.val v2) []` to `.val v2` inside `.unseq` when left is `.val v1`. -/
theorem wp_unseq_expr_val_r (a2 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ WP (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.unseq (.val v1) (.expr a2 (.val v2) []) hl hr ks pl pr st?) @ s; E {{ Φ }} := by
  refine wp_step_det_pure rfl fun σ _ _ => ?_
  cases hl; cases hr; cases pl; cases pr
  simp [stepList, stepsTagged, hasActiveCall, Footprint.union, Footprint.empty,
    Effect.empty, finish, hno]

/-- Step both `.expr _ (.val _) []` operands inside `.unseq` in 2 steps (either interleaving). -/
theorem wp_unseq_expr_vals (a1 a2 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ ▷ WP (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.unseq (.expr a1 (.val v1) []) (.expr a2 (.val v2) []) hl hr ks pl pr st?) @ s; E {{ Φ }} := by
  let e := ExecExpr.unseq (.expr a1 (.val v1) []) (.expr a2 (.val v2) []) hl hr ks pl pr st?
  let eL := ExecExpr.unseq (.val v1) (.expr a2 (.val v2) []) hl hr ks pl pr st?
  let eR := ExecExpr.unseq (.expr a1 (.val v1) []) (.val v2) hl hr ks pl pr st?
  have hlist : ∀ σ : State, stepList e σ = [(eL, σ), (eR, σ)] := by
    intro σ
    cases hl; cases hr; cases pl; cases pr
    simp [e, eL, eR, stepList, stepsTagged, hasActiveCall, Footprint.union, Footprint.empty,
      Effect.empty, finish, hno]
  iintro Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset; iintro Hclose
  isplit
  · cases s with
    | MaybeStuck => ipureintro; trivial
    | NotStuck =>
      ipureintro
      exact ⟨[], eL, σ₁, [], by change _ ∈ stepList e σ₁; rw [hlist σ₁]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList e σ₁ at hs
      rw [hlist σ₁] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
      imod Hclose; imodintro
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · isplitl [Hσ]
        · iexact Hσ
        · isplitl [Hcont]
          · iapply wp_unseq_expr_val_r a2 v1 v2 hl hr pl pr ks st? hno
            iexact Hcont
          · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial
      · isplitl [Hσ]
        · iexact Hσ
        · isplitl [Hcont]
          · iapply wp_unseq_expr_val_l a1 v1 v2 hl hr pl pr ks st? hno
            iexact Hcont
          · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

/-- Monitored `WPΔ` left pure `.expr _ (.val _)` step inside `.unseq`. -/
theorem wpΔ_unseq_expr_val_l {δ : Bound} (a1 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ WPΔ (GF := GF) δ E (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.unseq (.expr a1 (.val v1) []) (.val v2) hl hr ks pl pr st?) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) fun σ _ _ => by
    cases hl; cases hr; cases pl; cases pr
    simp [stepsTagged, hasActiveCall, Footprint.union, Footprint.empty, Effect.empty, finish, hno]

/-- Monitored `WPΔ` right pure `.expr _ (.val _)` step inside `.unseq`. -/
theorem wpΔ_unseq_expr_val_r {δ : Bound} (a2 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ WPΔ (GF := GF) δ E (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.unseq (.val v1) (.expr a2 (.val v2) []) hl hr ks pl pr st?) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) fun σ _ _ => by
    cases hl; cases hr; cases pl; cases pr
    simp [stepsTagged, hasActiveCall, Footprint.union, Footprint.empty, Effect.empty, finish, hno]

/-- Monitored `WPΔ` 2-operand pure `.expr _ (.val _)` step inside `.unseq`. -/
theorem wpΔ_unseq_expr_vals {δ : Bound} (a1 a2 : Activation) (v1 v2 : Val)
    (hl hr pl pr : Footprint) (ks : List Frame) (st? : Option (Activation × CType))
    (hno : Footprint.conflicts hl hr = false := by decide) :
    ▷ ▷ WPΔ (GF := GF) δ E (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.unseq (.expr a1 (.val v1) []) (.expr a2 (.val v2) []) hl hr ks pl pr st?) Φ := by
  let e := ExecExpr.unseq (.expr a1 (.val v1) []) (.expr a2 (.val v2) []) hl hr ks pl pr st?
  let eL := ExecExpr.unseq (.val v1) (.expr a2 (.val v2) []) hl hr ks pl pr st?
  let eR := ExecExpr.unseq (.expr a1 (.val v1) []) (.val v2) hl hr ks pl pr st?
  have hlist : ∀ σ : State,
      stepList (.monitor δ e []) σ = [(watchMonitor δ eL [], σ), (watchMonitor δ eR [], σ)] := by
    intro σ
    cases hl; cases hr; cases pl; cases pr
    simp [e, eL, eR, stepList, stepsTagged, hasActiveCall, Footprint.union, Footprint.empty,
      Effect.empty, finish, hno, Bound.allowed]
  unfold WPΔ
  change ▷ ▷ WP (watchMonitor δ (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) [])
      @ Stuckness.NotStuck; E {{ Φ }} ⊢
    WP (watchMonitor δ e []) @ Stuckness.NotStuck; E {{ Φ }}
  rw [show watchMonitor δ e [] = .monitor δ e [] from rfl]
  iintro Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  iapply fupd_mask_intro Std.LawfulSet.empty_subset; iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor δ eL [], σ₁, [], by change _ ∈ stepList _ _; rw [hlist σ₁]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hlist σ₁] at hs
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hs
      imod Hclose; imodintro
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · isplitl [Hσ]
        · iexact Hσ
        · isplitl [Hcont]
          · have hR : ▷ WP (watchMonitor δ (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) [])
                  @ Stuckness.NotStuck; E {{ Φ }} ⊢
                WP (watchMonitor δ eL []) @ Stuckness.NotStuck; E {{ Φ }} :=
              wpΔ_unseq_expr_val_r (δ := δ) a2 v1 v2 hl hr pl pr ks st? hno
            iapply hR; iexact Hcont
          · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial
      · isplitl [Hσ]
        · iexact Hσ
        · isplitl [Hcont]
          · have hL : ▷ WP (watchMonitor δ (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr st?) [])
                  @ Stuckness.NotStuck; E {{ Φ }} ⊢
                WP (watchMonitor δ eR []) @ Stuckness.NotStuck; E {{ Φ }} :=
              wpΔ_unseq_expr_val_l (δ := δ) a1 v1 v2 hl hr pl pr ks st? hno
            iapply hL; iexact Hcont
          · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

/-- Transfer into a block whose scope list extends `a.scopePath` by one new scope `sid`. -/
theorem wp_transfer_enter_tac (a : Activation) (pc : BlockId) (sid : ScopeId)
    (fdef : FunDef) (blk : Block) (sdef : ScopeDef) (ks : List Frame)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hdepth : a.scopes.length = commonPrefixLen a.scopePath blk.scopes)
    (hnext : blk.scopes[a.scopes.length]? = some sid)
    (hsdef : lookupScopeDef fdef sid = some sdef) :
    ▷ WP (ExecExpr.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} := by
  have hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg →
      stepList (.transfer a (.block pc) ks) σ =
        [(.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls, σ)] := by
    intro σ hp _
    have hlt : a.scopes.length < blk.scopes.length :=
      (List.getElem?_eq_some_iff.mp hnext).1
    have hne : ¬ (a.scopes.length > commonPrefixLen a.scopePath blk.scopes) := by omega
    have hlcp : commonPrefixLen a.scopePath blk.scopes < blk.scopes.length := by omega
    simp only [stepList, stepsTagged, hp, hfn, hblk, Option.map_some, hne, hlcp, ↓reduceIte]
    rw [← hdepth]
    simp [hnext, hsdef]
  exact wp_step_det_pure rfl hstep

/-- Enter an empty scope (zero declarations, zero const declarations) in 2 steps. -/
theorem wp_transfer_enter_empty_tac
    (a : Activation) (pc : BlockId) (sid : ScopeId) (fdef : FunDef)
    (blk : Block) (sdef : ScopeDef) (ks : List Frame)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hdepth : commonPrefixLen a.scopePath blk.scopes = a.scopes.length)
    (hnext : blk.scopes[a.scopes.length]? = some sid)
    (hsdef : lookupScopeDef fdef sid = some sdef)
    (hempty : sdef.decls = [])
    (hnc : sdef.constDecls = [] := by rfl) :
    ▷ ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, []⟩ :: a.scopes } (.block pc) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_transfer_enter_tac a pc sid fdef blk sdef ks hfn hblk hdepth.symm hnext hsdef
  iintro !>
  rw [hempty, hnc]
  iapply wp_enterScope_nil a sid [] (.block pc) ks
  iexact Hcont

/-- Pure `(ty*)NULL` pointer conversion step under `WP`. -/
theorem wp_convNull (a : Activation) (ty : CType) (ks : List Frame) :
    ▷ WP (finish (.ofPtr .null) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.convPtr ty)) (.ofPtr .null) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, convPtr])

/-- Pure `(ty*)NULL` pointer conversion step under `WPΔ`. -/
theorem wpΔ_convNull {δ : Bound} (a : Activation) (ty : CType) (ks : List Frame) :
    ▷ WPΔ (GF := GF) δ E (finish (.ofPtr .null) ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.convPtr ty)) (.ofPtr .null) ks) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
    simp [stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, convPtr])

/-- Pure local-address evaluation under monitored `WPΔ`. -/
theorem wpΔ_term_localAddr {δ : Bound} (a : Activation) (did : DeclId) (ks : List Frame)
    (fdef : FunDef) (aid : AllocId) (ty : CType)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a did = some aid)
    (hty : lookupDeclType fdef did = some ty) :
    ▷ WPΔ (GF := GF) δ E (finish (.ofPtr (initialDeclaredPtr aid ty)) ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.expr a (.localAddr did) ks) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [stepsTagged, hp, hfn, hslot, hty])

/-- Pure unary operator step under monitored `WPΔ`. -/
theorem wpΔ_resume_unOp {δ : Bound} (a : Activation) (op : UnOp) (τi : IntType)
    (v v' : Val) (ks : List Frame)
    (heval : ∀ σ : State, evalTermUnOp G.prog.tagEnv σ.mem op τi v = .ok v') :
    ▷ WPΔ (GF := GF) δ E (finish v' ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.unOp op τi)) v ks) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [stepsTagged, stepResumeExpr, hp, heval σ])

/-- Pure binary operator join step under monitored `WPΔ`. -/
theorem wpΔ_resume_binOpJoin {δ : Bound} (a : Activation) (op : BinOp) (τi : IntType)
    (v1 v2 v' : Val) (ks : List Frame) (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ▷ WPΔ (GF := GF) δ E (finish v' ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.binOpJoin op τi)) (.tuple [v1, v2]) ks) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
    simp [stepsTagged, stepResumeExpr, heval])

/-- Pure integer conversion step under monitored `WPΔ`. -/
theorem wpΔ_resume_convInt {δ : Bound} (a : Activation) (dst src : IntType) (n : Int)
    (ks : List Frame) (hnb : dst.rank ≠ .bool) :
    ▷ WPΔ (GF := GF) δ E (finish (.ofInt dst (convInt dst n)) ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.convInt dst)) (.ofInt src n) ks) Φ :=
  wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
    have hb : (dst.rank == .bool) = false := by cases h : dst.rank <;> simp_all
    simp [stepsTagged, stepResumeExpr, hb, valAsInt?, Val.ofInt])

/-- Lift a deterministic step whose effect is allowed by `δ` into monitored `WPΔ`. -/
theorem wpΔ_step_det_allowed {δ : Bound} {e e' : ExecExpr} (eff : Effect)
    (hnone : execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hallow : δ.allowed eff = true)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → stepsTagged e σ = [(eff, e', σ)]) :
    ▷ WPΔ (GF := GF) δ E e' Φ ⊢ WPΔ (GF := GF) δ E e Φ := by
  iintro Hwp
  unfold WPΔ
  have hwm : watchMonitor δ e [] = .monitor δ e [] := by
    unfold watchMonitor
    cases e <;> simp_all [execToVal]
  rw [hwm]
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hlist : stepList (.monitor δ e []) σ₁ = [(watchMonitor δ e' [], σ₁)] := by
    have hmon : stepsTagged (.monitor δ e []) σ₁ = [(eff, watchMonitor δ e' [], σ₁)] := by
      cases e <;> simp_all [execToVal, stepsTagged]
    simp only [stepList, hmon, List.map_cons, List.map_nil]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor δ e' [], σ₁, [], by change _ ∈ stepList _ _; rw [hlist]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hlist, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose; imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hwp]
        · iexact Hwp
        · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

/-- Pure conditional true step under monitored `WPΔ`. -/
theorem wpΔ_resume_ite_true {δ : Bound} (a : Activation) (t f : Term) (v : Val) (ks : List Frame)
    (ht : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok true) :
    ▷ WPΔ (GF := GF) δ E (ExecExpr.expr a t ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.ite t f)) v ks) Φ :=
  wpΔ_step_det_allowed { seqTop := true } rfl (by intro r h; cases h) (by simp [Bound.allowed]) (fun σ hp _ => by
    simp [stepsTagged, stepResumeExpr, hp, ht σ])

/-- Pure conditional false step under monitored `WPΔ`. -/
theorem wpΔ_resume_ite_false {δ : Bound} (a : Activation) (t f : Term) (v : Val) (ks : List Frame)
    (hf : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok false) :
    ▷ WPΔ (GF := GF) δ E (ExecExpr.expr a f ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.resume (.expr a (.ite t f)) v ks) Φ :=
  wpΔ_step_det_allowed { seqTop := true } rfl (by intro r h; cases h) (by simp [Bound.allowed]) (fun σ hp _ => by
    simp [stepsTagged, stepResumeExpr, hp, hf σ])

/-- Pure value join for `unseq` with `storeTarget? = none` under `WPΔ`. -/
theorem wpΔ_unseq_none_val {δ : Bound} (v1 v2 : Val) (hl hr pl pr : Footprint) (ks : List Frame)
    (hallow : δ.allowed { pending := pl.union pr } = true) :
    ▷ WPΔ (GF := GF) δ E (finish (.tuple [v1, v2]) ks) Φ ⊢
      WPΔ (GF := GF) δ E (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr none) Φ :=
  wpΔ_step_det_allowed { pending := pl.union pr } rfl (by intro r h; cases h) hallow
    (fun _ _ _ => by simp [stepsTagged])

-- --- Load wrappers across `WritablePointsTo`, `Writable`, `VarPts`, `Var` ---

theorem wp_load_wpt_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (ks : List Frame) :
    WritablePointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    ▷ (WritablePointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗
        WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  unfold WritablePointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  iapply wp_load_int a am Eeff p τi q n ks $$ Hpt
  iintro !> Hpt'
  iapply Hcont
  isplitr; · ipureintro; exact hro
  · iexact Hpt'

theorem wp_load_wpt_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (q : Qp) (ks : List Frame) :
    WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    ▷ (WritablePointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
        WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  unfold WritablePointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  iapply wp_load_ptr a am Eeff p tgt qual pt q ks $$ Hpt
  iintro !> Hpt'
  iapply Hcont
  isplitr; · ipureintro; exact hro
  · iexact Hpt'

theorem wp_load_writable_int (a : Activation) (x : Place) (τi : IntType) (n : Int) (ks : List Frame) :
    Writable (GF := GF) x (.int τi) (.specified (.int τi n)) -∗
    ▷ (Writable x (.int τi) (.specified (.int τi n)) -∗
        WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr x.ptr) ks) @ s; E {{ Φ }} := by
  unfold Writable
  iintro ⟨%hok, Hw⟩ Hcont
  iapply wp_load_wpt_int a x.am x.eff x.ptr τi 1 n ks $$ Hw
  iintro !> Hw'
  iapply Hcont
  isplitr; · ipureintro; exact hok
  · iexact Hw'

theorem wp_load_writable_ptr (a : Activation) (x : Place) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (ks : List Frame) :
    Writable (GF := GF) x (.ptr qual pt) (.specified (.ptr tgt)) -∗
    ▷ (Writable x (.ptr qual pt) (.specified (.ptr tgt)) -∗
        WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr x.ptr) ks) @ s; E {{ Φ }} := by
  unfold Writable
  iintro ⟨%hok, Hw⟩ Hcont
  iapply wp_load_wpt_ptr a x.am x.eff x.ptr tgt qual pt 1 ks $$ Hw
  iintro !> Hw'
  iapply Hcont
  isplitr; · ipureintro; exact hok
  · iexact Hw'

theorem wpΔ_load_wpt_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (ks : List Frame) :
    WritablePointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    ▷ (WritablePointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.int τi n))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr p) ks) Φ := by
  unfold WritablePointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  iapply wpΔ_load_int a am Eeff p τi q n ks $$ Hpt
  iintro !> Hpt'
  iapply Hcont
  isplitr; · ipureintro; exact hro
  · iexact Hpt'

theorem wpΔ_load_wpt_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (q : Qp) (ks : List Frame) :
    WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    ▷ (WritablePointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.ptr tgt))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) ks) Φ := by
  unfold WritablePointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  iapply wpΔ_load_ptr a am Eeff p tgt qual pt q ks $$ Hpt
  iintro !> Hpt'
  iapply Hcont
  isplitr; · ipureintro; exact hro
  · iexact Hpt'

theorem wpΔ_load_writable_int (a : Activation) (x : Place) (τi : IntType) (n : Int) (ks : List Frame) :
    Writable (GF := GF) x (.int τi) (.specified (.int τi n)) -∗
    ▷ (Writable x (.int τi) (.specified (.int τi n)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.int τi n))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr x.ptr) ks) Φ := by
  unfold Writable
  iintro ⟨%hok, Hw⟩ Hcont
  iapply wpΔ_load_wpt_int a x.am x.eff x.ptr τi 1 n ks $$ Hw
  iintro !> Hw'
  iapply Hcont
  isplitr; · ipureintro; exact hok
  · iexact Hw'

theorem wpΔ_load_writable_ptr (a : Activation) (x : Place) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (ks : List Frame) :
    Writable (GF := GF) x (.ptr qual pt) (.specified (.ptr tgt)) -∗
    ▷ (Writable x (.ptr qual pt) (.specified (.ptr tgt)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.ptr tgt))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr x.ptr) ks) Φ := by
  unfold Writable
  iintro ⟨%hok, Hw⟩ Hcont
  iapply wpΔ_load_wpt_ptr a x.am x.eff x.ptr tgt qual pt 1 ks $$ Hw
  iintro !> Hw'
  iapply Hcont
  isplitr; · ipureintro; exact hok
  · iexact Hw'

theorem wp_load_var_int (a : Activation) (sl : Slot) (τi : IntType) (n : Int) (ks : List Frame)
    (hty : sl.ty = .int τi) :
    Var (GF := GF) sl (.specified (.int τi n)) -∗
    ▷ (Var sl (.specified (.int τi n)) -∗
        WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr (initialDeclaredPtr sl.aid (.int τi))) ks) @ s; E {{ Φ }} := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty ⊢
  subst hty
  cases ro
  · unfold Var VarPts; simp only [Bool.false_eq_true, ↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wp_load_writable_int a ⟨initialDeclaredPtr aid (.int τi), Slot.meta ⟨did, aid, .int τi, false⟩ G.prog.tagEnv, .declared (.int τi)⟩ τi n ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'
  · unfold Var VarPts; simp only [↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wp_load_int a (Slot.meta ⟨did, aid, .int τi, true⟩ G.prog.tagEnv) (.declared (.int τi))
      (initialDeclaredPtr aid (.int τi)) τi 1 n ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'

theorem wp_load_var_ptr (a : Activation) (sl : Slot) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (ks : List Frame) (hty : sl.ty = .ptr qual pt) :
    Var (GF := GF) sl (.specified (.ptr tgt)) -∗
    ▷ (Var sl (.specified (.ptr tgt)) -∗
        WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr (initialDeclaredPtr sl.aid (.ptr qual pt))) ks) @ s; E {{ Φ }} := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty ⊢
  subst hty
  cases ro
  · unfold Var VarPts; simp only [Bool.false_eq_true, ↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wp_load_writable_ptr a ⟨initialDeclaredPtr aid (.ptr qual pt), Slot.meta ⟨did, aid, .ptr qual pt, false⟩ G.prog.tagEnv, .declared (.ptr qual pt)⟩ qual pt tgt ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'
  · unfold Var VarPts; simp only [↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wp_load_ptr a (Slot.meta ⟨did, aid, .ptr qual pt, true⟩ G.prog.tagEnv) (.declared (.ptr qual pt))
      (initialDeclaredPtr aid (.ptr qual pt)) tgt qual pt 1 ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'

theorem wpΔ_load_var_int (a : Activation) (sl : Slot) (τi : IntType) (n : Int) (ks : List Frame)
    (hty : sl.ty = .int τi) :
    Var (GF := GF) sl (.specified (.int τi n)) -∗
    ▷ (Var sl (.specified (.int τi n)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.int τi n))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr (initialDeclaredPtr sl.aid (.int τi))) ks) Φ := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty ⊢
  subst hty
  cases ro
  · unfold Var VarPts; simp only [Bool.false_eq_true, ↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wpΔ_load_writable_int a ⟨initialDeclaredPtr aid (.int τi), Slot.meta ⟨did, aid, .int τi, false⟩ G.prog.tagEnv, .declared (.int τi)⟩ τi n ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'
  · unfold Var VarPts; simp only [↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wpΔ_load_int a (Slot.meta ⟨did, aid, .int τi, true⟩ G.prog.tagEnv) (.declared (.int τi))
      (initialDeclaredPtr aid (.int τi)) τi 1 n ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'

theorem wpΔ_load_var_ptr (a : Activation) (sl : Slot) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (ks : List Frame) (hty : sl.ty = .ptr qual pt) :
    Var (GF := GF) sl (.specified (.ptr tgt)) -∗
    ▷ (Var sl (.specified (.ptr tgt)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.ptr tgt))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr (initialDeclaredPtr sl.aid (.ptr qual pt))) ks) Φ := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty ⊢
  subst hty
  cases ro
  · unfold Var VarPts; simp only [Bool.false_eq_true, ↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wpΔ_load_writable_ptr a ⟨initialDeclaredPtr aid (.ptr qual pt), Slot.meta ⟨did, aid, .ptr qual pt, false⟩ G.prog.tagEnv, .declared (.ptr qual pt)⟩ qual pt tgt ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'
  · unfold Var VarPts; simp only [↓reduceIte, Slot.place]
    iintro ⟨Hlife, Hv⟩ Hcont
    iapply wpΔ_load_ptr a (Slot.meta ⟨did, aid, .ptr qual pt, true⟩ G.prog.tagEnv) (.declared (.ptr qual pt))
      (initialDeclaredPtr aid (.ptr qual pt)) tgt qual pt 1 ks $$ Hv
    iintro !> Hv'
    iapply Hcont
    isplitl [Hlife]; · iexact Hlife
    · iexact Hv'

-- --- ProofMode bridge theorems (`tac_c11_*`) ---

theorem tac_c11_val {Δ : IProp GF} {v : Val}
    (H : Δ ⊢ Φ v) : Δ ⊢ WP (ExecExpr.val v) @ s; E {{ Φ }} :=
  H.trans wp_val

theorem tac_c11_wpΔ_val {δ : Bound} {Δ : IProp GF} {v : Val}
    (H : Δ ⊢ Φ v) : Δ ⊢ WPΔ (GF := GF) δ E (.val v) Φ :=
  H.trans wpΔ_val

theorem tac_c11_load_gen {Δ Δ'' Δ''' H : IProp GF} {e e' : ExecExpr}
    (hrule : H -∗ ▷ (H -∗ WP e' @ s; E {{ Φ }}) -∗ WP e @ s; E {{ Φ }})
    (hsplit : Δ ⊣⊢ Δ'' ∗ H)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ H ⊢ WP e' @ s; E {{ Φ }}) :
    Δ ⊢ WP e @ s; E {{ Φ }} := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ'', Hh⟩
  iapply hrule $$ Hh
  have h1 : Δ'' ⊢ ▷ (H -∗ WP e' @ s; E {{ Φ }}) := hlater.trans (later_mono (wand_intro hcont))
  iapply h1 $$ HΔ''

theorem tac_c11_wpΔ_load_gen {δ : Bound} {Δ Δ'' Δ''' H : IProp GF} {e e' : ExecExpr}
    (hrule : H -∗ ▷ (H -∗ WPΔ (GF := GF) δ E e' Φ) -∗ WPΔ (GF := GF) δ E e Φ)
    (hsplit : Δ ⊣⊢ Δ'' ∗ H)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ H ⊢ WPΔ (GF := GF) δ E e' Φ) :
    Δ ⊢ WPΔ (GF := GF) δ E e Φ := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ'', Hh⟩
  iapply hrule $$ Hh
  have h1 : Δ'' ⊢ ▷ (H -∗ WPΔ (GF := GF) δ E e' Φ) := hlater.trans (later_mono (wand_intro hcont))
  iapply h1 $$ HΔ''

theorem tac_c11_store_gen {Δ Δ'' Δ''' Hold Hnew : IProp GF} {e e' : ExecExpr}
    (hrule : Hold -∗ ▷ (Hnew -∗ WP e' @ s; E {{ Φ }}) -∗ WP e @ s; E {{ Φ }})
    (hsplit : Δ ⊣⊢ Δ'' ∗ Hold)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Hnew ⊢ WP e' @ s; E {{ Φ }}) :
    Δ ⊢ WP e @ s; E {{ Φ }} := by
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ'', Hh⟩
  iapply hrule $$ Hh
  have h1 : Δ'' ⊢ ▷ (Hnew -∗ WP e' @ s; E {{ Φ }}) := hlater.trans (later_mono (wand_intro hcont))
  iapply h1 $$ HΔ''

theorem tac_c11_store_unseq_int {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {τi : IntType} {oldV : LoadedVal} {n : Int}
    {hl hr pl pr : Footprint} {ks : List Frame}
    (hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
      (accessWriteEffect G.prog.tagEnv p (.int τi)).exposed = false)
    (hin : inRange τi n = true)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off (.int τi) = .ok Eeff)
    (hsplit : Δ ⊣⊢ Δ'' ∗ WritablePointsTo (GF := GF) am Eeff p (.int τi) 1 oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ WritablePointsTo (GF := GF) am Eeff p (.int τi) 1 (.specified (.int τi n)) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.unseq (.val (.ofPtr p)) (.val (.loaded (.specified (.int τi n))))
      hl hr ks pl pr (some (a, .int τi))) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_unseq_val a am Eeff p (.int τi) oldV (.specified (.int τi n)) (encodeInt τi n)
      hl hr pl pr ks hnoConf hnotConst
      (encodeObj_int_ok G.prog.tagEnv τi n hin)
      (by simp [C11.encodeInt_length, sizeof, sizeofInt])
      (represents_int_ok G.prog.tagEnv τi n hin)
      hstore_eff)
    hsplit hlater hcont

theorem tac_c11_store_unseq_ptr {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {am : AllocMeta} {Eeff : EffTypeState}
    {p tgt : PtrVal} {qual : Qualifiers} {pt : CType} {oldV : LoadedVal}
    {hl hr pl pr : Footprint} {ks : List Frame}
    (hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
      (accessWriteEffect G.prog.tagEnv p (.ptr qual pt)).exposed = false)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off (.ptr qual pt) = .ok Eeff)
    (hsplit : Δ ⊣⊢ Δ'' ∗ WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) 1 oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) 1 (.specified (.ptr tgt)) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.unseq (.val (.ofPtr p)) (.val (.loaded (.specified (.ptr tgt))))
      hl hr ks pl pr (some (a, .ptr qual pt))) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_unseq_val a am Eeff p (.ptr qual pt) oldV (.specified (.ptr tgt)) (encodePtr tgt)
      hl hr pl pr ks hnoConf hnotConst
      (encodeObj_ptr_ok G.prog.tagEnv qual pt tgt)
      (by simp [C11.encodePtr_length, sizeof])
      (represents_ptr_ok G.prog.tagEnv qual pt tgt rfl)
      hstore_eff)
    hsplit hlater hcont

theorem tac_c11_store_compat_int {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {τi : IntType} {oldV : LoadedVal} {n : Int} {ks : List Frame}
    (hin : inRange τi n = true)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off (.int τi) = .ok Eeff)
    (hsplit : Δ ⊣⊢ Δ'' ∗ WritablePointsTo (GF := GF) am Eeff p (.int τi) 1 oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ WritablePointsTo (GF := GF) am Eeff p (.int τi) 1 (.specified (.int τi n)) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.int τi) .empty))
      (.tuple [.ofPtr p, .loaded (.specified (.int τi n))]) ks) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_compat a am Eeff p (.int τi) oldV (.specified (.int τi n)) (encodeInt τi n)
      ks hnotConst
      (encodeObj_int_ok G.prog.tagEnv τi n hin)
      (by simp [C11.encodeInt_length, sizeof, sizeofInt])
      (represents_int_ok G.prog.tagEnv τi n hin)
      hstore_eff)
    hsplit hlater hcont

theorem tac_c11_store_compat_ptr {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {am : AllocMeta} {Eeff : EffTypeState}
    {p tgt : PtrVal} {qual : Qualifiers} {pt : CType} {oldV : LoadedVal} {ks : List Frame}
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off (.ptr qual pt) = .ok Eeff)
    (hsplit : Δ ⊣⊢ Δ'' ∗ WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) 1 oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ WritablePointsTo (GF := GF) am Eeff p (.ptr qual pt) 1 (.specified (.ptr tgt)) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.ptr qual pt) .empty))
      (.tuple [.ofPtr p, .loaded (.specified (.ptr tgt))]) ks) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_compat a am Eeff p (.ptr qual pt) oldV (.specified (.ptr tgt)) (encodePtr tgt)
      ks hnotConst
      (encodeObj_ptr_ok G.prog.tagEnv qual pt tgt)
      (by simp [C11.encodePtr_length, sizeof])
      (represents_ptr_ok G.prog.tagEnv qual pt tgt rfl)
      hstore_eff)
    hsplit hlater hcont

theorem tac_c11_store_unseq_writable_int {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {x : Place} {τi : IntType} {oldV : LoadedVal} {n : Int}
    {hl hr pl pr : Footprint} {ks : List Frame}
    (hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
      (accessWriteEffect G.prog.tagEnv x.ptr (.int τi)).exposed = false)
    (hin : inRange τi n = true)
    (hsplit : Δ ⊣⊢ Δ'' ∗ Writable (GF := GF) x (.int τi) oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Writable (GF := GF) x (.int τi) (.specified (.int τi n)) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.unseq (.val (.ofPtr x.ptr)) (.val (.loaded (.specified (.int τi n))))
      hl hr ks pl pr (some (a, .int τi))) @ s; E {{ Φ }} := by
  have hrule : Writable (GF := GF) x (.int τi) oldV -∗
      ▷ (Writable x (.int τi) (.specified (.int τi n)) -∗
          WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) -∗
      WP (ExecExpr.unseq (.val (.ofPtr x.ptr)) (.val (.loaded (.specified (.int τi n))))
        hl hr ks pl pr (some (a, .int τi))) @ s; E {{ Φ }} := by
    unfold Writable
    iintro ⟨%hok, Hw⟩ Hc
    iapply wp_store_unseq_val a x.am x.eff x.ptr (.int τi) oldV (.specified (.int τi n)) (encodeInt τi n)
      hl hr pl pr ks hnoConf hok.path
      (encodeObj_int_ok G.prog.tagEnv τi n hin)
      (by simp [C11.encodeInt_length, sizeof, sizeofInt])
      (represents_int_ok G.prog.tagEnv τi n hin)
      hok.stable $$ Hw
    iintro !> Hw'
    iapply Hc
    isplitr; · ipureintro; exact hok
    · iexact Hw'
  exact tac_c11_store_gen hrule hsplit hlater hcont

theorem tac_c11_store_unseq_writable_ptr {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {x : Place} {qual : Qualifiers} {pt : CType} {tgt : PtrVal}
    {oldV : LoadedVal} {hl hr pl pr : Footprint} {ks : List Frame}
    (hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
      (accessWriteEffect G.prog.tagEnv x.ptr (.ptr qual pt)).exposed = false)
    (hsplit : Δ ⊣⊢ Δ'' ∗ Writable (GF := GF) x (.ptr qual pt) oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Writable (GF := GF) x (.ptr qual pt) (.specified (.ptr tgt)) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.unseq (.val (.ofPtr x.ptr)) (.val (.loaded (.specified (.ptr tgt))))
      hl hr ks pl pr (some (a, .ptr qual pt))) @ s; E {{ Φ }} := by
  have hrule : Writable (GF := GF) x (.ptr qual pt) oldV -∗
      ▷ (Writable x (.ptr qual pt) (.specified (.ptr tgt)) -∗
          WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) -∗
      WP (ExecExpr.unseq (.val (.ofPtr x.ptr)) (.val (.loaded (.specified (.ptr tgt))))
        hl hr ks pl pr (some (a, .ptr qual pt))) @ s; E {{ Φ }} := by
    unfold Writable
    iintro ⟨%hok, Hw⟩ Hc
    iapply wp_store_unseq_val a x.am x.eff x.ptr (.ptr qual pt) oldV (.specified (.ptr tgt)) (encodePtr tgt)
      hl hr pl pr ks hnoConf hok.path
      (encodeObj_ptr_ok G.prog.tagEnv qual pt tgt)
      (by simp [C11.encodePtr_length, sizeof])
      (represents_ptr_ok G.prog.tagEnv qual pt tgt rfl)
      hok.stable $$ Hw
    iintro !> Hw'
    iapply Hc
    isplitr; · ipureintro; exact hok
    · iexact Hw'
  exact tac_c11_store_gen hrule hsplit hlater hcont

theorem tac_c11_store_compat_writable_int {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {x : Place} {τi : IntType} {oldV : LoadedVal} {n : Int} {ks : List Frame}
    (hin : inRange τi n = true)
    (hsplit : Δ ⊣⊢ Δ'' ∗ Writable (GF := GF) x (.int τi) oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Writable (GF := GF) x (.int τi) (.specified (.int τi n)) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.int τi) .empty))
      (.tuple [.ofPtr x.ptr, .loaded (.specified (.int τi n))]) ks) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_writable a x (.int τi) oldV (.specified (.int τi n)) (encodeInt τi n) ks
      (encodeObj_int_ok G.prog.tagEnv τi n hin)
      (by simp [C11.encodeInt_length, sizeof, sizeofInt])
      (represents_int_ok G.prog.tagEnv τi n hin))
    hsplit hlater hcont

theorem tac_c11_store_compat_writable_ptr {Δ Δ'' Δ''' : IProp GF}
    {a : Activation} {x : Place} {qual : Qualifiers} {pt : CType} {tgt : PtrVal}
    {oldV : LoadedVal} {ks : List Frame}
    (hsplit : Δ ⊣⊢ Δ'' ∗ Writable (GF := GF) x (.ptr qual pt) oldV)
    (hlater : Δ'' ⊢ ▷ Δ''')
    (hcont : Δ''' ∗ Writable (GF := GF) x (.ptr qual pt) (.specified (.ptr tgt)) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.ptr qual pt) .empty))
      (.tuple [.ofPtr x.ptr, .loaded (.specified (.ptr tgt))]) ks) @ s; E {{ Φ }} :=
  tac_c11_store_gen
    (wp_store_writable a x (.ptr qual pt) oldV (.specified (.ptr tgt)) (encodePtr tgt) ks
      (encodeObj_ptr_ok G.prog.tagEnv qual pt tgt)
      (by simp [C11.encodePtr_length, sizeof])
      (represents_ptr_ok G.prog.tagEnv qual pt tgt rfl))
    hsplit hlater hcont

end SupportTheorems

-- =========================================================================
-- Section 3: Core Meta Helpers (WP Parsing, Lookup, Spatial Resource Match)
-- =========================================================================

public meta section

open Lean Elab Tactic Meta Qq

/-- Parsed C11 weakest-precondition goal (`WP` or `WPΔ`). -/
inductive C11WpKind where
  | wp (wpFn : Expr) (instWp : Expr) (s : Expr) (E : Expr) (e : Expr) (Φ : Expr)
  | wpΔ (δ : Expr) (E : Expr) (e : Expr) (Φ : Expr)

structure C11WpGoal where
  {u : Level}
  {prop : Q(Type u)}
  {bi : Q(BI $prop)}
  {ehyps : Q($prop)}
  hyps : Hyps bi ehyps
  GF : Q(BundledGFunctors.{0, 0, 0})
  hlc : Q(HasLC)
  G : Q(C11GS $hlc $GF)
  kind : C11WpKind
  hu : QuotedLevelDefEq u 0
  hprop : $prop =Q IProp $GF
  hbi : $bi =Q UPred.instBIUPred

/-- Parse `Iris.Wp.wp` returning `(wpFn, instWp, s, E, e, Φ)`. -/
def parseWpApp? (goal : Expr) : Option (Expr × Expr × Expr × Expr × Expr × Expr) :=
  let g := goal.consumeMData
  if g.isAppOfArity ``Iris.Wp.wp 9 then
    let args := g.getAppArgs
    some (g.getAppFn, args[4]!, args[5]!, args[6]!, args[7]!, args[8]!)
  else none

/-- Run a `ProofModeM` action on either a `WP` or a `WPΔ` goal over `C11GS`. -/
def runC11Wp (tacName : Name) (k : MVarId → C11WpGoal → ProofModeM Unit) : TacticM Unit := do
  ProofModeM.runTactic tacName fun mvar {u, prop, bi, hyps, goal, ..} => do
    let .defEq _ ← isLevelDefEqQ u 0
      | throwIPMError "goal must be an `IProp` at universe 0"
    let ~q(IProp $GF) := prop
      | throwIPMError "goal must be an `IProp`, got {prop}"
    let ~q(UPred.instBIUPred) := bi
      | throwIPMError "expected `UPred.instBIUPred`"
    let g := goal.consumeMData
    if g.isAppOfArity ``C11.IrisLogic.WPΔ 7 then
      let args := g.getAppArgs
      let hlc : Q(HasLC) := args[1]!
      let G : Q(C11GS $hlc $GF) := args[2]!
      let δ := args[3]!
      let E := args[4]!
      let e := args[5]!
      let Φ := args[6]!
      k mvar { hyps, GF, hlc, G, kind := .wpΔ δ E e Φ, hu := ⟨⟩, hprop := ⟨⟩, hbi := ⟨⟩ }
    else
      let some (wpFn, instWp, s, E, e, Φ) := parseWpApp? g
        | throwIPMError "goal is neither a C11 `WP` nor a `WPΔ`: {goal}"
      let mut foundG : Option (Expr × Expr) := none
      let iwArgs := instWp.consumeMData.getAppArgs
      if instWp.consumeMData.isAppOf ``Iris.wp.def && iwArgs.size ≥ 8 then
        let ι := iwArgs[7]!.consumeMData
        if ι.isAppOfArity ``C11.IrisLogic.C11IrisGS 3 then
          foundG := some (ι.getArg! 0, ι.getArg! 2)
      if foundG.isNone then
        let lctx ← getLCtx
        for decl in lctx do
          if decl.isImplementationDetail then continue
          let ty ← whnf decl.type
          if ty.isAppOfArity ``C11.IrisLogic.C11GS 2 then
            if ← isDefEq (ty.getArg! 1) GF then
              foundG := some (ty.getArg! 0, decl.toExpr)
              break
      let some (hlcE, GE) := foundG
        | throwIPMError "could not locate `C11GS` instance for {instWp}"
      let hlc : Q(HasLC) := hlcE
      let G : Q(C11GS $hlc $GF) := GE
      k mvar { hyps, GF, hlc, G, kind := .wp wpFn instWp s E e Φ, hu := ⟨⟩, hprop := ⟨⟩, hbi := ⟨⟩ }

/-- Reduce `e` just enough to expose its outer `ExecExpr` constructor (without blowing up `Program`). -/
def whnfHead (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  match e.consumeMData.getAppFn with
  | .const ``C11.ExecExpr.expr _
  | .const ``C11.ExecExpr.resume _
  | .const ``C11.ExecExpr.stmt _
  | .const ``C11.ExecExpr.transfer _
  | .const ``C11.ExecExpr.enterScope _
  | .const ``C11.ExecExpr.bindParams _
  | .const ``C11.ExecExpr.unseq _
  | .const ``C11.ExecExpr.monitor _
  | .const ``C11.ExecExpr.fault _
  | .const ``C11.ExecExpr.val _ => return e.consumeMData
  | _ =>
    let e' ← whnf e
    return e'.consumeMData

/-- Prove a closed decidable `Prop` via `rfl` or `decide`. -/
def proveDecide? (ty : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprMVar ty
  let s ← saveState
  try
    let saved ← getGoals
    setGoals [m.mvarId!]
    evalTactic (← `(tactic| first | rfl | decide))
    let rem ← getGoals
    setGoals saved
    if rem.isEmpty then
      return some (← instantiateMVars m)
    restoreState s
    return none
  catch _ =>
    restoreState s
    return none

/-- Run `c11_norm` on the current main goal. -/
def runC11Norm : TacticM Unit := do
  try evalTactic (← `(tactic| c11_norm)) catch _ => pure ()

/-- Focus only the main goal, execute `act`, and preserve all sibling goals untouched. -/
def withMainGoalOnly (act : TacticM Bool) : TacticM Bool := do
  let g :: rest ← getGoals | return false
  let s ← saveState
  setGoals [g]
  try
    let ok ← act
    if ok then
      let newGs ← getGoals
      setGoals (newGs ++ rest)
      return true
    else
      restoreState s
      return false
  catch e =>
    restoreState s
    throw e

/-- Run `tac` on the main goal only, succeeding iff it does not error, does not
    add net goals beyond `nBefore`, and introduces no new error messages. -/
def tryTac (tac : TSyntax `tactic) : TacticM Bool := do
  let s ← saveState
  let nBefore := (← getGoals).length
  let nErrBefore := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  try
    evalTactic tac
    let nErrAfter := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    if (← getGoals).length > nBefore || nErrAfter > nErrBefore then
      restoreState s
      return false
    return true
  catch _ =>
    restoreState s
    return false

/-- Strip any leading `▷` (`later`) modalities from the Iris goal via `iintro !>`. -/
def stripLaters : TacticM Unit := do
  for _ in [0:16] do
    let g0 ← getMainGoal
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | break
    let ge := irisG.goal.consumeMData
    if ge.isAppOf ``Iris.BI.BIBase.later then
      let s ← saveState
      try
        evalTactic (← `(tactic| iintro !>))
      catch _ =>
        restoreState s
        break
    else
      break

/-- Extract `p` from `Val.ofPtr p` or `Val.loaded (.specified (.ptr p))`. -/
def extractPtrVal? (v : Expr) : MetaM (Option Expr) := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``C11.Val.ofPtr 1 then
    return some (v.getArg! 0)
  let v' ← if v.isAppOfArity ``C11.Val.loaded 1 then pure v else whnf v
  if v'.isAppOfArity ``C11.Val.loaded 1 then
    let lv ← whnf (v'.getArg! 0)
    if lv.isAppOfArity ``C11.LoadedVal.specified 1 then
      let ov ← whnf (lv.getArg! 0)
      if ov.isAppOfArity ``C11.ObjVal.ptr 1 then
        return some (ov.getArg! 0)
  return none

/-- Extract `(τi, n)` from `Val.ofInt τi n` or `Val.loaded (.specified (.int τi n))`. -/
def extractIntVal? (v : Expr) : MetaM (Option (Expr × Expr)) := do
  let v ← instantiateMVars v
  if v.isAppOfArity ``C11.Val.ofInt 2 then
    return some (v.getArg! 0, v.getArg! 1)
  let v' ← whnf v
  if v'.isAppOfArity ``C11.Val.loaded 1 then
    let lv ← whnf (v'.getArg! 0)
    if lv.isAppOfArity ``C11.LoadedVal.specified 1 then
      let ov ← whnf (lv.getArg! 0)
      if ov.isAppOfArity ``C11.ObjVal.int 2 then
        return some (ov.getArg! 0, ov.getArg! 1)
  return none

/-- Extract `(hlc, G)` from a `WP` or `WPΔ` Iris goal expression. -/
def extractC11GSFromGoal? (goalExpr : Expr) : MetaM (Option Expr) := do
  if goalExpr.isAppOfArity ``C11.IrisLogic.WPΔ 7 then
    return some (goalExpr.getAppArgs[2]!)
  let some (_, instWp, _, _, _, _) := parseWpApp? goalExpr | return none
  let iwArgs := instWp.consumeMData.getAppArgs
  if instWp.consumeMData.isAppOf ``Iris.wp.def && iwArgs.size ≥ 8 then
    let ι := iwArgs[7]!.consumeMData
    if ι.isAppOfArity ``C11.IrisLogic.C11IrisGS 3 then
      return some (ι.getArg! 2)
  return none

/-- Locate or synthesize a function-lookup proof
    `a.fn.bind (C11.lookupFunById G.prog) = some fdef`
    WITHOUT unfolding `Program`/`FunDef` and WITHOUT asserting `_c11_hfn` in context:
    1. Direct local equality hypothesis matching `a.fn.bind (lookupFunById G.prog) = some _`.
    2. Registered `c11ProgExt` theorem `P_byId_f` combined with `hp : G.prog = P`.
    3. Fallback for manually constructed programs with `hp : G.prog = P`. -/
def resolveFunLookup? (G a : Expr) : TacticM (Option Expr) := do
  let g0 ← getMainGoal
  g0.withContext do
    let aW ← whnf a
    let fnOpt ← whnf (← mkAppM ``C11.Activation.fn #[aW])
    unless fnOpt.isAppOfArity ``Option.some 2 do
      return none
    let fid := fnOpt.getArg! 1
    let gTy ← whnf (← inferType G)
    let gTyArgs := gTy.getAppArgs
    let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
    let bindLhs ← mkAppM ``Option.bind #[fnOpt, ← mkAppM ``C11.lookupFunById #[gProg]]
    let lctx ← getLCtx
    -- 1. Direct local `hfn` hypothesis
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        if rhs.isAppOfArity ``Option.some 2 then
          if ← isDefEq lhs bindLhs then
            return some decl.toExpr
    -- 2. Look for `hp : G.prog = P`
    let env ← getEnv
    for decl in lctx do
      if decl.isImplementationDetail then continue
      let ty ← instantiateMVars decl.type
      if let some (_, lhs, rhs) := ty.eq? then
        if ← isDefEq lhs gProg then
          let fidW ← whnf fid
          let some idx := fidW.rawNatLit? | continue
          -- 2a. Fast path: `c11ProgExt` registered constant `P` (zero unfolding!)
          if let .const pName _ := rhs.consumeMData then
            if let some info := C11.Frontend.Macros.Meta.findC11FunById? env pName idx then
              let pFun ← withLocalDeclD `p_tmp (← inferType gProg) fun p => do
                let lk ← mkAppM ``C11.lookupFunById #[p]
                let body ← mkAppM ``Option.bind #[fnOpt, lk]
                mkLambdaFVars #[p] body
              let congrPf ← mkAppM ``congrArg #[pFun, decl.toExpr]
              let byIdPf := mkConst info.byIdThm
              let pf ← mkAppM ``Eq.trans #[congrPf, byIdPf]
              return some pf
          -- 2b. Fallback for unregistered/manual `Program` defs
          let funs ← whnf (← mkAppM ``C11.Program.funs #[rhs])
          let mut cur := funs
          let mut i := 0
          let mut fdef? : Option Expr := none
          while cur.isAppOfArity ``List.cons 3 do
            if i == idx then
              fdef? := some (cur.getArg! 1)
              break
            cur := cur.getArg! 2
            i := i + 1
          let some fdef := fdef? | continue
          let someFdef ← mkAppM ``Option.some #[fdef]
          let pFun ← withLocalDeclD `p_tmp (← inferType gProg) fun p => do
            let lk ← mkAppM ``C11.lookupFunById #[p]
            let body ← mkAppM ``Option.bind #[fnOpt, lk]
            mkLambdaFVars #[p] body
          let congrPf ← mkAppM ``congrArg #[pFun, decl.toExpr]
          let rhsLookup ← mkAppM ``Option.bind #[fnOpt, ← mkAppM ``C11.lookupFunById #[rhs]]
          let reflTy ← mkEq rhsLookup someFdef
          let reflM ← mkFreshExprMVar reflTy
          reflM.mvarId!.assign (← mkEqRefl someFdef)
          return some (← mkAppM ``Eq.trans #[congrPf, reflM])
    return none

/-- Run `k` with `hfnPf` (if resolved) passed directly via a local lemma name in scope
    WITHOUT leaking `_c11_hfn` into the user's goal AND WITHOUT dropping sibling goals. -/
def withFunLookup (G a : Expr) (k : TacticM Bool) : TacticM Bool := do
  if ← k then return true
  if let some hfnPf ← resolveFunLookup? G a then
    return ← withMainGoalOnly do
      let g ← getMainGoal
      let hfnTy ← g.withContext do inferType hfnPf
      let g' ← g.assert `_c11_hfn hfnTy hfnPf
      let (fvarId, g'') ← g'.intro1
      setGoals [g'']
      if ← k then
        -- Clean up `_c11_hfn` from any remaining subgoals where it wasn't consumed
        let mut cleaned : List MVarId := []
        for sg in (← getGoals) do
          try
            cleaned := cleaned ++ [← sg.clear fvarId]
          catch _ =>
            cleaned := cleaned ++ [sg]
        setGoals cleaned
        return true
      return false
  return false

/-- Recognized spatial resource view returned by `findSpatialResource`. -/
inductive C11ResView where
  | pointsTo (am : Expr) (eff : Expr) (q : Expr) (lv : Expr)
  | writablePointsTo (am : Expr) (eff : Expr) (q : Expr) (lv : Expr)
  | writable (place : Expr) (lv : Expr)
  | var (slot : Expr) (lv : Expr)
  deriving Repr

/-- Match a single Iris hypothesis type against `PointsTo`, `WritablePointsTo`, `Writable`,
    or `Var` at pointer `p` and type `τ`. Checks `q = 1` when `needFull = true`. -/
def matchSpatialRes? (_G p τ : Expr) (needFull : Bool) (ty : Expr) : MetaM (Option C11ResView) := do
  let tyW := ty.consumeMData
  if tyW.isAppOf ``C11.IrisLogic.WritablePointsTo then
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    unless ← isDefEq args[5]! p do return none
    unless ← isDefEq args[6]! τ do return none
    if needFull then
      let one ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
      unless ← isDefEq args[7]! one do return none
    return some (.writablePointsTo args[3]! args[4]! args[7]! args[8]!)
  else if tyW.isAppOf ``C11.IrisLogic.PointsTo then
    if needFull then return none
    let args := tyW.getAppArgs
    if args.size < 9 then return none
    unless ← isDefEq args[5]! p do return none
    unless ← isDefEq args[6]! τ do return none
    return some (.pointsTo args[3]! args[4]! args[7]! args[8]!)
  else if tyW.isAppOf ``C11.IrisLogic.Writable then
    let args := tyW.getAppArgs
    if args.size < 6 then return none
    let place := args[3]!
    let ty' := args[4]!
    let lv := args[5]!
    let ptrE ← mkAppM ``C11.IrisLogic.Place.ptr #[place]
    unless ← isDefEq ptrE p do return none
    unless ← isDefEq ty' τ do return none
    return some (.writable place lv)
  else if tyW.isAppOf ``C11.IrisLogic.Var then
    if needFull then return none
    let args := tyW.getAppArgs
    if args.size < 5 then return none
    let slot := args[3]!
    let lv := args[4]!
    let slTy ← mkAppM ``C11.IrisLogic.Slot.ty #[slot]
    unless ← isDefEq slTy τ do return none
    let slAid ← mkAppM ``C11.IrisLogic.Slot.aid #[slot]
    let slPtr ← mkAppM ``C11.initialDeclaredPtr #[slAid, τ]
    unless ← isDefEq slPtr p do return none
    return some (.var slot lv)
  else
    return none

end

end C11.IrisLogic
