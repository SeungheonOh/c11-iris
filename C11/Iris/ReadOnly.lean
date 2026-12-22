module

public import C11.Iris.Resources
public import C11.Iris.Variables
public import C11.Iris.Layout

@[expose] public section

/-!
# Compositional Read-Only Expression Evaluation (`ROEval`) & Store Bridge

Provides:
- `ROEval E a t w R` — `R -∗ WPΔ Bound.readOnly E (.expr a t []) (fun v => ⌜v = w⌝ ∗ R)`.
- Compositional `ROEval` rules for `val`, `localAddr`, `load` (int/ptr), `unOp`,
  `binOp`, `convInt`, `unseq`, and `store` bridging (`wp_store_ro_eval` via
  `wp_ro_store_join`).
- `wp_expr_ro` — lifts `WPΔ Bound.readOnly` into ordinary `WP` for arbitrary `ks`.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType IntType Qualifiers BinOp UnOp DeclId AllocId AllocMeta EffTypeState
  PtrVal LoadedVal Val MemByte FunDef Activation Frame ExecExpr Term Bound Footprint
  finish plug lookupFunById lookupSlot lookupDeclType
  evalTermUnOp evalTermBinOp convInt hasActiveCall)
open C11.IrisLogic (plugList)

section ReadOnlyEval

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Monitored `Bound.readOnly` evaluation of term `t` to value `w`, preserving `R`. -/
abbrev ROEval (E : CoPset) (a : Activation) (t : Term) (w : Val) (R : IProp GF) : IProp GF :=
  iprop(R -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a t []) (fun v => iprop(⌜v = w⌝ ∗ R)))

/-- Unfold a `WPΔ` at a value into `|={E}=> Ψ v`. -/
theorem wpΔ_val_elim {δ : Bound} {v : Val} {Ψ : Val → IProp GF} :
    WPΔ (GF := GF) δ E (.val v) Ψ ⊢ |={E}=> Ψ v := by
  unfold WPΔ watchMonitor finish
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, execToVal]
  exact .rfl

/-- Absorb a `fupd` into `WPΔ`. -/
theorem fupd_wpΔ {δ : Bound} {e : ExecExpr} {Ψ : Val → IProp GF} :
    (|={E}=> WPΔ (GF := GF) δ E e Ψ) ⊢ WPΔ (GF := GF) δ E e Ψ := by
  unfold WPΔ
  exact fupd_wp

/-- Nested postcondition matching repeated `wpΔ_bind_frame` applications over `ks`. -/
def wpΔ_bind_post (δ : Bound) (E : CoPset) : List Frame → (Val → IProp GF) → Val → IProp GF
  | [], Φ, v => WPΔ (GF := GF) δ E (.val v) Φ
  | k :: ks, Φ, v => WPΔ (GF := GF) δ E (plug k (.val v)) (wpΔ_bind_post δ E ks Φ)

/-- Monitored multi-frame bind rule for `WPΔ`. -/
theorem wpΔ_bind_list {δ : Bound} (ks : List Frame) (e : ExecExpr) :
    WPΔ (GF := GF) δ E e (wpΔ_bind_post δ E ks Φ) ⊢
      WPΔ (GF := GF) δ E (plugList ks e) Φ := by
  induction ks generalizing e Φ with
  | nil =>
    change WPΔ (GF := GF) δ E e (fun v => WPΔ (GF := GF) δ E (.val v) Φ) ⊢ WPΔ δ E e Φ
    iintro H
    unfold WPΔ
    iapply wp_fupd
    iapply wp_wand $$ H
    iintro %v Hv
    iapply (wpΔ_val_elim (δ := δ) (E := E) (v := v) (Ψ := Φ)) $$ [Hv]
    exact .rfl
  | cons k ks ih =>
    dsimp only [plugList, wpΔ_bind_post]
    exact (wpΔ_bind_frame k e).trans (ih (plug k e))

/-- Lift a read-only `WPΔ` expression into ordinary `WP` inside arbitrary frame stack `ks`. -/
theorem wp_expr_ro (a : Activation) (t : Term) (ks : List Frame) :
    WPΔ (GF := GF) Bound.readOnly E (.expr a t []) (fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }})) ⊢
      WP (ExecExpr.expr a t ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks (.expr a t [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wpΔ_erase $$ H

-- =========================================================================
-- Core `WPΔ` Read-Only Building Blocks
-- =========================================================================

theorem wpΔ_val_ro (a : Activation) (v : Val) :
    Φ v ⊢ WPΔ (GF := GF) Bound.readOnly E (.expr a (.val v) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  rw [show finish v [] = ExecExpr.val v from rfl]
  iapply wpΔ_val
  iexact Hv

theorem wpΔ_localAddr_ro (a : Activation) (did : DeclId) (fdef : FunDef)
    (aid : AllocId) (ty : CType)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a did = some aid)
    (hty : lookupDeclType fdef did = some ty) :
    Φ (.ofPtr (C11.initialDeclaredPtr aid ty)) ⊢
      WPΔ (GF := GF) Bound.readOnly E (.expr a (.localAddr did) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [C11.stepsTagged, hp, hfn, hslot, hty, finish]
    rfl)
  iintro !>
  iapply wpΔ_val
  iexact Hv

theorem roEval_val (a : Activation) (v : Val) (R : IProp GF) :
    ⊢ ROEval (GF := GF) E a (.val v) v R := by
  iintro HR
  iapply wpΔ_val_ro
  isplitr; · ipureintro; rfl
  · iexact HR

theorem roEval_localAddr (a : Activation) (did : DeclId) (fdef : FunDef)
    (aid : AllocId) (ty : CType) (R : IProp GF)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a did = some aid)
    (hty : lookupDeclType fdef did = some ty) :
    ⊢ ROEval (GF := GF) E a (.localAddr did) (.ofPtr (C11.initialDeclaredPtr aid ty)) R := by
  iintro HR
  iapply wpΔ_localAddr_ro a did fdef aid ty hfn hslot hty
  isplitr; · ipureintro; rfl
  · iexact HR

/-- Frame an extra resource `F` onto any `ROEval`. -/
theorem roEval_frame {a : Activation} {t : Term} {w : Val} {R F : IProp GF} :
    ROEval (GF := GF) E a t w R ⊢ ROEval (GF := GF) E a t w iprop(R ∗ F) := by
  iintro H ⟨HR, HF⟩
  iapply wpΔ_wand $$ [H HR] [HF]
  · iapply H $$ HR
  · iintro %v ⟨%hv, HR'⟩
    isplitr; · ipureintro; exact hv
    iframe HR' HF

/-- Read-only load of an integer from `PointsTo`. -/
theorem roEval_load_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (ep : Term)
    (hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a ep (.ofPtr p) Q) :
    ⊢ ROEval (GF := GF) E a (.load (.int τi) ep) (.ofInt τi n)
        (PointsTo am Eeff p (.int τi) q (.specified (.int τi n))) := by
  iintro Hpt
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.load (.int τi))) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofInt τi n⌝ ∗ PointsTo am Eeff p (.int τi) q (.specified (.int τi n))))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] []
  · iapply hep _ $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p τi q n [] $$ Hpt'
    iintro !> Hpt''
    rw [show finish (.loaded (.specified (.int τi n))) [] = ExecExpr.val (.ofInt τi n) from rfl]
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    · iexact Hpt''

/-- Read-only load of a pointer from `PointsTo`. -/
theorem roEval_load_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (q : Qp) (ep : Term)
    (hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a ep (.ofPtr p) Q) :
    ⊢ ROEval (GF := GF) E a (.load (.ptr qual pt) ep) (.ofPtr tgt)
        (PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt))) := by
  iintro Hpt
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.load (.ptr qual pt))) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofPtr tgt⌝ ∗ PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt))))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] []
  · iapply hep _ $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_ptr a am Eeff p tgt qual pt q [] $$ Hpt'
    iintro !> Hpt''
    rw [show finish (.loaded (.specified (.ptr tgt))) [] = ExecExpr.val (.ofPtr tgt) from rfl]
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    · iexact Hpt''

/-- Read-only evaluation of a unary operator (state-independent result). -/
theorem roEval_unOp (a : Activation) (op : UnOp) (τi : IntType)
    (e1 : Term) (v1 v' : Val) (R : IProp GF)
    (heval : ∀ m, evalTermUnOp G.prog.tagEnv m op τi v1 = .ok v') :
    ROEval (GF := GF) E a e1 v1 R ⊢ ROEval (GF := GF) E a (.unOp op τi e1) v' R := by
  iintro H1 HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.unOp op τi)) (.expr a e1 [])
    (Φ := fun v => iprop(⌜v = v'⌝ ∗ R))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [H1 HR] []
  · iapply H1 $$ HR
  · iintro %x ⟨%hx, HR'⟩
    subst hx
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
      simp [C11.stepsTagged, C11.stepResumeExpr, hp, heval σ.mem, finish]; rfl)
    iintro !>
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    · iexact HR'

/-- Read-only evaluation of a non-bool integer conversion. -/
theorem roEval_convInt (a : Activation) (dst src : IntType) (e1 : Term) (n : Int) (R : IProp GF)
    (hnb : dst.rank ≠ .bool) :
    ROEval (GF := GF) E a e1 (.ofInt src n) R ⊢
      ROEval (GF := GF) E a (.convInt dst e1) (.ofInt dst (convInt dst n)) R := by
  iintro H1 HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.convInt dst)) (.expr a e1 [])
    (Φ := fun v => iprop(⌜v = .ofInt dst (convInt dst n)⌝ ∗ R))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [H1 HR] []
  · iapply H1 $$ HR
  · iintro %x ⟨%hx, HR'⟩
    subst hx
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsInt?, Val.ofInt, hnb, finish]; rfl)
    iintro !>
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    · iexact HR'

/-- Read-only evaluation of a binary operator with disjoint operand resources `R1`, `R2`. -/
theorem wpΔ_binOp_ro (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 R2 : IProp GF)
    (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    R1 -∗ R2 -∗
    ROEval (GF := GF) E a e1 v1 R1 -∗
    ROEval (GF := GF) E a e2 v2 R2 -∗
    (R1 -∗ R2 -∗ Φ v') -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.binOp op τi e1 e2) []) Φ := by
  iintro HR1 HR2 h1 h2 HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.binOpJoin op τi)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e1 []) (e2 := .expr a e2 [])
    (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = v2⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a (.binOpJoin op τi)) (.val v)) Φ))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 h1] [HR2 h2] [HΦ]
  · iapply h1 $$ HR1
  · iapply h2 $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      simp [C11.stepsTagged, C11.stepResumeExpr, heval, finish]; rfl)
    iintro !>
    iapply wpΔ_val
    iapply HΦ $$ HR1' HR2'

/-- Compositional `ROEval` rule for `binOp`. -/
theorem roEval_binOp (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 R2 : IProp GF)
    (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ROEval (GF := GF) E a e1 v1 R1 -∗
    ROEval (GF := GF) E a e2 v2 R2 -∗
    ROEval (GF := GF) E a (.binOp op τi e1 e2) v' iprop(R1 ∗ R2) := by
  iintro H1 H2 ⟨HR1, HR2⟩
  iapply wpΔ_binOp_ro a op τi e1 e2 v1 v2 v' R1 R2 heval $$ HR1 HR2 H1 H2
  iintro HR1' HR2'
  isplitr; · ipureintro; rfl
  iframe HR1' HR2'

/-- Compositional `ROEval` rule for `unseq` with read-only operands. -/
theorem wpΔ_unseq_ro (a : Activation) (e1 e2 : Term) (v1 v2 : Val) (R1 R2 : IProp GF) :
    ROEval (GF := GF) E a e1 v1 R1 -∗
    ROEval (GF := GF) E a e2 v2 R2 -∗
    R1 -∗ R2 -∗
    (R1 -∗ R2 -∗ Φ (.tuple [v1, v2])) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) []) Φ := by
  iintro H1 H2 HR1 HR2 HΦ
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e1 []) (e2 := .expr a e2 [])
    (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = v2⌝ ∗ R2))
    (Ψ := Φ)
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu ⊢
  iapply hu $$ [H1 HR1] [H2 HR2] [HΦ]
  · iapply H1 $$ HR1
  · iapply H2 $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply HΦ $$ HR1' HR2'

/-- Read-only store evaluation bridge: evaluates `ep` and `ev` under `Bound.readOnly`
    (supporting shared reads like `*a = *a + 1`), applies `wp_ro_store_join`, and
    hands off to `wp_store_writable` / `wp_store_compat` / `wp_store_establish`. -/
theorem wp_store_ro_eval (a : Activation) (τ : CType) (p : PtrVal) (newV : LoadedVal)
    (ep ev : Term) (ks : List Frame) (R1 R2 : IProp GF) :
    ROEval (GF := GF) E a ep (.ofPtr p) R1 -∗
    ROEval (GF := GF) E a ev (.loaded newV) R2 -∗
    R1 -∗ R2 -∗
    (R1 -∗ R2 -∗
      WP (ExecExpr.resume (.expr a (.storeJoin τ .empty))
            (.tuple [.ofPtr p, .loaded newV]) []) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }} }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H1 H2 HR1 HR2 Hcont
  iapply wp_term_store
  iintro !>
  have hbind := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks
    (.unseq (.expr a ep []) (.expr a ev []) .empty .empty [] .empty .empty (some (a, τ)))
  rw [plugList_unseq] at hbind
  iapply hbind
  have hsp := wp_unseq_store (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ev [])
    (a := a) (τ := τ)
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R2))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [hasActiveCall])
  iapply hsp $$ [H1 HR1] [H2 HR2] [Hcont]
  · iapply H1 $$ HR1
  · iapply H2 $$ HR2
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hv1, HR1'⟩ ⟨%hv2, HR2'⟩
    subst hv1 hv2
    iapply wp_ro_store_join a τ p newV hl hr pl pr [] hpl hpr
    iapply Hcont $$ HR1' HR2'

theorem wpΔ_load_int_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (ep : Term)
    (hep : ∀ Q, ⊢ ROEval (GF := GF) E a ep (.ofPtr p) Q) :
    PointsTo (GF := GF) am Eeff p (.int C11.tInt) q (.specified (.int C11.tInt n)) -∗
    (PointsTo am Eeff p (.int C11.tInt) q (.specified (.int C11.tInt n)) -∗
      Φ (.loaded (.specified (.int C11.tInt n)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.int C11.tInt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply roEval_load_int a am Eeff p C11.tInt q n ep hep $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    rw [show Val.ofInt C11.tInt n = .loaded (.specified (.int C11.tInt n)) from rfl]
    iapply Hcont $$ Hpt'

theorem wpΔ_load_ptr_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (pt : CType) (q : Qp) (ep : Term)
    (hep : ∀ Q, ⊢ ROEval (GF := GF) E a ep (.ofPtr p) Q) :
    PointsTo (GF := GF) am Eeff p (.ptr C11.qNone pt) q (.specified (.ptr tgt)) -∗
    (PointsTo am Eeff p (.ptr C11.qNone pt) q (.specified (.ptr tgt)) -∗
      Φ (.loaded (.specified (.ptr tgt)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.ptr C11.qNone pt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply roEval_load_ptr a am Eeff p tgt C11.qNone pt q ep hep $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    rw [show Val.ofPtr tgt = .loaded (.specified (.ptr tgt)) from rfl]
    iapply Hcont $$ Hpt'

-- =========================================================================
-- Convenience `ROEval` Load Rules for `Writable` and `Var`
-- =========================================================================

theorem roEval_load_writable_int (a : Activation) (x : Place) (τi : IntType) (n : Int) (ep : Term)
    (hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a ep (.ofPtr x.ptr) Q) :
    ⊢ ROEval (GF := GF) E a (.load (.int τi) ep) (.ofInt τi n)
        (Writable x (.int τi) (.specified (.int τi n))) := by
  iintro Hw
  unfold Writable WritablePointsTo
  icases Hw with ⟨%hro, %hok, Hpt⟩
  iapply wpΔ_wand $$ [Hpt] []
  · iapply roEval_load_int a x.am x.eff x.ptr τi 1 n ep hep $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    isplitr; · ipureintro; exact hv
    isplitr; · ipureintro; exact hro
    isplitr; · ipureintro; exact hok
    iexact Hpt'

theorem roEval_load_writable_ptr (a : Activation) (x : Place) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (ep : Term)
    (hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a ep (.ofPtr x.ptr) Q) :
    ⊢ ROEval (GF := GF) E a (.load (.ptr qual pt) ep) (.ofPtr tgt)
        (Writable x (.ptr qual pt) (.specified (.ptr tgt))) := by
  iintro Hw
  unfold Writable WritablePointsTo
  icases Hw with ⟨%hro, %hok, Hpt⟩
  iapply wpΔ_wand $$ [Hpt] []
  · iapply roEval_load_ptr a x.am x.eff x.ptr tgt qual pt 1 ep hep $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    isplitr; · ipureintro; exact hv
    isplitr; · ipureintro; exact hro
    isplitr; · ipureintro; exact hok
    iexact Hpt'

theorem roEval_load_var_int (a : Activation) (sl : Slot) (τi : IntType) (n : Int) (fdef : FunDef)
    (hty : sl.ty = .int τi)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a sl.did = some sl.aid)
    (hdty : lookupDeclType fdef sl.did = some (.int τi)) :
    ⊢ ROEval (GF := GF) E a (.load (.int τi) (.localAddr sl.did)) (.ofInt τi n)
        (Var sl (.specified (.int τi n))) := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty hslot hdty ⊢
  subst hty
  have hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a (.localAddr did)
      (.ofPtr (C11.initialDeclaredPtr aid (.int τi))) Q := fun Q =>
    roEval_localAddr a did fdef aid (.int τi) Q hfn hslot hdty
  unfold Var
  cases ro
  · simp only [VarPts, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hl, Hvp⟩
    iapply wpΔ_wand $$ [Hvp] [Hl]
    · iapply roEval_load_writable_int a (Slot.place ⟨did, aid, .int τi, false⟩ G.prog.tagEnv)
        τi n (.localAddr did) hep $$ Hvp
    · iintro %v ⟨%hv, Hvp'⟩
      isplitr; · ipureintro; exact hv
      iframe Hl Hvp'
  · simp only [VarPts, Slot.place, ↓reduceIte]
    iintro ⟨Hl, Hvp⟩
    iapply wpΔ_wand $$ [Hvp] [Hl]
    · iapply roEval_load_int a (Slot.meta ⟨did, aid, .int τi, true⟩ G.prog.tagEnv) (.declared (.int τi))
        (C11.initialDeclaredPtr aid (.int τi)) τi 1 n (.localAddr did) hep $$ Hvp
    · iintro %v ⟨%hv, Hvp'⟩
      isplitr; · ipureintro; exact hv
      iframe Hl Hvp'

theorem roEval_load_var_ptr (a : Activation) (sl : Slot) (qual : Qualifiers) (pt : CType)
    (tgt : PtrVal) (fdef : FunDef)
    (hty : sl.ty = .ptr qual pt)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a sl.did = some sl.aid)
    (hdty : lookupDeclType fdef sl.did = some (.ptr qual pt)) :
    ⊢ ROEval (GF := GF) E a (.load (.ptr qual pt) (.localAddr sl.did)) (.ofPtr tgt)
        (Var sl (.specified (.ptr tgt))) := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty hslot hdty ⊢
  subst hty
  have hep : ∀ Q : IProp GF, ⊢ ROEval (GF := GF) E a (.localAddr did)
      (.ofPtr (C11.initialDeclaredPtr aid (.ptr qual pt))) Q := fun Q =>
    roEval_localAddr a did fdef aid (.ptr qual pt) Q hfn hslot hdty
  unfold Var
  cases ro
  · simp only [VarPts, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hl, Hvp⟩
    iapply wpΔ_wand $$ [Hvp] [Hl]
    · iapply roEval_load_writable_ptr a (Slot.place ⟨did, aid, .ptr qual pt, false⟩ G.prog.tagEnv)
        qual pt tgt (.localAddr did) hep $$ Hvp
    · iintro %v ⟨%hv, Hvp'⟩
      isplitr; · ipureintro; exact hv
      iframe Hl Hvp'
  · simp only [VarPts, Slot.place, ↓reduceIte]
    iintro ⟨Hl, Hvp⟩
    iapply wpΔ_wand $$ [Hvp] [Hl]
    · iapply roEval_load_ptr a (Slot.meta ⟨did, aid, .ptr qual pt, true⟩ G.prog.tagEnv) (.declared (.ptr qual pt))
        (C11.initialDeclaredPtr aid (.ptr qual pt)) tgt qual pt 1 (.localAddr did) hep $$ Hvp
    · iintro %v ⟨%hv, Hvp'⟩
      isplitr; · ipureintro; exact hv
      iframe Hl Hvp'

/-- Integer conversion under `Bound.readOnly` (non-`bool` destination). -/
theorem wpΔ_convInt_ro (a : Activation) (dst src : IntType) (n : Int)
    (e1 : Term) (R : IProp GF) (hnb : dst.rank ≠ .bool) :
    R -∗
    ROEval (GF := GF) E a e1 (.ofInt src n) R -∗
    (R -∗ Φ (.ofInt dst (C11.convInt dst n))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.convInt dst e1) []) Φ := by
  iintro HR H1 HΦ
  iapply wpΔ_wand $$ [HR H1] [HΦ]
  · iapply roEval_convInt a dst src e1 n R hnb $$ H1 HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply HΦ $$ HR'

/-- Pointer comparison (`==` / `!=`) under `Bound.readOnly`. -/
theorem wpΔ_ptrCmp_ro (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int)
    (R1 R2 : IProp GF)
    (heval : C11.evalTermBinOp op tInt (.ofPtr p1) (.ofPtr p2) = .ok (.ofInt tInt res)) :
    R1 -∗ R2 -∗
    ROEval (GF := GF) E a e1 (.ofPtr p1) R1 -∗
    ROEval (GF := GF) E a e2 (.ofPtr p2) R2 -∗
    (R1 -∗ R2 -∗ Φ (.ofInt tInt res)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.binOp op tInt e1 e2) []) Φ := by
  iintro HR1 HR2 H1 H2 HΦ
  iapply wpΔ_binOp_ro a op tInt e1 e2 (.ofPtr p1) (.ofPtr p2) (.ofInt tInt res) R1 R2 heval
    $$ HR1 HR2 H1 H2 HΦ

/-- Compositional `ROEval` rule for pointer comparison. -/
theorem roEval_ptrCmp (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (R1 R2 : IProp GF)
    (heval : C11.evalTermBinOp op tInt (.ofPtr p1) (.ofPtr p2) = .ok (.ofInt tInt res)) :
    ROEval (GF := GF) E a e1 (.ofPtr p1) R1 -∗
    ROEval (GF := GF) E a e2 (.ofPtr p2) R2 -∗
    ROEval (GF := GF) E a (.binOp op tInt e1 e2) (.ofInt tInt res) iprop(R1 ∗ R2) :=
  roEval_binOp a op tInt e1 e2 (.ofPtr p1) (.ofPtr p2) (.ofInt tInt res) R1 R2 heval

/-- Read-only load of an `int` local variable from a fractional `PointsTo` share. -/
theorem roEval_load_local_pt_int (a : Activation) (sl : Slot) (τi : IntType) (q : Qp) (n : Int)
    (fdef : FunDef)
    (hty : sl.ty = .int τi)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a sl.did = some sl.aid)
    (hdty : lookupDeclType fdef sl.did = some (.int τi)) :
    ⊢ ROEval (GF := GF) E a (.load (.int τi) (.localAddr sl.did)) (.ofInt τi n)
        (PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
          (initialDeclaredPtr sl.aid sl.ty) sl.ty q (.specified (.int τi n))) := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty hslot hdty ⊢
  subst hty
  exact roEval_load_int a (Slot.meta ⟨did, aid, .int τi, ro⟩ G.prog.tagEnv) (.declared (.int τi))
    (initialDeclaredPtr aid (.int τi)) τi q n (.localAddr did)
    (fun Q => roEval_localAddr a did fdef aid (.int τi) Q hfn hslot hdty)

/-- Read-only load of a pointer local variable from a fractional `PointsTo` share. -/
theorem roEval_load_local_pt_ptr (a : Activation) (sl : Slot) (qual : Qualifiers) (pt : CType)
    (q : Qp) (tgt : PtrVal) (fdef : FunDef)
    (hty : sl.ty = .ptr qual pt)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a sl.did = some sl.aid)
    (hdty : lookupDeclType fdef sl.did = some (.ptr qual pt)) :
    ⊢ ROEval (GF := GF) E a (.load (.ptr qual pt) (.localAddr sl.did)) (.ofPtr tgt)
        (PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
          (initialDeclaredPtr sl.aid sl.ty) sl.ty q (.specified (.ptr tgt))) := by
  obtain ⟨did, aid, ty, ro⟩ := sl
  dsimp only at hty hslot hdty ⊢
  subst hty
  exact roEval_load_ptr a (Slot.meta ⟨did, aid, .ptr qual pt, ro⟩ G.prog.tagEnv) (.declared (.ptr qual pt))
    (initialDeclaredPtr aid (.ptr qual pt)) tgt qual pt q (.localAddr did)
    (fun Q => roEval_localAddr a did fdef aid (.ptr qual pt) Q hfn hslot hdty)

end ReadOnlyEval

end C11.IrisLogic
