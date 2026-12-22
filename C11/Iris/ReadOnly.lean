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

/-- Compositional `ROEval` rule for a load whose pointer sub-expression evaluates
    using `R_ep` and whose cell is read using `R_cell`. -/
theorem roEval_load_compose (a : Activation) (τ : CType) (ep : Term)
    (p : PtrVal) (w : Val) (R_ep R_cell : IProp GF)
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R_ep)
    (hload : ∀ (Ψ : Val → IProp GF),
      R_cell -∗ (R_cell -∗ Ψ w) -∗
      WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load τ)) (.ofPtr p) []) Ψ) :
    ⊢ ROEval (GF := GF) E a (.load τ ep) w iprop(R_ep ∗ R_cell) := by
  iintro ⟨Hrep, Hcell⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.load τ)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = w⌝ ∗ (R_ep ∗ R_cell)))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hrep] [Hcell]
  · iapply hep $$ Hrep
  · iintro %v ⟨%hv, Hrep'⟩
    subst hv
    iapply hload _ $$ Hcell
    iintro Hcell'
    isplitr; · ipureintro; rfl
    iframe Hrep' Hcell'

/-- Compositional `ROEval` rule for a load whose pointer sub-expression is pure (`emp`). -/
theorem roEval_load_compose_emp (a : Activation) (τ : CType) (ep : Term)
    (p : PtrVal) (w : Val) (R_cell : IProp GF)
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp)
    (hload : ∀ (Ψ : Val → IProp GF),
      R_cell -∗ (R_cell -∗ Ψ w) -∗
      WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load τ)) (.ofPtr p) []) Ψ) :
    ⊢ ROEval (GF := GF) E a (.load τ ep) w R_cell := by
  iintro Hcell
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.load τ)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = w⌝ ∗ R_cell))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [] [Hcell]
  · iapply hep; itrivial
  · iintro %v ⟨%hv, _⟩
    subst hv
    iapply hload _ $$ Hcell
    iintro Hcell'
    isplitr; · ipureintro; rfl
    iexact Hcell'

/-- `ROEval` rule for `binOp` with pure left operand (`emp`). -/
theorem roEval_binOp_emp_l (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R2 : IProp GF)
    (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ROEval (GF := GF) E a e1 v1 emp -∗
    ROEval (GF := GF) E a e2 v2 R2 -∗
    ROEval (GF := GF) E a (.binOp op τi e1 e2) v' R2 := by
  iintro H1 H2 HR2
  iapply wpΔ_binOp_ro a op τi e1 e2 v1 v2 v' emp R2 heval $$ [] HR2 H1 H2
  · itrivial
  · iintro _ HR2'
    isplitr; · ipureintro; rfl
    iexact HR2'

/-- `ROEval` rule for `binOp` with pure right operand (`emp`). -/
theorem roEval_binOp_emp_r (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 : IProp GF)
    (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ROEval (GF := GF) E a e1 v1 R1 -∗
    ROEval (GF := GF) E a e2 v2 emp -∗
    ROEval (GF := GF) E a (.binOp op τi e1 e2) v' R1 := by
  iintro H1 H2 HR1
  iapply wpΔ_binOp_ro a op τi e1 e2 v1 v2 v' R1 emp heval $$ HR1 [] H1 H2
  · itrivial
  · iintro HR1' _
    isplitr; · ipureintro; rfl
    iexact HR1'

/-- `ROEval` rule for `binOp` with both operands pure (`emp`). -/
theorem roEval_binOp_emp_both (a : Activation) (op : BinOp) (τi : IntType)
    (e1 e2 : Term) (v1 v2 v' : Val)
    (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ROEval (GF := GF) E a e1 v1 emp -∗
    ROEval (GF := GF) E a e2 v2 emp -∗
    ROEval (GF := GF) E a (.binOp op τi e1 e2) v' emp := by
  iintro H1 H2 _
  iapply wpΔ_binOp_ro a op τi e1 e2 v1 v2 v' emp emp heval $$ [] [] H1 H2
  · itrivial
  · itrivial
  · iintro _ _
    isplitr; · ipureintro; rfl
    itrivial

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

-- =========================================================================
-- Uniform Liveness Witness (`LiveStep`) & Address/Pointer `ROEval` Rules
-- =========================================================================

/-- Abstract deterministic read-only step witness proving allocation `aid` is live with `am`. -/
structure LiveStep (aid : AllocId) (am : AllocMeta) (W : IProp GF) : Prop where
  lookup : ∀ {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat},
    ⊢ stateInterp (GF := GF) σ ns obs nt -∗ W -∗
      ⌜C11.requireLive σ.mem aid = .ok am⌝

theorem liveStep_slice (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (hne : bs.length > 0) :
    LiveStep (GF := GF) (hlc := hlc) aid am (Slice aid off q am Eeff bs) where
  lookup := by
    intro σ ns obs nt
    iintro Hσ Hs
    icases ghost_lookup_slice hne $$ Hσ Hs with %⟨hinfo, hlive, _, _, _⟩
    ipureintro
    exact (by unfold C11.requireLive; rw [hlive, hinfo])

theorem liveStep_pt (aid : AllocId) (dom : C11.SubobjDomain) (idx : Nat)
    (am : AllocMeta) (Eeff : EffTypeState) (τ : CType) (q : Qp) (lv : LoadedVal) :
    LiveStep (GF := GF) (hlc := hlc) aid am (PointsTo am Eeff (.obj aid dom idx) τ q lv) where
  lookup := by
    intro σ ns obs nt
    unfold PointsTo
    iintro Hσ ⟨%aid', %off, %bs, %⟨hvta, _, _⟩, Hs⟩
    have ha_eq : aid' = aid := hvta.1.symm
    subst aid'
    have hne : bs.length > 0 := by
      obtain ⟨_, _, _, _, hsz, _⟩ := hvta
      omega
    icases ghost_lookup_slice hne $$ Hσ Hs with %⟨hinfo, hlive, _, _, _⟩
    ipureintro
    exact (by unfold C11.requireLive; rw [hlive, hinfo])

theorem liveStep_arraySlice (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n : Nat)
    (hpos : n > 0) (hne : (encode (arr start)).length > 0) :
    LiveStep (GF := GF) (hlc := hlc) aid am
      (ArraySliceFrom aid am Eeff baseOff stride q encode arr start n) where
  lookup := by
    intro σ ns obs nt
    cases n with
    | zero => omega
    | succ m =>
      dsimp only [ArraySliceFrom]
      iintro Hσ ⟨Hhd, _⟩
      icases ghost_lookup_slice hne $$ Hσ Hhd with %⟨hinfo, hlive, _, _, _⟩
      ipureintro
      exact (by unfold C11.requireLive; rw [hlive, hinfo])

/-- Lift a deterministic `.empty`-effect step into monitored `WPΔ` using any `LiveStep`. -/
theorem wpΔ_step_det_live {δ : Bound} {e e' : ExecExpr}
    {aid : AllocId} {am : AllocMeta} {W : IProp GF} {Ψ : Val → IProp GF}
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hnone : C11.execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → C11.requireLive σ.mem aid = .ok am →
      C11.stepsTagged e σ = [(.empty, e', σ)]) :
    W -∗ ▷ (W -∗ WPΔ (GF := GF) δ E e' Ψ) -∗ WPΔ (GF := GF) δ E e Ψ := by
  iintro HW Hcont
  iapply wpΔ_mon_intro hnone hnf
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases hlive.lookup $$ Hσ HW with %hreq
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hlist : C11.stepList (.monitor δ e []) σ₁ = [(watchMonitor δ e' [], σ₁)] := by
    simp only [C11.stepList]
    rw [stepsTagged_monitor_nv δ e σ₁ hnone hnf, hstep σ₁ hp hc hreq]
    simp [allowed_empty]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor δ e' [], σ₁, [], by change _ ∈ C11.stepList _ _; rw [hlist]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ C11.stepList _ _ at hs
      rw [hlist, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose; imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont HW]
        · rw [show WP (watchMonitor δ e' []) @ Stuckness.NotStuck; E {{ Ψ }} = WPΔ (GF := GF) δ E e' Ψ from rfl]
          iapply Hcont $$ HW
        · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

/-- Lift a deterministic `.empty`-effect step into monitored `WPΔ` using two `LiveStep`s. -/
theorem wpΔ_step_det_live2 {δ : Bound} {e e' : ExecExpr}
    {aid1 aid2 : AllocId} {am1 am2 : AllocMeta} {W1 W2 : IProp GF} {Ψ : Val → IProp GF}
    (hlive1 : LiveStep (GF := GF) (hlc := hlc) aid1 am1 W1)
    (hlive2 : LiveStep (GF := GF) (hlc := hlc) aid2 am2 W2)
    (hnone : C11.execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg →
      C11.requireLive σ.mem aid1 = .ok am1 →
      C11.requireLive σ.mem aid2 = .ok am2 →
      C11.stepsTagged e σ = [(.empty, e', σ)]) :
    W1 -∗ W2 -∗ ▷ (W1 -∗ W2 -∗ WPΔ (GF := GF) δ E e' Ψ) -∗ WPΔ (GF := GF) δ E e Ψ := by
  iintro HW1 HW2 Hcont
  iapply wpΔ_mon_intro hnone hnf
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases hlive1.lookup $$ Hσ HW1 with %hreq1
  icases hlive2.lookup $$ Hσ HW2 with %hreq2
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hlist : C11.stepList (.monitor δ e []) σ₁ = [(watchMonitor δ e' [], σ₁)] := by
    simp only [C11.stepList]
    rw [stepsTagged_monitor_nv δ e σ₁ hnone hnf, hstep σ₁ hp hc hreq1 hreq2]
    simp [allowed_empty]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor δ e' [], σ₁, [], by change _ ∈ C11.stepList _ _; rw [hlist]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ C11.stepList _ _ at hs
      rw [hlist, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose; imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont HW1 HW2]
        · rw [show WP (watchMonitor δ e' []) @ Stuckness.NotStuck; E {{ Ψ }} = WPΔ (GF := GF) δ E e' Ψ from rfl]
          iapply Hcont $$ HW1 HW2
        · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

theorem roEval_memberShift (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (R W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R) :
    ⊢ ROEval (GF := GF) E a (.memberShift ep tag fld) (.ofPtr p') iprop(R ∗ W) := by
  iintro ⟨HR, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.memberShift tag fld)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofPtr p'⌝ ∗ (R ∗ W)))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR] [HW]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hms' := hms σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hms', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR' HW'

theorem roEval_memberShift_emp (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp) :
    ⊢ ROEval (GF := GF) E a (.memberShift ep tag fld) (.ofPtr p') W := by
  iintro HW
  iapply wpΔ_wand $$ [HW] []
  · iapply roEval_memberShift a ep tag fld p p' aid am emp W hlive hms hep $$ [HW]
    isplitr; · itrivial
    iexact HW
  · iintro %v ⟨%hv, _, HW'⟩
    isplitr; · ipureintro; exact hv
    iexact HW'

theorem roEval_arrayDecay (a : Activation) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (R W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (had : ∀ m, C11.requireLive m aid = .ok am → C11.arrayDecay G.prog.tagEnv m p = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R) :
    ⊢ ROEval (GF := GF) E a (.arrayDecay ep) (.ofPtr p') iprop(R ∗ W) := by
  iintro ⟨HR, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a .arrayDecay) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofPtr p'⌝ ∗ (R ∗ W)))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR] [HW]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have had' := had σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, had', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR' HW'

theorem roEval_arrayDecay_emp (a : Activation) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (had : ∀ m, C11.requireLive m aid = .ok am → C11.arrayDecay G.prog.tagEnv m p = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp) :
    ⊢ ROEval (GF := GF) E a (.arrayDecay ep) (.ofPtr p') W := by
  iintro HW
  iapply wpΔ_wand $$ [HW] []
  · iapply roEval_arrayDecay a ep p p' aid am emp W hlive had hep $$ [HW]
    isplitr; · itrivial
    iexact HW
  · iintro %v ⟨%hv, _, HW'⟩
    isplitr; · ipureintro; exact hv
    iexact HW'

theorem roEval_arrayShift (a : Activation) (ep ei : Term)
    (p p' : PtrVal) (τi : IntType) (idx : Int)
    (aid : AllocId) (am : AllocMeta) (R1 R2 W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (has : ∀ m, C11.requireLive m aid = .ok am → C11.arrayShift G.prog.tagEnv m p idx = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R1)
    (hei : ⊢ ROEval (GF := GF) E a ei (.ofInt τi idx) R2) :
    ⊢ ROEval (GF := GF) E a (.arrayShift ep ei) (.ofPtr p') iprop((R1 ∗ R2) ∗ W) := by
  iintro ⟨⟨HR1, HR2⟩, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a .arrayShiftJoin) (ExecExpr.unseqInit (.expr a ep []) (.expr a ei []) [])
    (Φ := fun v => iprop(⌜v = .ofPtr p'⌝ ∗ ((R1 ∗ R2) ∗ W)))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ei [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a .arrayShiftJoin) (.val v))
      (fun v => iprop(⌜v = .ofPtr p'⌝ ∗ ((R1 ∗ R2) ∗ W)))))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1] [HR2] [HW]
  · iapply hep $$ HR1
  · iapply hei $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have has' := has σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr, Val.ofInt, hp, has', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR1' HR2' HW'

theorem roEval_convPtr_null (a : Activation) (targetElem : CType) (ep : Term) (R : IProp GF)
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr .null) R) :
    ⊢ ROEval (GF := GF) E a (.convPtr targetElem ep) (.ofPtr .null) R := by
  iintro HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.convPtr targetElem)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofPtr .null⌝ ∗ R))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR] []
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iexact HR'

theorem roEval_convPtr_live (a : Activation) (targetElem : CType) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (R W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hcv : ∀ m, C11.requireLive m aid = .ok am → C11.convPtr G.prog.tagEnv m targetElem p = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R) :
    ⊢ ROEval (GF := GF) E a (.convPtr targetElem ep) (.ofPtr p') iprop(R ∗ W) := by
  iintro ⟨HR, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.convPtr targetElem)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofPtr p'⌝ ∗ (R ∗ W)))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR] [HW]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hcv' := hcv σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcv', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR' HW'

theorem roEval_convPtr_live_emp (a : Activation) (targetElem : CType) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (am : AllocMeta) (W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hcv : ∀ m, C11.requireLive m aid = .ok am → C11.convPtr G.prog.tagEnv m targetElem p = .ok p')
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp) :
    ⊢ ROEval (GF := GF) E a (.convPtr targetElem ep) (.ofPtr p') W := by
  iintro HW
  iapply wpΔ_wand $$ [HW] []
  · iapply roEval_convPtr_live a targetElem ep p p' aid am emp W hlive hcv hep $$ [HW]
    isplitr; · itrivial
    iexact HW
  · iintro %v ⟨%hv, _, HW'⟩
    isplitr; · ipureintro; exact hv
    iexact HW'

theorem roEval_unOp_logNot_live (a : Activation) (τi : IntType) (ep : Term)
    (p : PtrVal) (aid : AllocId) (am : AllocMeta) (R W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (htruth : ∀ m, C11.requireLive m aid = .ok am → C11.valAsTruthy G.prog.tagEnv m (.ofPtr p) = .ok true)
    (hep : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R) :
    ⊢ ROEval (GF := GF) E a (.unOp .logNot τi ep) (.ofInt tInt 0) iprop(R ∗ W) := by
  iintro ⟨HR, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.unOp .logNot τi)) (.expr a ep [])
    (Φ := fun v => iprop(⌜v = .ofInt tInt 0⌝ ∗ (R ∗ W)))
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR] [HW]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have ht' := htruth σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.evalTermUnOp, hp, ht', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR' HW'

theorem roEval_ptrCmp_pure2 (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (R1 R2 : IProp GF)
    (hcmp : ∀ m, C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (h1 : ⊢ ROEval (GF := GF) E a e1 (.ofPtr p1) R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 (.ofPtr p2) R2) :
    ⊢ ROEval (GF := GF) E a (.ptrCmp op e1 e2) (.ofInt tInt res) (iprop(R1 ∗ R2)) := by
  iintro ⟨HR1, HR2⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
    (Φ := fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ (R1 ∗ R2)))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wpΔ_unseq_ro (GF := GF) (E := E) a e1 e2 (.ofPtr p1) (.ofPtr p2) R1 R2
    (Φ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.ptrCmpJoin op)) v [])
      (fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ (R1 ∗ R2)))))
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [] HR1 HR2
  · iapply h1
  · iapply h2
  · iintro HR1' HR2'
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
      have hc' := hcmp σ.mem
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    isplitl [HR1']; · iexact HR1'
    · iexact HR2'

theorem wpΔ_term_globalAddr {δ : Bound} (a : Activation) (name : String) (ty : CType) (ks : List Frame)
    {g : C11.GlobalDef} (hg : C11.lookupGlobal G.prog name = some g) :
    ▷ WPΔ (GF := GF) δ E
        (C11.finish (.ofPtr (C11.initialDeclaredPtr (.global name) ty)) ks) Φ ⊢
      WPΔ (GF := GF) δ E (.expr a (.globalAddr name ty) ks) Φ := by
  iintro Hcont
  iapply wpΔ_step_det_pure (e' := C11.finish (.ofPtr (C11.initialDeclaredPtr (.global name) ty)) ks)
    rfl (by intro r h; cases h) (fun σ hp _ => by
      have hg' : C11.lookupGlobal σ.prog name = some g := hp.symm ▸ hg
      simp [C11.stepsTagged, hg', Val.ofPtr])
  iexact Hcont

theorem roEval_ptrCmp_pure (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (R : IProp GF)
    (hcmp : ∀ m, C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (hunseq : ⊢ ROEval (GF := GF) E a e1 (.ofPtr p1) R)
    (h2 : ⊢ ROEval (GF := GF) E a e2 (.ofPtr p2) emp) :
    ⊢ ROEval (GF := GF) E a (.ptrCmp op e1 e2) (.ofInt tInt res) R := by
  iintro HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
    (Φ := fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ R))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wpΔ_unseq_ro (GF := GF) (E := E) a e1 e2 (.ofPtr p1) (.ofPtr p2) R emp
    (Φ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.ptrCmpJoin op)) v [])
      (fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ R))))
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [] HR []
  · iapply hunseq
  · iapply h2
  · itrivial
  · iintro HR' _
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
      have hc' := hcmp σ.mem
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iexact HR'

theorem roEval_ptrCmp_live1 (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (aid : AllocId) (am : AllocMeta) (R1 R2 W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hcmp : ∀ m, C11.requireLive m aid = .ok am → C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (h1 : ⊢ ROEval (GF := GF) E a e1 (.ofPtr p1) R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 (.ofPtr p2) R2) :
    ⊢ ROEval (GF := GF) E a (.ptrCmp op e1 e2) (.ofInt tInt res) iprop((R1 ∗ R2) ∗ W) := by
  iintro ⟨⟨HR1, HR2⟩, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
    (Φ := fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ ((R1 ∗ R2) ∗ W)))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wpΔ_unseq_ro (GF := GF) (E := E) a e1 e2 (.ofPtr p1) (.ofPtr p2) R1 R2
    (Φ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.ptrCmpJoin op)) v [])
      (fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ ((R1 ∗ R2) ∗ W)))))
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [] HR1 HR2
  · iapply h1
  · iapply h2
  · iintro HR1' HR2'
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hc' := hcmp σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR1' HR2' HW'

theorem roEval_ptrDiff_live1 (a : Activation) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (aid : AllocId) (am : AllocMeta) (R1 R2 W : IProp GF)
    (hlive : LiveStep (GF := GF) (hlc := hlc) aid am W)
    (hdiff : ∀ m, C11.requireLive m aid = .ok am → C11.ptrDiff G.prog.tagEnv m p1 p2 = .ok res)
    (h1 : ⊢ ROEval (GF := GF) E a e1 (.ofPtr p1) R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 (.ofPtr p2) R2) :
    ⊢ ROEval (GF := GF) E a (.ptrDiff e1 e2) (.ofInt tPtrdiff res) iprop((R1 ∗ R2) ∗ W) := by
  iintro ⟨⟨HR1, HR2⟩, HW⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a .ptrDiffJoin) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
    (Φ := fun v => iprop(⌜v = .ofInt tPtrdiff res⌝ ∗ ((R1 ∗ R2) ∗ W)))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wpΔ_unseq_ro (GF := GF) (E := E) a e1 e2 (.ofPtr p1) (.ofPtr p2) R1 R2
    (Φ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a .ptrDiffJoin) v [])
      (fun v => iprop(⌜v = .ofInt tPtrdiff res⌝ ∗ ((R1 ∗ R2) ∗ W)))))
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [] HR1 HR2
  · iapply h1
  · iapply h2
  · iintro HR1' HR2'
    iapply wpΔ_step_det_live hlive rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hd' := hdiff σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hd', finish]
      rfl) $$ HW
    iintro !> HW'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR1' HR2' HW'

theorem roEval_ptrCmp_live2 (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int) (aid1 aid2 : AllocId) (am1 am2 : AllocMeta)
    (R1 R2 W1 W2 : IProp GF)
    (hlive1 : LiveStep (GF := GF) (hlc := hlc) aid1 am1 W1)
    (hlive2 : LiveStep (GF := GF) (hlc := hlc) aid2 am2 W2)
    (hcmp : ∀ m, C11.requireLive m aid1 = .ok am1 → C11.requireLive m aid2 = .ok am2 →
      C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (h1 : ⊢ ROEval (GF := GF) E a e1 (.ofPtr p1) R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 (.ofPtr p2) R2) :
    ⊢ ROEval (GF := GF) E a (.ptrCmp op e1 e2) (.ofInt tInt res) iprop((R1 ∗ R2) ∗ (W1 ∗ W2)) := by
  iintro ⟨⟨HR1, HR2⟩, ⟨HW1, HW2⟩⟩
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
    (Φ := fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ ((R1 ∗ R2) ∗ (W1 ∗ W2))))
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wpΔ_unseq_ro (GF := GF) (E := E) a e1 e2 (.ofPtr p1) (.ofPtr p2) R1 R2
    (Φ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.ptrCmpJoin op)) v [])
      (fun v => iprop(⌜v = .ofInt tInt res⌝ ∗ ((R1 ∗ R2) ∗ (W1 ∗ W2))))))
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [] HR1 HR2
  · iapply h1
  · iapply h2
  · iintro HR1' HR2'
    iapply wpΔ_step_det_live2 hlive1 hlive2 rfl (by intro r h; cases h) (fun σ hp _ hreq1 hreq2 => by
      have hc' := hcmp σ.mem hreq1 hreq2
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hc', finish]
      rfl) $$ HW1 HW2
    iintro !> HW1' HW2'
    iapply wpΔ_val
    isplitr; · ipureintro; rfl
    iframe HR1' HR2' HW1' HW2'

theorem roEval_convInt_eq (a : Activation) (dst src : IntType) (e1 : Term) (n n' : Int)
    (R : IProp GF) (hnb : dst.rank ≠ .bool) (hconv : C11.convInt dst n = n') :
    ROEval (GF := GF) E a e1 (.ofInt src n) R ⊢
      ROEval (GF := GF) E a (.convInt dst e1) (.ofInt dst n') R := by
  rw [← hconv]
  exact roEval_convInt a dst src e1 n R hnb

end ReadOnlyEval

section EvalTermArith

open C11 (IntType BinOp UnOp Val TagEnv MemState tInt inRange promoteInt wrapUnsigned intWidthBits
  evalTermBinOp evalTermUnOp evalBinOp evalUnOp valAsInt?)

theorem evalTermBinOp_add_signed (τi : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a + b) = true) :
    evalTermBinOp .add τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a + b)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hr]

theorem evalTermBinOp_sub_signed (τi : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a - b) = true) :
    evalTermBinOp .sub τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a - b)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hr]

theorem evalTermBinOp_mul_signed (τi : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a * b) = true) :
    evalTermBinOp .mul τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a * b)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hr]

theorem evalTermBinOp_add_unsigned (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .add τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (wrapUnsigned (intWidthBits τi) (a + b))) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb]

theorem evalTermBinOp_sub_unsigned (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .sub τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (wrapUnsigned (intWidthBits τi) (a - b))) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb]

theorem evalTermBinOp_mul_unsigned (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .mul τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (wrapUnsigned (intWidthBits τi) (a * b))) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb]

theorem evalTermBinOp_eq_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .eq τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a = b then 1 else 0)) := by
  by_cases h : a = b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_ne_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .ne τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a ≠ b then 1 else 0)) := by
  by_cases h : a ≠ b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_lt_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .lt τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a < b then 1 else 0)) := by
  by_cases h : a < b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_le_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .le τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a ≤ b then 1 else 0)) := by
  by_cases h : a ≤ b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_gt_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .gt τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a > b then 1 else 0)) := by
  by_cases h : a > b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermBinOp_ge_int (τi : IntType) (a b : Int)
    (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .ge τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt tInt (if a ≥ b then 1 else 0)) := by
  by_cases h : a ≥ b <;> simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, ha, hb, h]

theorem evalTermUnOp_neg_signed (te : TagEnv) (m : MemState) (τi : IntType) (n : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (hn : inRange τi n = true) (hr : inRange τi (-n) = true) :
    evalTermUnOp te m .neg τi (.ofInt τi n) = .ok (.ofInt τi (-n)) := by
  simp [evalTermUnOp, evalUnOp, valAsInt?, Val.ofInt, hs, hp, hn, hr]

theorem evalTermUnOp_plus_signed (te : TagEnv) (m : MemState) (τi : IntType) (n : Int)
    (hp : promoteInt τi = τi) (hn : inRange τi n = true) :
    evalTermUnOp te m .plus τi (.ofInt τi n) = .ok (.ofInt τi n) := by
  have hconv : C11.convInt τi n = n := by
    have hwu (bits : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < (2 : Int) ^ bits) :
        C11.wrapUnsigned bits x = x := by
      unfold C11.wrapUnsigned
      have hm : x % (2 : Int) ^ bits = x := Int.emod_eq_of_lt h0 h1
      dsimp only
      rw [hm]
      by_cases hlt : x < 0
      · omega
      · simp only [hlt, ↓reduceIte]
    have hws (bits : Nat) (x : Int) (hpos : 0 < bits)
        (h0 : -((2 : Int) ^ (bits - 1)) ≤ x) (h1 : x < (2 : Int) ^ (bits - 1)) :
        C11.wrapSigned bits x = x := by
      unfold C11.wrapSigned C11.wrapUnsigned
      have hpow : (2 : Int) ^ bits = 2 * (2 : Int) ^ (bits - 1) := by
        cases bits with
        | zero => omega
        | succ k => simp [Int.pow_succ]; omega
      have hhalf_pos : (0 : Int) < (2 : Int) ^ (bits - 1) := Int.pow_pos (by decide)
      dsimp only
      by_cases hx : x < 0
      · have hm : x % (2 : Int) ^ bits = x + (2 : Int) ^ bits := by
          have := Int.emod_eq_of_lt (by omega : 0 ≤ x + (2 : Int) ^ bits) (by omega : x + (2 : Int) ^ bits < (2 : Int) ^ bits)
          rw [Int.add_emod_right] at this
          exact this
        rw [hm]
        have hnn : ¬ (x + (2 : Int) ^ bits < 0) := by omega
        have hge : x + (2 : Int) ^ bits ≥ (2 : Int) ^ (bits - 1) := by omega
        simp only [hnn, hge, ↓reduceIte]
        omega
      · have hm : x % (2 : Int) ^ bits = x := Int.emod_eq_of_lt (by omega) (by omega)
        rw [hm]
        have hlt : ¬ (x ≥ (2 : Int) ^ (bits - 1)) := by omega
        simp only [hx, hlt, ↓reduceIte]
    obtain ⟨s, r, pc⟩ := τi
    cases s <;> cases r <;>
      first
      | (simp [C11.promoteInt, C11.rankOrder, C11.tInt] at hp; done)
      | (simp only [C11.inRange, C11.intMin, C11.intMax, C11.intWidthBits,
           Bool.and_eq_true] at hn;
         have h0 := of_decide_eq_true hn.1
         have h1 := of_decide_eq_true hn.2
         simp only [C11.convInt, C11.intWidthBits];
         first
         | exact hws 32 n (by decide) h0 (by omega)
         | exact hws 64 n (by decide) h0 (by omega)
         | exact hwu 32 n h0 (by omega)
         | exact hwu 64 n h0 (by omega))
  simp [evalTermUnOp, evalUnOp, valAsInt?, Val.ofInt, hp, hn, hconv]

theorem evalTermUnOp_logNot_null (te : TagEnv) (m : MemState) (τi : IntType) :
    evalTermUnOp te m .logNot τi (.ofPtr .null) = .ok (.ofInt tInt 1) := by
  simp [evalTermUnOp, valAsTruthy, Val.ofPtr]

theorem wrapUnsigned_eq_of_inRange (τi : IntType) (n : Int)
    (hs : τi.signedness = .unsigned) (hn : inRange τi n = true) :
    wrapUnsigned (intWidthBits τi) n = n := by
  have hwu (bits : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < (2 : Int) ^ bits) :
      wrapUnsigned bits x = x := by
    unfold wrapUnsigned
    have hm : x % (2 : Int) ^ bits = x := Int.emod_eq_of_lt h0 h1
    dsimp only
    rw [hm]
    have hnn : ¬ (x < 0) := by omega
    simp only [hnn, ↓reduceIte]
  simp only [inRange, intMin, intMax, hs, Bool.and_eq_true] at hn
  have h0 : 0 ≤ n := of_decide_eq_true hn.1
  have h1 : n ≤ (2 : Int) ^ intWidthBits τi - 1 := of_decide_eq_true hn.2
  exact hwu (intWidthBits τi) n h0 (by omega)

theorem convInt_eq_of_inRange (τi : IntType) (n : Int)
    (hnb : τi.rank ≠ .bool) (hn : inRange τi n = true) :
    C11.convInt τi n = n := by
  have hwu (bits : Nat) (x : Int) (h0 : 0 ≤ x) (h1 : x < (2 : Int) ^ bits) :
      wrapUnsigned bits x = x := by
    unfold wrapUnsigned
    have hm : x % (2 : Int) ^ bits = x := Int.emod_eq_of_lt h0 h1
    dsimp only
    rw [hm]
    have hnn : ¬ (x < 0) := by omega
    simp only [hnn, ↓reduceIte]
  have hws (bits : Nat) (x : Int) (hpos : 0 < bits)
      (h0 : -((2 : Int) ^ (bits - 1)) ≤ x) (h1 : x < (2 : Int) ^ (bits - 1)) :
      C11.wrapSigned bits x = x := by
    unfold C11.wrapSigned wrapUnsigned
    have hpow : (2 : Int) ^ bits = 2 * (2 : Int) ^ (bits - 1) := by
      cases bits with
      | zero => omega
      | succ k => simp [Int.pow_succ]; omega
    have hhalf_pos : (0 : Int) < (2 : Int) ^ (bits - 1) := Int.pow_pos (by decide)
    dsimp only
    by_cases hx : x < 0
    · have hm : x % (2 : Int) ^ bits = x + (2 : Int) ^ bits := by
        have := Int.emod_eq_of_lt (by omega : 0 ≤ x + (2 : Int) ^ bits) (by omega : x + (2 : Int) ^ bits < (2 : Int) ^ bits)
        rw [Int.add_emod_right] at this
        exact this
      rw [hm]
      have hnn : ¬ (x + (2 : Int) ^ bits < 0) := by omega
      have hge : x + (2 : Int) ^ bits ≥ (2 : Int) ^ (bits - 1) := by omega
      simp only [hnn, hge, ↓reduceIte]
      omega
    · have hm : x % (2 : Int) ^ bits = x := Int.emod_eq_of_lt (by omega) (by omega)
      rw [hm]
      have hlt : ¬ (x ≥ (2 : Int) ^ (bits - 1)) := by omega
      simp only [hx, hlt, ↓reduceIte]
  obtain ⟨s, r, pc⟩ := τi
  cases r with
  | bool => exact False.elim (hnb rfl)
  | _ =>
    cases s with
    | unsigned =>
      simp only [C11.convInt]
      exact wrapUnsigned_eq_of_inRange ⟨.unsigned, _, pc⟩ n rfl hn
    | signed =>
      simp only [inRange, C11.intMin, C11.intMax, Bool.and_eq_true] at hn
      have h0 := of_decide_eq_true hn.1
      have h1 := of_decide_eq_true hn.2
      simp only [C11.convInt]
      exact hws _ n (by simp [intWidthBits]) h0 (by omega)

theorem evalTermBinOp_add_unsigned_inRange (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a + b) = true) :
    evalTermBinOp .add τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a + b)) := by
  rw [evalTermBinOp_add_unsigned τi a b hs hp ha hb, wrapUnsigned_eq_of_inRange τi (a + b) hs hr]

theorem evalTermBinOp_sub_unsigned_inRange (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a - b) = true) :
    evalTermBinOp .sub τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a - b)) := by
  rw [evalTermBinOp_sub_unsigned τi a b hs hp ha hb, wrapUnsigned_eq_of_inRange τi (a - b) hs hr]

theorem evalTermBinOp_mul_unsigned_inRange (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hr : inRange τi (a * b) = true) :
    evalTermBinOp .mul τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a * b)) := by
  rw [evalTermBinOp_mul_unsigned τi a b hs hp ha hb, wrapUnsigned_eq_of_inRange τi (a * b) hs hr]

theorem evalTermBinOp_rem_unsigned (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hpos : 0 < b) :
    evalTermBinOp .rem τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a % b)) := by
  have ha0 : 0 ≤ a := by
    simp only [inRange, C11.intMin, hs, Bool.and_eq_true] at ha
    exact of_decide_eq_true ha.1
  have hbn : (b == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have htmod : Int.tmod a b = a % b := Int.tmod_eq_emod_of_nonneg ha0
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hbn, htmod]

theorem evalTermBinOp_rem_signed (τi : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hbn : b ≠ 0) (hno : ¬ (a = C11.intMin τi ∧ b = -1)) :
    evalTermBinOp .rem τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (Int.tmod a b)) := by
  have hbeq : (b == 0) = false := beq_false_of_ne hbn
  have hno' : (a == C11.intMin τi && b == -1) = false := by
    by_cases h1 : a = C11.intMin τi
    · have h2 : b ≠ -1 := fun h => hno ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hbeq, hno']

theorem evalTermBinOp_div_unsigned (τi : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hpos : 0 < b) :
    evalTermBinOp .div τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (a / b)) := by
  have ha0 : 0 ≤ a := by
    simp only [inRange, C11.intMin, hs, Bool.and_eq_true] at ha
    exact of_decide_eq_true ha.1
  have hbn : (b == 0) = false := by
    rw [beq_eq_false_iff_ne]; omega
  have htdiv : Int.tdiv a b = a / b := by
    exact Int.tdiv_eq_ediv_of_nonneg ha0
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hbn, htdiv]

theorem evalTermBinOp_div_signed (τi : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τi b = true)
    (hbn : b ≠ 0) (hno : ¬ (a = C11.intMin τi ∧ b = -1)) :
    evalTermBinOp .div τi (.ofInt τi a) (.ofInt τi b) = .ok (.ofInt τi (Int.tdiv a b)) := by
  have hbeq : (b == 0) = false := beq_false_of_ne hbn
  have hno' : (a == C11.intMin τi && b == -1) = false := by
    by_cases h1 : a = C11.intMin τi
    · have h2 : b ≠ -1 := fun h => hno ⟨h1, h⟩
      simp [h1, h2]
    · simp [h1]
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, hbeq, hno']

-- =========================================================================
-- General Unary, Boolean Conversion, Global, Shift & Bitwise Lemmas
-- =========================================================================

theorem evalTermUnOp_neg_signed_all (te : TagEnv) (τi : IntType) (n : Int)
    (hs : (C11.promoteInt τi).signedness = .signed)
    (hin : inRange τi n = true)
    (hres : inRange (C11.promoteInt τi) (-n) = true) :
    ∀ m, C11.evalTermUnOp te m .neg τi (.ofInt τi n) = .ok (.ofInt (C11.promoteInt τi) (-n)) := by
  intro m
  simp [C11.evalTermUnOp, C11.evalUnOp, C11.valAsInt?, Val.ofInt, hs, hin, hres]

theorem evalTermUnOp_neg_unsigned_all (te : TagEnv) (τi : IntType) (n : Int)
    (hs : (C11.promoteInt τi).signedness = .unsigned)
    (hin : inRange τi n = true) :
    ∀ m, C11.evalTermUnOp te m .neg τi (.ofInt τi n) =
      .ok (.ofInt (C11.promoteInt τi) (C11.wrapUnsigned (C11.intWidthBits (C11.promoteInt τi)) (-n))) := by
  intro m
  simp [C11.evalTermUnOp, C11.evalUnOp, C11.valAsInt?, Val.ofInt, hs, hin]

theorem evalTermUnOp_plus_all (te : TagEnv) (τi : IntType) (n : Int)
    (hin : inRange τi n = true) :
    ∀ m, C11.evalTermUnOp te m .plus τi (.ofInt τi n) =
      .ok (.ofInt (C11.promoteInt τi) (C11.convInt (C11.promoteInt τi) n)) := by
  intro m
  simp [C11.evalTermUnOp, C11.evalUnOp, C11.valAsInt?, Val.ofInt, hin]

theorem evalTermUnOp_bitNot_all (te : TagEnv) (τi : IntType) (n : Int)
    (hin : inRange τi n = true) :
    ∀ m, C11.evalTermUnOp te m .bitNot τi (.ofInt τi n) =
      .ok (.ofInt (C11.promoteInt τi)
        (C11.convInt (C11.promoteInt τi)
          ((BitVec.ofNat (C11.intWidthBits (C11.promoteInt τi))
            (C11.wrapUnsigned (C11.intWidthBits (C11.promoteInt τi)) n).toNat).not.toNat))) := by
  intro m
  simp [C11.evalTermUnOp, C11.evalUnOp, C11.valAsInt?, Val.ofInt, hin]

theorem evalTermUnOp_logNot_int_all (te : TagEnv) (τi τ1 : IntType) (n : Int) :
    ∀ m, C11.evalTermUnOp te m .logNot τi (.ofInt τ1 n) =
      .ok (.ofInt C11.tInt (if n == 0 then 1 else 0)) := by
  intro m
  by_cases hn : n = 0
  · subst hn; simp [C11.evalTermUnOp, C11.valAsTruthy, Val.ofInt]
  · have hne : (n != 0) = true := by simp [hn]
    have hbeq : (n == 0) = false := by simp [hn]
    simp [C11.evalTermUnOp, C11.valAsTruthy, Val.ofInt, hne, hbeq]

theorem roEval_convInt_bool_int {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {E : CoPset} (a : Activation) (dst src : IntType) (e1 : Term) (n : Int) (R : IProp GF)
    (hb : dst.rank = .bool) :
    ROEval (GF := GF) E a e1 (.ofInt src n) R ⊢
      ROEval (GF := GF) E a (.convInt dst e1) (.ofInt dst (if n == 0 then 0 else 1)) R := by
  iintro H1 HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hbnd := wpΔ_bind_frame (GF := GF) (E := E) (δ := Bound.readOnly)
    (.expr a (.convInt dst)) (.expr a e1 [])
    (Φ := fun v => iprop(⌜v = .ofInt dst (if n == 0 then 0 else 1)⌝ ∗ R))
  dsimp only [plug, List.nil_append] at hbnd
  iapply hbnd
  iapply wpΔ_wand $$ [H1 HR] []
  · iapply H1 $$ HR
  · iintro %x ⟨%hx, HR'⟩
    subst hx
    by_cases hn : n = 0
    · subst hn
      iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsTruthy, Val.ofInt, hb, finish]; rfl)
      iintro !>
      iapply wpΔ_val
      isplitr; · ipureintro; rfl
      · iexact HR'
    · have hne : (n != 0) = true := by simp [hn]
      have hbeq : (n == 0) = false := by simp [hn]
      iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
        simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsTruthy, Val.ofInt, hb, hne, finish]; rfl)
      iintro !>
      iapply wpΔ_val
      isplitr; · ipureintro; simp [hbeq]; rfl
      · iexact HR'

theorem roEval_globalAddr {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {E : CoPset} (a : Activation) (name : String) (ty : CType) (R : IProp GF)
    (g : C11.GlobalDef) (hg : C11.lookupGlobal G.prog name = some g) :
    ⊢ ROEval (GF := GF) E a (.globalAddr name ty) (.ofPtr (C11.initialDeclaredPtr (.global name) ty)) R := by
  iintro HR
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [C11.stepsTagged, hp, hg, finish]; rfl)
  iintro !>
  iapply wpΔ_val
  isplitr; · ipureintro; rfl
  · iexact HR

theorem evalTermBinOp_shl_unsigned (τi τ2 : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τ2 b = true)
    (hlo : 0 ≤ b) (hhi : b < (C11.intWidthBits τi : Int)) :
    evalTermBinOp .shl τi (.ofInt τi a) (.ofInt τ2 b) =
      .ok (.ofInt τi (C11.wrapUnsigned (C11.intWidthBits τi) (a * (2 : Int) ^ b.toNat))) := by
  have h1 : (b < 0 || b ≥ (C11.intWidthBits τi : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1]

theorem evalTermBinOp_shl_signed (τi τ2 : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τ2 b = true)
    (ha0 : 0 ≤ a) (hlo : 0 ≤ b) (hhi : b < (C11.intWidthBits τi : Int))
    (hr : a * (2 : Int) ^ b.toNat ≤ C11.intMax τi) :
    evalTermBinOp .shl τi (.ofInt τi a) (.ofInt τ2 b) =
      .ok (.ofInt τi (a * (2 : Int) ^ b.toNat)) := by
  have h1 : (b < 0 || b ≥ (C11.intWidthBits τi : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have ha' : ¬ (a < 0) := by omega
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1, ha', hr]

theorem evalTermBinOp_shr_unsigned (τi τ2 : IntType) (a b : Int)
    (hs : τi.signedness = .unsigned) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τ2 b = true)
    (hlo : 0 ≤ b) (hhi : b < (C11.intWidthBits τi : Int)) :
    evalTermBinOp .shr τi (.ofInt τi a) (.ofInt τ2 b) =
      .ok (.ofInt τi (((C11.wrapUnsigned (C11.intWidthBits τi) a).toNat >>> b.toNat : Nat) : Int)) := by
  have h1 : (b < 0 || b ≥ (C11.intWidthBits τi : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1]

theorem evalTermBinOp_shr_signed (τi τ2 : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τ2 b = true)
    (hlo : 0 ≤ b) (hhi : b < (C11.intWidthBits τi : Int)) :
    evalTermBinOp .shr τi (.ofInt τi a) (.ofInt τ2 b) =
      .ok (.ofInt τi (if a < 0 then Int.fdiv a ((2 : Int) ^ b.toNat) else Int.tdiv a ((2 : Int) ^ b.toNat))) := by
  have h1 : (b < 0 || b ≥ (C11.intWidthBits τi : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  by_cases hneg : a < 0
  · simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1, hneg]
  · simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1, hneg]

theorem evalTermBinOp_shr_signed_nonneg (τi τ2 : IntType) (a b : Int)
    (hs : τi.signedness = .signed) (hp : promoteInt τi = τi)
    (ha : inRange τi a = true) (hb : inRange τ2 b = true)
    (han : 0 ≤ a) (hlo : 0 ≤ b) (hhi : b < (C11.intWidthBits τi : Int)) :
    evalTermBinOp .shr τi (.ofInt τi a) (.ofInt τ2 b) =
      .ok (.ofInt τi (Int.tdiv a ((2 : Int) ^ b.toNat))) := by
  have h1 : (b < 0 || b ≥ (C11.intWidthBits τi : Int)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  have hna : ¬ (a < 0) := by omega
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hs, hp, ha, hb, h1, hna]

theorem evalTermBinOp_bitAnd_ok (τi : IntType) (a b : Int)
    (hp : promoteInt τi = τi) (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .bitAnd τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (C11.convInt τi
        ((BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) a).toNat) &&&
         (BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) b).toNat)).toNat)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hp, ha, hb]

theorem evalTermBinOp_bitOr_ok (τi : IntType) (a b : Int)
    (hp : promoteInt τi = τi) (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .bitOr τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (C11.convInt τi
        ((BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) a).toNat) |||
         (BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) b).toNat)).toNat)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hp, ha, hb]

theorem evalTermBinOp_bitXor_ok (τi : IntType) (a b : Int)
    (hp : promoteInt τi = τi) (ha : inRange τi a = true) (hb : inRange τi b = true) :
    evalTermBinOp .bitXor τi (.ofInt τi a) (.ofInt τi b) =
      .ok (.ofInt τi (C11.convInt τi
        ((BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) a).toNat) ^^^
         (BitVec.ofNat (C11.intWidthBits τi) (C11.wrapUnsigned (C11.intWidthBits τi) b).toNat)).toNat)) := by
  simp [evalTermBinOp, evalBinOp, valAsInt?, Val.ofInt, hp, ha, hb]

end EvalTermArith

end C11.IrisLogic
