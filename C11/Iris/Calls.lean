module

public import C11.Iris.Rules
public import C11.Iris.ReadOnly
public import C11.Iris.SimpAttr

@[expose] public section

/-!
# Call Adapters for C11 + Iris

Provides continuation-safe call wrappers (`wp_call_direct_apply`, `wp_call_tuple_apply`,
`wp_call_with_ro_args`) bridging caller frames, `wp_bind_list`, `wp_wand`, and
`wp_resume_call` cleanly.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType FunId FunDef Activation Frame ExecExpr Val Term Bound
  finish lookupFunByName sigMatches flattenTupleN hasActiveCall)
open C11.IrisLogic (plugList)

section CallRules

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Apply a callee `WP` specification `Ψ` to a 0-argument direct call with arbitrary
    caller continuation `ks`, resuming the caller automatically afterward. -/
theorem wp_call_direct_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType)) (ks : List Frame) (Ψ : Val → IProp GF)
    (hlk : lookupFunByName G.prog name = some (fid, fdef))
    (hsig : sigMatches fdef sig? = true)
    (hnp : fdef.params = []) :
    WP (ExecExpr.bindParams fid [] [] fdef.entry [] fdef.constParams) @ s; E {{ Ψ }} -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.callFn sig? [])) (.ofPtr (.funPtr name)) ks) @ s; E {{ Φ }} := by
  iintro Hcallee Hcont
  iapply wp_call_direct a name fid fdef sig? ks hlk hsig hnp
  iintro !>
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) (.call a :: ks)
    (ExecExpr.bindParams fid [] [] fdef.entry [] fdef.constParams)
  have hpl : plugList (.call a :: ks)
      (ExecExpr.bindParams fid [] [] fdef.entry [] fdef.constParams) =
      ExecExpr.bindParams fid [] [] fdef.entry (.call a :: ks) fdef.constParams :=
    plugList_bindParams (.call a :: ks) fid [] [] fdef.entry fdef.constParams
  rw [hpl] at hb
  iapply hb
  iapply wp_wand $$ Hcallee
  iintro %v Hv
  rw [show finish v (Frame.call a :: ks) = ExecExpr.resume (Frame.call a) v ks from rfl]
  iapply wp_resume_call a v ks
  iintro !>
  iapply Hcont $$ Hv

/-- Apply a callee `WP` specification `Ψ` to an already-evaluated tuple call with arbitrary
    caller continuation `ks`, resuming the caller automatically afterward. -/
theorem wp_call_tuple_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType)) (argCount : Nat) (argsVal : Val) (argVals : List Val)
    (ks : List Frame) (Ψ : Val → IProp GF)
    (hflat : flattenTupleN argCount argsVal = some argVals)
    (hlk : lookupFunByName G.prog name = some (fid, fdef))
    (hsig : sigMatches fdef sig? = true)
    (hlen : argVals.length = fdef.params.length) :
    WP (ExecExpr.bindParams fid
        ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) @ s; E {{ Ψ }} -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.callTuple sig? argCount))
          (.tuple [.ofPtr (.funPtr name), argsVal]) ks) @ s; E {{ Φ }} := by
  iintro Hcallee Hcont
  iapply wp_call_tuple a name fid fdef sig? argCount argsVal argVals ks hflat hlk hsig hlen
  iintro !>
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) (.call a :: ks)
    (ExecExpr.bindParams fid ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
      [] fdef.entry [] fdef.constParams)
  have hpl : plugList (.call a :: ks)
      (ExecExpr.bindParams fid ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) =
      ExecExpr.bindParams fid ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry (.call a :: ks) fdef.constParams :=
    plugList_bindParams (.call a :: ks) fid _ [] fdef.entry fdef.constParams
  rw [hpl] at hb
  iapply hb
  iapply wp_wand $$ Hcallee
  iintro %v Hv
  rw [show finish v (Frame.call a :: ks) = ExecExpr.resume (Frame.call a) v ks from rfl]
  iapply wp_resume_call a v ks
  iintro !>
  iapply Hcont $$ Hv

/-- Direct 0-argument call applying a callee `WP` spec `Ψ` and resuming the caller afterward. -/
theorem wp_call0_ro_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (ks : List Frame) (Ψ : Val → IProp GF)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hnp : fdef.params = []) :
    WP (ExecExpr.bindParams fid [] [] fdef.entry [] fdef.constParams)
      @ Stuckness.NotStuck; E {{ Ψ }} -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro Hcallee Hcont
  iapply wp_term_call
  iintro !>
  iapply wp_term_val
  iintro !>
  rw [show finish (.ofPtr (.funPtr name)) (.expr a (.callFn none []) :: ks) =
    ExecExpr.resume (.expr a (.callFn none [])) (.ofPtr (.funPtr name)) ks from rfl]
  iapply wp_call_direct_apply a name fid fdef none ks Ψ hlk rfl hnp $$ Hcallee Hcont

/-- Direct 1-argument call with read-only argument evaluation, applying a callee `WP` spec `Ψ`
    and resuming the caller automatically afterward. -/
theorem wp_call1_ro_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 : Term) (v1 : Val) (R1 : IProp GF) (ks : List Frame) (Ψ : Val → IProp GF)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hlen : fdef.params.length = 1)
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1) :
    R1 -∗
    (R1 -∗ WP (ExecExpr.bindParams fid
        ((fdef.params.zip [v1]).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) @ Stuckness.NotStuck; E {{ Ψ }}) -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 Hcallee Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 1)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) []) (.expr a e1 []) [])
  dsimp only [ExecExpr.unseqInit, C11.mkUnseqArgs, List.length_cons, List.length_nil] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a e1 [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = v1⌝ ∗ R1))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1] [Hcallee Hcont]
  · iapply wpΔ_val_ro; ipureintro; rfl
  · iapply h1 $$ HR1
  · iintro %vf %va %hvf ⟨%hva, HR1'⟩
    rw [hvf, hva, show finish (.tuple [.ofPtr (.funPtr name), v1]) (kCall :: ks) =
      ExecExpr.resume (.expr a (.callTuple none 1)) (.tuple [.ofPtr (.funPtr name), v1]) ks from rfl]
    iapply wp_call_tuple_apply a name fid fdef none 1 v1 [v1] ks Ψ rfl hlk rfl (by simp [hlen])
      $$ [Hcallee HR1'] [Hcont]
    · iapply Hcallee $$ HR1'
    · iexact Hcont

/-- Direct 2-argument call with disjoint read-only argument evaluations, applying a callee `WP`
    spec `Ψ` and resuming the caller automatically afterward. -/
theorem wp_call2_ro_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 e2 : Term) (v1 v2 : Val) (R1 R2 : IProp GF) (ks : List Frame) (Ψ : Val → IProp GF)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hlen : fdef.params.length = 2)
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 R2) :
    R1 -∗ R2 -∗
    (R1 -∗ R2 -∗ WP (ExecExpr.bindParams fid
        ((fdef.params.zip [v1, v2]).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) @ Stuckness.NotStuck; E {{ Ψ }}) -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1, e2] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hcallee Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 2)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
      (.expr a (C11.mkUnseqArgs [e1, e2]) []) [])
  dsimp only [ExecExpr.unseqInit, List.length_cons, List.length_nil] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a (C11.mkUnseqArgs [e1, e2]) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = .tuple [v1, v2]⌝ ∗ R1 ∗ R2))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1 HR2] [Hcallee Hcont]
  · iapply wpΔ_val_ro; ipureintro; rfl
  · dsimp only [C11.mkUnseqArgs]
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hu2 := wp_unseq (GF := GF) (E := E)
      (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
      (e1 := .expr a e1 []) (e2 := .expr a e2 [])
      (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
      (Φ2 := fun v => iprop(⌜v = v2⌝ ∗ R2))
      (Ψ := fun v => iprop(⌜v = .tuple [v1, v2]⌝ ∗ R1 ∗ R2))
      boundIndep_readOnly (by simp [hasActiveCall])
    rw [bound_readOnly_union] at hu2
    dsimp only [ExecExpr.unseqInit] at hu2 ⊢
    iapply hu2 $$ [HR1] [HR2]
    · iapply h1 $$ HR1
    · iapply h2 $$ HR2
    · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
      isplitr; · ipureintro; rw [hx1, hx2]
      iframe HR1' HR2'
  · iintro %vf %va %hvf ⟨%hva, HR1', HR2'⟩
    rw [hvf, hva, show finish (.tuple [.ofPtr (.funPtr name), .tuple [v1, v2]]) (kCall :: ks) =
      ExecExpr.resume (.expr a (.callTuple none 2)) (.tuple [.ofPtr (.funPtr name), .tuple [v1, v2]]) ks from rfl]
    iapply wp_call_tuple_apply a name fid fdef none 2 (.tuple [v1, v2]) [v1, v2] ks Ψ rfl hlk rfl (by simp [hlen])
      $$ [Hcallee HR1' HR2'] [Hcont]
    · iapply Hcallee $$ HR1' HR2'
    · iexact Hcont

/-- Direct 3-argument call with disjoint read-only argument evaluations, applying a callee `WP`
    spec `Ψ` and resuming the caller automatically afterward. -/
theorem wp_call3_ro_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 e2 e3 : Term) (v1 v2 v3 : Val) (R1 R2 R3 : IProp GF) (ks : List Frame) (Ψ : Val → IProp GF)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hlen : fdef.params.length = 3)
    (h1 : ⊢ ROEval (GF := GF) E a e1 v1 R1)
    (h2 : ⊢ ROEval (GF := GF) E a e2 v2 R2)
    (h3 : ⊢ ROEval (GF := GF) E a e3 v3 R3) :
    R1 -∗ R2 -∗ R3 -∗
    (R1 -∗ R2 -∗ R3 -∗ WP (ExecExpr.bindParams fid
        ((fdef.params.zip [v1, v2, v3]).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) @ Stuckness.NotStuck; E {{ Ψ }}) -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1, e2, e3] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 HR3 Hcallee Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 3)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
      (.expr a (C11.mkUnseqArgs [e1, e2, e3]) []) [])
  dsimp only [ExecExpr.unseqInit, List.length_cons, List.length_nil] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a (C11.mkUnseqArgs [e1, e2, e3]) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = .tuple [v1, .tuple [v2, v3]]⌝ ∗ R1 ∗ R2 ∗ R3))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1 HR2 HR3] [Hcallee Hcont]
  · iapply wpΔ_val_ro; ipureintro; rfl
  · dsimp only [C11.mkUnseqArgs]
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hu2 := wp_unseq (GF := GF) (E := E)
      (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
      (e1 := .expr a e1 []) (e2 := .expr a (.unseq e2 e3) [])
      (Φ1 := fun v => iprop(⌜v = v1⌝ ∗ R1))
      (Φ2 := fun v => iprop(⌜v = .tuple [v2, v3]⌝ ∗ R2 ∗ R3))
      (Ψ := fun v => iprop(⌜v = .tuple [v1, .tuple [v2, v3]]⌝ ∗ R1 ∗ R2 ∗ R3))
      boundIndep_readOnly (by simp [hasActiveCall])
    rw [bound_readOnly_union] at hu2
    dsimp only [ExecExpr.unseqInit] at hu2 ⊢
    iapply hu2 $$ [HR1] [HR2 HR3]
    · iapply h1 $$ HR1
    · iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
      iintro !>
      have hu3 := wp_unseq (GF := GF) (E := E)
        (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
        (e1 := .expr a e2 []) (e2 := .expr a e3 [])
        (Φ1 := fun v => iprop(⌜v = v2⌝ ∗ R2))
        (Φ2 := fun v => iprop(⌜v = v3⌝ ∗ R3))
        (Ψ := fun v => iprop(⌜v = .tuple [v2, v3]⌝ ∗ R2 ∗ R3))
        boundIndep_readOnly (by simp [hasActiveCall])
      rw [bound_readOnly_union] at hu3
      dsimp only [ExecExpr.unseqInit] at hu3 ⊢
      iapply hu3 $$ [HR2] [HR3]
      · iapply h2 $$ HR2
      · iapply h3 $$ HR3
      · iintro %x2 %x3 ⟨%hx2, HR2'⟩ ⟨%hx3, HR3'⟩
        isplitr; · ipureintro; rw [hx2, hx3]
        iframe HR2' HR3'
    · iintro %x1 %x23 ⟨%hx1, HR1'⟩ ⟨%hx23, HR2', HR3'⟩
      isplitr; · ipureintro; rw [hx1, hx23]
      iframe HR1' HR2' HR3'
  · iintro %vf %va %hvf ⟨%hva, HR1', HR2', HR3'⟩
    rw [hvf, hva, show finish (.tuple [.ofPtr (.funPtr name), .tuple [v1, .tuple [v2, v3]]]) (kCall :: ks) =
      ExecExpr.resume (.expr a (.callTuple none 3)) (.tuple [.ofPtr (.funPtr name), .tuple [v1, .tuple [v2, v3]]]) ks from rfl]
    iapply wp_call_tuple_apply a name fid fdef none 3 (.tuple [v1, .tuple [v2, v3]]) [v1, v2, v3] ks Ψ rfl hlk rfl (by simp [hlen])
      $$ [Hcallee HR1' HR2' HR3'] [Hcont]
    · iapply Hcallee $$ HR1' HR2' HR3'
    · iexact Hcont

-- =========================================================================
-- Arbitrary-Arity Read-Only Call Tuple Combinators
-- =========================================================================

/-- Recursive `ROEval` evaluator for `C11.mkUnseqArgs` producing a right-associated
    nested tuple compatible with `C11.flattenTupleN`. -/
theorem roEval_mkUnseqArgs_singleton (a : Activation) (e : Term) (v : Val) (R : IProp GF) :
    ROEval (GF := GF) E a e v R ⊢
      ROEval (GF := GF) E a (C11.mkUnseqArgs [e]) v R := by
  dsimp only [C11.mkUnseqArgs]
  exact .rfl

theorem roEval_mkUnseqArgs_cons (a : Activation) (e : Term) (es : List Term)
    (v vRest : Val) (R Rrest : IProp GF) (hne : es ≠ []) :
    ROEval (GF := GF) E a e v R -∗
    ROEval (GF := GF) E a (C11.mkUnseqArgs es) vRest Rrest -∗
    ROEval (GF := GF) E a (C11.mkUnseqArgs (e :: es)) (.tuple [v, vRest]) iprop(R ∗ Rrest) := by
  iintro H1 H2 ⟨HR1, HR2⟩
  have heq : C11.mkUnseqArgs (e :: es) = .unseq e (C11.mkUnseqArgs es) := by
    cases es with
    | nil => exact absurd rfl hne
    | cons _ _ => rfl
  rw [heq]
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e []) (e2 := .expr a (C11.mkUnseqArgs es) [])
    (Φ1 := fun x => iprop(⌜x = v⌝ ∗ R))
    (Φ2 := fun x => iprop(⌜x = vRest⌝ ∗ Rrest))
    (Ψ := fun x => iprop(⌜x = .tuple [v, vRest]⌝ ∗ (R ∗ Rrest)))
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu ⊢
  iapply hu $$ [H1 HR1] [H2 HR2]
  · iapply H1 $$ HR1
  · iapply H2 $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    isplitr; · ipureintro; rfl
    iframe HR1' HR2'

theorem tac_roEval_mkUnseqArgs_cons (a : Activation) (e : Term) (es : List Term)
    (v vRest : Val) (R Rrest : IProp GF) (hne : es ≠ [])
    (h1 : ⊢ ROEval (GF := GF) E a e v R)
    (h2 : ⊢ ROEval (GF := GF) E a (C11.mkUnseqArgs es) vRest Rrest) :
    ⊢ ROEval (GF := GF) E a (C11.mkUnseqArgs (e :: es)) (.tuple [v, vRest]) iprop(R ∗ Rrest) := by
  iintro HR
  iapply roEval_mkUnseqArgs_cons a e es v vRest R Rrest hne $$ [] [] HR
  · iapply h1
  · iapply h2

/-- General N-argument (`args ≠ []`) direct call rule supporting arbitrary arity and
    arbitrary `expectedSig?`. -/
theorem wp_call_n_ro_apply (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType)) (args : List Term) (argsVal : Val) (argVals : List Val)
    (R : IProp GF) (ks : List Frame) (Ψ : Val → IProp GF)
    (hne : args ≠ [])
    (hflat : C11.flattenTupleN args.length argsVal = some argVals)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hsig : sigMatches fdef sig? = true)
    (hlen : argVals.length = fdef.params.length)
    (hargs : ⊢ ROEval (GF := GF) E a (C11.mkUnseqArgs args) argsVal R) :
    R -∗
    (R -∗ WP (ExecExpr.bindParams fid
        ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry [] fdef.constParams) @ s; E {{ Ψ }}) -∗
    (∀ v, Ψ v -∗ WP (finish v ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) args sig?) ks)
      @ s; E {{ Φ }} := by
  iintro HR Hcallee Hcont
  cases args with
  | nil => exact absurd rfl hne
  | cons a0 rest =>
    iapply wp_term_call_args
    iintro !>
    let kCall := Frame.expr a (.callTuple sig? (a0 :: rest).length)
    have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) (kCall :: ks)
      (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
        (.expr a (C11.mkUnseqArgs (a0 :: rest)) []) [])
    dsimp only [ExecExpr.unseqInit] at hb ⊢
    rw [plugList_unseq] at hb
    iapply hb
    have hle : Stuckness.NotStuck ≤ s := by
      cases s with
      | NotStuck => exact Std.IsPreorder.le_refl _
      | MaybeStuck => exact Iris.Stuckness.le_MaybeStuck
    iapply wp_wand $$ [HR] [Hcallee Hcont]
    · iapply wp_stuck_mono hle
      iapply wpΔ_erase
      have hu := wp_unseq (GF := GF) (E := E)
        (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
        (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
        (e2 := .expr a (C11.mkUnseqArgs (a0 :: rest)) [])
        (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
        (Φ2 := fun v => iprop(⌜v = argsVal⌝ ∗ R))
        (Ψ := fun v => iprop(⌜v = .tuple [.ofPtr (.funPtr name), argsVal]⌝ ∗ R))
        boundIndep_readOnly (by simp [hasActiveCall])
      rw [bound_readOnly_union] at hu
      dsimp only [ExecExpr.unseqInit] at hu
      iapply hu $$ [] [HR] []
      · iapply wpΔ_val_ro; ipureintro; rfl
      · iapply hargs $$ HR
      · iintro %vf %va %hvf ⟨%hva, HR'⟩
        rw [hvf, hva]
        isplitr; · ipureintro; rfl
        · iexact HR'
    · iintro %v ⟨%hv, HR'⟩
      subst hv
      rw [show finish (.tuple [.ofPtr (.funPtr name), argsVal]) (kCall :: ks) =
        ExecExpr.resume (.expr a (.callTuple sig? (a0 :: rest).length)) (.tuple [.ofPtr (.funPtr name), argsVal]) ks from rfl]
      iapply wp_call_tuple_apply a name fid fdef sig? (a0 :: rest).length argsVal argVals ks Ψ
        hflat hlk hsig hlen $$ [Hcallee HR'] [Hcont]
      · iapply Hcallee $$ HR'
      · iexact Hcont

end CallRules

end C11.IrisLogic
