module

public import C11.Iris.Rules
public import C11.Iris.Tactics
public import C11.Iris.Adequacy
public import C11.Frontend.Macros

@[expose] public section

/-!
# Shared Definitions and Proof Helpers for C11 + Iris Examples

Provides common type abbreviations (`qNone`, `pInt`), `callMain`,
adequacy/fault helpers (`not_adequate_of_nsteps_fault`, `prim_of_mem`),
ownership conversion lemmas (`Slice` ↔ `WritablePointsTo` ↔ `FullBlock`),
and read-only `WPΔ` combinators used across the `Examples` suite.
-/

namespace Examples.Common

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.Frontend (lower lower_ok_wf ProgramWF)
open C11.IrisLogic (C11S C11GS C11IrisGS c11_adequacy_C11S PointsTo WritablePointsTo
  Slice allocInfo lifePts effTypePts rawBytes validTypedAccess
  wp_val wp_step_det_pure wp_term_val wp_term_localAddr wp_term_unOp wp_term_binOp
  wp_term_load wp_term_store wp_term_free wp_term_call wp_term_call_args
  wp_resume_binOpJoin wp_resume_convInt wp_resume_ite_true wp_resume_ite_false
  wp_load_int wp_load_ptr wp_store_compat wp_store_unseq_val wp_unseq_none_val
  wp_malloc_nondet wp_free wp_stmt_jump wp_stmt_eval wp_stmt_branch
  wp_stmt_init wp_stmt_ret_none wp_stmt_ret_some wp_resume_stmt_next
  wp_resume_branch_true wp_resume_branch_false wp_resume_initDecl wp_resume_stmt_ret
  wp_enterScope_nil wp_enterScope_cons wp_transfer_block wp_transfer_pop_empty
  wp_transfer_pop_slot wp_transfer_ret_param wp_transfer_ret_done wp_resume_call
  wp_bindParams_cons wp_call_direct wp_call_tuple wp_cfg_invariants)

def qNone : Qualifiers := {}
abbrev pInt : CType := .ptr qNone (.int tInt)

theorem qNone_eq : ({} : Qualifiers) = qNone := rfl
theorem tInt_eq :
    ({ signedness := .signed, rank := .int, isPlainChar := false } : IntType) = tInt := rfl
theorem loaded_ofInt (ti : IntType) (n : Int) :
    Val.loaded (.specified (.int ti n)) = Val.ofInt ti n := rfl
theorem loaded_ofPtr (p : PtrVal) :
    Val.loaded (.specified (.ptr p)) = Val.ofPtr p := rfl

def callMain (_P : Program) : ExecExpr :=
  .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr "main")) []

theorem not_adequate_of_nsteps_fault {e0 : ExecExpr} {σ0 σf : State}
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

theorem prim_of_mem {e e' : ExecExpr} {σ σ' : State}
    (h : (e', σ') ∈ stepList e σ) :
    Language.Step ([e], σ) ([] : List Unit) ([e'], σ') := by
  have hp : PrimStep.primStep (e, σ) ([] : List Unit) (e', σ', ([] : List ExecExpr)) := h
  simpa using Language.Step.of_primStep hp (t₁ := []) (t₂ := [])

-- Proof Helpers: Ownership Conversions & Read-Only WPΔ Combinators
-- =========================================================================

section ProofHelpers

open C11 (Bound Footprint)
open C11.IrisLogic (WPΔ FullBlock stackAlloc malloced Slice_split_at Slice_append
  boundIndep_readOnly bound_readOnly_union fpWithin_readOnly_writes_nil allowed_empty
  plugList plugList_val plugList_expr plugList_unseq plugList_stmt plugList_bindParams
  wp_bind_list wp_bindParams_nil_any wpΔ_val wpΔ_wand wpΔ_step_det_pure
  wp_step_det_slice wpΔ_step_det_slice wpΔ_bind_frame wpΔ_load_int wpΔ_load_ptr
  wp_unseq wp_unseq_store)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem encodeObj_int_ok (te : C11.TagEnv) (n : Int) (h : C11.inRange tInt n = true) :
    C11.encodeObj te (.int tInt) (.specified (.int tInt n)) = some (encodeInt tInt n) :=
  C11.encodeObj_int te tInt n h

theorem represents_int_ok (te : C11.TagEnv) (n : Int) (h : C11.inRange tInt n = true) :
    C11.Represents te (.int tInt) (encodeInt tInt n) (.specified (.int tInt n)) := by
  simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
    encodeInt_length, C11.sizeof, C11.sizeofInt, h]

theorem encodeObj_ptr_ok (te : C11.TagEnv) (pt : CType) (tgt : PtrVal) :
    C11.encodeObj te (.ptr qNone pt) (.specified (.ptr tgt)) = some (C11.encodePtr tgt) := by
  simp [C11.encodeObj, C11.typeDepth, C11.typeDepthAux, C11.encodeObjAux]

theorem represents_ptr_ok (te : C11.TagEnv) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof te (.ptr qNone pt) = 8) :
    C11.Represents te (.ptr qNone pt) (C11.encodePtr tgt) (.specified (.ptr tgt)) := by
  have htd : C11.typeDepth te (.ptr qNone pt) = 1 := by
    simp [C11.typeDepth, C11.typeDepthAux]
  unfold C11.Represents
  rw [htd]
  exact ⟨by rw [C11.encodePtr_length, hsz_pt], .inl rfl⟩

theorem slice_int_to_wpt (aid : AllocId) (am : AllocMeta) (n : Int)
    (htag : G.prog.tagEnv = [])
    (hsz : am.size = 4) (hro : am.readOnly = false)
    (hRange : C11.inRange tInt n = true) :
    Slice (GF := GF) aid 0 1 am (.declared (.int tInt)) (encodeInt tInt n) ⊢
      WritablePointsTo am (.declared (.int tInt)) (C11.initialDeclaredPtr aid (.int tInt))
        (.int tInt) 1 (.specified (.int tInt n)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, encodeInt tInt n
    isplitr
    · ipureintro
      refine ⟨?_, ?_, represents_int_ok G.prog.tagEnv n hRange⟩
      · rw [htag]
        refine ⟨rfl, ⟨0, .int tInt, 4, 1⟩, by decide, by decide, by decide, rfl, ?_,
          by decide, .inr ⟨0, .int tInt, by decide, rfl, by decide, by decide⟩⟩
        rw [show C11.sizeof [] (.int tInt) = 4 by decide, hsz]; omega
      · rw [htag]; exact encodeInt_length tInt n
    · iexact Hs

theorem wpt_int_to_fullBlock (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (n : Int) (htag : G.prog.tagEnv = []) (hsz : am.size = 4) :
    WritablePointsTo (GF := GF) am Eeff (C11.initialDeclaredPtr aid (.int tInt))
      (.int tInt) 1 (.specified (.int tInt n)) ⊢
      FullBlock aid am Eeff := by
  unfold WritablePointsTo PointsTo FullBlock
  iintro ⟨_, Hpt⟩
  icases Hpt with ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  rcases hvta with ⟨ha, di, hdom, _, _, hoff, _, _, _⟩
  subst ha
  rw [htag] at hdom hlen
  have hdi : di = ⟨0, .int tInt, 4, 1⟩ := by
    have : C11.resolveDomain [] (.single (.int tInt) []) = some ⟨0, .int tInt, 4, 1⟩ := by decide
    change C11.resolveDomain [] (.single (.int tInt) []) = some di at hdom
    rw [this] at hdom; exact (Option.some.inj hdom).symm
  subst hdi
  have hoff0 : off = 0 := by simpa [C11.initialDeclaredPtr] using hoff
  subst hoff0
  iexists bs
  isplitr
  · ipureintro; rw [hlen, hsz]; decide
  · iexact Hs

theorem slice_ptr_to_wpt (aid : AllocId) (am : AllocMeta) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hal_pt : C11.alignof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) (hro : am.readOnly = false) :
    Slice (GF := GF) aid 0 1 am (.declared (.ptr qNone pt)) (C11.encodePtr tgt) ⊢
      WritablePointsTo am (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aid (.ptr qNone pt))
        (.ptr qNone pt) 1 (.specified (.ptr tgt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, C11.encodePtr tgt
    isplitr
    · ipureintro
      refine ⟨?_, ?_, represents_ptr_ok G.prog.tagEnv pt tgt hsz_pt⟩
      · refine ⟨rfl, ⟨0, .ptr qNone pt, 8, 1⟩, ?_, Nat.zero_lt_one, by omega, rfl, by omega,
          by simp [hal_pt], .inr ⟨0, .ptr qNone pt, ?_, rfl, rfl, ?_⟩⟩
        · simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt]
        · simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go]
        · simp [C11.effCompatible]
      · rw [C11.encodePtr_length, hsz_pt]
    · iexact Hs

theorem wpt_ptr_to_fullBlock (aid : AllocId) (am : AllocMeta) (pt : CType) (tgt : PtrVal)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) :
    WritablePointsTo (GF := GF) am (.declared (.ptr qNone pt))
      (C11.initialDeclaredPtr aid (.ptr qNone pt)) (.ptr qNone pt) 1 (.specified (.ptr tgt)) ⊢
      FullBlock aid am (.declared (.ptr qNone pt)) := by
  unfold WritablePointsTo PointsTo FullBlock
  iintro ⟨_, Hpt⟩
  icases Hpt with ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  rcases hvta with ⟨ha, di, hdom, _, _, hoff, _, _, _⟩
  subst ha
  have hdi : di = ⟨0, .ptr qNone pt, 8, 1⟩ := by
    simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt] at hdom
    exact hdom.symm
  subst hdi
  have hoff0 : off = 0 := by simpa [C11.initialDeclaredPtr] using hoff
  subst hoff0
  iexists bs
  isplitr
  · ipureintro; rw [hlen, hsz_pt, hsz]
  · iexact Hs

theorem slice_unspec4_to_wpt_int (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (off : Nat) (p : PtrVal)
    (hvta : C11.IrisLogic.validTypedAccess G.prog.tagEnv am Eeff p (.int tInt) aid off)
    (hro : am.readOnly = false) :
    Slice (GF := GF) aid off 1 am Eeff (List.replicate 4 .unspec) ⊢
      WritablePointsTo am Eeff p (.int tInt) 1 (.unspecified (.int tInt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, off, List.replicate 4 .unspec
    isplitr
    · ipureintro
      refine ⟨hvta, ?_, ?_⟩
      · have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by
          simp [C11.sizeof, C11.sizeofInt, tInt]
        simp [hsz4]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux,
          tInt, C11.sizeofInt, C11.sizeof]
    · iexact Hs

theorem slice_unspec8_to_wpt_ptr (aid : AllocId) (am : AllocMeta) (pt : CType)
    (hsz_pt : C11.sizeof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hal_pt : C11.alignof G.prog.tagEnv (.ptr qNone pt) = 8)
    (hsz : am.size = 8) (hro : am.readOnly = false) :
    Slice (GF := GF) aid 0 1 am (.declared (.ptr qNone pt)) (List.replicate 8 .unspec) ⊢
      WritablePointsTo am (.declared (.ptr qNone pt)) (C11.initialDeclaredPtr aid (.ptr qNone pt))
        (.ptr qNone pt) 1 (.unspecified (.ptr qNone pt)) := by
  unfold WritablePointsTo PointsTo
  iintro Hs
  isplitr
  · ipureintro; exact hro
  · iexists aid, 0, List.replicate 8 .unspec
    isplitr
    · ipureintro
      refine ⟨?_, ?_, ?_⟩
      · refine ⟨rfl, ⟨0, .ptr qNone pt, 8, 1⟩, ?_, Nat.zero_lt_one, by omega, rfl, by omega,
          by simp [hal_pt], .inr ⟨0, .ptr qNone pt, ?_, rfl, rfl, ?_⟩⟩
        · simp [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go, hsz_pt]
        · simp [C11.accessPathOf, C11.resolvePath, C11.resolvePath.go]
        · simp [C11.effCompatible]
      · simp [hsz_pt]
      · simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux, hsz_pt,
          List.replicate]
    · iexact Hs

theorem wpΔ_val_ro (a : Activation) (v : Val) :
    Φ v ⊢ WPΔ (GF := GF) Bound.readOnly E (.expr a (.val v) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  c11_val
  iexact Hv

theorem wpΔ_localAddr_ro (a : Activation) (did : C11.DeclId) (fdef : FunDef)
    (aid : AllocId) (ty : CType)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hslot : C11.lookupSlot a did = some aid)
    (hty : C11.lookupDeclType fdef did = some ty) :
    Φ (.ofPtr (C11.initialDeclaredPtr aid ty)) ⊢
      WPΔ (GF := GF) Bound.readOnly E (.expr a (.localAddr did) []) Φ := by
  iintro Hv
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun σ hp _ => by
    simp [stepsTagged, hp, hfn, hslot, hty, finish]
    rfl)
  iintro !>
  c11_val
  iexact Hv

theorem wp_transfer_enter (a : Activation) (pc : BlockId) (sid : C11.ScopeId)
    (fdef : FunDef) (blk : Block) (sdef : C11.ScopeDef) (ks : List Frame)
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hdepth : a.scopes.length = C11.commonPrefixLen a.scopePath blk.scopes)
    (hnext : blk.scopes[a.scopes.length]? = some sid)
    (hsdef : C11.lookupScopeDef fdef sid = some sdef) :
    ▷ WP (ExecExpr.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} := by
  have hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg →
      stepList (.transfer a (.block pc) ks) σ =
        [(.enterScope a sid sdef.decls [] (.block pc) ks sdef.constDecls, σ)] := by
    intro σ hp _
    have hlt : a.scopes.length < blk.scopes.length :=
      (List.getElem?_eq_some_iff.mp hnext).1
    have hne : ¬ (a.scopes.length > C11.commonPrefixLen a.scopePath blk.scopes) := by omega
    have hlcp : C11.commonPrefixLen a.scopePath blk.scopes < blk.scopes.length := by omega
    simp only [stepList, stepsTagged, hp, hfn, hblk, Option.map_some, hne, hlcp, ↓reduceIte]
    rw [← hdepth]
    simp [hnext, hsdef]
  exact wp_step_det_pure rfl hstep

/-- Enter a single empty block scope (`decls := []`) in one helper step. -/
theorem wp_transfer_enter_empty {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (a : Activation) (pc : BlockId) (sid : C11.ScopeId) (fdef : FunDef)
    (blk : Block) (sdef : C11.ScopeDef) (ks : List Frame)
    {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
    (hfn : a.fn.bind (C11.lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hdepth : C11.commonPrefixLen a.scopePath blk.scopes = a.scopes.length)
    (hnext : blk.scopes[a.scopes.length]? = some sid)
    (hsdef : C11.lookupScopeDef fdef sid = some sdef)
    (hempty : sdef.decls = [])
    (hnc : sdef.constDecls = [] := by rfl) :
    ▷ ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, []⟩ :: a.scopes } (.block pc) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_transfer_enter a pc sid fdef blk sdef ks hfn hblk hdepth.symm hnext hsdef
  iintro !>
  rw [hempty, hnc]
  iapply wp_enterScope_nil a sid [] (.block pc) ks
  iexact Hcont

theorem wpΔ_load_int_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (n : Int) (q : Qp) (ep : Term)
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗
    (PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n)) -∗ Φ (.loaded (.specified (.int tInt n)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.int tInt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.load (.int tInt))) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p (.int tInt) q (.specified (.int tInt n))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_int a am Eeff p tInt q n [] $$ Hpt'
    iintro !> Hpt''
    c11_val
    iapply Hcont $$ Hpt''

theorem wpΔ_load_ptr_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (pt : CType) (q : Qp) (ep : Term)
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    PointsTo (GF := GF) am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt)) -∗
    (PointsTo am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt)) -∗ Φ (.loaded (.specified (.ptr tgt)))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.load (.ptr qNone pt) ep) []) Φ := by
  iintro Hpt Hcont
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.load (.ptr qNone pt))) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hpt] [Hcont]
  · iapply hep (PointsTo am Eeff p (.ptr qNone pt) q (.specified (.ptr tgt))) $$ Hpt
  · iintro %v ⟨%hv, Hpt'⟩
    subst hv
    iapply wpΔ_load_ptr a am Eeff p tgt qNone pt q [] $$ Hpt'
    iintro !> Hpt''
    c11_val
    iapply Hcont $$ Hpt''

theorem wpΔ_binOp_ro (a : Activation) (op : BinOp) (τi : C11.IntType)
    (e1 e2 : Term) (v1 v2 v' : Val) (R1 R2 : IProp GF)
    (heval : C11.evalTermBinOp op τi v1 v2 = .ok v') :
    R1 -∗ R2 -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = v1⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = v2⌝ ∗ R2))) -∗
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
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 h1] [HR2 h2] [HΦ]
  · iapply h1 $$ HR1
  · iapply h2 $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
      simp [stepsTagged, C11.stepResumeExpr, heval, finish]
      rfl)
    iintro !>
    iapply wpΔ_val
    iapply HΦ $$ HR1' HR2'

theorem wpΔ_arrayDecay_ro (a : Activation) (ep : Term)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (had : ∀ m, C11.requireLive m aid = .ok am → C11.arrayDecay G.prog.tagEnv m p = .ok p')
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.arrayDecay ep) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a .arrayDecay) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [Hs] [HΦ]
  · iapply hep (Slice aid off q am Eeff bs) $$ Hs
  · iintro %v ⟨%hv, Hs'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have had' := had σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, had', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ Hs''
  -- memberShift

theorem wpΔ_ptrCmp_ro (a : Activation) (op : BinOp) (e1 e2 : Term)
    (p1 p2 : PtrVal) (res : Int)
    (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (hcmp : ∀ m, C11.requireLive m aid = .ok am → C11.ptrCmp G.prog.tagEnv m op p1 p2 = .ok res)
    (h1 : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = .ofPtr p1⌝ ∗ Q)))
    (h2 : iprop(True) ⊢ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = .ofPtr p2⌝))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofInt tInt res)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.ptrCmp op e1 e2) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.ptrCmpJoin op)) (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a e1 []) (e2 := .expr a e2 [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p1⌝ ∗ Slice aid off q am Eeff bs))
    (Φ2 := fun v => iprop(⌜v = .ofPtr p2⌝))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a (.ptrCmpJoin op)) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [Hs] [] [HΦ]
  · iapply h1 (Slice aid off q am Eeff bs) $$ Hs
  · iapply h2; itrivial
  · iintro %x1 %x2 ⟨%hx1, Hs'⟩ %hx2
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hcmp' := hcmp σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcmp', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    iapply HΦ $$ Hs''

/-- Call a 2-argument function via read-only argument evaluation, leaving `bindParams` in `ks`. -/
theorem wp_call2_ro (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (e1 e2 : Term) (v1 v2 : Val) (R1 R2 : IProp GF) (ks : List Frame)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (h1 : R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e1 []) (fun v => iprop(⌜v = v1⌝ ∗ R1)))
    (h2 : R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a e2 []) (fun v => iprop(⌜v = v2⌝ ∗ R2)))
    (hlen : fdef.params.length = 2) :
    R1 -∗ R2 -∗
    (R1 -∗ R2 -∗
      WP (ExecExpr.bindParams fid
          ((fdef.params.zip [v1, v2]).map fun ((did, ty), v) => (did, ty, v))
          [] fdef.entry (.call a :: ks) fdef.constParams) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.call (.val (.ofPtr (.funPtr name))) [e1, e2] none) ks)
      @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hcont
  iapply wp_term_call_args
  iintro !>
  let kCall := Frame.expr a (.callTuple none 2)
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) (kCall :: ks)
    (ExecExpr.unseqInit (.expr a (.val (.ofPtr (.funPtr name))) [])
      (.expr a (C11.mkUnseqArgs [e1, e2]) []) [])
  dsimp only [ExecExpr.unseqInit] at hb ⊢
  rw [plugList_unseq] at hb
  iapply hb
  iapply C11.IrisLogic.wpΔ_erase
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a (.val (.ofPtr (.funPtr name))) [])
    (e2 := .expr a (C11.mkUnseqArgs [e1, e2]) [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr (.funPtr name)⌝))
    (Φ2 := fun v => iprop(⌜v = .tuple [v1, v2]⌝ ∗ R1 ∗ R2))
    (Ψ := fun v => iprop(WP (finish v (kCall :: ks)) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit] at hu
  iapply hu $$ [] [HR1 HR2] [Hcont]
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
      boundIndep_readOnly (by simp [C11.hasActiveCall])
    rw [bound_readOnly_union] at hu2
    dsimp only [ExecExpr.unseqInit] at hu2 ⊢
    iapply hu2 $$ [HR1] [HR2]
    · iapply h1 $$ HR1
    · iapply h2 $$ HR2
    · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
      isplitr; · ipureintro; rw [hx1, hx2]
      · iframe HR1' HR2'
  · iintro %vf %va %hvf ⟨%hva, HR1', HR2'⟩
    rw [hvf, hva]
    dsimp only [finish, kCall]
    iapply wp_call_tuple a name fid fdef none 2 _ _ ks rfl hlk rfl (by simp [hlen])
    iintro !>
    iapply Hcont $$ HR1' HR2'

theorem evalTermBinOp_sub_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a - b) = true) :
    C11.evalTermBinOp .sub tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a - b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_add_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a + b) = true) :
    C11.evalTermBinOp .add tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a + b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_mul_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) (hr : C11.inRange tInt (a * b) = true) :
    C11.evalTermBinOp .mul tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (a * b)) := by
  have hts : tInt.signedness = .signed := rfl
  have hpr : C11.promoteInt tInt = tInt := rfl
  simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, hts, hr, hpr]

theorem evalTermBinOp_lt_int (a b : Int) (ha : C11.inRange tInt a = true)
    (hb : C11.inRange tInt b = true) :
    C11.evalTermBinOp .lt tInt (.ofInt tInt a) (.ofInt tInt b) = .ok (.ofInt tInt (if a < b then 1 else 0)) := by
  by_cases h : a < b <;> simp [C11.evalTermBinOp, C11.evalBinOp, C11.valAsInt?, Val.ofInt, ha, hb, h]

/-- General separation-logic store rule where LHS and RHS read-only evaluations own disjoint resources `R1`, `R2`. -/
theorem wp_store_ro_sep (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame) (R1 R2 : IProp GF)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff) :
    R1 -∗ R2 -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ev []) (fun v => iprop(⌜v = .loaded newV⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ WritablePointsTo am Eeff p τ 1 newV -∗ WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR1 HR2 Hwpt hp_eval hv_eval Hcont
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
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R2 ∗ WritablePointsTo am Eeff p τ 1 oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [HR1 hp_eval] [HR2 Hwpt hv_eval] [Hcont]
  · iapply hp_eval $$ HR1
  · iapply wpΔ_wand $$ [HR2 hv_eval]
    · iapply hv_eval $$ HR2
    · iintro %v ⟨%hv, HR2'⟩; isplitr; (ipureintro; exact hv); iframe HR2' Hwpt
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ ⟨%hv1, HR1'⟩ ⟨%hv2, HR2', Hwpt'⟩
    subst hv1 hv2
    have hpw1 := fpWithin_readOnly_writes_nil hpl
    have hpw2 := fpWithin_readOnly_writes_nil hpr
    have hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.union, hpw1, hpw2, Footprint.conflicts]
    iapply wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
      hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt'
    iintro !> HwptNew
    c11_val
    iapply Hcont $$ HR1' HR2' HwptNew

theorem rep_int_bytes {te : TagEnv} {τi : C11.IntType} {bs : List MemByte} {n : Int}
    (h : C11.Represents te (.int τi) bs (.specified (.int τi n))) : bs = encodeInt τi n := by
  simp only [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux] at h
  exact h.2.2.2

/-- Store rule for self-updates (e.g. `total = total + a[i]`, `i = i + 1`) where the LHS
    evaluates without memory ownership and the RHS reads the updated cell under `Bound.readOnly`. -/
theorem wp_store_self_ro (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (ep ev : Term) (ks : List Frame) (R : IProp GF)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      C11.pathIsConst G.prog.tagEnv am.origin (C11.accessPathOf dom idx) = false)
    (henc : C11.encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = C11.sizeof G.prog.tagEnv τ)
    (hrep_new : C11.Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, C11.resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      C11.checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (C11.accessPathOf dom idx) off τ = .ok Eeff) :
    R -∗ WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝)) -∗
    (R -∗ WritablePointsTo am Eeff p τ 1 oldV -∗
      WPΔ (GF := GF) Bound.readOnly E (.expr a ev []) (fun v => iprop(⌜v = .loaded newV⌝ ∗ R ∗ WritablePointsTo am Eeff p τ 1 oldV))) -∗
    (R -∗ WritablePointsTo am Eeff p τ 1 newV -∗ WP (finish (.loaded newV) ks) @ Stuckness.NotStuck; E {{ Φ }}) -∗
    WP (ExecExpr.expr a (.store τ ep ev) ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro HR Hwpt hp_eval hv_eval Hcont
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
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝))
    (Φ2 := fun v => iprop(⌜v = .loaded newV⌝ ∗ R ∗ WritablePointsTo am Eeff p τ 1 oldV))
    (Ψ := fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }}))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  iapply hsp $$ [hp_eval] [HR Hwpt hv_eval] [Hcont]
  · iexact hp_eval
  · iapply hv_eval $$ HR Hwpt
  · iintro %v1 %v2 %hl %hr %pl %pr %⟨_, _, hpl, hpr⟩ %hv1 ⟨%hv2, HR', Hwpt'⟩
    subst hv1 hv2
    have hpw1 := fpWithin_readOnly_writes_nil hpl
    have hpw2 := fpWithin_readOnly_writes_nil hpr
    have hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
        (C11.accessWriteEffect G.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.union, hpw1, hpw2, Footprint.conflicts]
    iapply wp_store_unseq_val a am Eeff p τ oldV newV newBs hl hr pl pr []
      hnoConf hnotConst henc hlen_new hrep_new hstore_eff $$ Hwpt'
    iintro !> HwptNew
    c11_val
    iapply Hcont $$ HR' HwptNew

theorem wpΔ_memberShift_ro_sep (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R : IProp GF)
    (hne : bs.length > 0)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p') :
    R -∗ Slice (GF := GF) aid off q am Eeff bs -∗
    (R -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R))) -∗
    (R -∗ Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.memberShift ep tag fld) []) Φ := by
  iintro HR Hs hep HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a (.memberShift tag fld)) (.expr a ep [])
  dsimp only [plug, List.nil_append] at hb
  iapply hb
  iapply wpΔ_wand $$ [HR hep] [Hs HΦ]
  · iapply hep $$ HR
  · iintro %v ⟨%hv, HR'⟩
    subst hv
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have hms' := hms σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hms', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR' Hs'

theorem wpΔ_arrayShift_ro_sep (a : Activation) (ep ei : Term)
    (p p' : PtrVal) (τi : C11.IntType) (idx : Int)
    (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) (R1 R2 : IProp GF)
    (hne : bs.length > 0)
    (has : ∀ m, C11.requireLive m aid = .ok am → C11.arrayShift G.prog.tagEnv m p idx = .ok p') :
    R1 -∗ R2 -∗ Slice (GF := GF) aid off q am Eeff bs -∗
    (R1 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))) -∗
    (R2 -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ei []) (fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))) -∗
    (R1 -∗ R2 -∗ Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.arrayShift ep ei) []) Φ := by
  iintro HR1 HR2 Hs hep hei HΦ
  iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
  iintro !>
  have hb := wpΔ_bind_frame (GF := GF) (E := E) (Φ := Φ) (δ := Bound.readOnly)
    (.expr a .arrayShiftJoin) (ExecExpr.unseqInit (.expr a ep []) (.expr a ei []) [])
  dsimp only [plug, ExecExpr.unseqInit, List.nil_append] at hb ⊢
  iapply hb
  have hu := wp_unseq (GF := GF) (E := E)
    (δ1 := Bound.readOnly) (δ2 := Bound.readOnly)
    (e1 := .expr a ep []) (e2 := .expr a ei [])
    (Φ1 := fun v => iprop(⌜v = .ofPtr p⌝ ∗ R1))
    (Φ2 := fun v => iprop(⌜v = .ofInt τi idx⌝ ∗ R2))
    (Ψ := fun v => iprop(WPΔ (GF := GF) Bound.readOnly E (plug (.expr a .arrayShiftJoin) (.val v)) Φ))
    boundIndep_readOnly (by simp [C11.hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 hep] [HR2 hei] [Hs HΦ]
  · iapply hep $$ HR1
  · iapply hei $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have has' := has σ.mem hreq
      simp [stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr, Val.ofInt, hp, has', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR1' HR2' Hs'

/-- Lift a read-only `WPΔ` expression into plain `WP` inside arbitrary frame stack `ks`. -/
theorem wp_expr_ro (a : Activation) (t : Term) (ks : List Frame) :
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.expr a t []) (fun v => iprop(WP (finish v ks) @ Stuckness.NotStuck; E {{ Φ }})) ⊢
      WP (ExecExpr.expr a t ks) @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H
  have hb := wp_bind_list (s := Stuckness.NotStuck) (E := E) (Φ := Φ) ks (.expr a t [])
  rw [plugList_expr] at hb
  iapply hb
  iapply C11.IrisLogic.wpΔ_erase $$ H

end ProofHelpers

end Examples.Common
