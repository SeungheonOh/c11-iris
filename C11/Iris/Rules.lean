module

public import Iris.ProgramLogic.Lifting
public import C11.Iris.State

@[expose] public section

/-!
# Separation Logic Rules, CFG Invariants, Monitored `WPΔ` & `wp_unseq` for ISO C11

Derives weakest-precondition rules over `C11.Machine` and
the 11-slot `C11S` ghost state:
- Core lifting (`wp_lift_stepList`, `wp_step_det_pure`), `wp_bind_frame`, `wp_fault_false`,
  `fupd_false_elim`.
- Pure expression & pointer arithmetic rules.
- Memory rules: strictly aliased `wp_load_strict` (`wp_load_int`, `wp_load_ptr`),
  chaining `wp_store_compat`, whole-object `wp_store_establish`, nondeterministic
  `wp_malloc_nondet` / `wp_malloc_raw_nondet`, `wp_free_null`, `wp_free`, `wp_memcpy`.
- CFG, scope cleanup, call & modular recursion rules (`wp_enterScope_cons`,
  `wp_transfer_pop_slot`, `wp_transfer_pop_empty`, `wp_transfer_block`,
  `wp_transfer_ret_param`, `wp_transfer_ret_done`, `wp_bindParams_nil`,
  `wp_call_direct`, `wp_cfg_invariants`).
- Monitored `WPΔ` (`WP (watchMonitor δ e [])`), `wpΔ_val`, `wpΔ_erase`, and
  the `wp_unseq` independence rule.
-/

namespace C11.IrisLogic

open Iris Iris.Std Iris.Algebra Iris.ProgramLogic Iris.BI Iris.ProofMode
open C11 (TagEnv CType IntType StorageDuration AllocId ByteLoc
  BinOp UnOp sizeof alignof isCharacterType tInt tPtrdiff)
open C11
-- =========================================================================
-- Pure Effect-Bound & Domain Helpers
-- =========================================================================

/-- Pointwise non-interference between two effect bounds (allows shared reads). -/
def boundIndep (δ1 δ2 : Bound) : Prop :=
  (∀ k, ¬ (δ1.writeOK k = true ∧ (δ2.readOK k = true ∨ δ2.writeOK k = true))) ∧
  (∀ k, ¬ (δ2.writeOK k = true ∧ (δ1.readOK k = true ∨ δ1.writeOK k = true)))

/-- Every effect key in footprint `fp` is permitted by bound `δ`. -/
def fpWithin (fp : Footprint) (δ : Bound) : Prop :=
  (∀ k ∈ fp.reads, δ.readOK k = true) ∧
  (∀ k ∈ fp.writes, δ.writeOK k = true)

theorem allowed_union_left {δ1 δ2 : Bound} {d : Effect}
    (h : δ1.allowed d = true) : (δ1.union δ2).allowed d = true := by
  simp only [Bound.allowed, Bound.union, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨hr1, hw1⟩, her1⟩, hew1⟩, hpr1⟩, hpw1⟩ := h
  exact ⟨⟨⟨⟨⟨fun k hk => by simp [hr1 k hk],
             fun k hk => by simp [hw1 k hk]⟩,
            fun k hk => by simp [her1 k hk]⟩,
           fun k hk => by simp [hew1 k hk]⟩,
          fun k hk => by simp [hpr1 k hk]⟩,
         fun k hk => by simp [hpw1 k hk]⟩

theorem allowed_union_right {δ1 δ2 : Bound} {d : Effect}
    (h : δ2.allowed d = true) : (δ1.union δ2).allowed d = true := by
  simp only [Bound.allowed, Bound.union, Bool.and_eq_true, List.all_eq_true] at h ⊢
  obtain ⟨⟨⟨⟨⟨hr1, hw1⟩, her1⟩, hew1⟩, hpr1⟩, hpw1⟩ := h
  exact ⟨⟨⟨⟨⟨fun k hk => by simp [hr1 k hk],
             fun k hk => by simp [hw1 k hk]⟩,
            fun k hk => by simp [her1 k hk]⟩,
           fun k hk => by simp [hew1 k hk]⟩,
          fun k hk => by simp [hpr1 k hk]⟩,
         fun k hk => by simp [hpw1 k hk]⟩

theorem fpWithin_empty (δ : Bound) : fpWithin Footprint.empty δ :=
  ⟨fun _ h => by simp [Footprint.empty] at h, fun _ h => by simp [Footprint.empty] at h⟩

theorem fpWithin_union {f1 f2 : Footprint} {δ : Bound}
    (h1 : fpWithin f1 δ) (h2 : fpWithin f2 δ) : fpWithin (f1.union f2) δ := by
  refine ⟨?_, ?_⟩
  · intro k hk
    simp only [Footprint.union, List.mem_append] at hk
    exact hk.elim (h1.1 k) (h2.1 k)
  · intro k hk
    simp only [Footprint.union, List.mem_append] at hk
    exact hk.elim (h1.2 k) (h2.2 k)

theorem exposed_within_of_allowed {d : Effect} {δ : Bound}
    (h : δ.allowed d = true) : fpWithin d.exposed δ := by
  simp only [Bound.allowed, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.1.1.2, h.1.1.2⟩

theorem pending_within_of_allowed {d : Effect} {δ : Bound}
    (h : δ.allowed d = true) : fpWithin d.pending δ := by
  simp only [Bound.allowed, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨h.1.2, h.2⟩

theorem boundIndep_readOnly : boundIndep Bound.readOnly Bound.readOnly := by
  constructor <;> intro k ⟨hw, _⟩ <;> simp [Bound.readOnly] at hw

theorem bound_readOnly_union : Bound.readOnly.union Bound.readOnly = Bound.readOnly := by
  simp [Bound.readOnly, Bound.union]

theorem fpWithin_readOnly_writes_nil {fp : Footprint} (h : fpWithin fp Bound.readOnly) :
    fp.writes = [] := by
  cases hw : fp.writes with
  | nil => rfl
  | cons k ks =>
    have := h.2 k (by rw [hw]; simp)
    simp [Bound.readOnly] at this

theorem allowed_empty (δ : Bound) : δ.allowed .empty = true := by
  simp [Bound.allowed, Effect.empty, Footprint.empty]

theorem allowed_readOnly_accessRead (te : TagEnv) (p : PtrVal) (τ : CType) :
    Bound.readOnly.allowed (accessReadEffect te p τ) = true := by
  unfold accessReadEffect
  cases p with
  | null | funPtr _ | wild _ => exact allowed_empty _
  | obj aid dom idx =>
    cases ptrPhysOffset te (.obj aid dom idx) with
    | none => exact allowed_empty _
    | some pair =>
      simp [Bound.allowed, Bound.readOnly]

theorem no_conflict_of_indep {f1 f2 : Footprint} {δ1 δ2 : Bound}
    (hInd : boundIndep δ1 δ2)
    (h1 : fpWithin f1 δ1) (h2 : fpWithin f2 δ2) :
    Footprint.conflicts f1 f2 = false := by
  unfold Footprint.conflicts
  rw [Bool.or_eq_false_iff]
  constructor
  · rw [List.any_eq_false]
    intro k hk htrue
    rw [Bool.or_eq_true] at htrue
    have hw1 : δ1.writeOK k = true := h1.2 k hk
    rcases htrue with hr2 | hw2
    · exact hInd.1 k ⟨hw1, .inl (h2.1 k (List.contains_iff_mem.mp hr2))⟩
    · exact hInd.1 k ⟨hw1, .inr (h2.2 k (List.contains_iff_mem.mp hw2))⟩
  · rw [List.any_eq_false]
    intro k hk htrue
    have hw2 : δ2.writeOK k = true := h2.2 k hk
    exact hInd.2 k ⟨hw2, .inl (h1.1 k (List.contains_iff_mem.mp htrue))⟩

private theorem resolveDomain_stride_pos {te : TagEnv} {dom : SubobjDomain} {di : DomainInfo}
    (h : resolveDomain te dom = some di) : di.stride > 0 := by
  cases dom with
  | single root path =>
    simp only [resolveDomain] at h
    cases hres : resolvePath te root path with
    | none => rw [hres] at h; cases h
    | some p =>
      rw [hres] at h; dsimp only at h
      split at h
      · injection h with hdi; subst hdi; assumption
      · cases h
  | array root path =>
    simp only [resolveDomain] at h
    cases hres : resolvePath te root path with
    | none => rw [hres] at h; cases h
    | some p =>
      obtain ⟨off, ty⟩ := p
      rw [hres] at h
      cases ty with
      | array elem n? =>
        cases n? with
        | none => cases h
        | some n =>
          dsimp only at h
          split at h
          · injection h with hdi; subst hdi; assumption
          · cases h
      | _ => cases h
  | fam root path elem _ =>
    simp only [resolveDomain] at h
    cases hres : resolvePath te root path with
    | none => rw [hres] at h; cases h
    | some p =>
      obtain ⟨off, ty⟩ := p
      rw [hres] at h
      cases ty with
      | array elem' n? =>
        cases n? with
        | some _ => cases h
        | none =>
          dsimp only at h
          split at h
          · next hc =>
            simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
            injection h with hdi; subst hdi; exact hc.2
          · cases h
      | _ => cases h
  | repr root path =>
    simp only [resolveDomain] at h
    cases hres : resolvePath te root path with
    | none => rw [hres] at h; cases h
    | some p =>
      rw [hres] at h; dsimp only at h
      split at h
      · injection h with hdi; subst hdi; simp
      · cases h
  | raw sz =>
    simp only [resolveDomain] at h
    split at h
    · injection h with hdi; subst hdi; simp
    · cases h

private theorem watchMonitor_eq_monitor (δ : Bound) (e : ExecExpr)
    (hnv : execToVal e = none) (hnf : ∀ r, e ≠ .fault r) :
    watchMonitor δ e [] = .monitor δ e [] := by
  cases e with
  | val _ => cases hnv
  | fault r => exact absurd rfl (hnf r)
  | _ => rfl

private theorem stepsTagged_monitor_nonval (δ : Bound) (e : ExecExpr) (σ : State)
    (hnv : execToVal e = none) (hnf : ∀ r, e ≠ .fault r) :
    stepsTagged (.monitor δ e []) σ =
      (stepsTagged e σ).map (fun (d, e', σ') =>
        if δ.allowed d then (d, watchMonitor δ e' [], σ')
        else (d, .fault .effectBound, σ')) := by
  cases e with
  | val _ => cases hnv
  | fault r => exact absurd rfl (hnf r)
  | _ => rfl

private theorem stepsTagged_unseq_nonval (l r : ExecExpr) (hl hr : Footprint)
    (σ : State) (hboth : ¬ ((∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2))) :
    stepsTagged (.unseq l r hl hr [] .empty .empty none) σ =
      (if hasActiveCall r then [] else
        (stepsTagged l σ).map fun (d, l', σ') =>
          match l' with
          | .fault reason => (d, .fault reason, σ')
          | _ =>
            let exp := if hasActiveCall l || hasActiveCall l' then .empty else d.exposed
            let hl' := hl.union exp
            let pl' := if d.seqTop then .empty else Footprint.empty.union d.pending
            if Footprint.conflicts hl' hr then (d, .fault .unsequenced, σ')
            else (d, .unseq l' r hl' hr [] pl' .empty none, σ')) ++
      (if hasActiveCall l then [] else
        (stepsTagged r σ).map fun (d, r', σ') =>
          match r' with
          | .fault reason => (d, .fault reason, σ')
          | _ =>
            let exp := if hasActiveCall r || hasActiveCall r' then .empty else d.exposed
            let hr' := hr.union exp
            let pr' := if d.seqTop then .empty else Footprint.empty.union d.pending
            if Footprint.conflicts hl hr' then (d, .fault .unsequenced, σ')
            else (d, .unseq l r' hl hr' [] .empty pr' none, σ')) := by
  cases l <;> cases r <;> try rfl
  exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hboth

private theorem stepsTagged_unseq_nonval_gen (l r : ExecExpr) (hl hr pl pr : Footprint)
    (st? : Option (Activation × CType))
    (σ : State) (hboth : ¬ ((∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2))) :
    stepsTagged (.unseq l r hl hr [] pl pr st?) σ =
      (if hasActiveCall r then [] else
        (stepsTagged l σ).map fun (d, l', σ') =>
          match l' with
          | .fault reason => (d, .fault reason, σ')
          | _ =>
            let exp := if hasActiveCall l || hasActiveCall l' then .empty else d.exposed
            let hl' := hl.union exp
            let pl' := if d.seqTop then .empty else pl.union d.pending
            if Footprint.conflicts hl' hr then (d, .fault .unsequenced, σ')
            else (d, .unseq l' r hl' hr [] pl' pr st?, σ')) ++
      (if hasActiveCall l then [] else
        (stepsTagged r σ).map fun (d, r', σ') =>
          match r' with
          | .fault reason => (d, .fault reason, σ')
          | _ =>
            let exp := if hasActiveCall r || hasActiveCall r' then .empty else d.exposed
            let hr' := hr.union exp
            let pr' := if d.seqTop then .empty else pr.union d.pending
            if Footprint.conflicts hl hr' then (d, .fault .unsequenced, σ')
            else (d, .unseq l r' hl hr' [] pl pr' st?, σ')) := by
  cases l <;> cases r <;> try rfl
  exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hboth

private theorem not_hasActiveCall_of_val {e : ExecExpr} (h : ∃ v, e = .val v) :
    hasActiveCall e = false := by
  obtain ⟨_, rfl⟩ := h; rfl

section Rules

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

-- =========================================================================
-- Section 1: Core Lifting, Framing & Fault Exclusion
-- =========================================================================

theorem wp_val {v : Val} : Φ v ⊢ WP (ExecExpr.val v) @ s; E {{ Φ }} :=
  wp_value'

theorem wp_bind_frame (k : Frame) (e : ExecExpr) :
    WP e @ s; E {{ v, WP (plug k (.val v)) @ s; E {{ Φ }} }} ⊢
      WP (plug k e) @ s; E {{ Φ }} := by
  haveI : Language.Context (plug k) := instContextPlug k
  exact wp_bind (plug k)

/-- Plug a list of continuation frames around an execution expression (head is innermost). -/
def plugList : List Frame → ExecExpr → ExecExpr
  | [], e => e
  | k :: ks, e => plugList ks (plug k e)

theorem plugList_val (ks : List Frame) (v : Val) :
    plugList ks (.val v) = finish v ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    change plugList ks (.resume k v []) = finish v (k :: ks)
    have haux : ∀ (acc : List Frame) (ls : List Frame),
        plugList ls (.resume k v acc) = .resume k v (acc ++ ls) := by
      intro acc ls
      induction ls generalizing acc with
      | nil => simp [plugList]
      | cons hd tl ihtl =>
        simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
    simpa [finish] using haux [] ks

theorem plugList_unseq (ks : List Frame) (l r : ExecExpr) (hl hr pl pr : Footprint)
    (st? : Option (Activation × CType)) :
    plugList ks (.unseq l r hl hr [] pl pr st?) = .unseq l r hl hr ks pl pr st? := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.unseq l r hl hr acc pl pr st?) = .unseq l r hl hr (acc ++ ls) pl pr st? := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

theorem plugList_expr (ks : List Frame) (a : Activation) (t : Term) :
    plugList ks (.expr a t []) = .expr a t ks := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.expr a t acc) = .expr a t (acc ++ ls) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

theorem plugList_stmt (ks : List Frame) (a : Activation) (pc : BlockId) :
    plugList ks (.stmt a pc []) = .stmt a pc ks := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.stmt a pc acc) = .stmt a pc (acc ++ ls) := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

theorem plugList_bindParams (ks : List Frame) (fid : FunId)
    (rem : List (DeclId × CType × Val)) (cr : List (DeclId × AllocId))
    (en : BlockId) (cp : List DeclId) :
    plugList ks (.bindParams fid rem cr en [] cp) = .bindParams fid rem cr en ks cp := by
  have haux : ∀ (acc ls : List Frame),
      plugList ls (.bindParams fid rem cr en acc cp) = .bindParams fid rem cr en (acc ++ ls) cp := by
    intro acc ls
    induction ls generalizing acc with
    | nil => simp [plugList]
    | cons hd tl ihtl =>
      simp only [plugList, plug, ihtl, List.append_assoc, List.singleton_append]
  simpa using haux [] ks

theorem instContextPlugList (ks : List Frame) : Language.Context (plugList ks) := by
  induction ks with
  | nil =>
    exact {
      toVal_eq_none_fill := fun h => h
      primStep_fill := fun h => h
      primStep_fill_inv := fun _ h => ⟨_, rfl, h⟩
    }
  | cons k ks ih =>
    haveI : Language.Context (plug k) := instContextPlug k
    haveI : Language.Context (plugList ks) := ih
    refine {
      toVal_eq_none_fill := fun h =>
        Language.Context.toVal_eq_none_fill (K := plugList ks)
          (Language.Context.toVal_eq_none_fill (K := plug k) h)
      primStep_fill := fun h =>
        Language.Context.primStep_fill (K := plugList ks)
          (Language.Context.primStep_fill (K := plug k) h)
      primStep_fill_inv := fun hv h => by
        have hv' : ToVal.toVal (plug k _) = none :=
          Language.Context.toVal_eq_none_fill (K := plug k) hv
        obtain ⟨e', heq, hp⟩ := Language.Context.primStep_fill_inv (K := plugList ks) hv' h
        obtain ⟨e'', heq'', hp''⟩ := Language.Context.primStep_fill_inv (K := plug k) hv hp
        exact ⟨e'', heq.trans (congrArg (plugList ks) heq''), hp''⟩
    }

theorem wp_bind_list (ks : List Frame) (e : ExecExpr) :
    WP e @ s; E {{ v, WP (finish v ks) @ s; E {{ Φ }} }} ⊢
      WP (plugList ks e) @ s; E {{ Φ }} := by
  haveI : Language.Context (plugList ks) := instContextPlugList ks
  have h := wp_bind (s := s) (E := E) (Φ := Φ) (plugList ks) (e := e)
  have heq : (fun v : Val => iprop(WP (plugList ks (ToVal.ofVal v)) @ s; E {{ Φ }})) =
      (fun v : Val => iprop(WP (finish v ks) @ s; E {{ Φ }})) := by
    funext v
    change iprop(WP (plugList ks (.val v)) @ s; E {{ Φ }}) = _
    rw [plugList_val]
  rw [heq] at h
  exact h

theorem fupd_false_elim {E1 E2 : CoPset} {P : IProp GF} :
    (|={E1,∅}=> False) ⊢ |={E1,E2}=> P := by
  iintro H
  iapply fupd_trans (E2 := ∅)
  imod H with %hf
  exact False.elim hf

/-- A `.fault` expression cannot hold `WP` under `NotStuck` in the presence of `stateInterp`. -/
theorem wp_fault_false {r : FaultReason} {σ : State} {ns : Nat}
    {obs obs' : List Unit} {nt : Nat} :
    WP (ExecExpr.fault r) @ Stuckness.NotStuck; E {{ Φ }} -∗
    stateInterp (GF := GF) σ ns (obs ++ obs') nt ={E,∅}=∗ False := by
  iintro Hwp Hσ
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, execToVal]
  imod Hwp $$ Hσ with ⟨%hred, _⟩
  imodintro
  ipureintro
  have hst := fault_stuck r σ
  change PrimStep.Reducible (ExecExpr.fault r, σ) at hred
  obtain ⟨o, e', σ', eₜ, hp⟩ := hred
  exact hst.2 o e' σ' eₜ hp

/-- Lift a step-list transition into `WP` (hiding `cPrimStep` boilerplate). -/
theorem wp_lift_stepList {e₁ : ExecExpr} (h : execToVal e₁ = none) :
    (∀ σ₁ ns obs obs' nt,
      stateInterp (GF := GF) σ₁ ns (obs ++ obs') nt ={E,∅}=∗
        ⌜stepList e₁ σ₁ ≠ []⌝ ∗
        ▷ ∀ e₂ σ₂, ⌜(e₂, σ₂) ∈ stepList e₁ σ₁⌝ -∗ £ 1 ={∅,E}=∗
          stateInterp (GF := GF) σ₂ (ns + 1) obs' nt ∗
          WP e₂ @ s; E {{ Φ }})
    ⊢ WP e₁ @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_step h
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  imod H $$ Hσ with ⟨%hne, Hnext⟩
  imodintro
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    cases hls : stepList e₁ σ₁ with
    | nil => exact absurd hls hne
    | cons p _ =>
      refine ⟨[], p.1, p.2, [], ?_⟩
      change (p.1, p.2) ∈ stepList e₁ σ₁
      rw [hls]; simp
  iintro !> %e₂ %σ₂ %eₜ %hstep Hcred
  cases obs with
  | cons _ _ => exact False.elim hstep
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hstep
    | nil =>
      have hmem : (e₂, σ₂) ∈ stepList e₁ σ₁ := hstep
      imod Hnext $$ %e₂ %σ₂ %hmem Hcred with ⟨Hσ', Hwp'⟩
      imodintro
      isplitl [Hσ']
      · rw [List.length_nil, Nat.add_zero]; iexact Hσ'
      · isplitl [Hwp']
        · iexact Hwp'
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_step_det_pure {e e' : ExecExpr}
    (hnone : execToVal e = none)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → stepList e σ = [(e', σ)]) :
    ▷ WP e' @ s; E {{ Φ }} ⊢ WP e @ s; E {{ Φ }} := by
  iintro Hwp
  iapply wp_lift_step hnone
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hlist := hstep σ₁ hp hc
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], e', σ₁, [], by change (e', σ₁) ∈ stepList e σ₁; rw [hlist]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList e σ₁ at hs
      rw [hlist, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hwp]
        · iexact Hwp
        · simp only [BigOpL.bigOpL_nil]; itrivial

-- =========================================================================
-- Section 2: Pure Expression & Pointer Arithmetic Rules
-- =========================================================================

theorem wp_term_val (a : Activation) (v : Val) (ks : List Frame) :
    ▷ WP (finish v ks) @ s; E {{ Φ }} ⊢ WP (ExecExpr.expr a (.val v) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_localAddr (a : Activation) (did : DeclId) (ks : List Frame)
    (fdef : FunDef) (aid : AllocId) (ty : CType)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a did = some aid)
    (hty : lookupDeclType fdef did = some ty) :
    ▷ WP (finish (.ofPtr (initialDeclaredPtr aid ty)) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.localAddr did) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hslot, hty])

theorem wp_term_globalAddr (a : Activation) (name : String) (ty : CType) (ks : List Frame)
    (g : GlobalDef) (hg : lookupGlobal G.prog name = some g) :
    ▷ WP (finish (.ofPtr (initialDeclaredPtr (.global name) ty)) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.globalAddr name ty) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hg])

theorem wp_term_unOp (a : Activation) (op : UnOp) (τi : IntType) (e1 : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a e1 (.expr a (.unOp op τi) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.unOp op τi e1) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_binOp (a : Activation) (op : BinOp) (τi : IntType) (e1 e2 : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.unseqInit (.expr a e1 []) (.expr a e2 []) (.expr a (.binOpJoin op τi) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.binOp op τi e1 e2) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_load (a : Activation) (τ : CType) (e1 : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a e1 (.expr a (.load τ) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.load τ e1) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_store (a : Activation) (τ : CType) (ep ev : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.unseq (.expr a ep []) (.expr a ev []) .empty .empty ks .empty .empty (some (a, τ))) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.store τ ep ev) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_free (a : Activation) (e1 : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a e1 (.expr a .free :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.free e1) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_call (a : Activation) (fn : Term)
    (sig? : Option (CType × List CType)) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a fn (.expr a (.callFn sig? []) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.call fn [] sig?) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_call_args (a : Activation) (fn : Term) (a0 : Term) (rest : List Term)
    (sig? : Option (CType × List CType)) (ks : List Frame) :
    ▷ WP (ExecExpr.unseqInit (.expr a fn []) (.expr a (mkUnseqArgs (a0 :: rest)) [])
            (.expr a (.callTuple sig? (a0 :: rest).length) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.call fn (a0 :: rest) sig?) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_ite (a : Activation) (c t f : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a c (.expr a (.ite t f) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.ite c t f) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_term_seq (a : Activation) (e1 e2 : Term) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a e1 (.expr a (.seq e2) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.expr a (.seq e1 e2) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_resume_unOp (a : Activation) (op : UnOp) (τi : IntType) (v v' : Val) (ks : List Frame)
    (heval : ∀ σ : State, evalTermUnOp G.prog.tagEnv σ.mem op τi v = .ok v') :
    ▷ WP (finish v' ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.unOp op τi)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, stepResumeExpr, hp, heval σ])

theorem wp_resume_binOpJoin (a : Activation) (op : BinOp) (τi : IntType) (v1 v2 v' : Val)
    (ks : List Frame) (heval : evalTermBinOp op τi v1 v2 = .ok v') :
    ▷ WP (finish v' ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.binOpJoin op τi)) (.tuple [v1, v2]) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => by
    simp only [stepList, stepsTagged, stepResumeExpr, heval, List.map_cons, List.map_nil])

theorem wp_resume_convInt (a : Activation) (dst : IntType) (src : IntType) (n : Int)
    (ks : List Frame) (hnb : dst.rank ≠ .bool) :
    ▷ WP (finish (.ofInt dst (C11.convInt dst n)) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.convInt dst)) (.ofInt src n) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => by
    have hb : (dst.rank == .bool) = false := by cases h : dst.rank <;> simp_all
    simp [stepList, stepsTagged, stepResumeExpr, hb, valAsInt?, Val.ofInt])

theorem wp_resume_ite_true (a : Activation) (t f : Term) (v : Val) (ks : List Frame)
    (ht : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok true) :
    ▷ WP (ExecExpr.expr a t ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.ite t f)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, stepResumeExpr, hp, ht σ])

theorem wp_resume_ite_false (a : Activation) (t f : Term) (v : Val) (ks : List Frame)
    (hf : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok false) :
    ▷ WP (ExecExpr.expr a f ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.ite t f)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, stepResumeExpr, hp, hf σ])

theorem wp_resume_seq (a : Activation) (e2 : Term) (v : Val) (ks : List Frame) :
    ▷ WP (ExecExpr.expr a e2 ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.seq e2)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

-- =========================================================================
-- Section 3: Memory Rules (Strict Load, Store, Establish, Malloc, Free, Memcpy)
-- =========================================================================

private theorem requireLive_eq_ok {m : MemState} {aid : AllocId} {am : AllocMeta}
    (hlive : m.life.get? aid = some .live) (hinfo : m.info.get? aid = some am) :
    requireLive m aid = .ok am := by
  unfold requireLive
  rw [hlive, hinfo]

private theorem initialHeapPtr_aid_eq {a1 a2 : AllocId} {p1 p2 : Option CType} {s1 s2 : Nat}
    (h : initialHeapPtr a1 p1 s1 = initialHeapPtr a2 p2 s2) : a1 = a2 := by
  cases p1 <;> cases p2 <;> simp [initialHeapPtr] at h <;> exact h.1

private theorem initialDeclaredPtr_aid_eq {a1 a2 : AllocId} {t1 t2 : CType}
    (h : initialDeclaredPtr a1 t1 = initialDeclaredPtr a2 t2) : a1 = a2 := by
  simp [initialDeclaredPtr] at h; exact h.1

private theorem decodeObj_unspec_eq {te : TagEnv} {τ τ' : CType} {bs : List MemByte}
    (h : decodeObj te τ bs = some (.unspecified τ')) : τ' = τ := by
  unfold decodeObj at h
  cases hf : typeDepth te τ with
  | zero => simp [hf, decodeObjAux] at h
  | succ f =>
    rw [hf] at h
    cases τ with
    | int τi =>
      simp only [decodeObjAux, decodeInt] at h
      split at h
      · cases h
      · cases he : extractBytes bs with
        | some raw =>
          rw [he] at h; dsimp only at h
          split at h <;> cases h
        | none =>
          rw [he] at h; dsimp only at h
          split at h
          · injection h with h; exact (LoadedVal.unspecified.inj h).symm
          · split at h
            · split at h <;> cases h
            · cases h
    | ptr q pt =>
      simp only [decodeObjAux, decodePtrTyped] at h
      split at h
      · split at h <;> simp at h
      · cases h
      · split at h
        · injection h with h; exact (LoadedVal.unspecified.inj h).symm
        · cases h
    | byte =>
      simp only [decodeObjAux] at h
      split at h <;> simp_all
    | array elem sz =>
      cases sz <;> simp only [decodeObjAux] at h
      · cases h
      · split at h
        · simp [Option.map] at h; split at h <;> cases h
        · cases h
    | struct tag =>
      simp only [decodeObjAux] at h
      cases ht : lookupTag te tag with
      | none => simp [ht] at h
      | some defn =>
        cases defn <;> simp [ht, Option.map] at h
        rcases h with ⟨_, h⟩
        split at h <;> cases h
    | union tag =>
      simp only [decodeObjAux] at h
      cases ht : lookupTag te tag with
      | none => simp [ht] at h
      | some defn =>
        cases defn <;> simp [ht] at h
        rcases h with ⟨_, h⟩
        by_cases hall : (∀ x ∈ bs, x = MemByte.unspec)
        · rw [ite_eq_left hall] at h; exact (LoadedVal.unspecified.inj (Option.some.inj h)).symm
        · rw [ite_eq_right hall] at h
          split at h
          · simp [Option.map] at h; split at h <;> cases h
          · cases h
    | _ => simp [decodeObjAux] at h

private theorem validTypedAccess_loadObj {te : TagEnv} {strict : Bool} {m : MemState}
    {am : AllocMeta} {Eeff : EffTypeState} {p : PtrVal} {τ : CType}
    {aid : AllocId} {off : Nat} {bs : List MemByte} {v : LoadedVal}
    (hvta : validTypedAccess te am Eeff p τ aid off)
    (hinfo : m.info.get? aid = some am)
    (hlive : m.life.get? aid = some .live)
    (heff : m.effective.get? aid = some Eeff)
    (hlen : bs.length = sizeof te τ)
    (hread : readBytesFromHeap m.heap aid off bs.length = some bs)
    (hdec : decodeObj te τ bs = some v)
    (hspec : isNonCharScalar τ = true → ∃ ov, v = .specified ov) :
    loadObj te strict m p τ = .ok v := by
  cases p with
  | null | funPtr _ | wild _ => exact False.elim hvta
  | obj a dom idx =>
    obtain ⟨ha, di, hdom, hlt, _, hoff, hbd, halign, hcompat⟩ := hvta
    subst ha
    have hreq : requireLive m a = .ok am := requireLive_eq_ok hlive hinfo
    have hstride_pos : di.stride > 0 := resolveDomain_stride_pos hdom
    have hstride_ne : (di.stride == 0) = false := by
      cases hst : di.stride <;> simp_all
    have hnotGt : ¬ (idx ≥ di.count) := by omega
    have hszNe : (sizeof te τ == 0) = false := by
      cases hs : sizeof te τ <;> simp_all
    have hnotOob : ¬ (off + sizeof te τ > am.size) := by omega
    have hal : (off % max 1 (alignof te τ) != 0) = false := by simp [halign]
    have hce : checkEffectiveRead te strict m a (accessPathOf dom idx) off τ = .ok () := by
      unfold checkEffectiveRead
      by_cases hs : (!strict || isCharacterType τ) = true
      · simp [hs]
      · simp only [hs, Bool.false_eq_true, ↓reduceIte, heff]
        rcases hcompat with hchar | hroot
        · simp [hchar] at hs
        · cases Eeff with
          | untyped => exact False.elim hroot
          | declared root | planned root | established root =>
            obtain ⟨subOff, subTy, hres, hsubOff, hsubSz, hcmp⟩ := hroot
            simp [resolveEffSubobj, hres, hsubOff, hcmp]
    unfold loadObj
    simp only [hreq, hdom, bind, Except.bind, hnotGt, ↓reduceIte, hszNe,
      ← hoff, hnotOob, hal, Bool.false_eq_true, hce]
    rw [← hlen, hread]; dsimp only; rw [hdec]
    cases hv : v with
    | unspecified τ' =>
      have hτeq : τ' = τ := decodeObj_unspec_eq (hv ▸ hdec)
      have hns : isNonCharScalar τ = false := by
        cases h : isNonCharScalar τ with
        | false => rfl
        | true =>
          obtain ⟨ov, hov⟩ := hspec h
          rw [hv] at hov; cases hov
      simp [hns, hτeq]
    | specified _ => rfl

/-- Strictly aliased load rule (works even when `G.cfg.strictAliasing = true`).
    Uses `ghost_lookup_slice` (does not require `γlife`). -/
theorem wp_load_strict (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (q : Qp) (v : LoadedVal) (ks : List Frame)
    (hdec_of_rep : ∀ bs, bs.length = sizeof G.prog.tagEnv τ →
      Represents G.prog.tagEnv τ bs v → decodeObj G.prog.tagEnv τ bs = some v)
    (hspec : isNonCharScalar τ = true → ∃ ov, v = .specified ov) :
    PointsTo (GF := GF) am Eeff p τ q v -∗
    ▷ (PointsTo am Eeff p τ q v -∗ WP (finish (.loaded v) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load τ)) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  iintro Hpt Hcont
  unfold PointsTo
  icases Hpt with ⟨%aid, %off, %bs, %⟨hvta, hlen, hrep⟩, Hslice⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have hne : bs.length > 0 := by
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj _ _ _ => obtain ⟨_, _, _, _, hsz, _⟩ := hvta; omega
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, hread⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hdec : decodeObj G.prog.tagEnv τ bs = some v := hdec_of_rep bs hlen hrep
  have hload : loadObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ = .ok v := by
    rw [hp, hc]
    exact validTypedAccess_loadObj hvta hinfo hlive heff hlen hread hdec hspec
  have hstep : stepList (.resume (.expr a (.load τ)) (.ofPtr p) ks) σ₁ =
      [(finish (.loaded v) ks, σ₁)] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hload]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.loaded v) ks, σ₁, [], by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont Hslice]
        · iapply Hcont
          iexists aid, off, bs
          isplitr
          · ipureintro; exact ⟨hvta, hlen, hrep⟩
          · iexact Hslice
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_load_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (ks : List Frame) :
    PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    ▷ (PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗
        WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr p) ks) @ s; E {{ Φ }} :=
  wp_load_strict a am Eeff p (.int τi) q (.specified (.int τi n)) ks
    (fun _ _ hrep => decodeObj_of_Represents_int hrep)
    (fun _ => ⟨.int τi n, rfl⟩)

theorem wp_load_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : C11.Qualifiers) (pt : CType) (q : Qp) (ks : List Frame) :
    PointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    ▷ (PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
        WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) ks) @ s; E {{ Φ }} :=
  wp_load_strict a am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) ks
    (fun _ _ hrep => decodeObj_of_Represents_ptr hrep)
    (fun _ => ⟨.ptr tgt, rfl⟩)

/-- Chaining writable store rule: preserves `am`, `Eeff`, and `am.readOnly = false`. -/
theorem wp_store_compat (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte) (ks : List Frame)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep_new : Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off τ = .ok Eeff) :
    WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    ▷ (WritablePointsTo am Eeff p τ 1 newV -∗
        WP (finish (.loaded newV) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) @ s; E {{ Φ }} := by
  unfold WritablePointsTo PointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  icases Hpt with ⟨%aid, %off, %oldBs, %⟨hvta, hlen_old, _⟩, Hslice⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have hne : oldBs.length > 0 := by
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj _ _ _ => obtain ⟨_, _, _, _, hsz, _⟩ := hvta; omega
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hsameLen : oldBs.length = newBs.length := by rw [hlen_old, hlen_new]
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid off newBs
    effective := σ₁.mem.effective.insert aid Eeff }
  have hmemEq : σ₁.mem.effective.insert aid Eeff = σ₁.mem.effective := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
    by_cases hk : aid = k
    · subst hk; rw [ext_get?_insert_self, heff]
    · rw [ext_get?_insert_ne _ _ hk]
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ newV = .ok mem' := by
    rw [hp, hc]
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj a' dom idx =>
      obtain ⟨ha, di, hdom, hlt, hsz_pos, hoff, hbd', halign, _⟩ := hvta
      subst ha
      have hce := hstore_eff σ₁ a' dom idx off rfl ⟨di, hdom, hoff⟩ heff
      have hnc := hnotConst a' dom idx rfl
      have hreq : requireLive σ₁.mem a' = .ok am := requireLive_eq_ok hlive hinfo
      have hstride_pos : di.stride > 0 := resolveDomain_stride_pos hdom
      have hszNe : (sizeof G.prog.tagEnv τ == 0) = false := by
        cases hsz : sizeof G.prog.tagEnv τ <;> simp_all
      have hnotGt : ¬ (idx ≥ di.count) := by omega
      have hnotOob : ¬ (off + sizeof G.prog.tagEnv τ > am.size) := by omega
      have hal : (off % max 1 (alignof G.prog.tagEnv τ) != 0) = false := by simp [halign]
      unfold storeObj
      simp only [hreq, hdom, hro, hnc, bind, Except.bind, hnotGt, ↓reduceIte, hszNe,
        Bool.false_eq_true, Bool.or_false, ← hoff, hnotOob, hal, hce, henc, hlen_new]
      simp [mem']
  have hstep : stepList (.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) σ₁ =
      [(finish (.loaded newV) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, valAsLoaded?, Val.ofPtr,
      Footprint.conflicts, Footprint.empty, hstore]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_storeObj hwf (by rw [← hp]; exact hstore)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.loaded newV) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imod ghost_update_slice_bytes hsameLen $$ Hh Hslice with ⟨Hh', Hslice'⟩
      imodintro
      have hEffEq : expandEffective mem' = expandEffective σ₁.mem := by
        dsimp only [mem']
        rw [hmemEq]
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro loc
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
            get?_expandEffective, get?_expandEffective]
      isplitl [Hh' Hi Hl Ha He]
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        rw [hEffEq]; dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem aid Eeff _]
        iframe Hh' Hi Hl Ha He
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hslice']
        · iapply Hcont
          isplitr
          · ipureintro; exact hro
          · iexists aid, off, newBs
            isplitr
            · ipureintro; exact ⟨hvta, hlen_new, hrep_new⟩
            · iexact Hslice'
        · simp only [BigOpL.bigOpL_nil]; itrivial

private theorem Slice_equiv {aid : AllocId} {off : Nat} {q : Qp} {am : AllocMeta}
    {E : EffTypeState} {bs : List MemByte} :
    Slice (GF := GF) aid off q am E bs ⊣⊢
      allocInfo aid am ∗
      rawBytes aid off (.own q) bs ∗
      accessPts aid off bs.length (.own q) (accessPermOf am) ∗
      effTypePts aid off bs.length (.own q) E := by
  unfold Slice
  exact .rfl

/-- Whole-object heap type establishment rule: transitions a full writable
    `.planned τ` or `.untyped` slice into `.established τ`. -/
theorem wp_store_establish (a : Activation) (aid : AllocId) (am : AllocMeta)
    (Eold : EffTypeState) (p : PtrVal) (τ : CType)
    (oldBs newBs : List MemByte) (newV : LoadedVal) (ks : List Frame)
    (hro : am.readOnly = false)
    (holdLen : oldBs.length = am.size)
    (hsz_eq : sizeof G.prog.tagEnv τ = am.size)
    (hsz_pos : am.size > 0)
    (halign : max 1 (alignof G.prog.tagEnv τ) ≤ am.align)
    (hnotChar : isCharacterType τ = false)
    (hp_eq : p = .obj aid (.single τ []) 0 ∨ p = .obj aid (.raw am.size) 0)
    (hEold : Eold = .planned τ ∨ Eold = .untyped)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = am.size) :
    Slice (GF := GF) aid 0 1 am Eold oldBs -∗
    ▷ (Slice aid 0 1 am (.established τ) newBs -∗
        WP (finish (.loaded newV) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) @ s; E {{ Φ }} := by
  iintro Hslice Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice (by omega) $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hsameLen : oldBs.length = newBs.length := by rw [holdLen, hlen_new]
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 newBs
    effective := σ₁.mem.effective.insert aid (.established τ) }
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ newV = .ok mem' := by
    rw [hp, hc]
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    have hnotOob : ¬ (am.size > am.size) := by omega
    have hzeroMod : (0 % max 1 (alignof G.prog.tagEnv τ) != 0) = false := by simp
    have hszNe : (am.size == 0) = false := by cases hsz : am.size <;> simp_all
    have hcond : (am.size > 0 && am.size ≤ am.size && max 1 (alignof G.prog.tagEnv τ) ≤ am.align) = true := by
      simp [hsz_pos, halign]
    rcases hp_eq with rfl | rfl
    · have hce : checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am [] 0 τ =
          .ok (.established τ) := by
        unfold checkEffectiveWrite
        rw [heff]
        rcases hEold with rfl | rfl <;>
          simp [hnotChar, hsz_eq, hsz_pos, halign]
      have hnc : pathIsConst G.prog.tagEnv am.origin [] = false := by
        cases ho : am.origin with
        | declared root => simp [pathIsConst, pathIsConst.go]
        | heap plan => cases plan <;> simp [pathIsConst, pathIsConst.go]
      unfold storeObj
      simp only [hreq, resolveDomain, resolvePath, resolvePath.go, accessPathOf, hro, hnc, hsz_eq,
        hsz_pos, hszNe, henc, hlen_new, mem', bind, Except.bind,
        ↓reduceIte, Bool.false_eq_true, Bool.or_false, Nat.zero_mul, Nat.zero_add,
        hzeroMod, hce, hnotOob, bne_self_eq_false]
      simp
    · have hce : checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am [] 0 τ =
          .ok (.established τ) := by
        unfold checkEffectiveWrite
        rw [heff]
        rcases hEold with rfl | rfl <;>
          simp [hnotChar, hsz_eq, hsz_pos, halign]
      have hnc : pathIsConst G.prog.tagEnv am.origin [] = false := by
        cases ho : am.origin with
        | declared root => simp [pathIsConst, pathIsConst.go]
        | heap plan => cases plan <;> simp [pathIsConst, pathIsConst.go]
      unfold storeObj
      simp only [hreq, resolveDomain, accessPathOf, hro, hnc, hsz_eq, hsz_pos, hszNe,
        hzeroMod, hce, henc, hlen_new, mem', bind, Except.bind,
        ↓reduceIte, Bool.false_eq_true, Bool.or_false]
      simp [hnotOob]; omega
  have hstep : stepList (.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) σ₁ =
      [(finish (.loaded newV) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, valAsLoaded?, Val.ofPtr,
      Footprint.conflicts, Footprint.empty, hstore]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_storeObj hwf (by rw [← hp]; exact hstore)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.loaded newV) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      unfold Slice
      icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
      imod ghost_update_slice_bytes hsameLen $$ Hh [Hinfo Hbs Hacc Heff] with ⟨Hh', Hslice'⟩
      · unfold Slice; iframe Hinfo Hbs Hacc Heff
      icases (Slice_equiv).mp $$ Hslice' with ⟨_, Hbs', Hacc', Heff'⟩
      imod ghost_update_eff_whole (E2 := .established τ) (h := writeBytesToHeap σ₁.mem.heap aid 0 newBs)
        hinfo hlive $$ He [Heff'] with ⟨He', Heff''⟩
      · rw [← hlen_new]; iexact Heff'
      imodintro
      isplitl [Hh' Hi Hl Ha He']
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem aid (.established τ) _]
        iframe Hh' Hi Hl Ha He'
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hbs' Hacc' Heff'']
        · iapply Hcont
          rw [hlen_new]
          iframe Hinfo Hbs' Hacc' Heff''
        · simp only [BigOpL.bigOpL_nil]; itrivial

private theorem effTypePts_append {aid : AllocId} {start n m : Nat} {dq : DFrac} {E : EffTypeState} :
    effTypePts (GF := GF) aid start (n + m) dq E ⊣⊢
    effTypePts (GF := GF) aid start n dq E ∗ effTypePts (GF := GF) aid (start + n) m dq E := by
  induction n generalizing start with
  | zero =>
    simp only [Nat.zero_add, effTypePts]
    exact emp_sep.symm
  | succ k ih =>
    simp only [Nat.succ_add, effTypePts]
    have heq : start + 1 + k = start + (k + 1) := by omega
    constructor
    · iintro ⟨H0, Hrest⟩
      icases (ih (start := start + 1)).mp $$ Hrest with ⟨H1, H2⟩
      rw [heq]
      iframe H0 H1 H2
    · iintro ⟨⟨H0, H1⟩, H2⟩
      isplitl [H0]; · iexact H0
      · iapply (ih (start := start + 1)).mpr
        isplitl [H1]; · iexact H1
        · rw [heq]; iexact H2

/-- Whole-block prefix establishment rule: allows establishing `.established τ`
    on a raw or planned heap allocation when `sizeof τ ≤ am.size`, updating the
    whole allocation's effective-type tokens while writing only the prefix bytes. -/
theorem wp_store_establish_prefix (a : Activation) (aid : AllocId) (am : AllocMeta)
    (Eold : EffTypeState) (τ : CType) (oldBs newBs : List MemByte) (newV : LoadedVal)
    (ks : List Frame)
    (hro : am.readOnly = false)
    (hsz_le : sizeof G.prog.tagEnv τ ≤ am.size)
    (hsz_pos : sizeof G.prog.tagEnv τ > 0)
    (holdLen : oldBs.length = sizeof G.prog.tagEnv τ)
    (halign : max 1 (alignof G.prog.tagEnv τ) ≤ am.align)
    (hnotChar : isCharacterType τ = false)
    (hEold : Eold = .planned τ ∨ Eold = .untyped)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (p : PtrVal) (hp_eq : p = .obj aid (.single τ []) 0 ∨ p = .obj aid (.raw am.size) 0) :
    Slice (GF := GF) aid 0 1 am Eold oldBs -∗
    effTypePts (GF := GF) aid (sizeof G.prog.tagEnv τ) (am.size - sizeof G.prog.tagEnv τ) (.own 1) Eold -∗
    ▷ (Slice aid 0 1 am (.established τ) newBs -∗
        effTypePts aid (sizeof G.prog.tagEnv τ) (am.size - sizeof G.prog.tagEnv τ) (.own 1) (.established τ) -∗
        WP (finish (.loaded newV) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) @ s; E {{ Φ }} := by
  iintro Hslice HeffTail Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have hne : oldBs.length > 0 := by omega
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hsameLen : oldBs.length = newBs.length := by rw [holdLen, hlen_new]
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 newBs
    effective := σ₁.mem.effective.insert aid (.established τ) }
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ newV = .ok mem' := by
    rw [hp, hc]
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    have hnotOob : ¬ (sizeof G.prog.tagEnv τ > am.size) := by omega
    have hzeroMod : (0 % max 1 (alignof G.prog.tagEnv τ) != 0) = false := by simp
    have hszNe : (sizeof G.prog.tagEnv τ == 0) = false := by
      cases h : sizeof G.prog.tagEnv τ <;> simp_all
    have hce : checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am [] 0 τ =
        .ok (.established τ) := by
      unfold checkEffectiveWrite
      rw [heff]
      rcases hEold with rfl | rfl <;>
        simp [hnotChar, hsz_le, hsz_pos, halign]
    have hnc : pathIsConst G.prog.tagEnv am.origin [] = false := by
      cases ho : am.origin with
      | declared root => simp [pathIsConst, pathIsConst.go]
      | heap plan => cases plan <;> simp [pathIsConst, pathIsConst.go]
    rcases hp_eq with rfl | rfl
    · unfold storeObj
      simp only [hreq, resolveDomain, resolvePath, resolvePath.go, accessPathOf, hro, hnc,
        hsz_pos, hszNe, henc, hlen_new, mem', bind, Except.bind,
        ↓reduceIte, Bool.false_eq_true, Bool.or_false, Nat.zero_mul, Nat.zero_add,
        hzeroMod, hce, bne_self_eq_false]
      simp [hnotOob]
    · unfold storeObj
      have hamPos : 0 < am.size := by omega
      have hamNe : am.size ≠ 0 := by omega
      simp only [hreq, resolveDomain, accessPathOf, hro, hnc,
        hszNe, henc, hlen_new, mem', bind, Except.bind,
        ↓reduceIte, Bool.false_eq_true, Bool.or_false,
        hzeroMod, hce, bne_self_eq_false, hamPos]
      simp [hnotOob, hamNe]
  have hstep : stepList (.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded newV]) ks) σ₁ =
      [(finish (.loaded newV) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, valAsLoaded?, Val.ofPtr,
      Footprint.conflicts, Footprint.empty, hstore]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_storeObj hwf (by rw [← hp]; exact hstore)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.loaded newV) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      unfold Slice
      icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
      imod ghost_update_slice_bytes hsameLen $$ Hh [Hinfo Hbs Hacc Heff] with ⟨Hh', Hslice'⟩
      · unfold Slice; iframe Hinfo Hbs Hacc Heff
      icases (Slice_equiv).mp $$ Hslice' with ⟨_, Hbs', Hacc', Heff'⟩
      have hsplit : sizeof G.prog.tagEnv τ + (am.size - sizeof G.prog.tagEnv τ) = am.size := by omega
      ihave HeffAll : effTypePts (GF := GF) aid 0 am.size (.own 1) Eold $$ [Heff' HeffTail]
      · have happ := (effTypePts_append (GF := GF) (aid := aid) (start := 0)
          (n := sizeof G.prog.tagEnv τ) (m := am.size - sizeof G.prog.tagEnv τ)
          (dq := .own 1) (E := Eold)).mpr
        rw [hsplit, Nat.zero_add] at happ
        iapply happ
        isplitl [Heff']
        · rw [hlen_new]; iexact Heff'
        · iexact HeffTail
      imod ghost_update_eff_whole (E2 := .established τ) (h := writeBytesToHeap σ₁.mem.heap aid 0 newBs)
        hinfo hlive $$ He HeffAll with ⟨He', HeffAll'⟩
      have hsplit_eq : effTypePts (GF := GF) aid 0 am.size (.own 1) (.established τ) ⊢
          effTypePts (GF := GF) aid 0 (sizeof G.prog.tagEnv τ) (.own 1) (.established τ) ∗
          effTypePts (GF := GF) aid (sizeof G.prog.tagEnv τ) (am.size - sizeof G.prog.tagEnv τ) (.own 1) (.established τ) := by
        have h := (effTypePts_append (GF := GF) (aid := aid) (start := 0)
          (n := sizeof G.prog.tagEnv τ) (m := am.size - sizeof G.prog.tagEnv τ)
          (dq := .own 1) (E := .established τ)).mp
        rw [hsplit, Nat.zero_add] at h
        exact h
      ihave ⟨HeffHead', HeffTail'⟩ :
          effTypePts (GF := GF) aid 0 (sizeof G.prog.tagEnv τ) (.own 1) (.established τ) ∗
          effTypePts (GF := GF) aid (sizeof G.prog.tagEnv τ) (am.size - sizeof G.prog.tagEnv τ) (.own 1) (.established τ) $$ [HeffAll']
      · iapply hsplit_eq $$ HeffAll'
      imodintro
      isplitl [Hh' Hi Hl Ha He']
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem aid (.established τ) _]
        iframe Hh' Hi Hl Ha He'
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hbs' Hacc' HeffHead' HeffTail']
        · iapply Hcont $$ [Hbs' Hacc' HeffHead'] HeffTail'
          rw [hlen_new]
          iframe Hinfo Hbs' Hacc' HeffHead'
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Writable store rule for the `.unseq` join emitted by `Term.store`. -/
theorem wp_store_unseq_val (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (oldV newV : LoadedVal) (newBs : List MemByte)
    (hl hr pl pr : Footprint) (ks : List Frame)
    (hnoConf : Footprint.conflicts { reads := [], writes := (pl.union pr).writes }
      (accessWriteEffect G.prog.tagEnv p τ).exposed = false)
    (hnotConst : ∀ aid dom idx, p = .obj aid dom idx →
      pathIsConst G.prog.tagEnv am.origin (accessPathOf dom idx) = false)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep_new : Represents G.prog.tagEnv τ newBs newV)
    (hstore_eff : ∀ (σ₁ : State) aid dom idx off,
      p = .obj aid dom idx →
      (∃ di, resolveDomain G.prog.tagEnv dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? aid = some Eeff →
      checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing σ₁.mem aid am
        (accessPathOf dom idx) off τ = .ok Eeff) :
    WritablePointsTo (GF := GF) am Eeff p τ 1 oldV -∗
    ▷ (WritablePointsTo am Eeff p τ 1 newV -∗
        WP (finish (.loaded newV) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.unseq (.val (.ofPtr p)) (.val (.loaded newV)) hl hr ks pl pr (some (a, τ))) @ s; E {{ Φ }} := by
  unfold WritablePointsTo PointsTo
  iintro ⟨%hro, Hpt⟩ Hcont
  icases Hpt with ⟨%aid, %off, %oldBs, %⟨hvta, hlen_old, _⟩, Hslice⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have hne : oldBs.length > 0 := by
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj _ _ _ => obtain ⟨_, _, _, _, hsz, _⟩ := hvta; omega
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hsameLen : oldBs.length = newBs.length := by rw [hlen_old, hlen_new]
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid off newBs
    effective := σ₁.mem.effective.insert aid Eeff }
  have hmemEq : σ₁.mem.effective.insert aid Eeff = σ₁.mem.effective := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
    by_cases hk : aid = k
    · subst hk; rw [ext_get?_insert_self, heff]
    · rw [ext_get?_insert_ne _ _ hk]
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ newV = .ok mem' := by
    rw [hp, hc]
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj a' dom idx =>
      obtain ⟨ha, di, hdom, hlt, hsz_pos, hoff, hbd', halign, _⟩ := hvta
      subst ha
      have hce := hstore_eff σ₁ a' dom idx off rfl ⟨di, hdom, hoff⟩ heff
      have hnc := hnotConst a' dom idx rfl
      have hreq : requireLive σ₁.mem a' = .ok am := requireLive_eq_ok hlive hinfo
      have hstride_pos : di.stride > 0 := resolveDomain_stride_pos hdom
      have hszNe : (sizeof G.prog.tagEnv τ == 0) = false := by
        cases hsz : sizeof G.prog.tagEnv τ <;> simp_all
      have hnotGt : ¬ (idx ≥ di.count) := by omega
      have hnotOob : ¬ (off + sizeof G.prog.tagEnv τ > am.size) := by omega
      have hal : (off % max 1 (alignof G.prog.tagEnv τ) != 0) = false := by simp [halign]
      unfold storeObj
      simp only [hreq, hdom, hro, hnc, bind, Except.bind, hnotGt, ↓reduceIte, hszNe,
        Bool.false_eq_true, Bool.or_false, ← hoff, hnotOob, hal, hce, henc, hlen_new]
      simp [mem']
  have hstep : stepList (.unseq (.val (.ofPtr p)) (.val (.loaded newV)) hl hr ks pl pr (some (a, τ))) σ₁ =
      [(finish (.loaded newV) ks, { σ₁ with mem := mem' })] := by
    simp only [stepList, stepsTagged, valAsPtr?, valAsLoaded?, Val.ofPtr,
      hp, hc, hnoConf, Bool.false_eq_true, ↓reduceIte]
    rw [← hp, ← hc]
    simp [hstore]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_storeObj hwf (by rw [← hp]; exact hstore)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.loaded newV) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imod ghost_update_slice_bytes hsameLen $$ Hh Hslice with ⟨Hh', Hslice'⟩
      imodintro
      have hEffEq : expandEffective mem' = expandEffective σ₁.mem := by
        dsimp only [mem']
        rw [hmemEq]
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro loc
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
            get?_expandEffective, get?_expandEffective]
      isplitl [Hh' Hi Hl Ha He]
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        rw [hEffEq]; dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem aid Eeff _]
        iframe Hh' Hi Hl Ha He
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hslice']
        · iapply Hcont
          isplitr; · ipureintro; exact hro
          · iexists aid, off, newBs; isplitr; · ipureintro; exact ⟨hvta, hlen_new, hrep_new⟩
            · iexact Hslice'
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Value join step for an unsequenced pair (`storeTarget? = none`). -/
theorem wp_unseq_none_val (v1 v2 : Val) (hl hr pl pr : Footprint) (ks : List Frame) :
    ▷ WP (finish (.tuple [v1, v2]) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.unseq (.val v1) (.val v2) hl hr ks pl pr none) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

/-- Nondeterministic typed `malloc` rule: verifies BOTH NULL return and fresh allocation.
    Uses additive conjunction `∧` so both branches receive the caller's full spatial context. -/
theorem wp_malloc_nondet (a : Activation) (τ : CType) (sz al : Nat) (ks : List Frame)
    (hsz : sz > 0) (hal : al > 0)
    (hτpos : sizeof G.prog.tagEnv τ > 0)
    (hfit : sizeof G.prog.tagEnv τ ≤ sz)
    (halign : max 1 (alignof G.prog.tagEnv τ) ≤ al) :
    ▷ (WP (finish (.ofPtr .null) ks) @ s; E {{ Φ }} ∧
       (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
          ⌜p = initialHeapPtr aid (some τ) sz ∧ am.duration = .allocated ∧
           am.origin = .heap (some τ) ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
          malloced (GF := GF) p τ -∗
          Slice (GF := GF) aid 0 1 am (.planned τ) (List.replicate sz .unspec) -∗
          WP (finish (.ofPtr p) ks) @ s; E {{ Φ }})) -∗
    WP (ExecExpr.expr a (.malloc (some τ) sz al) ks) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let aid : AllocId := .heap σ₁.mem.nextHeap
  let p : PtrVal := initialHeapPtr aid (some τ) sz
  let am : AllocMeta := {
    duration := .allocated, origin := .heap (some τ),
    size := sz, align := al, readOnly := false }
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 (List.replicate sz .unspec)
    info := σ₁.mem.info.insert aid am
    life := σ₁.mem.life.insert aid .live
    effective := σ₁.mem.effective.insert aid (.planned τ)
    nextHeap := σ₁.mem.nextHeap + 1 }
  have hsz_ne : (sz == 0) = false := by cases sz <;> simp at hsz ⊢
  have hm : mallocHeap σ₁.prog.tagEnv σ₁.mem (some τ) sz al = .ok (aid, p, mem') := by
    rw [hp]
    simp [mallocHeap, hsz_ne,
      show (sizeof G.prog.tagEnv τ == 0) = false from by cases h : sizeof G.prog.tagEnv τ <;> simp_all,
      show (al == 0) = false from by cases al <;> simp at hal ⊢,
      show ¬ (sizeof G.prog.tagEnv τ > sz) by omega,
      show ¬ (max 1 (alignof G.prog.tagEnv τ) > al) by omega,
      aid, p, am, mem']
  have hfresh : σ₁.mem.info.get? aid = none := by
    cases hg : σ₁.mem.info.get? aid with
    | none => rfl
    | some _ =>
      have hlt := hwf.counters_fresh aid (by rw [hg]; rfl)
      simp [aid, C11.allocLtCounters] at hlt
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_mallocHeap hwf (by rw [← hp]; exact hm)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    refine ⟨[], finish (.ofPtr p) ks, { σ₁ with mem := mem' }, [], ?_⟩
    change _ ∈ stepList _ _
    simp only [stepList, stepsTagged, hsz_ne, Bool.false_eq_true, ↓reduceIte, hm]
    cases σ₁.cfg.nondetMalloc <;> simp
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      simp only [stepList, stepsTagged, hsz_ne, Bool.false_eq_true, ↓reduceIte, hm] at hs
      cases hnd : σ₁.cfg.nondetMalloc <;>
        simp only [hnd, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, _root_.or_false] at hs
      · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
        rw [he2, hσ2]
        imod Hclose
        ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
        · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
          iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
        imod ghost_alloc_fresh hfresh (by simp [am]) hwf' $$ Hs0 with ⟨Hs', Hlife, Hslice⟩
        imodintro
        isplitl [Hs']; · iexact Hs'
        · isplitl [H Hlife Hslice]
          · ihave Halloc : (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
                ⌜p = initialHeapPtr aid (some τ) sz ∧ am.duration = .allocated ∧
                 am.origin = .heap (some τ) ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
                malloced (GF := GF) p τ -∗
                Slice (GF := GF) aid 0 1 am (.planned τ) (List.replicate sz .unspec) -∗
                WP (finish (.ofPtr p) ks) @ s; E {{ Φ }}) $$ [H]
            · iapply BI.and_elim_r; iexact H
            icases (Slice_equiv).mp $$ Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
            iapply Halloc $$ %aid %p %am %⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ [Hlife] [Hbs Hacc Heff]
            · unfold malloced; iexists aid, am; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
              · iframe Hinfo Hlife
            · unfold Slice; iframe Hinfo Hbs Hacc Heff
          · simp only [BigOpL.bigOpL_nil]; itrivial
      · rcases hs with hnull | hok
        · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hnull
          rw [he2, hσ2]
          imod Hclose; imodintro
          isplitl [Hh Hi Hl Ha He]
          · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
            iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
          · isplitl [H]; · iapply BI.and_elim_l; iexact H
            · simp only [BigOpL.bigOpL_nil]; itrivial
        · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hok
          rw [he2, hσ2]
          imod Hclose
          ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
          · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
            iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
          imod ghost_alloc_fresh hfresh (by simp [am]) hwf' $$ Hs0 with ⟨Hs', Hlife, Hslice⟩
          imodintro
          isplitl [Hs']; · iexact Hs'
          · isplitl [H Hlife Hslice]
            · ihave Halloc : (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
                  ⌜p = initialHeapPtr aid (some τ) sz ∧ am.duration = .allocated ∧
                   am.origin = .heap (some τ) ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
                  malloced (GF := GF) p τ -∗
                  Slice (GF := GF) aid 0 1 am (.planned τ) (List.replicate sz .unspec) -∗
                  WP (finish (.ofPtr p) ks) @ s; E {{ Φ }}) $$ [H]
              · iapply BI.and_elim_r; iexact H
              icases (Slice_equiv).mp $$ Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
              iapply Halloc $$ %aid %p %am %⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ [Hlife] [Hbs Hacc Heff]
              · unfold malloced; iexists aid, am; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
                · iframe Hinfo Hlife
              · unfold Slice; iframe Hinfo Hbs Hacc Heff
            · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Nondeterministic untyped `malloc` rule (`plan? = none`).
    Uses additive conjunction `∧` so both branches receive the caller's full spatial context. -/
theorem wp_malloc_raw_nondet (a : Activation) (sz al : Nat) (ks : List Frame)
    (hsz : sz > 0) (hal : al > 0) :
    ▷ (WP (finish (.ofPtr .null) ks) @ s; E {{ Φ }} ∧
       (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
          ⌜p = initialHeapPtr aid none sz ∧ am.duration = .allocated ∧
           am.origin = .heap none ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
          mallocedRaw (GF := GF) p sz -∗
          Slice (GF := GF) aid 0 1 am .untyped (List.replicate sz .unspec) -∗
          WP (finish (.ofPtr p) ks) @ s; E {{ Φ }})) -∗
    WP (ExecExpr.expr a (.malloc none sz al) ks) @ s; E {{ Φ }} := by
  iintro H
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let aid : AllocId := .heap σ₁.mem.nextHeap
  let p : PtrVal := initialHeapPtr aid none sz
  let am : AllocMeta := {
    duration := .allocated, origin := .heap none,
    size := sz, align := al, readOnly := false }
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 (List.replicate sz .unspec)
    info := σ₁.mem.info.insert aid am
    life := σ₁.mem.life.insert aid .live
    effective := σ₁.mem.effective.insert aid .untyped
    nextHeap := σ₁.mem.nextHeap + 1 }
  have hsz_ne : (sz == 0) = false := by cases sz <;> simp at hsz ⊢
  have hm : mallocHeap σ₁.prog.tagEnv σ₁.mem none sz al = .ok (aid, p, mem') := by
    simp [mallocHeap, hsz_ne,
      show (al == 0) = false from by cases al <;> simp at hal ⊢,
      aid, p, am, mem']
  have hfresh : σ₁.mem.info.get? aid = none := by
    cases hg : σ₁.mem.info.get? aid with
    | none => rfl
    | some _ =>
      have hlt := hwf.counters_fresh aid (by rw [hg]; rfl)
      simp [aid, C11.allocLtCounters] at hlt
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_mallocHeap hwf (by rw [← hp]; exact hm)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    refine ⟨[], finish (.ofPtr p) ks, { σ₁ with mem := mem' }, [], ?_⟩
    change _ ∈ stepList _ _
    simp only [stepList, stepsTagged, hsz_ne, Bool.false_eq_true, ↓reduceIte, hm]
    cases σ₁.cfg.nondetMalloc <;> simp
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      simp only [stepList, stepsTagged, hsz_ne, Bool.false_eq_true, ↓reduceIte, hm] at hs
      cases hnd : σ₁.cfg.nondetMalloc <;>
        simp only [hnd, ↓reduceIte, Bool.false_eq_true, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, _root_.or_false] at hs
      · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
        rw [he2, hσ2]
        imod Hclose
        ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
        · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
          iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
        imod ghost_alloc_fresh hfresh (by simp [am]) hwf' $$ Hs0 with ⟨Hs', Hlife, Hslice⟩
        imodintro
        isplitl [Hs']; · iexact Hs'
        · isplitl [H Hlife Hslice]
          · ihave Halloc : (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
                ⌜p = initialHeapPtr aid none sz ∧ am.duration = .allocated ∧
                 am.origin = .heap none ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
                mallocedRaw (GF := GF) p sz -∗
                Slice (GF := GF) aid 0 1 am .untyped (List.replicate sz .unspec) -∗
                WP (finish (.ofPtr p) ks) @ s; E {{ Φ }}) $$ [H]
            · iapply BI.and_elim_r; iexact H
            icases (Slice_equiv).mp $$ Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
            iapply Halloc $$ %aid %p %am %⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ [Hlife] [Hbs Hacc Heff]
            · unfold mallocedRaw; iexists aid, am; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
              · iframe Hinfo Hlife
            · unfold Slice; iframe Hinfo Hbs Hacc Heff
          · simp only [BigOpL.bigOpL_nil]; itrivial
      · rcases hs with hnull | hok
        · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hnull
          rw [he2, hσ2]
          imod Hclose; imodintro
          isplitl [Hh Hi Hl Ha He]
          · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
            iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
          · isplitl [H]; · iapply BI.and_elim_l; iexact H
            · simp only [BigOpL.bigOpL_nil]; itrivial
        · obtain ⟨he2, hσ2⟩ := Prod.mk.inj hok
          rw [he2, hσ2]
          imod Hclose
          ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
          · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
            iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
          imod ghost_alloc_fresh hfresh (by simp [am]) hwf' $$ Hs0 with ⟨Hs', Hlife, Hslice⟩
          imodintro
          isplitl [Hs']; · iexact Hs'
          · isplitl [H Hlife Hslice]
            · ihave Halloc : (∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
                  ⌜p = initialHeapPtr aid none sz ∧ am.duration = .allocated ∧
                   am.origin = .heap none ∧ am.size = sz ∧ am.align = al ∧ am.readOnly = false⌝ -∗
                  mallocedRaw (GF := GF) p sz -∗
                  Slice (GF := GF) aid 0 1 am .untyped (List.replicate sz .unspec) -∗
                  WP (finish (.ofPtr p) ks) @ s; E {{ Φ }}) $$ [H]
              · iapply BI.and_elim_r; iexact H
              icases (Slice_equiv).mp $$ Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
              iapply Halloc $$ %aid %p %am %⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ [Hlife] [Hbs Hacc Heff]
              · unfold mallocedRaw; iexists aid, am; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl⟩
                · iframe Hinfo Hlife
              · unfold Slice; iframe Hinfo Hbs Hacc Heff
            · simp only [BigOpL.bigOpL_nil]; itrivial

/-- `free(NULL)` is a safe no-op. -/
theorem wp_free_null (a : Activation) (ks : List Frame) :
    ▷ WP (finish .unit ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a .free) (.ofPtr .null) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, freeHeap])

/-- Deallocation rule: consumes `malloced p τ ∗ FullBlock aid am Eeff`. -/
theorem wp_free (a : Activation) (p : PtrVal) (τ : CType)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (ks : List Frame)
    (hsz_pos : am.size > 0) (hτ_pos : sizeof G.prog.tagEnv τ > 0)
    (hp_eq : p = initialHeapPtr aid (some τ) am.size) :
    malloced (GF := GF) p τ -∗
    FullBlock (GF := GF) aid am Eeff -∗
    ▷ WP (finish .unit ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.resume (.expr a .free) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  iintro Hm Hfb Hcont
  unfold malloced
  icases Hm with ⟨%aid', %am', %⟨hp', hdur, _, _⟩, #Hinfo', Hlife⟩
  unfold FullBlock
  icases Hfb with ⟨%bs, %hlen, Hslice⟩
  unfold Slice
  icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have haid_eq : aid' = aid := by
    rw [hp_eq] at hp'
    exact initialHeapPtr_aid_eq hp'.symm
  subst aid'
  icases allocInfo_agree $$ Hinfo' Hinfo with %ham_eq
  subst am'
  ihave HsliceFull : Slice (GF := GF) aid 0 1 am Eeff bs $$ [Hbs Hacc Heff]
  · unfold Slice; iframe Hinfo Hbs Hacc Heff
  icases ghost_lookup_slice (by omega) $$ Hσ HsliceFull with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := tombstoneBytesInHeap σ₁.mem.heap aid 0 am.size
    life := σ₁.mem.life.insert aid .dead
    effective := σ₁.mem.effective.erase aid }
  have hfree : freeHeap σ₁.prog.tagEnv σ₁.mem p = .ok mem' := by
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    rw [hp, hp_eq]
    simp [freeHeap, initialHeapPtr, ptrPhysOffset, hreq, hdur, resolveDomain, resolvePath,
      resolvePath.go, hτ_pos, mem', bind, Except.bind]
  have hstep : stepList (.resume (.expr a .free) (.ofPtr p) ks) σ₁ =
      [(finish .unit ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hfree]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_freeHeap hwf (by rw [← hp]; exact hfree)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish .unit ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_die_free hwf' $$ Hs0 Hlife [HsliceFull] with ⟨Hs', _, _, _⟩
      · unfold FullBlock; iexists bs; isplitr; · ipureintro; exact hlen
        · iexact HsliceFull
      imodintro
      isplitl [Hs']; · iexact Hs'
      · isplitl [Hcont]; · iexact Hcont
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Deallocation rule for raw (unplanned) heap allocations. -/
theorem wp_free_raw (a : Activation) (p : PtrVal)
    (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState) (ks : List Frame)
    (hsz_pos : am.size > 0)
    (hp_eq : p = initialHeapPtr aid none am.size) :
    mallocedRaw (GF := GF) p am.size -∗
    FullBlock (GF := GF) aid am Eeff -∗
    ▷ WP (finish .unit ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.resume (.expr a .free) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  iintro Hm Hfb Hcont
  unfold mallocedRaw
  icases Hm with ⟨%aid', %am', %⟨hp', hdur, _, _, _⟩, #Hinfo', Hlife⟩
  unfold FullBlock
  icases Hfb with ⟨%bs, %hlen, Hslice⟩
  unfold Slice
  icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have haid_eq : aid' = aid := by
    rw [hp_eq] at hp'
    exact initialHeapPtr_aid_eq hp'.symm
  subst aid'
  icases allocInfo_agree $$ Hinfo' Hinfo with %ham_eq
  subst am'
  ihave HsliceFull : Slice (GF := GF) aid 0 1 am Eeff bs $$ [Hbs Hacc Heff]
  · unfold Slice; iframe Hinfo Hbs Hacc Heff
  icases ghost_lookup_slice (by omega) $$ Hσ HsliceFull with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := tombstoneBytesInHeap σ₁.mem.heap aid 0 am.size
    life := σ₁.mem.life.insert aid .dead
    effective := σ₁.mem.effective.erase aid }
  have hfree : freeHeap σ₁.prog.tagEnv σ₁.mem p = .ok mem' := by
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    rw [hp, hp_eq]
    simp [freeHeap, initialHeapPtr, ptrPhysOffset, hreq, hdur, resolveDomain,
      hsz_pos, mem', bind, Except.bind]
  have hstep : stepList (.resume (.expr a .free) (.ofPtr p) ks) σ₁ =
      [(finish .unit ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hfree]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_freeHeap hwf (by rw [← hp]; exact hfree)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish .unit ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_die_free hwf' $$ Hs0 Hlife [HsliceFull] with ⟨Hs', _, _, _⟩
      · unfold FullBlock; iexists bs; isplitr; · ipureintro; exact hlen
        · iexact HsliceFull
      imodintro
      isplitl [Hs']; · iexact Hs'
      · isplitl [Hcont]; · iexact Hcont
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Non-overlapping representation copy (`memcpy`) preserving `ptrFrag` bytes and
    destination effective type (when `dst` is already typed or `src` is `.untyped`). -/
theorem wp_memcpy (a : Activation) (dstAid srcAid : AllocId)
    (dstOff srcOff n : Nat) (dstAm srcAm : AllocMeta)
    (Edst Esrc : EffTypeState) (dstBs srcBs : List MemByte)
    (dstP srcP : PtrVal) (qSrc : Qp) (ks : List Frame)
    (hn : n > 0)
    (hro : dstAm.readOnly = false)
    (hdstLen : dstBs.length = n)
    (hsrcLen : srcBs.length = n)
    (hdstOff : ptrPhysOffset G.prog.tagEnv dstP = some (dstAid, dstOff))
    (hsrcOff : ptrPhysOffset G.prog.tagEnv srcP = some (srcAid, srcOff))
    (hdstSubBd : ∀ dDom dIdx dstDi, dstP = .obj dstAid dDom dIdx →
      resolveDomain G.prog.tagEnv dDom = some dstDi →
      dIdx ≤ dstDi.count ∧ dstOff + n ≤ dstDi.base + dstDi.count * dstDi.stride)
    (hsrcSubBd : ∀ sDom sIdx srcDi, srcP = .obj srcAid sDom sIdx →
      resolveDomain G.prog.tagEnv sDom = some srcDi →
      sIdx ≤ srcDi.count ∧ srcOff + n ≤ srcDi.base + srcDi.count * srcDi.stride)
    (hnoOverlap : dstAid ≠ srcAid ∨ rangesOverlap dstOff srcOff n = false)
    (heffPres : ∀ m sDom sIdx,
      srcP = .obj srcAid sDom sIdx →
      m.effective.get? dstAid = some Edst →
      m.effective.get? srcAid = some Esrc →
      copyEffFor G.prog.tagEnv m dstAid srcAid dstAm srcAm sDom sIdx dstOff srcOff n = some Edst) :
    Slice (GF := GF) dstAid dstOff 1 dstAm Edst dstBs -∗
    Slice (GF := GF) srcAid srcOff qSrc srcAm Esrc srcBs -∗
    ▷ (Slice dstAid dstOff 1 dstAm Edst srcBs -∗
        Slice srcAid srcOff qSrc srcAm Esrc srcBs -∗
        WP (finish (.ofPtr dstP) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.memcpyJoin n)) (.tuple [.ofPtr dstP, .ofPtr srcP]) ks) @ s; E {{ Φ }} := by
  iintro Hdst Hsrc Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice (by omega) $$ Hσ Hdst with %⟨hdInfo, hdLive, hdEff, hdBd, _⟩
  icases ghost_lookup_slice (by omega) $$ Hσ Hsrc with %⟨hsInfo, hsLive, hsEff, hsBd, hsRead⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap dstAid dstOff srcBs
    effective := σ₁.mem.effective.insert dstAid Edst }
  have hmemEq : σ₁.mem.effective.insert dstAid Edst = σ₁.mem.effective := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
    by_cases hk : dstAid = k
    · subst hk; rw [ext_get?_insert_self, hdEff]
    · rw [ext_get?_insert_ne _ _ hk]
  have hcpy : memcpyBytes σ₁.prog.tagEnv σ₁.mem dstP srcP n = .ok mem' := by
    rw [hp]
    have hdReq : requireLive σ₁.mem dstAid = .ok dstAm := requireLive_eq_ok hdLive hdInfo
    have hsReq : requireLive σ₁.mem srcAid = .ok srcAm := requireLive_eq_ok hsLive hsInfo
    cases dstP with
    | null | funPtr _ | wild _ => simp [ptrPhysOffset] at hdstOff
    | obj dAid dDom dIdx =>
      cases srcP with
      | null | funPtr _ | wild _ => simp [ptrPhysOffset] at hsrcOff
      | obj sAid sDom sIdx =>
        have hda : dAid = dstAid := by
          unfold ptrPhysOffset at hdstOff
          cases hdom : resolveDomain G.prog.tagEnv dDom with
          | none => simp [hdom] at hdstOff
          | some di =>
            simp only [hdom] at hdstOff
            split at hdstOff
            · exact (Prod.mk.inj (Option.some.inj hdstOff)).1
            · simp at hdstOff
        have hsa : sAid = srcAid := by
          unfold ptrPhysOffset at hsrcOff
          cases hdom : resolveDomain G.prog.tagEnv sDom with
          | none => simp [hdom] at hsrcOff
          | some di =>
            simp only [hdom] at hsrcOff
            split at hsrcOff
            · exact (Prod.mk.inj (Option.some.inj hsrcOff)).1
            · simp at hsrcOff
        subst dAid sAid
        have hnoOv : (decide (n > 0) && dstAid == srcAid && rangesOverlap dstOff srcOff n) = false := by
          rcases hnoOverlap with hne | hno
          · simp [hne]
          · simp [hno]
        cases hdRes : resolveDomain G.prog.tagEnv dDom with
        | none => simp [ptrPhysOffset, hdRes] at hdstOff
        | some dstDi =>
          cases hsRes : resolveDomain G.prog.tagEnv sDom with
          | none => simp [ptrPhysOffset, hsRes] at hsrcOff
          | some srcDi =>
            have hdOffEq : dstDi.base + dIdx * dstDi.stride = dstOff := by
              unfold ptrPhysOffset at hdstOff
              simp only [hdRes] at hdstOff
              split at hdstOff
              · exact (Prod.mk.inj (Option.some.inj hdstOff)).2
              · simp at hdstOff
            have hsOffEq : srcDi.base + sIdx * srcDi.stride = srcOff := by
              unfold ptrPhysOffset at hsrcOff
              simp only [hsRes] at hsrcOff
              split at hsrcOff
              · exact (Prod.mk.inj (Option.some.inj hsrcOff)).2
              · simp at hsrcOff
            have ⟨hdIdx, hdSub⟩ := hdstSubBd dDom dIdx dstDi rfl hdRes
            have ⟨hsIdx, hsSub⟩ := hsrcSubBd sDom sIdx srcDi rfl hsRes
            have hce' := heffPres σ₁.mem sDom sIdx rfl hdEff hsEff
            unfold memcpyBytes memmoveBytes
            simp only [hdstOff, hsrcOff, hnoOv, ↓reduceIte,
              hdReq, hsReq, hdRes, hsRes, hro, bind, Except.bind,
              hdOffEq, hsOffEq,
              show (n == 0) = false from by cases n <;> simp_all,
              show ¬ (dIdx > dstDi.count) by omega,
              show ¬ (sIdx > srcDi.count) by omega,
              show ¬ (dstOff + n > dstDi.base + dstDi.count * dstDi.stride) by omega,
              show ¬ (srcOff + n > srcDi.base + srcDi.count * srcDi.stride) by omega,
              show ¬ (dstOff + n > dstAm.size) by omega,
              show ¬ (srcOff + n > srcAm.size) by omega,
              Bool.or_false, decide_false, Bool.false_eq_true]
            rw [← hsrcLen, hsRead]; dsimp only
            simp only [hsrcLen, mem']
            rw [hce']
  have hstep : stepList (.resume (.expr a (.memcpyJoin n)) (.tuple [.ofPtr dstP, .ofPtr srcP]) ks) σ₁ =
      [(finish (.ofPtr dstP) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hcpy]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_memcpyBytes hwf (by rw [← hp]; exact hcpy)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.ofPtr dstP) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imod ghost_update_slice_bytes (newBs := srcBs) (by rw [hdstLen, hsrcLen]) $$ Hh Hdst with ⟨Hh', Hdst'⟩
      imodintro
      have hEffEq : expandEffective mem' = expandEffective σ₁.mem := by
        dsimp only [mem']
        rw [hmemEq]
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro loc
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
            get?_expandEffective, get?_expandEffective]
      isplitl [Hh' Hi Hl Ha He]
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        rw [hEffEq]; dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem dstAid Edst _]
        iframe Hh' Hi Hl Ha He
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hdst' Hsrc]
        · iapply Hcont $$ [Hdst'] [Hsrc]
          · iexact Hdst'
          · iexact Hsrc
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Non-overlapping `memcpy` rule when copying establishes a new effective type
    `Edst'` across the entire destination allocation (`dstOff = 0`, `n = dstAm.size`). -/
theorem wp_memcpy_establish (a : Activation) (dstAid srcAid : AllocId)
    (srcOff n : Nat) (dstAm srcAm : AllocMeta)
    (Edst Edst' Esrc : EffTypeState) (dstBs srcBs : List MemByte)
    (dstP srcP : PtrVal) (qSrc : Qp) (ks : List Frame)
    (hro : dstAm.readOnly = false)
    (hn : n > 0)
    (hdstFull : n = dstAm.size)
    (hdstOff : ptrPhysOffset G.prog.tagEnv dstP = some (dstAid, 0))
    (hdstSubBd : ∀ dDom dIdx dstDi, dstP = .obj dstAid dDom dIdx →
      resolveDomain G.prog.tagEnv dDom = some dstDi →
      dIdx ≤ dstDi.count ∧ n ≤ dstDi.base + dstDi.count * dstDi.stride)
    (hsrcOff : ptrPhysOffset G.prog.tagEnv srcP = some (srcAid, srcOff))
    (hsrcSubBd : ∀ sDom sIdx srcDi, srcP = .obj srcAid sDom sIdx →
      resolveDomain G.prog.tagEnv sDom = some srcDi →
      sIdx ≤ srcDi.count ∧ srcOff + n ≤ srcDi.base + srcDi.count * srcDi.stride)
    (hnoOverlap : dstAid ≠ srcAid ∨ rangesOverlap 0 srcOff n = false)
    (hdstLen : dstBs.length = n)
    (hsrcLen : srcBs.length = n)
    (hdstBd : n ≤ dstAm.size)
    (hsrcBd : srcOff + n ≤ srcAm.size)
    (heffEst : ∀ (m : MemState) sDom sIdx, srcP = .obj srcAid sDom sIdx →
      m.effective.get? dstAid = some Edst →
      m.effective.get? srcAid = some Esrc →
      copyEffFor G.prog.tagEnv m dstAid srcAid dstAm srcAm sDom sIdx 0 srcOff n = some Edst') :
    Slice (GF := GF) dstAid 0 1 dstAm Edst dstBs -∗
    Slice (GF := GF) srcAid srcOff qSrc srcAm Esrc srcBs -∗
    ▷ (Slice dstAid 0 1 dstAm Edst' srcBs -∗
        Slice srcAid srcOff qSrc srcAm Esrc srcBs -∗
        WP (finish (.ofPtr dstP) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.memcpyJoin n)) (.tuple [.ofPtr dstP, .ofPtr srcP]) ks) @ s; E {{ Φ }} := by
  iintro Hdst Hsrc Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice (by omega) $$ Hσ Hdst with %⟨hdInfo, hdLive, hdEff, _, _⟩
  icases ghost_lookup_slice (by omega) $$ Hσ Hsrc with %⟨hsInfo, hsLive, hsEff, _, hsRead⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap dstAid 0 srcBs
    effective := σ₁.mem.effective.insert dstAid Edst' }
  have hcpy : memcpyBytes σ₁.prog.tagEnv σ₁.mem dstP srcP n = .ok mem' := by
    rw [hp]
    have hdReq : requireLive σ₁.mem dstAid = .ok dstAm := requireLive_eq_ok hdLive hdInfo
    have hsReq : requireLive σ₁.mem srcAid = .ok srcAm := requireLive_eq_ok hsLive hsInfo
    cases dstP with
    | null | funPtr _ | wild _ => simp [ptrPhysOffset] at hdstOff
    | obj dAid dDom dIdx =>
      cases srcP with
      | null | funPtr _ | wild _ => simp [ptrPhysOffset] at hsrcOff
      | obj sAid sDom sIdx =>
        have hda : dAid = dstAid := by
          unfold ptrPhysOffset at hdstOff
          cases hdom : resolveDomain G.prog.tagEnv dDom with
          | none => simp [hdom] at hdstOff
          | some di =>
            simp only [hdom] at hdstOff
            split at hdstOff
            · exact (Prod.mk.inj (Option.some.inj hdstOff)).1
            · simp at hdstOff
        have hsa : sAid = srcAid := by
          unfold ptrPhysOffset at hsrcOff
          cases hdom : resolveDomain G.prog.tagEnv sDom with
          | none => simp [hdom] at hsrcOff
          | some di =>
            simp only [hdom] at hsrcOff
            split at hsrcOff
            · exact (Prod.mk.inj (Option.some.inj hsrcOff)).1
            · simp at hsrcOff
        subst dAid sAid
        have hnoOv : (decide (n > 0) && dstAid == srcAid && rangesOverlap 0 srcOff n) = false := by
          rcases hnoOverlap with hne | hno
          · simp [hne]
          · simp [hno]
        cases hdRes : resolveDomain G.prog.tagEnv dDom with
        | none => simp [ptrPhysOffset, hdRes] at hdstOff
        | some dstDi =>
          cases hsRes : resolveDomain G.prog.tagEnv sDom with
          | none => simp [ptrPhysOffset, hsRes] at hsrcOff
          | some srcDi =>
            have hdOffEq : dstDi.base + dIdx * dstDi.stride = 0 := by
              unfold ptrPhysOffset at hdstOff
              simp only [hdRes] at hdstOff
              split at hdstOff
              · exact (Prod.mk.inj (Option.some.inj hdstOff)).2
              · simp at hdstOff
            have hsOffEq : srcDi.base + sIdx * srcDi.stride = srcOff := by
              unfold ptrPhysOffset at hsrcOff
              simp only [hsRes] at hsrcOff
              split at hsrcOff
              · exact (Prod.mk.inj (Option.some.inj hsrcOff)).2
              · simp at hsrcOff
            have ⟨hdIdx, hdSub⟩ := hdstSubBd dDom dIdx dstDi rfl hdRes
            have ⟨hsIdx, hsSub⟩ := hsrcSubBd sDom sIdx srcDi rfl hsRes
            have hce' := heffEst σ₁.mem sDom sIdx rfl hdEff hsEff
            have hnNe : (n == 0) = false := by cases n with | zero => omega | succ _ => rfl
            have hsRead' : readBytesFromHeap σ₁.mem.heap srcAid srcOff n = some srcBs := by
              rw [← hsrcLen]; exact hsRead
            unfold memcpyBytes memmoveBytes
            simp only [hdstOff, hsrcOff, hnoOv, ↓reduceIte,
              hdReq, hsReq, hdRes, hsRes, hro, bind, Except.bind,
              hdOffEq, hsOffEq, hnNe,
              show ¬ (dIdx > dstDi.count) by omega,
              show ¬ (sIdx > srcDi.count) by omega,
              show ¬ (n > dstDi.base + dstDi.count * dstDi.stride) by omega,
              show ¬ (srcOff + n > srcDi.base + srcDi.count * srcDi.stride) by omega,
              show ¬ (n > dstAm.size) by omega,
              show ¬ (srcOff + n > srcAm.size) by omega,
              Bool.or_false, decide_false, Bool.false_eq_true, Nat.zero_add]
            rw [hsRead', hce']
  have hstep : stepList (.resume (.expr a (.memcpyJoin n)) (.tuple [.ofPtr dstP, .ofPtr srcP]) ks) σ₁ =
      [(finish (.ofPtr dstP) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hcpy]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_memcpyBytes hwf (by rw [← hp]; exact hcpy)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], finish (.ofPtr dstP) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imod ghost_update_slice_bytes (newBs := srcBs) (by rw [hdstLen, hsrcLen]) $$ Hh Hdst with ⟨Hh', Hdst'⟩
      icases (Slice_equiv).mp $$ Hdst' with ⟨#HdInfo, HdBs, HdAcc, HdEff⟩
      imod ghost_update_eff_whole (E2 := Edst') (h := writeBytesToHeap σ₁.mem.heap dstAid 0 srcBs)
        hdInfo hdLive $$ He [HdEff] with ⟨He', HdEff'⟩
      · rw [hsrcLen, hdstFull]; iexact HdEff
      imodintro
      isplitl [Hh' Hi Hl Ha He']
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem dstAid Edst' _]
        iframe Hh' Hi Hl Ha He'
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont HdBs HdAcc HdEff' Hsrc]
        · iapply Hcont $$ [HdBs HdAcc HdEff'] [Hsrc]
          · unfold Slice; rw [hsrcLen, hdstFull]; iframe HdInfo HdBs HdAcc HdEff'
          · iexact Hsrc
        · simp only [BigOpL.bigOpL_nil]; itrivial

-- =========================================================================
-- Section 4: CFG, Scope Cleanup, Calls & Modular Recursion Rules
-- =========================================================================

theorem wp_stmt_jump (a : Activation) (pc dst : BlockId) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .jump dst) :
    ▷ WP (ExecExpr.transfer a (.block dst) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_stmt_eval (a : Activation) (pc next : BlockId) (e : Term) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .eval e next) :
    ▷ WP (ExecExpr.expr a e (.stmt a (.next next) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_stmt_branch (a : Activation) (pc yes no : BlockId) (c : Term) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .branch c yes no) :
    ▷ WP (ExecExpr.expr a c (.stmt a (.branch yes no) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_stmt_ret_none (a : Activation) (pc : BlockId) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .ret none) :
    ▷ WP (ExecExpr.transfer a (.ret .unit) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_stmt_init (a : Activation) (pc next : BlockId) (did : DeclId) (e : Term) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .init did e next) :
    ▷ WP (ExecExpr.expr a e (.stmt a (.initDecl did next) :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_resume_stmt_next (a : Activation) (pc : BlockId) (v : Val) (ks : List Frame) :
    ▷ WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.stmt a (.next pc)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_resume_branch_true (a : Activation) (yes no : BlockId) (v : Val) (ks : List Frame)
    (ht : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok true) :
    ▷ WP (ExecExpr.transfer a (.block yes) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.stmt a (.branch yes no)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, stepResumeStmt, hp, ht σ])

theorem wp_resume_branch_false (a : Activation) (yes no : BlockId) (v : Val) (ks : List Frame)
    (hf : ∀ σ : State, valAsTruthy G.prog.tagEnv σ.mem v = .ok false) :
    ▷ WP (ExecExpr.transfer a (.block no) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.stmt a (.branch yes no)) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, stepResumeStmt, hp, hf σ])

/-- Initializing store for a local declaration (uses `allowInit := true`, so `const` locals work). -/
theorem wp_resume_initDecl (a : Activation) (did : DeclId) (next : BlockId)
    (fdef : FunDef) (aid : AllocId) (am : AllocMeta) (τ : CType)
    (oldBs newBs : List MemByte) (newV : LoadedVal) (ks : List Frame)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a did = some aid)
    (hty : lookupDeclType fdef did = some τ)
    (hsz_eq : sizeof G.prog.tagEnv τ = am.size)
    (hsz_pos : am.size > 0)
    (_halign : max 1 (alignof G.prog.tagEnv τ) ≤ am.align)
    (holdLen : oldBs.length = am.size)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = am.size) :
    Slice (GF := GF) aid 0 1 am (.declared τ) oldBs -∗
    ▷ (Slice aid 0 1 am (.declared τ) newBs -∗
        WP (ExecExpr.transfer a (.block next) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.stmt a (.initDecl did next)) (.loaded newV) ks) @ s; E {{ Φ }} := by
  iintro Hslice Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice (by omega) $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hsameLen : oldBs.length = newBs.length := by rw [holdLen, hlen_new]
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 newBs
    effective := σ₁.mem.effective.insert aid (.declared τ) }
  have hmemEq : σ₁.mem.effective.insert aid (.declared τ) = σ₁.mem.effective := by
    apply Std.ExtTreeMap.ext_getElem?_iff.mpr
    intro k
    rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
    by_cases hk : aid = k
    · subst hk; rw [ext_get?_insert_self, heff]
    · rw [ext_get?_insert_ne _ _ hk]
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem (initialDeclaredPtr aid τ) τ newV true = .ok mem' := by
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    have hszNe : (am.size == 0) = false := by cases h : am.size <;> simp_all
    have hce : checkEffectiveWrite σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem aid am [] 0 τ =
        .ok (.declared τ) := by
      rw [hp, hc]
      unfold checkEffectiveWrite
      rw [heff]
      by_cases hch : isCharacterType τ = true <;>
        simp [hch, resolveEffSubobj, resolvePath, resolvePath.go, effCompatible]
    unfold storeObj
    simp only [hp, hc, hreq, initialDeclaredPtr, resolveDomain, resolvePath, resolvePath.go,
      accessPathOf, hsz_eq, hsz_pos, hszNe,
      henc, hlen_new, mem', bind, Except.bind, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      Bool.false_and, Nat.zero_mul, Nat.zero_add, Nat.zero_mod, bne_self_eq_false]
    rw [hp, hc] at hce
    simp [hce]
  have hstep : stepList (.resume (.stmt a (.initDecl did next)) (.loaded newV) ks) σ₁ =
      [(.transfer a (.block next) ks, { σ₁ with mem := mem' })] := by
    simp only [stepList, stepsTagged, stepResumeStmt, hfn, hslot, hty, valAsLoaded?,
      hp, hc]
    rw [← hp, ← hc, hstore]
    rfl
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_storeObj hwf (by rw [← hp]; exact hstore)
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], .transfer a (.block next) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      imod ghost_update_slice_bytes hsameLen $$ Hh Hslice with ⟨Hh', Hslice'⟩
      imodintro
      have hEffEq : expandEffective mem' = expandEffective σ₁.mem := by
        dsimp only [mem']
        rw [hmemEq]
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro loc
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
            get?_expandEffective, get?_expandEffective]
      isplitl [Hh' Hi Hl Ha He]
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem' } (ns + 1) obs' nt).mpr
        rw [hEffEq]; dsimp only [mem']
        rw [expandAccess_setEff σ₁.mem aid (.declared τ) _]
        iframe Hh' Hi Hl Ha He
        ipureintro; exact ⟨hwf', hp, hc⟩
      · isplitl [Hcont Hslice']
        · iapply Hcont $$ Hslice'
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_stmt_ret_some (a : Activation) (pc : BlockId) (e : Term) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hinstr : blk.instr = .ret (some e)) :
    ▷ WP (ExecExpr.expr a e (.stmt a .ret :: ks)) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by simp [stepList, stepsTagged, hp, hfn, hblk, hinstr])

theorem wp_resume_stmt_ret (a : Activation) (v : Val) (ks : List Frame) :
    ▷ WP (ExecExpr.transfer a (.ret v) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.stmt a .ret) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_enterScope_nil (a : Activation) (sid : ScopeId) (created : List (DeclId × AllocId))
    (dst : Target) (ks : List Frame) (constDecls : List DeclId := []) :
    ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, created⟩ :: a.scopes } dst ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.enterScope a sid [] created dst ks constDecls) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_enterScope_cons (a : Activation) (sid : ScopeId) (did : DeclId) (τ : CType)
    (rest : List (DeclId × CType)) (created : List (DeclId × AllocId))
    (dst : Target) (ks : List Frame)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (constDecls : List DeclId := []) :
    ▷ (∀ (aid : AllocId) (am : AllocMeta),
        ⌜am.duration = .automatic ∧ am.origin = .declared τ ∧
         am.size = sizeof G.prog.tagEnv τ ∧ am.align = max 1 (alignof G.prog.tagEnv τ) ∧
         am.readOnly = constDecls.contains did⌝ -∗
        stackAlloc (GF := GF) (initialDeclaredPtr aid τ) τ -∗
        Slice (GF := GF) aid 0 1 am (.declared τ) (List.replicate (sizeof G.prog.tagEnv τ) .unspec) -∗
        WP (ExecExpr.enterScope a sid rest ((did, aid) :: created) dst ks constDecls) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.enterScope a sid ((did, τ) :: rest) created dst ks constDecls) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let aid : AllocId := .stack σ₁.mem.nextStack
  let ro := constDecls.contains did
  let am : AllocMeta := {
    duration := .automatic, origin := .declared τ,
    size := sizeof G.prog.tagEnv τ, align := max 1 (alignof G.prog.tagEnv τ), readOnly := ro }
  let mem' : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 (List.replicate (sizeof G.prog.tagEnv τ) .unspec)
    info := σ₁.mem.info.insert aid am
    life := σ₁.mem.life.insert aid .live
    effective := σ₁.mem.effective.insert aid (.declared τ)
    nextStack := σ₁.mem.nextStack + 1 }
  have hcr : createStack σ₁.prog.tagEnv σ₁.mem τ ro = .ok (aid, initialDeclaredPtr aid τ, mem') := by
    rw [hp]
    simp [createStack, show (sizeof G.prog.tagEnv τ == 0) = false from by
      cases h : sizeof G.prog.tagEnv τ <;> simp_all, aid, am, mem', ro]
  have hfresh : σ₁.mem.info.get? aid = none := by
    cases hg : σ₁.mem.info.get? aid with
    | none => rfl
    | some _ =>
      have hlt := hwf.counters_fresh aid (by rw [hg]; rfl)
      simp [aid, C11.allocLtCounters] at hlt
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_createStack hwf (by rw [← hp]; exact hcr)
  have hstep : stepList (.enterScope a sid ((did, τ) :: rest) created dst ks constDecls) σ₁ =
      [(.enterScope a sid rest ((did, aid) :: created) dst ks constDecls, { σ₁ with mem := mem' })] := by
    simp only [stepList, stepsTagged]
    rw [show createStack σ₁.prog.tagEnv σ₁.mem τ (constDecls.contains did) =
        .ok (aid, initialDeclaredPtr aid τ, mem') from hcr]
    simp
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], .enterScope a sid rest ((did, aid) :: created) dst ks constDecls, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_alloc_fresh hfresh (by simp [am]) hwf' $$ Hs0 with ⟨Hs', Hlife, Hslice⟩
      imodintro
      isplitl [Hs']; · iexact Hs'
      · isplitl [Hcont Hlife Hslice]
        · unfold Slice; icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
          iapply Hcont $$ %aid %am %⟨rfl, rfl, rfl, rfl, rfl⟩ [Hlife] [Hbs Hacc Heff]
          · unfold stackAlloc; iexists aid, am; isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
            · iframe Hinfo Hlife
          · iframe Hinfo Hbs Hacc Heff
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_transfer_block (a : Activation) (pc : BlockId) (ks : List Frame)
    (fdef : FunDef) (blk : Block)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hblk : fdef.blocks[pc]? = some blk)
    (hpath : a.scopePath = blk.scopes) :
    ▷ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.block pc) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by
    have hlen : a.scopes.length = blk.scopes.length := by
      have := congrArg List.length hpath
      simp [Activation.scopePath] at this
      exact this
    have hlcp : commonPrefixLen a.scopePath blk.scopes = blk.scopes.length := by
      have hself : ∀ (ss : List ScopeId), commonPrefixLen ss ss = ss.length := by
        intro ss; induction ss with
        | nil => rfl
        | cons _ rest ih => simp [commonPrefixLen, ih]; omega
      rw [hpath]; exact hself blk.scopes
    simp [stepList, stepsTagged, hp, hfn, hblk, hlcp, hlen, Nat.lt_irrefl])

theorem wp_transfer_pop_empty (a : Activation) (sid : ScopeId) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, []⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes) :
    ▷ WP (ExecExpr.transfer { a with scopes := restScopes } dst ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by
    simp only [stepList, stepsTagged, hp, hfn]
    cases dst with
    | ret v =>
      simp only [Option.some.injEq] at htgt
      subst targetScopes
      have hgt' : commonPrefixLen a.scopePath [] < restScopes.length + 1 := by
        simpa [hscopes] using hgt
      simp [hscopes, hgt']
    | block pc =>
      have hgt' : commonPrefixLen a.scopePath targetScopes < restScopes.length + 1 := by
        simpa [hscopes] using hgt
      simp [htgt, hscopes, hgt'])

theorem wp_transfer_pop_slot (a : Activation) (sid : ScopeId) (did : DeclId) (aid : AllocId)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (τ : CType) (am : AllocMeta) (Eeff : EffTypeState)
    (hsz_pos : am.size > 0)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (did, aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes) :
    stackAlloc (GF := GF) (initialDeclaredPtr aid τ) τ -∗
    FullBlock (GF := GF) aid am Eeff -∗
    ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  iintro Hsa Hfb Hcont
  unfold stackAlloc
  icases Hsa with ⟨%aid', %am', %⟨hp', hdur, _⟩, #Hinfo', Hlife⟩
  unfold FullBlock
  icases Hfb with ⟨%bs, %hlen, Hslice⟩
  unfold Slice
  icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have haid_eq : aid' = aid := initialDeclaredPtr_aid_eq hp'.symm
  subst aid'
  icases allocInfo_agree $$ Hinfo' Hinfo with %ham_eq
  subst am'
  ihave HsliceFull : Slice (GF := GF) aid 0 1 am Eeff bs $$ [Hbs Hacc Heff]
  · unfold Slice; iframe Hinfo Hbs Hacc Heff
  icases ghost_lookup_slice (by omega) $$ Hσ HsliceFull with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := tombstoneBytesInHeap σ₁.mem.heap aid 0 am.size
    life := σ₁.mem.life.insert aid .dead
    effective := σ₁.mem.effective.erase aid }
  have hkill : killStack σ₁.mem aid = .ok mem' := by
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    unfold killStack
    simp [hreq, hdur, mem', bind, Except.bind]
  have hstep : stepList (.transfer a dst ks) σ₁ =
      [(.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks, { σ₁ with mem := mem' })] := by
    simp only [stepList, stepsTagged, hp, hfn]
    cases dst with
    | ret v =>
      simp only [Option.some.injEq] at htgt
      subst targetScopes
      have hgt' : commonPrefixLen a.scopePath [] < restScopes.length + 1 := by
        simpa [hscopes] using hgt
      simp [hscopes, hgt', hkill]
    | block pc =>
      have hgt' : commonPrefixLen a.scopePath targetScopes < restScopes.length + 1 := by
        simpa [hscopes] using hgt
      simp [htgt, hscopes, hgt', hkill]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_killStack hwf hkill
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], .transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_die_free hwf' $$ Hs0 Hlife [HsliceFull] with ⟨Hs', _, _, _⟩
      · unfold FullBlock; iexists bs; isplitr; · ipureintro; exact hlen
        · iexact HsliceFull
      imodintro
      isplitl [Hs']; · iexact Hs'
      · isplitl [Hcont]; · iexact Hcont
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_transfer_ret_param (a : Activation) (did : DeclId) (aid : AllocId)
    (restParams : List (DeclId × AllocId)) (v : Val) (ks : List Frame)
    (fdef : FunDef) (τ : CType) (am : AllocMeta) (Eeff : EffTypeState)
    (hsz_pos : am.size > 0)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = [])
    (hparams : a.params = (did, aid) :: restParams) :
    stackAlloc (GF := GF) (initialDeclaredPtr aid τ) τ -∗
    FullBlock (GF := GF) aid am Eeff -∗
    ▷ WP (ExecExpr.transfer { a with params := restParams } (.ret v) ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.transfer a (.ret v) ks) @ s; E {{ Φ }} := by
  iintro Hsa Hfb Hcont
  unfold stackAlloc
  icases Hsa with ⟨%aid', %am', %⟨hp', hdur, _⟩, #Hinfo', Hlife⟩
  unfold FullBlock
  icases Hfb with ⟨%bs, %hlen, Hslice⟩
  unfold Slice
  icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have haid_eq : aid' = aid := initialDeclaredPtr_aid_eq hp'.symm
  subst aid'
  icases allocInfo_agree $$ Hinfo' Hinfo with %ham_eq
  subst am'
  ihave HsliceFull : Slice (GF := GF) aid 0 1 am Eeff bs $$ [Hbs Hacc Heff]
  · unfold Slice; iframe Hinfo Hbs Hacc Heff
  icases ghost_lookup_slice (by omega) $$ Hσ HsliceFull with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let mem' : MemState := { σ₁.mem with
    heap := tombstoneBytesInHeap σ₁.mem.heap aid 0 am.size
    life := σ₁.mem.life.insert aid .dead
    effective := σ₁.mem.effective.erase aid }
  have hkill : killStack σ₁.mem aid = .ok mem' := by
    have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
    unfold killStack
    simp [hreq, hdur, mem', bind, Except.bind]
  have hstep : stepList (.transfer a (.ret v) ks) σ₁ =
      [(.transfer { a with params := restParams } (.ret v) ks, { σ₁ with mem := mem' })] := by
    simp [stepList, stepsTagged, hp, hfn, hscopes, hparams, Activation.scopePath, commonPrefixLen, hkill]
  have hwf' : MemWF G.prog.tagEnv mem' := MemWF_killStack hwf hkill
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], .transfer { a with params := restParams } (.ret v) ks, { σ₁ with mem := mem' }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_die_free hwf' $$ Hs0 Hlife [HsliceFull] with ⟨Hs', _, _, _⟩
      · unfold FullBlock; iexists bs; isplitr; · ipureintro; exact hlen
        · iexact HsliceFull
      imodintro
      isplitl [Hs']; · iexact Hs'
      · isplitl [Hcont]; · iexact Hcont
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_transfer_ret_done (a : Activation) (v : Val) (ks : List Frame)
    (hscopes : a.scopes = []) (hparams : a.params = []) :
    ▷ WP (finish v ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.transfer a (.ret v) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ _ _ => by
    simp only [stepList, stepsTagged]
    cases a.fn.bind (lookupFunById σ.prog) <;> simp [hscopes, hparams, Activation.scopePath, commonPrefixLen])

theorem wp_resume_call (a : Activation) (v : Val) (ks : List Frame) :
    ▷ WP (finish v ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.call a) v ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_bindParams_nil (fid : FunId) (created : List (DeclId × AllocId))
    (entry : BlockId) (ks : List Frame) :
    ▷ WP (ExecExpr.transfer ⟨some fid, [], created⟩ (.block entry) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.bindParams fid [] created entry ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_bindParams_nil_any (fid : FunId) (created : List (DeclId × AllocId))
    (entry : BlockId) (ks : List Frame) (constParams : List DeclId) :
    ▷ WP (ExecExpr.transfer ⟨some fid, [], created⟩ (.block entry) ks) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.bindParams fid [] created entry ks constParams) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun _ _ _ => rfl)

theorem wp_bindParams_cons (fid : FunId) (did : DeclId) (τ : CType) (v : Val) (lv : LoadedVal)
    (rest : List (DeclId × CType × Val)) (created : List (DeclId × AllocId))
    (entry : BlockId) (ks : List Frame) (constParams : List DeclId)
    (newBs : List MemByte)
    (hlv : valAsLoaded? v = some lv)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (henc : encodeObj G.prog.tagEnv τ lv = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ) :
    ▷ (∀ (aid : AllocId) (am : AllocMeta),
        ⌜am.duration = .automatic ∧ am.origin = .declared τ ∧
         am.size = sizeof G.prog.tagEnv τ ∧ am.align = max 1 (alignof G.prog.tagEnv τ) ∧
         am.readOnly = constParams.contains did⌝ -∗
        allocInfo (GF := GF) aid am -∗
        lifePts (GF := GF) aid (.own 1) .live -∗
        Slice (GF := GF) aid 0 1 am (.declared τ) newBs -∗
        WP (ExecExpr.bindParams fid rest ((did, aid) :: created) entry ks constParams) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.bindParams fid ((did, τ, v) :: rest) created entry ks constParams) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  let aid : AllocId := .stack σ₁.mem.nextStack
  let ro := constParams.contains did
  let sz := sizeof G.prog.tagEnv τ
  let al := max 1 (alignof G.prog.tagEnv τ)
  let am : AllocMeta := {
    duration := .automatic, origin := .declared τ,
    size := sz, align := al, readOnly := ro }
  let mem1 : MemState := { σ₁.mem with
    heap := writeBytesToHeap σ₁.mem.heap aid 0 (List.replicate sz .unspec)
    info := σ₁.mem.info.insert aid am
    life := σ₁.mem.life.insert aid .live
    effective := σ₁.mem.effective.insert aid (.declared τ)
    nextStack := σ₁.mem.nextStack + 1 }
  let mem2 : MemState := { mem1 with
    heap := writeBytesToHeap mem1.heap aid 0 newBs
    effective := mem1.effective.insert aid (.declared τ) }
  have hcr : createStack σ₁.prog.tagEnv σ₁.mem τ ro = .ok (aid, initialDeclaredPtr aid τ, mem1) := by
    rw [hp]
    simp [createStack, show (sizeof G.prog.tagEnv τ == 0) = false from by
      cases h : sizeof G.prog.tagEnv τ <;> simp_all, aid, am, mem1, sz, al, ro]
  have hfresh : σ₁.mem.info.get? aid = none := by
    cases hg : σ₁.mem.info.get? aid with
    | none => rfl
    | some _ =>
      have hlt := hwf.counters_fresh aid (by rw [hg]; rfl)
      simp [aid, C11.allocLtCounters] at hlt
  have hinfo1 : mem1.info.get? aid = some am := ext_get?_insert_self _ _ _
  have hlive1 : mem1.life.get? aid = some .live := ext_get?_insert_self _ _ _
  have heff1 : mem1.effective.get? aid = some (.declared τ) := ext_get?_insert_self _ _ _
  have hstore : storeObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing mem1 (initialDeclaredPtr aid τ) τ lv true = .ok mem2 := by
    rw [hp, hc]
    have hreq : requireLive mem1 aid = .ok am := requireLive_eq_ok hlive1 hinfo1
    have hszNe : (sizeof G.prog.tagEnv τ == 0) = false := by
      cases h : sizeof G.prog.tagEnv τ <;> simp_all
    have hce : checkEffectiveWrite G.prog.tagEnv G.cfg.strictAliasing mem1 aid am [] 0 τ =
        .ok (.declared τ) := by
      unfold checkEffectiveWrite
      rw [heff1]
      by_cases hch : isCharacterType τ = true <;>
        simp [hch, resolveEffSubobj, resolvePath, resolvePath.go, effCompatible]
    unfold storeObj
    simp only [hreq, initialDeclaredPtr, resolveDomain, resolvePath, resolvePath.go,
      accessPathOf, hszNe,
      henc, hlen_new, bind, Except.bind, ↓reduceIte, Bool.false_eq_true, Bool.not_true,
      Bool.false_and, Nat.zero_mul, bne_self_eq_false]
    simp only [am, sz, al, hsz, hce, Nat.zero_add, Nat.zero_mod, bne_self_eq_false,
      Bool.false_eq_true, ↓reduceIte]
    simp [mem2]
  have hwf1 : MemWF G.prog.tagEnv mem1 := MemWF_createStack hwf (by rw [← hp]; exact hcr)
  have hwf2 : MemWF G.prog.tagEnv mem2 := MemWF_storeObj hwf1 (by rw [← hp]; exact hstore)
  have hstep : stepList (.bindParams fid ((did, τ, v) :: rest) created entry ks constParams) σ₁ =
      [(.bindParams fid rest ((did, aid) :: created) entry ks constParams, { σ₁ with mem := mem2 })] := by
    simp only [stepList, stepsTagged, hlv]
    rw [show createStack σ₁.prog.tagEnv σ₁.mem τ (constParams.contains did) =
        .ok (aid, initialDeclaredPtr aid τ, mem1) from hcr]
    simp only [hstore, List.map_cons, List.map_nil]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], .bindParams fid rest ((did, aid) :: created) entry ks constParams, { σ₁ with mem := mem2 }, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose
      ihave Hs0 : stateInterp (GF := GF) σ₁ (ns + 1) obs' nt $$ [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      imod ghost_alloc_fresh hfresh (by simp [am, sz]) hwf1 $$ Hs0 with ⟨Hs1, Hlife, Hslice1⟩
      icases (c11StateInterp_unfold { σ₁ with mem := mem1 } (ns + 1) obs' nt).mp $$ Hs1 with ⟨Hh1, Hi1, Hl1, Ha1, He1, _⟩
      imod ghost_update_slice_bytes (newBs := newBs) (by simp [sz, hlen_new]) $$ Hh1 Hslice1 with ⟨Hh2, Hslice2⟩
      have hEffEq1 : mem1.effective.insert aid (.declared τ) = mem1.effective := by
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro k
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
        by_cases hk : aid = k
        · subst hk; rw [ext_get?_insert_self, heff1]
        · rw [ext_get?_insert_ne _ _ hk]
      have hEffEq2 : expandEffective mem2 = expandEffective mem1 := by
        dsimp only [mem2]; rw [hEffEq1]
        apply Std.ExtTreeMap.ext_getElem?_iff.mpr; intro loc
        rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?,
            get?_expandEffective, get?_expandEffective]
      imodintro
      isplitl [Hh2 Hi1 Hl1 Ha1 He1]
      · iapply (c11StateInterp_unfold { σ₁ with mem := mem2 } (ns + 1) obs' nt).mpr
        rw [hEffEq2]; dsimp only [mem2]
        rw [expandAccess_setEff mem1 aid (.declared τ) _]
        iframe Hh2 Hi1 Hl1 Ha1 He1
        ipureintro; exact ⟨hwf2, hp, hc⟩
      · isplitl [Hcont Hlife Hslice2]
        · unfold Slice; icases Hslice2 with ⟨#Hinfo, Hbs, Hacc, Heff⟩
          iapply Hcont $$ %aid %am %⟨rfl, rfl, rfl, rfl, rfl⟩ Hinfo Hlife [Hbs Hacc Heff]
          iframe Hinfo Hbs Hacc Heff
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wp_call_tuple (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType)) (argCount : Nat) (argsVal : Val) (argVals : List Val)
    (ks : List Frame)
    (hflat : flattenTupleN argCount argsVal = some argVals)
    (hlk : lookupFunByName G.prog name = some (fid, fdef))
    (hsig : sigMatches fdef sig? = true)
    (hlen : argVals.length = fdef.params.length) :
    ▷ WP (ExecExpr.bindParams fid
        ((fdef.params.zip argVals).map fun ((did, ty), v) => (did, ty, v))
        [] fdef.entry (.call a :: ks) fdef.constParams) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.callTuple sig? argCount)) (.tuple [.ofPtr (.funPtr name), argsVal]) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by
    simp [stepList, stepsTagged, stepResumeExpr, launchCall, valAsPtr?, Val.ofPtr,
      hflat, hp, hlk, hsig, show (argVals.length != fdef.params.length) = false by simp [hlen]])

theorem wp_call_direct (a : Activation) (name : String) (fid : FunId) (fdef : FunDef)
    (sig? : Option (CType × List CType)) (ks : List Frame)
    (hlk : lookupFunByName G.prog name = some (fid, fdef))
    (hsig : sigMatches fdef sig? = true)
    (hnp : fdef.params = []) :
    ▷ WP (ExecExpr.bindParams fid [] [] fdef.entry (.call a :: ks) fdef.constParams) @ s; E {{ Φ }} ⊢
      WP (ExecExpr.resume (.expr a (.callFn sig? [])) (.ofPtr (.funPtr name)) ks) @ s; E {{ Φ }} :=
  wp_step_det_pure rfl (fun σ hp _ => by
    simp [stepList, stepsTagged, stepResumeExpr, launchCall, valAsPtr?, Val.ofPtr, hp, hlk, hsig, hnp])

/-- Structured CFG block-invariant rule (via Löb induction) with arbitrary
    continuation frame stack `ks`. -/
theorem wp_cfg_invariants_ks (ks : List Frame) (I : BlockId → Activation → IProp GF)
    (hstep : ∀ pc a,
      (∀ pc' a', ▷ (I pc' a' -∗ WP (ExecExpr.stmt a' pc' ks) @ s; E {{ Φ }})) -∗
      I pc a -∗ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }}) :
    ∀ pc a, I pc a ⊢ WP (ExecExpr.stmt a pc ks) @ s; E {{ Φ }} := by
  intro pc a
  iintro HI
  iloeb as IH generalizing %pc %a
  iapply hstep pc a $$ [] HI
  iintro %pc' %a' !> HI'
  iapply IH $$ HI'

/-- Structured CFG block-invariant rule (via Löb induction): handles loops,
    mutual `goto`, and arbitrary CFG back-edges. -/
theorem wp_cfg_invariants (I : BlockId → Activation → IProp GF)
    (hstep : ∀ pc a,
      (∀ pc' a', ▷ (I pc' a' -∗ WP (ExecExpr.stmt a' pc' []) @ s; E {{ Φ }})) -∗
      I pc a -∗ WP (ExecExpr.stmt a pc []) @ s; E {{ Φ }}) :
    ∀ pc a, I pc a ⊢ WP (ExecExpr.stmt a pc []) @ s; E {{ Φ }} :=
  wp_cfg_invariants_ks [] I hstep

-- =========================================================================
-- Section 5: Monitored `WPΔ`, Erasure & `wp_unseq` Independence Rule
-- =========================================================================

/-- Effect-bounded weakest precondition via a monitored standard Iris `WP`. -/
def WPΔ (δ : Bound) (E : CoPset) (e : ExecExpr) (Φ : Val → IProp GF) : IProp GF :=
  iprop(WP (watchMonitor δ e []) @ Stuckness.NotStuck; E {{ Φ }})

theorem wpΔ_val {δ : Bound} {v : Val} :
    Φ v ⊢ WPΔ (GF := GF) δ E (.val v) Φ := by
  unfold WPΔ watchMonitor finish
  exact wp_value'

theorem wpΔ_wand {δ : Bound} {e : ExecExpr} {Φ Ψ : Val → IProp GF} :
    WPΔ (GF := GF) δ E e Φ -∗ (∀ v, Φ v -∗ Ψ v) -∗ WPΔ δ E e Ψ := by
  unfold WPΔ
  iapply wp_wand

theorem wpΔ_frame_l {δ : Bound} {e : ExecExpr} {R : IProp GF} {Φ : Val → IProp GF} :
    R ∗ WPΔ (GF := GF) δ E e Φ ⊢ WPΔ δ E e (fun v => iprop(R ∗ Φ v)) := by
  unfold WPΔ
  exact wp_frame_l

private theorem wpΔ_unfold_val {δ : Bound} {v : Val} :
    WPΔ (GF := GF) δ E (.val v) Φ ⊢ |={E}=> Φ v := by
  unfold WPΔ watchMonitor finish
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, execToVal]
  exact .rfl

private theorem wpΔ_unfold_fault {δ : Bound} {r : FaultReason}
    {σ₁ : State} {ns : Nat} {obs' : List Unit} {nt : Nat} :
    WPΔ (GF := GF) δ E (.fault r) Φ -∗
    stateInterp σ₁ ns obs' nt -∗
    |={E, ∅}=> ⌜False⌝ := by
  unfold WPΔ watchMonitor
  exact wp_fault_false (obs := []) (obs' := obs')

private theorem wpΔ_step_false_of_nil {δ : Bound} {e : ExecExpr}
    {σ₁ : State} {ns : Nat} {obs' : List Unit} {nt : Nat}
    (hnv : execToVal e = none) (hnf : ∀ reason, e ≠ .fault reason)
    (hnil : stepsTagged e σ₁ = []) :
    WPΔ (GF := GF) δ E e Φ -∗
    stateInterp σ₁ ns obs' nt -∗
    |={E, ∅}=> ⌜False⌝ := by
  unfold WPΔ
  rw [watchMonitor_eq_monitor δ e hnv hnf]
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, execToVal]
  iintro H Hσ
  imod H $$ %σ₁ %ns %([] : List Unit) %obs' %nt Hσ with ⟨%hred, _⟩
  imodintro; ipureintro
  obtain ⟨o, e', σ', eₜ, hp⟩ := hred
  cases o with
  | cons _ _ => exact False.elim hp
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hp
    | nil =>
      change (e', σ') ∈ stepList (.monitor δ e []) σ₁ at hp
      simp [stepList, stepsTagged_monitor_nonval δ e σ₁ hnv hnf, hnil] at hp

private theorem wp_ite_true {b : Bool} {e1 e2 : ExecExpr} {Φ : Val → IProp GF} (hb : b = true) :
    WP (if b then e1 else e2) @ Stuckness.NotStuck; E {{ Φ }} ⊢ WP e1 @ Stuckness.NotStuck; E {{ Φ }} := by
  simp [hb]

private theorem wp_ite_false {b : Bool} {e1 e2 : ExecExpr} {Φ : Val → IProp GF} (hb : b = false) :
    WP (if b then e1 else e2) @ Stuckness.NotStuck; E {{ Φ }} ⊢ WP e2 @ Stuckness.NotStuck; E {{ Φ }} := by
  simp [hb]

private theorem wp_watchMonitor_fault {δ : Bound} {r : FaultReason} {Φ : Val → IProp GF} :
    WP (watchMonitor δ (.fault r) []) @ Stuckness.NotStuck; E {{ Φ }} ⊢ WP (ExecExpr.fault r) @ Stuckness.NotStuck; E {{ Φ }} := by
  simp [watchMonitor]

private theorem wpΔ_step_child {δ : Bound} {e : ExecExpr} {Φ : Val → IProp GF}
    {σ₁ : State} {ns : Nat} {obs' : List Unit} {nt : Nat}
    {d : Effect} {e' : ExecExpr} {σ' : State}
    (hnv : execToVal e = none) (hnf : ∀ reason, e ≠ .fault reason)
    (hmem : (d, e', σ') ∈ stepsTagged e σ₁) :
    WPΔ (GF := GF) δ E e Φ -∗
    stateInterp σ₁ ns obs' nt -∗
    £ 1 -∗
    |={E, ∅}=> ▷ |={∅}=> |={∅, E}=>
      stateInterp σ' (ns + 1) obs' nt ∗
      WP (if δ.allowed d then watchMonitor δ e' [] else .fault .effectBound) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold WPΔ
  rw [watchMonitor_eq_monitor δ e hnv hnf]
  rw [wp_unfold.to_eq]
  simp only [wp.pre, ToVal.toVal, execToVal,
    IrisGS_gen.numLatersPerStep, Nat.zero_add, step_fupdN]
  iintro H Hσ Hcred
  imod H $$ %σ₁ %ns %([] : List Unit) %obs' %nt Hσ with ⟨_, Hnext⟩
  have hmon : ((if δ.allowed d then watchMonitor δ e' [] else .fault .effectBound), σ') ∈
      stepList (.monitor δ e []) σ₁ := by
    simp only [stepList, stepsTagged_monitor_nonval δ e σ₁ hnv hnf,
      List.map_map, Function.comp_def, List.mem_map]
    refine ⟨(d, e', σ'), hmem, ?_⟩
    by_cases ha : δ.allowed d = true <;> simp [ha]
  imod Hnext $$ %_ %σ' %([] : List ExecExpr) %hmon Hcred with HstepFupd
  imodintro
  iintro !>
  imod HstepFupd with Hpost
  imod Hpost with ⟨Hσ', Hwp', _⟩
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hc; imod Hc; imodintro
  isplitl [Hσ']
  · simp only [List.length_nil, Nat.add_zero]; iexact Hσ'
  · iexact Hwp'

/-- Monitor erasure: a monitored `WPΔ` always implies the unmonitored `WP`. -/
theorem wpΔ_erase {δ : Bound} {e : ExecExpr} :
    WPΔ (GF := GF) δ E e Φ ⊢ WP e @ Stuckness.NotStuck; E {{ Φ }} := by
  iintro H
  iloeb as IH generalizing %e
  by_cases hv : ∃ v, e = .val v
  · obtain ⟨v, rfl⟩ := hv
    iapply wp_value_fupd'.mpr
    iapply wpΔ_unfold_val $$ H
  · by_cases hf : ∃ r, e = .fault r
    · obtain ⟨r, rfl⟩ := hf
      unfold WPΔ watchMonitor
      iexact H
    · have hnv : execToVal e = none := by
        cases e with
        | val v => exact absurd ⟨v, rfl⟩ hv
        | _ => rfl
      have hnf : ∀ r, e ≠ .fault r := fun r heq => hf ⟨r, heq⟩
      rw [wp_unfold.to_eq]
      simp only [wp.pre, ToVal.toVal, hnv,
        IrisGS_gen.numLatersPerStep, Nat.zero_add, step_fupdN]
      iintro %σ₁ %ns %obs %obs' %nt Hσ
      by_cases hnil : stepsTagged e σ₁ = []
      · cases obs with
        | cons _ _ =>
          imod wpΔ_step_false_of_nil hnv hnf hnil $$ H Hσ with %hf'
          exact False.elim hf'
        | nil =>
          imod wpΔ_step_false_of_nil hnv hnf hnil $$ H Hσ with %hf'
          exact False.elim hf'
      · iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose
        isplit
        · ipureintro
          cases hs : stepsTagged e σ₁ with
          | nil => exact absurd hs hnil
          | cons p _ =>
            obtain ⟨d, ec, σc⟩ := p
            refine ⟨[], ec, σc, [], ?_⟩
            change (ec, σc) ∈ stepList e σ₁
            simp [stepList, hs]
        · iintro %e₂ %σ₂ %eₜ %hstep Hcred
          cases obs with
          | cons _ _ => exact False.elim hstep
          | nil =>
            cases eₜ with
            | cons _ _ => exact False.elim hstep
            | nil =>
              change (e₂, σ₂) ∈ stepList e σ₁ at hstep
              simp only [stepList, List.mem_map] at hstep
              obtain ⟨⟨d, ec, σc⟩, hmem, hpair⟩ := hstep
              obtain ⟨he2, hσ2⟩ := Prod.mk.inj hpair
              rw [← he2, ← hσ2]
              imod Hclose
              imod wpΔ_step_child hnv hnf hmem $$ H Hσ Hcred with HstepFupd
              imodintro; iintro !>
              imod HstepFupd with Hpost
              imod Hpost with ⟨Hσ', Hwp'⟩
              by_cases ha : δ.allowed d = true
              · ihave HwpM : WPΔ (GF := GF) δ E ec Φ $$ [Hwp']
                · unfold WPΔ; iapply wp_ite_true ha $$ Hwp'
                iapply fupd_mask_intro Std.LawfulSet.empty_subset
                iintro Hc; imod Hc; imodintro
                isplitl [Hσ']
                · simp only [↓reduceIte, List.length_nil, Nat.add_zero]; iexact Hσ'
                · isplitl [IH HwpM]
                  · iapply IH $$ %ec HwpM
                  · simp only [BigOpL.bigOpL_nil]; itrivial
              · ihave HwpF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ Φ }} $$ [Hwp']
                · iapply wp_ite_false (Bool.eq_false_iff.mpr ha) $$ Hwp'
                iapply fupd_false_elim
                iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpF Hσ'

private theorem wpΔ_monitor_intro {δ : Bound} {e : ExecExpr} {Φ : Val → IProp GF}
    (hnv : execToVal e = none) (hnf : ∀ r, e ≠ .fault r) :
    WP (ExecExpr.monitor δ e []) @ Stuckness.NotStuck; E {{ Φ }} ⊢ WPΔ (GF := GF) δ E e Φ := by
  unfold WPΔ
  rw [watchMonitor_eq_monitor δ e hnv hnf]

private theorem wpΔ_monitor_elim {δ : Bound} {e : ExecExpr} {Φ : Val → IProp GF} :
    WPΔ (GF := GF) δ E e Φ ⊢ WP (watchMonitor δ e []) @ Stuckness.NotStuck; E {{ Φ }} := by
  unfold WPΔ
  exact .rfl

/-- Lift a deterministic `.empty`-effect step into monitored `WPΔ`. -/
theorem wpΔ_step_det_pure {δ : Bound} {e e' : ExecExpr}
    (hnone : execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → stepsTagged e σ = [(.empty, e', σ)]) :
    ▷ WPΔ (GF := GF) δ E e' Φ ⊢ WPΔ (GF := GF) δ E e Φ := by
  iintro Hwp
  iapply wpΔ_monitor_intro hnone hnf
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hlist : stepList (.monitor δ e []) σ₁ = [(watchMonitor δ e' [], σ₁)] := by
    simp only [stepList]
    rw [stepsTagged_monitor_nonval δ e σ₁ hnone hnf, hstep σ₁ hp hc]
    simp [allowed_empty]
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
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hwp]
        · iapply wpΔ_monitor_elim $$ Hwp
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Lift a deterministic `.empty`-effect step that depends on a live allocation into plain `WP`. -/
theorem wp_step_det_slice {e e' : ExecExpr} {aid : AllocId} {off : Nat} {q : Qp}
    {am : AllocMeta} {Eeff : EffTypeState} {bs : List MemByte}
    (hne : bs.length > 0)
    (hnone : execToVal e = none)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → requireLive σ.mem aid = .ok am →
      stepList e σ = [(e', σ)]) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    ▷ (Slice aid off q am Eeff bs -∗ WP e' @ s; E {{ Φ }}) -∗
    WP e @ s; E {{ Φ }} := by
  iintro Hslice Hcont
  iapply wp_lift_step hnone
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
  have hlist := hstep σ₁ hp hc hreq
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    cases s <;> simp only [Stuckness.MaybeReducible]
    exact ⟨[], e', σ₁, [], by change _ ∈ stepList _ _; rw [hlist]; simp⟩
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
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont Hslice]
        · iapply Hcont $$ Hslice
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Lift a deterministic `.empty`-effect step that depends on a live allocation into monitored `WPΔ`. -/
theorem wpΔ_step_det_slice {δ : Bound} {e e' : ExecExpr} {aid : AllocId} {off : Nat} {q : Qp}
    {am : AllocMeta} {Eeff : EffTypeState} {bs : List MemByte}
    (hne : bs.length > 0)
    (hnone : execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → requireLive σ.mem aid = .ok am →
      stepsTagged e σ = [(.empty, e', σ)]) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    ▷ (Slice aid off q am Eeff bs -∗ WPΔ (GF := GF) δ E e' Φ) -∗
    WPΔ (GF := GF) δ E e Φ := by
  iintro Hslice Hcont
  iapply wpΔ_monitor_intro hnone hnf
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, _, _, _⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hreq : requireLive σ₁.mem aid = .ok am := requireLive_eq_ok hlive hinfo
  have hlist : stepList (.monitor δ e []) σ₁ = [(watchMonitor δ e' [], σ₁)] := by
    simp only [stepList]
    rw [stepsTagged_monitor_nonval δ e σ₁ hnone hnf, hstep σ₁ hp hc hreq]
    simp [allowed_empty]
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
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont Hslice]
        · iapply wpΔ_monitor_elim; iapply Hcont $$ Hslice
        · simp only [BigOpL.bigOpL_nil]; itrivial

/-- Monitored frame bind rule for `WPΔ`. -/
theorem wpΔ_bind_frame {δ : Bound} (k : Frame) (e : ExecExpr) :
    WPΔ (GF := GF) δ E e (fun v => WPΔ (GF := GF) δ E (plug k (.val v)) Φ) ⊢
      WPΔ (GF := GF) δ E (plug k e) Φ := by
  iintro H
  iloeb as IH generalizing %e
  by_cases hv : ∃ v, e = .val v
  · obtain ⟨v, rfl⟩ := hv
    have hv' : iprop(WPΔ (GF := GF) δ E (.val v) (fun v => WPΔ (GF := GF) δ E (plug k (.val v)) Φ)) ⊢
        |={E}=> WPΔ (GF := GF) δ E (plug k (.val v)) Φ := wpΔ_unfold_val
    simp only [WPΔ] at hv' ⊢
    iapply fupd_wp
    iapply hv' $$ H
  · by_cases hf : ∃ r, e = .fault r
    · obtain ⟨r, rfl⟩ := hf
      have : plug k (.fault r) = .fault r := rfl
      rw [this]
      unfold WPΔ watchMonitor
      iapply (wp_unfold (e := ExecExpr.fault r)).mpr
      simp only [wp.pre, ToVal.toVal, execToVal]
      iintro %σ₁ %ns %obs %obs' %nt Hσ
      imod wp_fault_false (obs := obs) (obs' := obs') $$ H Hσ with %hf'
      exact False.elim hf'
    · have hnv : execToVal e = none := by
        cases e with
        | val v => exact absurd ⟨v, rfl⟩ hv
        | _ => rfl
      have hnf : ∀ r, e ≠ .fault r := fun r h => hf ⟨r, h⟩
      have hnvp : execToVal (plug k e) = none := by
        cases e <;> rfl
      have hnfp : ∀ r, plug k e ≠ .fault r := by
        intro r h
        cases e <;> simp [plug] at h
        exact hnf _ rfl
      iapply wpΔ_monitor_intro hnvp hnfp
      iapply (wp_unfold (e := ExecExpr.monitor δ (plug k e) [])).mpr
      simp only [wp.pre, ToVal.toVal, execToVal,
        IrisGS_gen.numLatersPerStep, Nat.zero_add, step_fupdN]
      iintro %σ₁ %ns %obs %obs' %nt Hσ
      by_cases hnil : stepsTagged e σ₁ = []
      · cases obs with
        | cons _ _ =>
          imod wpΔ_step_false_of_nil hnv hnf hnil $$ H Hσ with %hf'
          exact False.elim hf'
        | nil =>
          imod wpΔ_step_false_of_nil hnv hnf hnil $$ H Hσ with %hf'
          exact False.elim hf'
      · iapply fupd_mask_intro Std.LawfulSet.empty_subset
        iintro Hclose
        isplit
        · ipureintro
          cases hs : stepsTagged e σ₁ with
          | nil => exact absurd hs hnil
          | cons p _ =>
            obtain ⟨d, e', σ'⟩ := p
            refine ⟨[], if δ.allowed d then watchMonitor δ (plug k e') [] else .fault .effectBound, σ', [], ?_⟩
            change _ ∈ stepList (.monitor δ (plug k e) []) σ₁
            simp only [stepList]
            rw [stepsTagged_monitor_nonval δ (plug k e) σ₁ hnvp hnfp,
                stepsTagged_plug_expr_resume k e σ₁ hnv, hs]
            simp only [List.map_cons, List.mem_cons]
            left; by_cases ha : δ.allowed d = true <;> simp [ha]
        · iintro %e₂ %σ₂ %eₜ %hstep Hcred
          cases obs with
          | cons _ _ => exact False.elim hstep
          | nil =>
            cases eₜ with
            | cons _ _ => exact False.elim hstep
            | nil =>
              change (e₂, σ₂) ∈ stepList (.monitor δ (plug k e) []) σ₁ at hstep
              simp only [stepList] at hstep
              rw [stepsTagged_monitor_nonval δ (plug k e) σ₁ hnvp hnfp,
                  stepsTagged_plug_expr_resume k e σ₁ hnv] at hstep
              simp only [List.map_map, Function.comp_def, List.mem_map] at hstep
              obtain ⟨⟨d, e', σ'⟩, hmem, hpair⟩ := hstep
              obtain ⟨he2, hσ2⟩ := Prod.mk.inj hpair
              rw [← he2, ← hσ2]
              imod Hclose
              imod wpΔ_step_child hnv hnf hmem $$ H Hσ Hcred with HstepFupd
              imodintro; iintro !>
              imod HstepFupd with Hpost
              imod Hpost with ⟨Hσ', Hwp'⟩
              by_cases ha : δ.allowed d = true
              · ihave HwpM : WPΔ (GF := GF) δ E e' (fun v => WPΔ (GF := GF) δ E (plug k (.val v)) Φ) $$ [Hwp']
                · unfold WPΔ; iapply wp_ite_true ha $$ Hwp'
                iapply fupd_mask_intro Std.LawfulSet.empty_subset
                iintro Hc; imod Hc; imodintro
                isplitl [Hσ']
                · simp only [ha, ↓reduceIte, List.length_nil, Nat.add_zero]; iexact Hσ'
                · isplitl [IH HwpM]
                  · simp only [ha, ↓reduceIte]
                    iapply wpΔ_monitor_elim
                    iapply IH $$ %e' HwpM
                  · simp only [BigOpL.bigOpL_nil]; itrivial
              · ihave HwpF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ _ }} $$ [Hwp']
                · iapply wp_ite_false (Bool.eq_false_iff.mpr ha) $$ Hwp'
                iapply fupd_false_elim
                iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpF Hσ'

/-- Strict typed load rule for read-only monitored `WPΔ`. -/
theorem wpΔ_load_strict (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (q : Qp) (lv : LoadedVal) (ks : List Frame)
    (hdec_of_rep : ∀ bs, bs.length = sizeof G.prog.tagEnv τ →
      Represents G.prog.tagEnv τ bs lv → decodeObj G.prog.tagEnv τ bs = some lv)
    (hspec : isNonCharScalar τ = true → ∃ ov, lv = .specified ov) :
    PointsTo (GF := GF) am Eeff p τ q lv -∗
    ▷ (PointsTo am Eeff p τ q lv -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded lv) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load τ)) (.ofPtr p) ks) Φ := by
  iintro Hpt Hcont
  unfold PointsTo
  icases Hpt with ⟨%aid, %off, %bs, %⟨hvta, hlen, hrep⟩, Hslice⟩
  iapply wpΔ_monitor_intro rfl (by intro r h; cases h)
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  have hne : bs.length > 0 := by
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj _ _ _ => obtain ⟨_, _, _, _, hsz, _⟩ := hvta; omega
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, hread⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hdec : decodeObj G.prog.tagEnv τ bs = some lv := hdec_of_rep bs hlen hrep
  have hload : loadObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p τ = .ok lv := by
    rw [hp, hc]
    exact validTypedAccess_loadObj hvta hinfo hlive heff hlen hread hdec hspec
  have hallow : Bound.readOnly.allowed (accessReadEffect G.prog.tagEnv p τ) = true :=
    allowed_readOnly_accessRead G.prog.tagEnv p τ
  have hstep : stepList (.monitor Bound.readOnly (.resume (.expr a (.load τ)) (.ofPtr p) ks) []) σ₁ =
      [(watchMonitor Bound.readOnly (finish (.loaded lv) ks) [], σ₁)] := by
    rw [hp] at hload
    simp only [stepList]
    rw [stepsTagged_monitor_nonval Bound.readOnly _ σ₁ rfl (by intro r h; cases h)]
    simp [stepsTagged, stepResumeExpr, valAsPtr?, Val.ofPtr, hload, hp, hallow]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor Bound.readOnly (finish (.loaded lv) ks) [], σ₁, [],
      by change _ ∈ stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose; imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hcont Hslice]
        · iapply wpΔ_monitor_elim
          iapply Hcont
          iexists aid, off, bs
          isplitr; · ipureintro; exact ⟨hvta, hlen, hrep⟩
          · iexact Hslice
        · simp only [BigOpL.bigOpL_nil]; itrivial

theorem wpΔ_load_int (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τi : IntType) (q : Qp) (n : Int) (ks : List Frame) :
    PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) -∗
    ▷ (PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.int τi n))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.int τi))) (.ofPtr p) ks) Φ :=
  wpΔ_load_strict a am Eeff p (.int τi) q (.specified (.int τi n)) ks
    (fun _ _ hrep => decodeObj_of_Represents_int hrep)
    (fun _ => ⟨.int τi n, rfl⟩)

theorem wpΔ_load_ptr (a : Activation) (am : AllocMeta) (Eeff : EffTypeState)
    (p tgt : PtrVal) (qual : C11.Qualifiers) (pt : CType) (q : Qp) (ks : List Frame) :
    PointsTo (GF := GF) am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
    ▷ (PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) -∗
        WPΔ (GF := GF) Bound.readOnly E (finish (.loaded (.specified (.ptr tgt))) ks) Φ) -∗
    WPΔ (GF := GF) Bound.readOnly E (ExecExpr.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) ks) Φ :=
  wpΔ_load_strict a am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) ks
    (fun _ _ hrep => decodeObj_of_Represents_ptr hrep)
    (fun _ => ⟨.ptr tgt, rfl⟩)

/-- Generalized `wp_unseq` over residual executions and accumulated footprints. -/
theorem wp_unseq_gen {δ1 δ2 : Bound} {l r : ExecExpr} {hl hr pl pr : Footprint}
    {Φ1 Φ2 Ψ : Val → IProp GF}
    (hInd : boundIndep δ1 δ2)
    (hhl : fpWithin hl δ1) (hhr : fpWithin hr δ2)
    (hpl : fpWithin pl δ1) (hpr : fpWithin pr δ2)
    (hcall : ¬ (hasActiveCall l = true ∧ hasActiveCall r = true)) :
    WPΔ (GF := GF) δ1 E l Φ1 -∗
    WPΔ (GF := GF) δ2 E r Φ2 -∗
    (∀ v1 v2, Φ1 v1 -∗ Φ2 v2 -∗ Ψ (.tuple [v1, v2])) -∗
    WPΔ (GF := GF) (δ1.union δ2) E (ExecExpr.unseq l r hl hr [] pl pr none) Ψ := by
  iintro H1 H2 Hjoin
  iloeb as IH generalizing %l %r %hl %hr %pl %pr %hhl %hhr %hpl %hpr %hcall
  by_cases hboth : (∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)
  · rcases hboth with ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩
    iapply wpΔ_monitor_intro rfl (by intro r h; cases h)
    have hpendU : (δ1.union δ2).allowed { pending := pl.union pr } = true := by
      have hpU : fpWithin (pl.union pr) (δ1.union δ2) := by
        refine ⟨?_, ?_⟩
        · intro k hk
          simp only [Footprint.union, List.mem_append] at hk
          simp only [Bound.union, Bool.or_eq_true]
          exact hk.elim (fun h => .inl (hpl.1 k h)) (fun h => .inr (hpr.1 k h))
        · intro k hk
          simp only [Footprint.union, List.mem_append] at hk
          simp only [Bound.union, Bool.or_eq_true]
          exact hk.elim (fun h => .inl (hpl.2 k h)) (fun h => .inr (hpr.2 k h))
      simp only [Bound.allowed, List.all_nil, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
      exact hpU
    iapply wp_step_det_pure (e' := .val (.tuple [v1, v2])) rfl (fun _ _ _ => by
      simp [stepList, stepsTagged, finish, watchMonitor, hpendU])
    iintro !>
    iapply wp_value_fupd'.mpr
    imod wpΔ_unfold_val $$ H1 with Hv1
    imod wpΔ_unfold_val $$ H2 with Hv2
    imodintro
    iapply Hjoin $$ Hv1 Hv2
  · iapply wpΔ_monitor_intro rfl (by intro r h; cases h)
    iapply (wp_unfold (e := ExecExpr.monitor (δ1.union δ2) (.unseq l r hl hr [] pl pr none) [])).mpr
    simp only [wp.pre, ToVal.toVal, execToVal,
      IrisGS_gen.numLatersPerStep, Nat.zero_add, step_fupdN]
    iintro %σ₁ %ns %obs %obs' %nt Hσ
    by_cases hne : stepsTagged (.unseq l r hl hr [] pl pr none) σ₁ = []
    · rw [stepsTagged_unseq_nonval_gen l r hl hr pl pr none σ₁ hboth] at hne
      have ⟨hlNil, hrNil⟩ := List.append_eq_nil_iff.mp hne
      by_cases hnvL : execToVal l = none
      · by_cases hRact : hasActiveCall r = true
        · have hLact : hasActiveCall l = false := by
            cases h : hasActiveCall l with
            | false => rfl
            | true => exact absurd ⟨h, hRact⟩ hcall
          simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hrNil
          have hnvR : execToVal r = none := by
            cases r with
            | val _ => cases hRact
            | _ => rfl
          have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => by
            subst heq; cases hRact
          cases obs with
          | cons _ _ =>
            imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf
            exact False.elim hf
          | nil =>
            imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf
            exact False.elim hf
        · simp only [Bool.eq_false_iff.mpr hRact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hlNil
          by_cases hfltL : ∃ reason, l = .fault reason
          · obtain ⟨reason, rfl⟩ := hfltL
            cases obs with
            | cons _ _ =>
              imod wpΔ_unfold_fault $$ H1 Hσ with %hf
              exact False.elim hf
            | nil =>
              imod wpΔ_unfold_fault $$ H1 Hσ with %hf
              exact False.elim hf
          · have hnfL : ∀ reason, l ≠ .fault reason := fun reason heq => hfltL ⟨reason, heq⟩
            cases obs with
            | cons _ _ =>
              imod wpΔ_step_false_of_nil hnvL hnfL hlNil $$ H1 Hσ with %hf
              exact False.elim hf
            | nil =>
              imod wpΔ_step_false_of_nil hnvL hnfL hlNil $$ H1 Hσ with %hf
              exact False.elim hf
      · obtain ⟨v1, rfl⟩ : ∃ v1, l = .val v1 := by
          cases he : l with
          | val v => exact ⟨v, rfl⟩
          | _ => exact absurd (by simp [he, execToVal]) hnvL
        have hnvR : execToVal r = none := by
          cases r with
          | val v2 => exact absurd ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩ hboth
          | _ => rfl
        have hLact : hasActiveCall (.val v1) = false := rfl
        simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hrNil
        by_cases hfltR : ∃ reason, r = .fault reason
        · obtain ⟨reason, rfl⟩ := hfltR
          cases obs with
          | cons _ _ =>
            imod wpΔ_unfold_fault $$ H2 Hσ with %hf
            exact False.elim hf
          | nil =>
            imod wpΔ_unfold_fault $$ H2 Hσ with %hf
            exact False.elim hf
        · have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => hfltR ⟨reason, heq⟩
          cases obs with
          | cons _ _ =>
            imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf
            exact False.elim hf
          | nil =>
            imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf
            exact False.elim hf
    · iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hclose
      isplit
      · ipureintro
        cases hls : stepsTagged (.unseq l r hl hr [] pl pr none) σ₁ with
        | nil => exact absurd hls hne
        | cons p _ =>
          obtain ⟨d, e', σ'⟩ := p
          refine ⟨[], if (δ1.union δ2).allowed d then watchMonitor (δ1.union δ2) e' [] else .fault .effectBound, σ', [], ?_⟩
          change _ ∈ stepList (.monitor (δ1.union δ2) (.unseq l r hl hr [] pl pr none) []) σ₁
          simp only [stepList]
          rw [stepsTagged_monitor_nonval (δ1.union δ2) (.unseq l r hl hr [] pl pr none) σ₁ rfl (by intro r h; cases h)]
          simp only [hls, List.map_cons, List.mem_cons]
          left; by_cases ha : (δ1.union δ2).allowed d = true <;> simp [ha]
      · iintro %e₂ %σ₂ %eₜ %hstep Hcred
        cases obs with
        | cons _ _ => exact False.elim hstep
        | nil =>
          cases eₜ with
          | cons _ _ => exact False.elim hstep
          | nil =>
            change (e₂, σ₂) ∈ stepList (.monitor (δ1.union δ2) (.unseq l r hl hr [] pl pr none) []) σ₁ at hstep
            simp only [stepList] at hstep
            rw [stepsTagged_monitor_nonval (δ1.union δ2) (.unseq l r hl hr [] pl pr none) σ₁ rfl (by intro r h; cases h)] at hstep
            simp only [List.map_map, Function.comp_def, List.mem_map] at hstep
            obtain ⟨⟨d, ec, σc⟩, hmem, hpair⟩ := hstep
            obtain ⟨he2, hσ2⟩ := Prod.mk.inj hpair
            rw [stepsTagged_unseq_nonval_gen l r hl hr pl pr none σ₁ hboth, List.mem_append] at hmem
            imod Hclose
            rcases hmem with hL | hR
            · by_cases hRact : hasActiveCall r = true
              · simp [hRact] at hL
              · simp only [hRact, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hL
                obtain ⟨⟨d', l', σ'⟩, hmemL, heqL⟩ := hL
                have hnvL : execToVal l = none := by
                  cases l with | val _ => simp [stepsTagged] at hmemL | _ => rfl
                by_cases hfltL : ∃ reason, l = .fault reason
                · obtain ⟨reason, rfl⟩ := hfltL; simp [stepsTagged] at hmemL
                · have hnfL : ∀ reason, l ≠ .fault reason := fun reason heq => hfltL ⟨reason, heq⟩
                  imod wpΔ_step_child hnvL hnfL hmemL $$ H1 Hσ Hcred with HstepFupd
                  imodintro; iintro !>
                  imod HstepFupd with Hpost
                  imod Hpost with ⟨Hσ', HwpL'⟩
                  by_cases ha1 : δ1.allowed d' = true
                  · ihave HwpLM : WPΔ (GF := GF) δ1 E l' Φ1 $$ [HwpL']
                    · unfold WPΔ; iapply wp_ite_true ha1 $$ HwpL'
                    by_cases hfl : ∃ reason, l' = .fault reason
                    · obtain ⟨reason, rfl⟩ := hfl
                      dsimp only at heqL
                      iapply fupd_false_elim
                      iapply wpΔ_unfold_fault $$ HwpLM Hσ'
                    · have hnfl : ∀ reason, l' ≠ .fault reason := fun reason heq => hfl ⟨reason, heq⟩
                      have heqL' :
                          (let exp := if hasActiveCall l || hasActiveCall l' then .empty else d'.exposed
                           let hl' := hl.union exp
                           let pl' := if d'.seqTop then .empty else pl.union d'.pending
                           if Footprint.conflicts hl' hr then (d', ExecExpr.fault .unsequenced, σ')
                           else (d', ExecExpr.unseq l' r hl' hr [] pl' pr none, σ')) = (d, ec, σc) := by
                        cases l' with
                        | fault reason => exact absurd rfl (hnfl reason)
                        | _ => exact heqL
                      have hexp : fpWithin (if hasActiveCall l || hasActiveCall l' then .empty else d'.exposed) δ1 := by
                        split
                        · exact fpWithin_empty δ1
                        · exact exposed_within_of_allowed ha1
                      have hhl' := fpWithin_union hhl hexp
                      have hpl' : fpWithin (if d'.seqTop then .empty else pl.union d'.pending) δ1 := by
                        split
                        · exact fpWithin_empty δ1
                        · exact fpWithin_union hpl (pending_within_of_allowed ha1)
                      have hnoc := no_conflict_of_indep hInd hhl' hhr
                      simp only [hnoc, Bool.false_eq_true, ↓reduceIte] at heqL'
                      obtain ⟨hd_eq, hrest⟩ := Prod.mk.inj heqL'
                      obtain ⟨hec_eq, hσ_eq⟩ := Prod.mk.inj hrest
                      subst hd_eq hσ_eq hec_eq
                      have haU : (δ1.union δ2).allowed d' = true := allowed_union_left ha1
                      rw [← he2, ← hσ2]
                      simp only [haU, ↓reduceIte]
                      have hcall' : ¬ (hasActiveCall l' = true ∧ hasActiveCall r = true) := by
                        rintro ⟨_, hrA⟩; exact absurd hrA hRact
                      iapply fupd_mask_intro Std.LawfulSet.empty_subset
                      iintro Hc; imod Hc; imodintro
                      isplitl [Hσ']
                      · simp only [List.length_nil, Nat.add_zero]; iexact Hσ'
                      · isplitl [IH HwpLM H2 Hjoin]
                        · iapply wpΔ_monitor_elim
                          iapply IH $$ %l' %r %_ %hr %_ %pr %hhl' %hhr %hpl' %hpr %hcall' [HwpLM] H2 Hjoin
                          iexact HwpLM
                        · simp only [BigOpL.bigOpL_nil]; itrivial
                  · ihave HwpLF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ Φ1 }} $$ [HwpL']
                    · iapply wp_ite_false (Bool.eq_false_iff.mpr ha1) $$ HwpL'
                    iapply fupd_false_elim
                    iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpLF Hσ'
            · by_cases hLact : hasActiveCall l = true
              · simp [hLact] at hR
              · simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hR
                obtain ⟨⟨d', r', σ'⟩, hmemR, heqR⟩ := hR
                have hnvR : execToVal r = none := by
                  cases r with | val _ => simp [stepsTagged] at hmemR | _ => rfl
                by_cases hfltR : ∃ reason, r = .fault reason
                · obtain ⟨reason, rfl⟩ := hfltR; simp [stepsTagged] at hmemR
                · have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => hfltR ⟨reason, heq⟩
                  imod wpΔ_step_child hnvR hnfR hmemR $$ H2 Hσ Hcred with HstepFupd
                  imodintro; iintro !>
                  imod HstepFupd with Hpost
                  imod Hpost with ⟨Hσ', HwpR'⟩
                  by_cases ha2 : δ2.allowed d' = true
                  · ihave HwpRM : WPΔ (GF := GF) δ2 E r' Φ2 $$ [HwpR']
                    · unfold WPΔ; iapply wp_ite_true ha2 $$ HwpR'
                    by_cases hfr : ∃ reason, r' = .fault reason
                    · obtain ⟨reason, rfl⟩ := hfr
                      dsimp only at heqR
                      iapply fupd_false_elim
                      iapply wpΔ_unfold_fault $$ HwpRM Hσ'
                    · have hnfr : ∀ reason, r' ≠ .fault reason := fun reason heq => hfr ⟨reason, heq⟩
                      have heqR' :
                          (let exp := if hasActiveCall r || hasActiveCall r' then .empty else d'.exposed
                           let hr' := hr.union exp
                           let pr' := if d'.seqTop then .empty else pr.union d'.pending
                           if Footprint.conflicts hl hr' then (d', ExecExpr.fault .unsequenced, σ')
                           else (d', ExecExpr.unseq l r' hl hr' [] pl pr' none, σ')) = (d, ec, σc) := by
                        cases r' with
                        | fault reason => exact absurd rfl (hnfr reason)
                        | _ => exact heqR
                      have hexp : fpWithin (if hasActiveCall r || hasActiveCall r' then .empty else d'.exposed) δ2 := by
                        split
                        · exact fpWithin_empty δ2
                        · exact exposed_within_of_allowed ha2
                      have hhr' := fpWithin_union hhr hexp
                      have hpr' : fpWithin (if d'.seqTop then .empty else pr.union d'.pending) δ2 := by
                        split
                        · exact fpWithin_empty δ2
                        · exact fpWithin_union hpr (pending_within_of_allowed ha2)
                      have hnoc := no_conflict_of_indep hInd hhl hhr'
                      simp only [hnoc, Bool.false_eq_true, ↓reduceIte] at heqR'
                      obtain ⟨hd_eq, hrest⟩ := Prod.mk.inj heqR'
                      obtain ⟨hec_eq, hσ_eq⟩ := Prod.mk.inj hrest
                      subst hd_eq hσ_eq hec_eq
                      have haU : (δ1.union δ2).allowed d' = true := allowed_union_right ha2
                      rw [← he2, ← hσ2]
                      simp only [haU, ↓reduceIte]
                      have hcall' : ¬ (hasActiveCall l = true ∧ hasActiveCall r' = true) := by
                        rintro ⟨hlA, _⟩; exact absurd hlA hLact
                      iapply fupd_mask_intro Std.LawfulSet.empty_subset
                      iintro Hc; imod Hc; imodintro
                      isplitl [Hσ']
                      · simp only [List.length_nil, Nat.add_zero]; iexact Hσ'
                      · isplitl [IH H1 HwpRM Hjoin]
                        · iapply wpΔ_monitor_elim
                          iapply IH $$ %l %r' %hl %_ %pl %_ %hhl %hhr' %hpl %hpr' %hcall' H1 [HwpRM] Hjoin
                          iexact HwpRM
                        · simp only [BigOpL.bigOpL_nil]; itrivial
                  · ihave HwpRF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ Φ2 }} $$ [HwpR']
                    · iapply wp_ite_false (Bool.eq_false_iff.mpr ha2) $$ HwpR'
                    iapply fupd_false_elim
                    iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpRF Hσ'

/-- Unsequenced independence rule for ISO C11 expressions. -/
theorem wp_unseq {δ1 δ2 : Bound} {e1 e2 : ExecExpr} {Φ1 Φ2 Ψ : Val → IProp GF}
    (hInd : boundIndep δ1 δ2)
    (hcall : ¬ (hasActiveCall e1 = true ∧ hasActiveCall e2 = true)) :
    WPΔ (GF := GF) δ1 E e1 Φ1 -∗
    WPΔ (GF := GF) δ2 E e2 Φ2 -∗
    (∀ v1 v2, Φ1 v1 -∗ Φ2 v2 -∗ Ψ (.tuple [v1, v2])) -∗
    WPΔ (GF := GF) (δ1.union δ2) E (ExecExpr.unseqInit e1 e2 []) Ψ :=
  wp_unseq_gen hInd (fpWithin_empty δ1) (fpWithin_empty δ2) (fpWithin_empty δ1) (fpWithin_empty δ2) hcall

/-- Generalized `wp_unseq_store` over residual executions and accumulated footprints. -/
theorem wp_unseq_store_gen {δ1 δ2 : Bound} {l r : ExecExpr} {hl hr pl pr : Footprint}
    {a : Activation} {τ : CType} {Φ1 Φ2 Ψ : Val → IProp GF}
    (hInd : boundIndep δ1 δ2)
    (hhl : fpWithin hl δ1) (hhr : fpWithin hr δ2)
    (hpl : fpWithin pl δ1) (hpr : fpWithin pr δ2)
    (hcall : ¬ (hasActiveCall l = true ∧ hasActiveCall r = true)) :
    WPΔ (GF := GF) δ1 E l Φ1 -∗
    WPΔ (GF := GF) δ2 E r Φ2 -∗
    (∀ v1 v2 hl' hr' pl' pr',
      ⌜fpWithin hl' δ1 ∧ fpWithin hr' δ2 ∧ fpWithin pl' δ1 ∧ fpWithin pr' δ2⌝ -∗
      Φ1 v1 -∗ Φ2 v2 -∗
      WP (ExecExpr.unseq (.val v1) (.val v2) hl' hr' [] pl' pr' (some (a, τ))) @ Stuckness.NotStuck; E {{ Ψ }}) -∗
    WP (ExecExpr.unseq l r hl hr [] pl pr (some (a, τ))) @ Stuckness.NotStuck; E {{ Ψ }} := by
  iintro H1 H2 Hjoin
  iloeb as IH generalizing %l %r %hl %hr %pl %pr %hhl %hhr %hpl %hpr %hcall
  by_cases hboth : (∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)
  · rcases hboth with ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩
    iapply fupd_wp
    imod wpΔ_unfold_val $$ H1 with Hv1
    imod wpΔ_unfold_val $$ H2 with Hv2
    imodintro
    iapply Hjoin $$ %v1 %v2 %hl %hr %pl %pr %(⟨hhl, hhr, hpl, hpr⟩) Hv1 Hv2
  · iapply (wp_unfold (e := ExecExpr.unseq l r hl hr [] pl pr (some (a, τ)))).mpr
    simp only [wp.pre, ToVal.toVal, execToVal,
      IrisGS_gen.numLatersPerStep, Nat.zero_add, step_fupdN]
    iintro %σ₁ %ns %obs %obs' %nt Hσ
    by_cases hne : stepsTagged (.unseq l r hl hr [] pl pr (some (a, τ))) σ₁ = []
    · rw [stepsTagged_unseq_nonval_gen l r hl hr pl pr (some (a, τ)) σ₁ hboth] at hne
      have ⟨hlNil, hrNil⟩ := List.append_eq_nil_iff.mp hne
      by_cases hnvL : execToVal l = none
      · by_cases hRact : hasActiveCall r = true
        · have hLact : hasActiveCall l = false := by
            cases h : hasActiveCall l with
            | false => rfl
            | true => exact absurd ⟨h, hRact⟩ hcall
          simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hrNil
          have hnvR : execToVal r = none := by
            cases r with | val _ => cases hRact | _ => rfl
          have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => by subst heq; cases hRact
          cases obs with
          | cons _ _ => imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf; exact False.elim hf
          | nil => imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf; exact False.elim hf
        · simp only [Bool.eq_false_iff.mpr hRact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hlNil
          by_cases hfltL : ∃ reason, l = .fault reason
          · obtain ⟨reason, rfl⟩ := hfltL
            cases obs with
            | cons _ _ => imod wpΔ_unfold_fault $$ H1 Hσ with %hf; exact False.elim hf
            | nil => imod wpΔ_unfold_fault $$ H1 Hσ with %hf; exact False.elim hf
          · have hnfL : ∀ reason, l ≠ .fault reason := fun reason heq => hfltL ⟨reason, heq⟩
            cases obs with
            | cons _ _ => imod wpΔ_step_false_of_nil hnvL hnfL hlNil $$ H1 Hσ with %hf; exact False.elim hf
            | nil => imod wpΔ_step_false_of_nil hnvL hnfL hlNil $$ H1 Hσ with %hf; exact False.elim hf
      · obtain ⟨v1, rfl⟩ : ∃ v1, l = .val v1 := by
          cases he : l with | val v => exact ⟨v, rfl⟩ | _ => exact absurd (by simp [he, execToVal]) hnvL
        have hnvR : execToVal r = none := by
          cases r with | val v2 => exact absurd ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩ hboth | _ => rfl
        have hLact : hasActiveCall (.val v1) = false := rfl
        simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.map_eq_nil_iff] at hrNil
        by_cases hfltR : ∃ reason, r = .fault reason
        · obtain ⟨reason, rfl⟩ := hfltR
          cases obs with
          | cons _ _ => imod wpΔ_unfold_fault $$ H2 Hσ with %hf; exact False.elim hf
          | nil => imod wpΔ_unfold_fault $$ H2 Hσ with %hf; exact False.elim hf
        · have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => hfltR ⟨reason, heq⟩
          cases obs with
          | cons _ _ => imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf; exact False.elim hf
          | nil => imod wpΔ_step_false_of_nil hnvR hnfR hrNil $$ H2 Hσ with %hf; exact False.elim hf
    · iapply fupd_mask_intro Std.LawfulSet.empty_subset
      iintro Hclose
      isplit
      · ipureintro
        cases hls : stepsTagged (.unseq l r hl hr [] pl pr (some (a, τ))) σ₁ with
        | nil => exact absurd hls hne
        | cons p _ =>
          obtain ⟨d, e', σ'⟩ := p
          exact ⟨[], e', σ', [], by change _ ∈ stepList _ _; simp [stepList, hls]⟩
      · iintro %e₂ %σ₂ %eₜ %hstep Hcred
        cases obs with
        | cons _ _ => exact False.elim hstep
        | nil =>
          cases eₜ with
          | cons _ _ => exact False.elim hstep
          | nil =>
            change (e₂, σ₂) ∈ stepList (.unseq l r hl hr [] pl pr (some (a, τ))) σ₁ at hstep
            simp only [stepList, List.mem_map] at hstep
            obtain ⟨⟨d, ec, σc⟩, hmem, hpair⟩ := hstep
            obtain ⟨he2, hσ2⟩ := Prod.mk.inj hpair
            rw [← he2, ← hσ2]
            rw [stepsTagged_unseq_nonval_gen l r hl hr pl pr (some (a, τ)) σ₁ hboth, List.mem_append] at hmem
            imod Hclose
            rcases hmem with hL | hR
            · by_cases hRact : hasActiveCall r = true
              · simp [hRact] at hL
              · simp only [hRact, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hL
                obtain ⟨⟨d', l', σ'⟩, hmemL, heqL⟩ := hL
                have hnvL : execToVal l = none := by
                  cases l with | val _ => simp [stepsTagged] at hmemL | _ => rfl
                by_cases hfltL : ∃ reason, l = .fault reason
                · obtain ⟨reason, rfl⟩ := hfltL; simp [stepsTagged] at hmemL
                · have hnfL : ∀ reason, l ≠ .fault reason := fun reason heq => hfltL ⟨reason, heq⟩
                  imod wpΔ_step_child hnvL hnfL hmemL $$ H1 Hσ Hcred with HstepFupd
                  imodintro; iintro !>
                  imod HstepFupd with Hpost
                  imod Hpost with ⟨Hσ', HwpL'⟩
                  by_cases ha1 : δ1.allowed d' = true
                  · ihave HwpLM : WPΔ (GF := GF) δ1 E l' Φ1 $$ [HwpL']
                    · unfold WPΔ; iapply wp_ite_true ha1 $$ HwpL'
                    by_cases hfl : ∃ reason, l' = .fault reason
                    · obtain ⟨reason, rfl⟩ := hfl
                      iapply fupd_false_elim
                      iapply wpΔ_unfold_fault $$ HwpLM Hσ'
                    · have hnfl : ∀ reason, l' ≠ .fault reason := fun reason heq => hfl ⟨reason, heq⟩
                      have heqL' :
                          (let exp := if hasActiveCall l || hasActiveCall l' then .empty else d'.exposed
                           let hl' := hl.union exp
                           let pl' := if d'.seqTop then .empty else pl.union d'.pending
                           if Footprint.conflicts hl' hr then (d', ExecExpr.fault .unsequenced, σ')
                           else (d', ExecExpr.unseq l' r hl' hr [] pl' pr (some (a, τ)), σ')) = (d, ec, σc) := by
                        cases l' with | fault reason => exact absurd rfl (hnfl reason) | _ => exact heqL
                      have hexp : fpWithin (if hasActiveCall l || hasActiveCall l' then .empty else d'.exposed) δ1 := by
                        split
                        · exact fpWithin_empty δ1
                        · exact exposed_within_of_allowed ha1
                      have hhl' := fpWithin_union hhl hexp
                      have hpl' : fpWithin (if d'.seqTop then .empty else pl.union d'.pending) δ1 := by
                        split
                        · exact fpWithin_empty δ1
                        · exact fpWithin_union hpl (pending_within_of_allowed ha1)
                      have hnoc := no_conflict_of_indep hInd hhl' hhr
                      simp only [hnoc, Bool.false_eq_true, ↓reduceIte] at heqL'
                      obtain ⟨hd_eq, hrest⟩ := Prod.mk.inj heqL'
                      obtain ⟨hec_eq, hσ_eq⟩ := Prod.mk.inj hrest
                      subst hd_eq hσ_eq hec_eq
                      have hcall' : ¬ (hasActiveCall l' = true ∧ hasActiveCall r = true) := by
                        rintro ⟨_, hrA⟩; exact absurd hrA hRact
                      iapply fupd_mask_intro Std.LawfulSet.empty_subset
                      iintro Hc; imod Hc; imodintro
                      isplitl [Hσ']
                      · simp only [List.length_nil, Nat.add_zero]; iexact Hσ'
                      · isplitl [IH HwpLM H2 Hjoin]
                        · iapply IH $$ %l' %r %_ %hr %_ %pr %hhl' %hhr %hpl' %hpr %hcall' [HwpLM] H2 Hjoin
                          iexact HwpLM
                        · simp only [BigOpL.bigOpL_nil]; itrivial
                  · ihave HwpLF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ Φ1 }} $$ [HwpL']
                    · iapply wp_ite_false (Bool.eq_false_iff.mpr ha1) $$ HwpL'
                    iapply fupd_false_elim
                    iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpLF Hσ'
            · by_cases hLact : hasActiveCall l = true
              · simp [hLact] at hR
              · simp only [hLact, Bool.false_eq_true, ↓reduceIte, List.mem_map] at hR
                obtain ⟨⟨d', r', σ'⟩, hmemR, heqR⟩ := hR
                have hnvR : execToVal r = none := by
                  cases r with | val _ => simp [stepsTagged] at hmemR | _ => rfl
                by_cases hfltR : ∃ reason, r = .fault reason
                · obtain ⟨reason, rfl⟩ := hfltR; simp [stepsTagged] at hmemR
                · have hnfR : ∀ reason, r ≠ .fault reason := fun reason heq => hfltR ⟨reason, heq⟩
                  imod wpΔ_step_child hnvR hnfR hmemR $$ H2 Hσ Hcred with HstepFupd
                  imodintro; iintro !>
                  imod HstepFupd with Hpost
                  imod Hpost with ⟨Hσ', HwpR'⟩
                  by_cases ha2 : δ2.allowed d' = true
                  · ihave HwpRM : WPΔ (GF := GF) δ2 E r' Φ2 $$ [HwpR']
                    · unfold WPΔ; iapply wp_ite_true ha2 $$ HwpR'
                    by_cases hfr : ∃ reason, r' = .fault reason
                    · obtain ⟨reason, rfl⟩ := hfr
                      iapply fupd_false_elim
                      iapply wpΔ_unfold_fault $$ HwpRM Hσ'
                    · have hnfr : ∀ reason, r' ≠ .fault reason := fun reason heq => hfr ⟨reason, heq⟩
                      have heqR' :
                          (let exp := if hasActiveCall r || hasActiveCall r' then .empty else d'.exposed
                           let hr' := hr.union exp
                           let pr' := if d'.seqTop then .empty else pr.union d'.pending
                           if Footprint.conflicts hl hr' then (d', ExecExpr.fault .unsequenced, σ')
                           else (d', ExecExpr.unseq l r' hl hr' [] pl pr' (some (a, τ)), σ')) = (d, ec, σc) := by
                        cases r' with | fault reason => exact absurd rfl (hnfr reason) | _ => exact heqR
                      have hexp : fpWithin (if hasActiveCall r || hasActiveCall r' then .empty else d'.exposed) δ2 := by
                        split
                        · exact fpWithin_empty δ2
                        · exact exposed_within_of_allowed ha2
                      have hhr' := fpWithin_union hhr hexp
                      have hpr' : fpWithin (if d'.seqTop then .empty else pr.union d'.pending) δ2 := by
                        split
                        · exact fpWithin_empty δ2
                        · exact fpWithin_union hpr (pending_within_of_allowed ha2)
                      have hnoc := no_conflict_of_indep hInd hhl hhr'
                      simp only [hnoc, Bool.false_eq_true, ↓reduceIte] at heqR'
                      obtain ⟨hd_eq, hrest⟩ := Prod.mk.inj heqR'
                      obtain ⟨hec_eq, hσ_eq⟩ := Prod.mk.inj hrest
                      subst hd_eq hσ_eq hec_eq
                      have hcall' : ¬ (hasActiveCall l = true ∧ hasActiveCall r' = true) := by
                        rintro ⟨hlA, _⟩; exact absurd hlA hLact
                      iapply fupd_mask_intro Std.LawfulSet.empty_subset
                      iintro Hc; imod Hc; imodintro
                      isplitl [Hσ']
                      · simp only [List.length_nil, Nat.add_zero]; iexact Hσ'
                      · isplitl [IH H1 HwpRM Hjoin]
                        · iapply IH $$ %l %r' %hl %_ %pl %_ %hhl %hhr' %hpl %hpr' %hcall' H1 [HwpRM] Hjoin
                          iexact HwpRM
                        · simp only [BigOpL.bigOpL_nil]; itrivial
                  · ihave HwpRF : WP (ExecExpr.fault .effectBound) @ Stuckness.NotStuck; E {{ Φ2 }} $$ [HwpR']
                    · iapply wp_ite_false (Bool.eq_false_iff.mpr ha2) $$ HwpR'
                    iapply fupd_false_elim
                    iapply wp_fault_false (obs := []) (obs' := obs') $$ HwpRF Hσ'

/-- Unsequenced store rule for ISO C11 assignment `lhs = rhs`. -/
theorem wp_unseq_store {δ1 δ2 : Bound} {e1 e2 : ExecExpr} {a : Activation} {τ : CType}
    {Φ1 Φ2 Ψ : Val → IProp GF}
    (hInd : boundIndep δ1 δ2)
    (hcall : ¬ (hasActiveCall e1 = true ∧ hasActiveCall e2 = true)) :
    WPΔ (GF := GF) δ1 E e1 Φ1 -∗
    WPΔ (GF := GF) δ2 E e2 Φ2 -∗
    (∀ v1 v2 hl hr pl pr,
      ⌜fpWithin hl δ1 ∧ fpWithin hr δ2 ∧ fpWithin pl δ1 ∧ fpWithin pr δ2⌝ -∗
      Φ1 v1 -∗ Φ2 v2 -∗
      WP (ExecExpr.unseq (.val v1) (.val v2) hl hr [] pl pr (some (a, τ))) @ Stuckness.NotStuck; E {{ Ψ }}) -∗
    WP (ExecExpr.unseq e1 e2 .empty .empty [] .empty .empty (some (a, τ))) @ Stuckness.NotStuck; E {{ Ψ }} :=
  wp_unseq_store_gen hInd (fpWithin_empty δ1) (fpWithin_empty δ2) (fpWithin_empty δ1) (fpWithin_empty δ2) hcall

/-- Read-only store-join adapter: when both operands had read-only pending footprints,
    the `unseq` store join has the exact same `stepList` as `resume (storeJoin τ .empty)`
    in every state, letting ordinary `WP` reuse `wp_store_compat` / `wp_store_establish`. -/
theorem wp_ro_store_join
    (a : Activation) (τ : CType) (p : PtrVal) (v : LoadedVal)
    (hl hr pl pr : Footprint) (ks : List Frame)
    (hlft : fpWithin pl Bound.readOnly)
    (hrgt : fpWithin pr Bound.readOnly) :
    WP (ExecExpr.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded v]) ks) @ s; E {{ Φ }} ⊢
    WP (ExecExpr.unseq (.val (.ofPtr p)) (.val (.loaded v)) hl hr ks pl pr (some (a, τ))) @ s; E {{ Φ }} := by
  let e1 : ExecExpr := .unseq (.val (.ofPtr p)) (.val (.loaded v)) hl hr ks pl pr (some (a, τ))
  let e2 : ExecExpr := .resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr p, .loaded v]) ks
  have hpw1 : pl.writes = [] := fpWithin_readOnly_writes_nil hlft
  have hpw2 : pr.writes = [] := fpWithin_readOnly_writes_nil hrgt
  have hstepEq : ∀ σ : State, stepList e1 σ = stepList e2 σ := by
    intro σ
    have hno1 : Footprint.conflicts { reads := [], writes := pl.writes ++ pr.writes }
        (accessWriteEffect σ.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.conflicts, hpw1, hpw2]
    have hno2 : Footprint.conflicts Footprint.empty
        (accessWriteEffect σ.prog.tagEnv p τ).exposed = false := by
      simp [Footprint.conflicts, Footprint.empty]
    simp only [e1, e2, stepList, stepsTagged, stepResumeExpr, valAsPtr?, valAsLoaded?, Val.ofPtr,
      Footprint.union, hno1, hno2, Bool.false_eq_true, ↓reduceIte]
    cases storeObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ v <;> rfl
  rw [wp_unfold.to_eq, wp_unfold.to_eq]
  change wp.pre (wp := _) s E e2 Φ ⊢ wp.pre (wp := _) s E e1 Φ
  have hnv1 : execToVal e1 = none := rfl
  have hnv2 : execToVal e2 = none := rfl
  simp only [wp.pre, ToVal.toVal, hnv1, hnv2]
  have hprim : ∀ σ₁ obs' eₜ e₂ σ₂,
      PrimStep.primStep (e1, σ₁) obs' (e₂, σ₂, eₜ) ↔
      PrimStep.primStep (e2, σ₁) obs' (e₂, σ₂, eₜ) := by
    intro σ₁ obs' eₜ e₂ σ₂
    cases obs' with
    | cons _ _ => exact Iff.rfl
    | nil =>
      cases eₜ with
      | cons _ _ => exact Iff.rfl
      | nil =>
        change (e₂, σ₂) ∈ stepList e1 σ₁ ↔ (e₂, σ₂) ∈ stepList e2 σ₁
        rw [hstepEq σ₁]
  iintro H
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  imod H $$ %σ₁ %ns %obs %obs' %nt Hσ with ⟨%hred, Hstep⟩
  imodintro
  isplit
  · ipureintro
    cases s with
    | MaybeStuck => trivial
    | NotStuck =>
      obtain ⟨obs0, e', σ', eₜ, hp⟩ := hred
      exact ⟨obs0, e', σ', eₜ, (hprim σ₁ obs0 eₜ e' σ').mpr hp⟩
  · iintro %e' %σ' %eₜ %hp
    iapply Hstep $$ %e' %σ' %eₜ %((hprim σ₁ obs eₜ e' σ').mp hp)

#print axioms C11.IrisLogic.wp_load_strict
#print axioms C11.IrisLogic.wp_store_compat
#print axioms C11.IrisLogic.wp_store_establish
#print axioms C11.IrisLogic.wp_malloc_nondet
#print axioms C11.IrisLogic.wp_free
#print axioms C11.IrisLogic.wp_cfg_invariants
#print axioms C11.IrisLogic.wpΔ_erase
#print axioms C11.IrisLogic.wp_unseq

end Rules

end C11.IrisLogic
