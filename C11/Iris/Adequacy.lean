module

public import Iris.ProgramLogic.Adequacy
public import C11.Iris.State

@[expose] public section

/-!
# Soundness / Adequacy Theorem for ISO C11 Iris Separation Logic

Proves whole-program soundness over the 11-slot `C11S` ghost state:
- Initializes empty ghost maps and folds `ghost_alloc_fresh` over `P.globals`
  so `c11_adequacy` / `c11_adequacy_C11S` deliver full `globalsOwn P` to `Hwp`.
- Connects `WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }}` directly to
  `Iris.ProgramLogic.adequate Stuckness.NotStuck e σ₀ (fun v _ => φ v)`.
- Includes `malloced_and_slice_satisfiable`, confirming that
  `malloced p τ ∗ Slice aid 0 1 am (.planned τ) bs` is satisfiable from `stateInterp`.
-/

namespace C11.IrisLogic

open Iris Iris.Std Iris.Algebra Iris.ProgramLogic Iris.BI Iris.ProofMode
open C11 (TagEnv CType StorageDuration AllocId ByteLoc sizeof alignof tInt)
-- =========================================================================
-- Global Initialization Helper
-- =========================================================================

private theorem allocDeclared_ok_inv {te : TagEnv} {m m' : MemState} {aid : AllocId}
    {dur : StorageDuration} {τ : CType} {initBs : List MemByte} {ro : Bool}
    (h : allocDeclared te m aid dur τ initBs ro = .ok m') :
    m.info.get? aid = none ∧
    sizeof te τ > 0 ∧
    initBs.length = sizeof te τ ∧
    m' = {
      heap := writeBytesToHeap m.heap aid 0 initBs
      info := m.info.insert aid {
        duration := dur, origin := .declared τ,
        size := sizeof te τ, align := max 1 (alignof te τ), readOnly := ro }
      life := m.life.insert aid .live
      effective := m.effective.insert aid (.declared τ)
      nextStack := match aid with | .stack n => max m.nextStack (n + 1) | _ => m.nextStack
      nextHeap := match aid with | .heap n => max m.nextHeap (n + 1) | _ => m.nextHeap } := by
  unfold allocDeclared at h
  split at h
  · cases h
  · split at h
    · cases h
    · rename_i hnotSome
      have hfresh : m.info.get? aid = none := by
        cases hg : m.info.get? aid with
        | none => rfl
        | some v =>
          rw [hg] at hnotSome
          simp at hnotSome
      dsimp only at h
      split at h
      · cases h
      · rename_i hbad
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or, Classical.not_not] at hbad
        injection h with hm
        cases aid <;> exact ⟨hfresh, Nat.pos_of_ne_zero hbad.1, hbad.2, hm.symm⟩

private theorem ghost_alloc_globals {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (P : Program) (cfg : Config) (hprog : G.prog = P) (_hcfg : G.cfg = cfg)
    (gs : List GlobalDef) (m0 m1 : MemState)
    (hfold : gs.foldlM (fun m g =>
      allocDeclared P.tagEnv m (.global g.name) .static g.ty
        (globalInitBytes P.tagEnv g) g.readOnly) m0 = .ok m1) :
    stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := m0 } : State) 0 [] 0 ==∗
    stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := m1 } : State) 0 [] 0 ∗
    globalsListOwn gs := by
  induction gs generalizing m0 with
  | nil =>
    simp only [List.foldlM_nil] at hfold
    injection hfold with heq
    subst heq
    simp only [globalsListOwn]
    iintro Hs
    imodintro
    iframe Hs
  | cons g rest ih =>
    simp only [List.foldlM_cons, bind, Except.bind] at hfold
    cases hstep : allocDeclared P.tagEnv m0 (.global g.name) .static g.ty
        (globalInitBytes P.tagEnv g) g.readOnly with
    | error e => rw [hstep] at hfold; cases hfold
    | ok mMid =>
      rw [hstep] at hfold
      obtain ⟨hfresh, _, hlen, hmMid⟩ := allocDeclared_ok_inv hstep
      simp only [globalsListOwn, globalOwn]
      iintro Hs
      icases (c11StateInterp_unfold _ _ _ _).mp $$ Hs with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
      have hwfMid : MemWF G.prog.tagEnv mMid := by
        rw [hprog]
        exact MemWF_allocDeclared (by rw [← hprog]; exact hwf) hstep
      ihave HsFull : stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := m0 } : State) 0 [] 0 $$ [Hh Hi Hl Ha He]
      · simp only [stateInterp]
        iframe Hh Hi Hl Ha He
        ipureintro; exact ⟨hwf, hp, hc⟩
      have hwfMid' : MemWF G.prog.tagEnv
          { heap := writeBytesToHeap m0.heap (.global g.name) 0 (globalInitBytes P.tagEnv g)
            info := m0.info.insert (.global g.name) (globalMeta P.tagEnv g)
            life := m0.life.insert (.global g.name) .live
            effective := m0.effective.insert (.global g.name) (.declared g.ty)
            nextStack := m0.nextStack, nextHeap := m0.nextHeap } := by
        simpa [hmMid, globalMeta] using hwfMid
      have hMid :
          stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := {
            heap := writeBytesToHeap m0.heap (.global g.name) 0 (globalInitBytes P.tagEnv g)
            info := m0.info.insert (.global g.name) (globalMeta P.tagEnv g)
            life := m0.life.insert (.global g.name) .live
            effective := m0.effective.insert (.global g.name) (.declared g.ty)
            nextStack := m0.nextStack, nextHeap := m0.nextHeap } } : State) 0 [] 0 =
          stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := mMid } : State) 0 [] 0 := by
        rw [hmMid]; rfl
      imod ghost_alloc_fresh
          (σ := ({ prog := P, cfg := cfg, mem := m0 } : State))
          (aid := .global g.name) (am := globalMeta P.tagEnv g)
          (E := .declared g.ty) (initBs := globalInitBytes P.tagEnv g)
          (nextStack' := m0.nextStack) (nextHeap' := m0.nextHeap)
          hfresh hlen hwfMid' $$ HsFull with ⟨HsMid, Hlife, Hslice⟩
      imod ih mMid hfold $$ [HsMid] with ⟨HsEnd, Hrest⟩
      · rw [← hMid]; iexact HsMid
      imodintro
      isplitl [HsEnd]
      · iexact HsEnd
      · rw [hprog]; iframe Hlife Hslice Hrest

-- =========================================================================
-- Adequacy Theorems (`c11_adequacy` & `c11_adequacy_C11S`)
-- =========================================================================

/-- Generic adequacy theorem for any `C11GpreS .hasLC GF`.
    Retains and delivers all initialized global ownership into `globalsOwn P`. -/
theorem c11_adequacy {GF : BundledGFunctors} [Gpre : C11GpreS .hasLC GF]
    (P : Program) (cfg : Config) (σ₀ : State)
    (hinit : initState P cfg = .ok σ₀)
    (e : ExecExpr) (φ : Val → Prop)
    (Hwp : ∀ [G : C11GS .hasLC GF],
      G.prog = P → G.cfg = cfg →
      globalsOwn (GF := GF) P ⊢ (WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }} : IProp GF)) :
    adequate Stuckness.NotStuck e σ₀ (fun v _ => φ v) := by
  refine wp_adequacy (GF := GF) Stuckness.NotStuck e σ₀ φ ?_
  intro instInv κs
  unfold initState at hinit
  simp only [bind, Except.bind, Pure.pure] at hinit
  cases hfold : P.globals.foldlM (fun m g =>
      allocDeclared P.tagEnv m (.global g.name) .static g.ty
        (globalInitBytes P.tagEnv g) g.readOnly) MemState.empty with
  | error err =>
    have hf : P.globals.foldlM (fun m g =>
        let sz := sizeof P.tagEnv g.ty
        let bytes := if g.initBytes.isEmpty then List.replicate sz (.byte 0) else g.initBytes
        allocDeclared P.tagEnv m (.global g.name) .static g.ty bytes g.readOnly) MemState.empty =
        .error err := hfold
    rw [hf] at hinit; cases hinit
  | ok m₀ =>
    have hf : P.globals.foldlM (fun m g =>
        let sz := sizeof P.tagEnv g.ty
        let bytes := if g.initBytes.isEmpty then List.replicate sz (.byte 0) else g.initBytes
        allocDeclared P.tagEnv m (.global g.name) .static g.ty bytes g.readOnly) MemState.empty =
        .ok m₀ := hfold
    rw [hf] at hinit
    injection hinit with hσ₀
    subst hσ₀
    imod genHeap_init (GF := GF) (H := ByteHeapF) (∅ : ByteHeapF (Option MemByte)) with ⟨%γh, Hh, _, _⟩
    imod ghost_map_alloc_empty (GF := GF) (K := AllocId) (V := AllocMeta) (H := AllocMapF) with ⟨%γinfo, Hinfo⟩
    imod ghost_map_alloc_empty (GF := GF) (K := AllocId) (V := Life) (H := AllocMapF) with ⟨%γlife, Hlife⟩
    imod ghost_map_alloc_empty (GF := GF) (K := ByteLoc) (V := AccessPerm) (H := ByteHeapF) with ⟨%γacc, Hacc⟩
    imod ghost_map_alloc_empty (GF := GF) (K := ByteLoc) (V := EffTypeState) (H := ByteHeapF) with ⟨%γeff, Heff⟩
    letI instGS : C11GS .hasLC GF :=
      { invGS := instInv
        heap := γh
        infoG := Gpre.info_pre
        lifeG := Gpre.life_pre
        accessG := Gpre.access_pre
        effG := Gpre.eff_pre
        γinfo := γinfo
        γlife := γlife
        γaccess := γacc
        γeff := γeff
        prog := P
        cfg := cfg }
    ihave Hs0 : stateInterp (GF := GF) ({ prog := P, cfg := cfg, mem := MemState.empty } : State) 0 [] 0
        $$ [Hh Hinfo Hlife Hacc Heff]
    · simp only [stateInterp]
      rw [expandAccess_empty, expandEffective_empty]
      simp only [infoAuth, lifeAuth, accessAuth, effAuth, MemState.empty]
      iframe Hh Hinfo Hlife Hacc Heff
      ipureintro
      exact ⟨MemWF_empty P.tagEnv, rfl, rfl⟩
    imod ghost_alloc_globals P cfg rfl rfl P.globals MemState.empty m₀ hfold $$ Hs0
      with ⟨HsInit, Hglobals⟩
    imodintro
    iexists (fun σ _ =>
      iprop(genHeapInterp (H := ByteHeapF) σ.mem.heap ∗
            infoAuth σ.mem.info ∗
            lifeAuth σ.mem.life ∗
            accessAuth (expandAccess σ.mem) ∗
            effAuth (expandEffective σ.mem) ∗
            ⌜MemWF P.tagEnv σ.mem ∧ σ.prog = P ∧ σ.cfg = cfg⌝))
    iexists (fun _ => iprop(True))
    isplitl [HsInit]
    · iexact HsInit
    · iapply (@Hwp instGS rfl rfl)
      unfold globalsOwn
      iexact Hglobals

/-- Specialized adequacy theorem over the 11-slot `C11S` functor list. -/
theorem c11_adequacy_C11S (P : Program) (cfg : Config) (σ₀ : State)
    (hinit : initState P cfg = .ok σ₀)
    (e : ExecExpr) (φ : Val → Prop)
    (Hwp : ∀ [G : C11GS .hasLC C11S],
      G.prog = P → G.cfg = cfg →
      globalsOwn (GF := C11S) P ⊢ (WP e @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }} : IProp C11S)) :
    adequate Stuckness.NotStuck e σ₀ (fun v _ => φ v) :=
  c11_adequacy (GF := C11S) P cfg σ₀ hinit e φ Hwp

-- =========================================================================
-- Satisfiability Smoke Test (`malloced ∗ Slice` is satisfiable)
-- =========================================================================

/-- Confirms that `malloced p τ ∗ Slice aid 0 1 am (.planned τ) bs` is
    simultaneously satisfiable from `stateInterp`. -/
theorem malloced_and_slice_satisfiable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (hprog : G.prog = {}) (_hcfg : G.cfg = {}) :
    stateInterp (GF := GF) ({ prog := {}, cfg := {}, mem := MemState.empty } : State) 0 [] 0 ==∗
    ∃ (aid : AllocId) (p : PtrVal) (am : AllocMeta) (m' : MemState),
      ⌜mallocHeap [] MemState.empty (some (.int tInt)) 4 4 = .ok (aid, p, m')⌝ ∗
      stateInterp (GF := GF) ({ prog := {}, cfg := {}, mem := m' } : State) 0 [] 0 ∗
      malloced (GF := GF) p (.int tInt) ∗
      Slice (GF := GF) aid 0 1 am (.planned (.int tInt)) (List.replicate 4 .unspec) := by
  let aid : AllocId := .heap 1
  let p : PtrVal := initialHeapPtr aid (some (.int tInt)) 4
  let am : AllocMeta := {
    duration := .allocated, origin := .heap (some (.int tInt)),
    size := 4, align := 4, readOnly := false }
  let m' : MemState := {
    heap := writeBytesToHeap MemState.empty.heap aid 0 (List.replicate 4 .unspec)
    info := MemState.empty.info.insert aid am
    life := MemState.empty.life.insert aid .live
    effective := MemState.empty.effective.insert aid (.planned (.int tInt))
    nextStack := 1, nextHeap := 2 }
  have hmalloc : mallocHeap [] MemState.empty (some (.int tInt)) 4 4 = .ok (aid, p, m') := by
    simp [mallocHeap, MemState.empty, aid, p, am, m', sizeof, C11.sizeofInt,
      alignof, C11.alignofInt, tInt]
  have hwf' : MemWF G.prog.tagEnv m' := by
    rw [hprog]
    exact MemWF_mallocHeap (MemWF_empty []) hmalloc
  iintro Hs
  imod ghost_alloc_fresh
      (σ := ({ prog := {}, cfg := {}, mem := MemState.empty } : State))
      (aid := aid) (am := am) (E := .planned (.int tInt))
      (initBs := List.replicate 4 .unspec)
      (nextStack' := 1) (nextHeap' := 2)
      (by rfl) (by simp [am]) hwf' $$ Hs with ⟨Hs', Hlife, Hslice⟩
  unfold Slice
  icases Hslice with ⟨#Hinfo, Hbs, Hacc, Heff⟩
  imodintro
  iexists aid, p, am, m'
  isplitr
  · ipureintro; exact hmalloc
  · isplitl [Hs']
    · iexact Hs'
    · isplitl [Hlife]
      · unfold malloced
        iexists aid, am
        isplitr
        · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
        · iframe Hinfo Hlife
      · iframe Hinfo Hbs Hacc Heff

#print axioms C11.IrisLogic.c11_adequacy_C11S
#print axioms C11.IrisLogic.malloced_and_slice_satisfiable

end C11.IrisLogic
