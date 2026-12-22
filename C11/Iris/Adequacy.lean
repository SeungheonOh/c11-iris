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
-- Arbitrary-Initial-State Strong Adequacy (`c11_strong_adequacy_state_C11S`)
-- =========================================================================

/-- Ghost ownership of all remaining unextracted bytes, metadata, liveness,
    access permissions, and effective types of an initial concrete `MemState`. -/
def initialMemMaps {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (h : ByteHeapF (Option MemByte)) (info : AllocMapF AllocMeta) (life : AllocMapF Life)
    (acc : ByteHeapF AccessPerm) (eff : ByteHeapF EffTypeState) : IProp GF := iprop(
  ([∗map] l ↦ v ∈ h, bytePts l (.own 1) v) ∗
  ([∗map] k ↦ v ∈ info, allocInfo k v) ∗
  ([∗map] k ↦ v ∈ life, G.γlife ↪◯MAP[k] v) ∗
  ([∗map] l ↦ v ∈ acc, G.γaccess ↪◯MAP[l] v) ∗
  ([∗map] l ↦ v ∈ eff, G.γeff ↪◯MAP[l] v))

private theorem bigSepM_extract_rawBytes {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) (bs : List MemByte)
    (hbytes : ∀ i (hi : i < bs.length), h.get? ⟨aid, start + i⟩ = some (some bs[i])) :
    ([∗map] l ↦ v ∈ h, bytePts l (.own 1) v) ⊢
      rawBytes aid start (.own 1) bs ∗
      ([∗map] l ↦ v ∈ eraseRange h aid start bs.length, bytePts l (.own 1) v) := by
  induction bs generalizing h start with
  | nil =>
    simp only [rawBytes, List.length_nil, eraseRange]
    iintro H; isplitr [H]; · itrivial
    · iexact H
  | cons b rest ih =>
    simp only [rawBytes, List.length_cons, eraseRange]
    have h0 : Std.PartialMap.get? (M := ByteHeapF) h ⟨aid, start⟩ = some (some b) := by
      rw [ext_partialGet?_eq]
      exact (hbytes 0 (by simp)).trans (by simp)
    have hdel := (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun l v => bytePts l (.own 1) v) h0).1
    rw [ext_partialDelete_eq] at hdel
    have hrest : ∀ i (hi : i < rest.length),
        (h.erase ⟨aid, start⟩).get? ⟨aid, (start + 1) + i⟩ = some (some rest[i]) := by
      intro i hi
      rw [ext_get?_erase]
      have hne : (⟨aid, start⟩ : ByteLoc) ≠ ⟨aid, (start + 1) + i⟩ := by
        intro heq; injection heq with _ ho; omega
      simp only [hne, ↓reduceIte]
      have := hbytes (i + 1) (by simp; omega)
      have heq : start + (i + 1) = (start + 1) + i := by omega
      rw [heq] at this; simpa using this
    iintro H
    icases hdel $$ H with ⟨Hb, Hrem⟩
    icases ih (h.erase ⟨aid, start⟩) (start + 1) hrest $$ Hrem with ⟨Hr, Hrem'⟩
    iframe Hb Hr Hrem'

private theorem bigSepM_extract_accessPts {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : ByteHeapF AccessPerm) (aid : AllocId) (start len : Nat) (ap : AccessPerm)
    (hacc : ∀ i, i < len → m.get? ⟨aid, start + i⟩ = some ap) :
    ([∗map] l ↦ v ∈ m, G.γaccess ↪◯MAP[l] v) ⊢
      accessPts aid start len (.own 1) ap ∗
      ([∗map] l ↦ v ∈ eraseRange m aid start len, G.γaccess ↪◯MAP[l] v) := by
  induction len generalizing m start with
  | zero =>
    simp only [accessPts, eraseRange]
    iintro H; isplitr [H]; · itrivial
    · iexact H
  | succ k ih =>
    simp only [accessPts, eraseRange]
    have h0 : Std.PartialMap.get? (M := ByteHeapF) m ⟨aid, start⟩ = some ap := by
      simpa [ext_partialGet?_eq] using hacc 0 (by omega)
    have hdel := (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun l v => iprop(G.γaccess ↪◯MAP[l] v)) h0).1
    rw [ext_partialDelete_eq] at hdel
    have hrest : ∀ i, i < k → (m.erase ⟨aid, start⟩).get? ⟨aid, (start + 1) + i⟩ = some ap := by
      intro i hi
      rw [ext_get?_erase]
      have hne : (⟨aid, start⟩ : ByteLoc) ≠ ⟨aid, (start + 1) + i⟩ := by
        intro heq; injection heq with _ ho; omega
      simp only [hne, ↓reduceIte]
      have := hacc (i + 1) (by omega)
      have heq : start + (i + 1) = (start + 1) + i := by omega
      rw [heq] at this; exact this
    iintro H
    icases hdel $$ H with ⟨H0, Hrem⟩
    icases ih (m.erase ⟨aid, start⟩) (start + 1) hrest $$ Hrem with ⟨Hr, Hrem'⟩
    iframe H0 Hr Hrem'

private theorem bigSepM_extract_effTypePts {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : ByteHeapF EffTypeState) (aid : AllocId) (start len : Nat) (E : EffTypeState)
    (heff : ∀ i, i < len → m.get? ⟨aid, start + i⟩ = some E) :
    ([∗map] l ↦ v ∈ m, G.γeff ↪◯MAP[l] v) ⊢
      effTypePts aid start len (.own 1) E ∗
      ([∗map] l ↦ v ∈ eraseRange m aid start len, G.γeff ↪◯MAP[l] v) := by
  induction len generalizing m start with
  | zero =>
    simp only [effTypePts, eraseRange]
    iintro H; isplitr [H]; · itrivial
    · iexact H
  | succ k ih =>
    simp only [effTypePts, eraseRange]
    have h0 : Std.PartialMap.get? (M := ByteHeapF) m ⟨aid, start⟩ = some E := by
      simpa [ext_partialGet?_eq] using heff 0 (by omega)
    have hdel := (BigSepM.bigSepM_delete (PROP := IProp GF)
      (Φ := fun l v => iprop(G.γeff ↪◯MAP[l] v)) h0).1
    rw [ext_partialDelete_eq] at hdel
    have hrest : ∀ i, i < k → (m.erase ⟨aid, start⟩).get? ⟨aid, (start + 1) + i⟩ = some E := by
      intro i hi
      rw [ext_get?_erase]
      have hne : (⟨aid, start⟩ : ByteLoc) ≠ ⟨aid, (start + 1) + i⟩ := by
        intro heq; injection heq with _ ho; omega
      simp only [hne, ↓reduceIte]
      have := heff (i + 1) (by omega)
      have heq : start + (i + 1) = (start + 1) + i := by omega
      rw [heq] at this; exact this
    iintro H
    icases hdel $$ H with ⟨H0, Hrem⟩
    icases ih (m.erase ⟨aid, start⟩) (start + 1) hrest $$ Hrem with ⟨Hr, Hrem'⟩
    iframe H0 Hr Hrem'

/-- Extract an exclusive `Slice` from `initialMemMaps`, leaving the rest of the
    maps intact (with `info` completely preserved because `allocInfo` is persistent). -/
theorem initialMemMaps_extract_slice {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (h : ByteHeapF (Option MemByte)) (info : AllocMapF AllocMeta) (life : AllocMapF Life)
    (acc : ByteHeapF AccessPerm) (eff : ByteHeapF EffTypeState)
    (aid : AllocId) (start : Nat) (am : AllocMeta) (E : EffTypeState) (bs : List MemByte)
    (hinfo : info.get? aid = some am)
    (hbytes : ∀ i (hi : i < bs.length), h.get? ⟨aid, start + i⟩ = some (some bs[i]))
    (hacc : ∀ i, i < bs.length → acc.get? ⟨aid, start + i⟩ = some (accessPermOf am))
    (heff : ∀ i, i < bs.length → eff.get? ⟨aid, start + i⟩ = some E) :
    initialMemMaps (GF := GF) h info life acc eff ⊢
      Slice aid start 1 am E bs ∗
      initialMemMaps (eraseRange h aid start bs.length) info life
        (eraseRange acc aid start bs.length) (eraseRange eff aid start bs.length) := by
  unfold initialMemMaps Slice
  have hinfo' : Std.PartialMap.get? (M := AllocMapF) info aid = some am := by
    simpa [ext_partialGet?_eq] using hinfo
  iintro ⟨Hh, Hi, Hl, Ha, He⟩
  ihave #Hinf : allocInfo aid am $$ [Hi]
  · iapply (BigSepM.bigSepM_lookup hinfo')
    iexact Hi
  icases bigSepM_extract_rawBytes h aid start bs hbytes $$ Hh with ⟨Hbs, Hh'⟩
  icases bigSepM_extract_accessPts acc aid start bs.length (accessPermOf am) hacc $$ Ha with ⟨Hacc, Ha'⟩
  icases bigSepM_extract_effTypePts eff aid start bs.length E heff $$ He with ⟨Heff, He'⟩
  iframe Hinf Hbs Hacc Heff Hh' Hi Hl Ha' He'

private theorem allocInfo_bigSepM_persist {GF : BundledGFunctors} {hlc : HasLC}
    [G : C11GS hlc GF] (info : AllocMapF AllocMeta) :
    ([∗map] k ↦ v ∈ info, G.γinfo ↪◯MAP[k] v) ⊢
      |==> ([∗map] k ↦ v ∈ info, allocInfo k v) := by
  iintro H
  iapply BigSepM.bigSepM_bupd
  iapply (BigSepM.bigSepM_mono
    (Φ := fun k v => iprop(G.γinfo ↪◯MAP[k] v))
    (Ψ := fun k v => iprop(|==> allocInfo k v))
    (fun {k v} _ => by
      unfold allocInfo
      iintro Hk
      iapply (ghost_map_elem_persist (GF := GF) (H := AllocMapF) G.γinfo k (.own 1) v) $$ Hk))
  iexact H

/-- Strong adequacy theorem starting from ANY well-formed concrete C11 `State σ₀`,
    delivering full initial ghost maps (`initialMemMaps`) to `Hwp` and allowing a
    final-state Iris postcondition `Φ` to be erased against `stateInterp σf`. -/
theorem c11_strong_adequacy_state {GF : BundledGFunctors} [Gpre : C11GpreS .hasLC GF]
    (σ₀ : State) (hwf : MemWF σ₀.prog.tagEnv σ₀.mem)
    (e : ExecExpr) (φ : Val → State → Prop)
    (Hwp : ∀ [G : C11GS .hasLC GF],
      G.prog = σ₀.prog → G.cfg = σ₀.cfg →
      ∃ (Φ : Val → IProp GF),
        (initialMemMaps (GF := GF) σ₀.mem.heap σ₀.mem.info σ₀.mem.life
            (expandAccess σ₀.mem) (expandEffective σ₀.mem) ⊢
          WP e @ Stuckness.NotStuck; ⊤ {{ Φ }}) ∧
        (∀ v σf ns nt,
          stateInterp (GF := GF) σf ns [] nt -∗ Φ v -∗ |={⊤, ∅}=> ⌜φ v σf⌝)) :
    adequate Stuckness.NotStuck e σ₀ φ := by
  refine (adequate_alt Stuckness.NotStuck e σ₀ φ).mpr ?_
  intro t2 σ2 hreach
  obtain ⟨n, κs, hsteps⟩ := (Language.erasedStep_nSteps _ _).mp hreach
  apply wp_strong_adequacy_gen (GF := GF) (hlc := .hasLC) Stuckness.NotStuck
    (Hsteps := hsteps) (numLaters := fun _ => 0)
  iintro %Hinv
  imod genHeap_init (GF := GF) (H := ByteHeapF) σ₀.mem.heap with ⟨%γh, Hh, HhElems, _⟩
  imod ghost_map_alloc (GF := GF) (K := AllocId) (V := AllocMeta) (H := AllocMapF) σ₀.mem.info
    with ⟨%γinfo, Hinfo, HinfoElems⟩
  imod ghost_map_alloc (GF := GF) (K := AllocId) (V := Life) (H := AllocMapF) σ₀.mem.life
    with ⟨%γlife, Hlife, HlifeElems⟩
  imod ghost_map_alloc (GF := GF) (K := ByteLoc) (V := AccessPerm) (H := ByteHeapF) (expandAccess σ₀.mem)
    with ⟨%γacc, Hacc, HaccElems⟩
  imod ghost_map_alloc (GF := GF) (K := ByteLoc) (V := EffTypeState) (H := ByteHeapF) (expandEffective σ₀.mem)
    with ⟨%γeff, Heff, HeffElems⟩
  letI instGS : C11GS .hasLC GF :=
    { invGS := Hinv
      heap := γh
      infoG := Gpre.info_pre
      lifeG := Gpre.life_pre
      accessG := Gpre.access_pre
      effG := Gpre.eff_pre
      γinfo := γinfo
      γlife := γlife
      γaccess := γacc
      γeff := γeff
      prog := σ₀.prog
      cfg := σ₀.cfg }
  imod allocInfo_bigSepM_persist (GF := GF) σ₀.mem.info $$ HinfoElems with HinfoPers
  obtain ⟨Φ, HwpE, Hpost⟩ := @Hwp instGS rfl rfl
  let stateI : State → Nat → List Unit → Nat → IProp GF := fun σ _ _ _ =>
    iprop(genHeapInterp (H := ByteHeapF) σ.mem.heap ∗
          infoAuth σ.mem.info ∗
          lifeAuth σ.mem.life ∗
          accessAuth (expandAccess σ.mem) ∗
          effAuth (expandEffective σ.mem) ∗
          ⌜MemWF σ₀.prog.tagEnv σ.mem ∧ σ.prog = σ₀.prog ∧ σ.cfg = σ₀.cfg⌝)
  iexists stateI, [Φ], (fun _ => iprop(True)), (fun _ _ _ _ => fupd_intro)
  imodintro
  isplitl [Hh Hinfo Hlife Hacc Heff]
  · dsimp only [stateI, infoAuth, lifeAuth, accessAuth, effAuth]
    iframe Hh Hinfo Hlife Hacc Heff
    ipureintro; exact ⟨hwf, rfl, rfl⟩
  isplitl [HhElems HinfoPers HlifeElems HaccElems HeffElems]
  · iapply BigSepL2.bigSepL2_cons.2
    isplitl [HhElems HinfoPers HlifeElems HaccElems HeffElems]
    · iapply HwpE
      unfold initialMemMaps bytePts
      isplitl [HhElems]; · iexact HhElems
      isplitl [HinfoPers]; · iexact HinfoPers
      isplitl [HlifeElems]; · iexact HlifeElems
      isplitl [HaccElems]; · iexact HaccElems
      iexact HeffElems
    · iapply BigSepL2.bigSepL2_nil; itrivial
  iintro %es' %t2' %Heq %Hlen %HNS Hσ Hes' _
  icases BigSepL2.bigSepL2_cons_inv_right $$ Hes' with ⟨%e', %_, %Heq', Hφe, Hnil⟩
  subst Heq' Heq
  icases BigSepL2.bigSepL2_nil_inv_right $$ Hnil with %Heq
  subst Heq
  dsimp only [List.cons_append, List.length_cons, Nat.pred_eq_sub_one, Nat.add_one_sub_one]
  cases htv : toVal e' with
  | none =>
    iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
    ipureintro
    refine ⟨fun v2 t2'' hcons => ?_, fun e2 hs hel => HNS e2 hs hel⟩
    injection hcons with he2 _; subst he2
    have htv' : toVal (ToVal.ofVal v2 : ExecExpr) = some v2 := ToVal.toVal_coe v2
    rw [htv'] at htv; cases htv
  | some v2 =>
    ihave Hφv : Φ v2 $$ [Hφe]
    · simp only [Option.elim_some]
      iexact Hφe
    imod Hpost v2 σ2 n t2'.length $$ Hσ Hφv with %hphi
    iapply fupd_mask_intro_discard Std.LawfulSet.empty_subset
    ipureintro
    refine ⟨fun v2' t2'' hcons => ?_, fun e2 hs hel => HNS e2 hs hel⟩
    injection hcons with he2 _; subst he2
    have htv' : toVal (ToVal.ofVal v2' : ExecExpr) = some v2' := ToVal.toVal_coe v2'
    rw [htv'] at htv; injection htv with hv; subst hv
    exact hphi

/-- Specialized arbitrary-initial-state strong adequacy over `C11S`. -/
theorem c11_strong_adequacy_state_C11S
    (σ₀ : State) (hwf : MemWF σ₀.prog.tagEnv σ₀.mem)
    (e : ExecExpr) (φ : Val → State → Prop)
    (Hwp : ∀ [G : C11GS .hasLC C11S],
      G.prog = σ₀.prog → G.cfg = σ₀.cfg →
      ∃ (Φ : Val → IProp C11S),
        (initialMemMaps (GF := C11S) σ₀.mem.heap σ₀.mem.info σ₀.mem.life
            (expandAccess σ₀.mem) (expandEffective σ₀.mem) ⊢
          WP e @ Stuckness.NotStuck; ⊤ {{ Φ }}) ∧
        (∀ v σf ns nt,
          stateInterp (GF := C11S) σf ns [] nt -∗ Φ v -∗ |={⊤, ∅}=> ⌜φ v σf⌝)) :
    adequate Stuckness.NotStuck e σ₀ φ :=
  c11_strong_adequacy_state (GF := C11S) σ₀ hwf e φ Hwp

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
#print axioms C11.IrisLogic.c11_strong_adequacy_state_C11S
#print axioms C11.IrisLogic.malloced_and_slice_satisfiable

end C11.IrisLogic
