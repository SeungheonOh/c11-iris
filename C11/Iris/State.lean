module

public import Iris.BI.Lib.GenHeap
public import Iris.Instances.Lib.GhostMap
public import Iris.ProgramLogic.WeakestPre
public import Iris.ProgramLogic.Adequacy
public import Iris.Std.HeapInstances
public import Iris.ProofMode
public import C11.Machine

@[expose] public section

/-!
# Real `iris-lean` Ghost State & State Interpretation for ISO C11

Defines the separation-logic resource layer over stock `iris-lean` functors:
- 11-slot `C11S : BundledGFunctors` using only stock `iris-lean` functors (zero custom CMRAs):
  - Slots `0..3`: `InvGpreS` / `WsatGpreS` / `LcGpreS`
  - Slots `4..6`: byte `GenHeap` (`ByteLoc ↦ Option MemByte`)
  - Slot `7`: `γinfo : AllocId ↦ AllocMeta` (persistent via `.discard`)
  - Slot `8`: `γlife : AllocId ↦ Life` (exclusive lifecycle token for `malloced`/`stackAlloc`)
  - Slot `9`: `γaccess : ByteLoc ↦ AccessPerm` (projected per-byte access permissions)
  - Slot `10`: `γeff : ByteLoc ↦ EffTypeState` (projected per-byte root effective-type state)
- Pointwise characterization and mutator lemmas for `expandAccess` and `expandEffective`.
- `Slice`, `FullBlock`, padding-tolerant `PointsTo`, `WritablePointsTo`, `pointsTo`,
  `malloced`, `mallocedRaw`, `stackAlloc`, and `globalsOwn`.
- Splitting/rejoining, agreement, and ghost-update lemmas (`ghost_lookup_slice`,
  `ghost_update_slice_bytes`, `ghost_update_eff_whole`, `ghost_alloc_fresh`, `ghost_die_free`).
-/

namespace C11.IrisLogic

open Iris Iris.Std Iris.Algebra Iris.ProgramLogic Iris.BI Iris.ProofMode
open C11 (TagEnv CType StorageDuration AllocId ByteLoc sizeof alignof isCharacterType)
open C11
-- =========================================================================
-- PartialMap Bridges for `Std.ExtTreeMap`
-- =========================================================================

theorem ext_partialInsert_eq {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) (k : K) (v : V) :
    Std.PartialMap.insert (M := fun W => Std.ExtTreeMap K W compare) m k v = m.insert k v := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k'
  change (m.alter k (fun _ => some v))[k']? = (m.insert k v)[k']?
  by_cases h : k = k'
  · subst h; simp
  · simp [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_insert, h]

theorem ext_partialDelete_eq {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) (k : K) :
    Std.PartialMap.delete (M := fun W => Std.ExtTreeMap K W compare) m k = m.erase k := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro k'
  change (m.alter k (fun _ => none))[k']? = (m.erase k)[k']?
  by_cases h : k = k'
  · subst h; simp
  · simp [Std.ExtTreeMap.getElem?_alter, Std.ExtTreeMap.getElem?_erase, h]

theorem ext_partialGet?_eq {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) (k : K) :
    Std.PartialMap.get? (M := fun W => Std.ExtTreeMap K W compare) m k = m.get? k :=
  rfl

-- =========================================================================
-- Projected Maps: `AccessPerm`, `writeConstRange`, `eraseRange`
-- =========================================================================

inductive AccessPerm where
  | readOnly
  | readWrite
  deriving DecidableEq, Repr, Inhabited

def accessPermOf (am : AllocMeta) : AccessPerm :=
  if am.readOnly then .readOnly else .readWrite

def writeConstRange {V : Type _} (m : ByteHeapF V) (aid : AllocId) (start : Nat) :
    Nat → V → ByteHeapF V
  | 0, _ => m
  | n + 1, v => writeConstRange (m.insert ⟨aid, start⟩ v) aid (start + 1) n v

def eraseRange {V : Type _} (m : ByteHeapF V) (aid : AllocId) (start : Nat) :
    Nat → ByteHeapF V
  | 0 => m
  | n + 1 => eraseRange (m.erase ⟨aid, start⟩) aid (start + 1) n

theorem get?_writeConstRange {V : Type _} (m : ByteHeapF V) (aid : AllocId)
    (start len : Nat) (v : V) (loc : ByteLoc) :
    (writeConstRange m aid start len v).get? loc =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + len then some v
      else m.get? loc := by
  induction len generalizing m start with
  | zero =>
    simp only [writeConstRange, Nat.add_zero]
    have hfalse : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start) := by
      rintro ⟨_, h1, h2⟩; omega
    simp [hfalse]
  | succ n ih =>
    simp only [writeConstRange]
    rw [ih]
    by_cases hrest : loc.aid = aid ∧ start + 1 ≤ loc.off ∧ loc.off < start + 1 + n
    · have hall : loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (n + 1) :=
        ⟨hrest.1, by omega, by omega⟩
      rw [ite_eq_left hrest, ite_eq_left hall]
    · simp only [hrest, ↓reduceIte]
      rw [ext_get?_insert]
      by_cases heq : (⟨aid, start⟩ : ByteLoc) = loc
      · subst heq
        have hlt : start < start + (n + 1) := by omega
        simp only [Nat.le_refl, hlt, and_self, ↓reduceIte]
      · have hnot : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (n + 1)) := by
          rintro ⟨ha, hlo, hhi⟩
          have hoff : loc.off = start := by
            by_cases hne : loc.off = start
            · exact hne
            · exact absurd ⟨ha, by omega, by omega⟩ hrest
          exact heq (by cases loc; simp_all)
        simp only [hnot, ↓reduceIte, heq]

theorem get?_eraseRange {V : Type _} (m : ByteHeapF V) (aid : AllocId)
    (start len : Nat) (loc : ByteLoc) :
    (eraseRange m aid start len).get? loc =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + len then none
      else m.get? loc := by
  induction len generalizing m start with
  | zero =>
    simp only [eraseRange, Nat.add_zero]
    have hfalse : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start) := by
      rintro ⟨_, h1, h2⟩; omega
    simp [hfalse]
  | succ n ih =>
    simp only [eraseRange]
    rw [ih]
    by_cases hrest : loc.aid = aid ∧ start + 1 ≤ loc.off ∧ loc.off < start + 1 + n
    · have hall : loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (n + 1) :=
        ⟨hrest.1, by omega, by omega⟩
      rw [ite_eq_left hrest, ite_eq_left hall]
    · simp only [hrest, ↓reduceIte]
      rw [ext_get?_erase]
      by_cases heq : (⟨aid, start⟩ : ByteLoc) = loc
      · subst heq
        have hlt : start < start + (n + 1) := by omega
        simp only [Nat.le_refl, hlt, and_self, ↓reduceIte]
      · have hnot : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (n + 1)) := by
          rintro ⟨ha, hlo, hhi⟩
          have hoff : loc.off = start := by
            by_cases hne : loc.off = start
            · exact hne
            · exact absurd ⟨ha, by omega, by omega⟩ hrest
          exact heq (by cases loc; simp_all)
        simp only [hnot, ↓reduceIte, heq]

-- =========================================================================
-- Projected Ghost Authoritative Maps: `expandAccess` & `expandEffective`
-- =========================================================================

def foldlWriteConst {V : Type _} (entries : List (AllocId × AllocMeta))
    (valOf : AllocId → AllocMeta → Option V) (acc : ByteHeapF V) : ByteHeapF V :=
  entries.foldl (fun cur p =>
    match valOf p.1 p.2 with
    | some v => writeConstRange cur p.1 0 p.2.size v
    | none => cur) acc

/-- Per-byte access-permission projection over all live allocations. -/
def expandAccess (m : MemState) : ByteHeapF AccessPerm :=
  foldlWriteConst m.info.toList
    (fun aid am => if m.life.get? aid = some .live then some (accessPermOf am) else none)
    Std.ExtTreeMap.empty

/-- Per-byte root effective-type projection over all live allocations. -/
def expandEffective (m : MemState) : ByteHeapF EffTypeState :=
  foldlWriteConst m.info.toList
    (fun aid _ =>
      match m.life.get? aid, m.effective.get? aid with
      | some .live, some E => some E
      | _, _ => none)
    Std.ExtTreeMap.empty

private theorem get?_foldl_writeConst {V : Type _}
    (entries : List (AllocId × AllocMeta))
    (valOf : AllocId → AllocMeta → Option V)
    (acc : ByteHeapF V) (loc : ByteLoc)
    (hdist : List.Pairwise (fun a b => a.1 ≠ b.1) entries) :
    (foldlWriteConst entries valOf acc).get? loc =
    match entries.find? (fun p => p.1 == loc.aid) with
    | some (_, am) =>
      if loc.off < am.size then
        match valOf loc.aid am with
        | some v => some v
        | none => acc.get? loc
      else acc.get? loc
    | none => acc.get? loc := by
  induction entries generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨aid, am⟩ := p
    rw [List.pairwise_cons] at hdist
    obtain ⟨hfresh, hdistRest⟩ := hdist
    simp only [foldlWriteConst, List.foldl_cons, List.find?_cons]
    have hih := ih (match valOf aid am with
      | some v => writeConstRange acc aid 0 am.size v
      | none => acc) hdistRest
    rw [show List.foldl _ _ rest = foldlWriteConst rest valOf _ from rfl, hih]
    by_cases heq : aid = loc.aid
    · rw [heq] at hfresh ⊢
      have hnone : rest.find? (fun q => q.1 == loc.aid) = none := by
        apply List.find?_eq_none.mpr
        intro q hq hbeq
        have hqe : q.1 = loc.aid := eq_of_beq hbeq
        exact hfresh q hq hqe.symm
      rw [beq_self_eq_true, hnone]
      cases hv : valOf loc.aid am with
      | none =>
        by_cases hsz : loc.off < am.size <;> simp [hsz, hv]
      | some v =>
        dsimp only
        rw [get?_writeConstRange]
        by_cases hsz : loc.off < am.size
        · simp [hsz, hv]
        · simp [hsz]
    · have hbeq : (aid == loc.aid) = false := beq_false_of_ne heq
      rw [hbeq]
      cases hf : rest.find? (fun q => q.1 == loc.aid) with
      | some q =>
        obtain ⟨qa, qam⟩ := q
        dsimp only
        by_cases hsz : loc.off < qam.size
        · simp only [hsz, ↓reduceIte]
          cases valOf loc.aid qam with
          | some _ => rfl
          | none =>
            cases valOf aid am with
            | none => rfl
            | some v =>
              rw [get?_writeConstRange]
              simp [Ne.symm heq]
        · simp only [hsz, ↓reduceIte]
          cases valOf aid am with
          | none => rfl
          | some v =>
            rw [get?_writeConstRange]
            simp [Ne.symm heq]
      | none =>
        dsimp only
        cases valOf aid am with
        | none => rfl
        | some v =>
          rw [get?_writeConstRange]
          simp [Ne.symm heq]

private theorem pairwise_ne_toList (m : AllocMapF AllocMeta) :
    List.Pairwise (fun a b => a.1 ≠ b.1) m.toList := by
  have hp := Std.ExtTreeMap.distinct_keys_toList (t := m)
  refine hp.imp ?_
  intro a b hcmp heq
  apply hcmp
  rw [heq]
  exact Std.ReflCmp.compare_self

private theorem find?_toList_eq_get? (m : AllocMapF AllocMeta) (aid : AllocId) :
    (m.toList.find? (fun p => p.1 == aid)).map Prod.snd = m.get? aid := by
  have hdist := pairwise_ne_toList m
  cases hf : m.toList.find? (fun p => p.1 == aid) with
  | none =>
    simp only [Option.map_none]
    symm
    cases hg : m.get? aid with
    | none => rfl
    | some am =>
      have hmem : (aid, am) ∈ m.toList :=
        (Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some).2
          (by rw [← Std.ExtTreeMap.get?_eq_getElem?]; exact hg)
      have hno := List.find?_eq_none.mp hf (aid, am) hmem
      simp at hno
  | some p =>
    obtain ⟨pa, pam⟩ := p
    have hmem : (pa, pam) ∈ m.toList := List.mem_of_find?_eq_some hf
    have hpa : pa = aid := by
      have h := List.find?_some hf
      exact eq_of_beq h
    subst hpa
    have hg : m[pa]? = some pam := Std.ExtTreeMap.mem_toList_iff_getElem?_eq_some.1 hmem
    simp only [Option.map_some, Std.ExtTreeMap.get?_eq_getElem?, hg]

theorem get?_expandAccess (m : MemState) (loc : ByteLoc) :
    (expandAccess m).get? loc =
      match m.info.get? loc.aid, m.life.get? loc.aid with
      | some am, some .live =>
        if loc.off < am.size then some (accessPermOf am) else none
      | _, _ => none := by
  unfold expandAccess
  rw [get?_foldl_writeConst _ _ _ _ (pairwise_ne_toList m.info)]
  have hmap := find?_toList_eq_get? m.info loc.aid
  cases hf : m.info.toList.find? (fun p => p.1 == loc.aid) with
  | none =>
    rw [hf] at hmap; simp only [Option.map_none] at hmap
    rw [← hmap]; rfl
  | some p =>
    obtain ⟨pa, am⟩ := p
    rw [hf] at hmap; simp only [Option.map_some] at hmap
    rw [← hmap]
    cases hl : m.life.get? loc.aid with
    | none => by_cases hsz : loc.off < am.size <;> simp [hsz]
    | some l =>
      cases l with
      | dead => by_cases hsz : loc.off < am.size <;> simp [hsz]
      | live => by_cases hsz : loc.off < am.size <;> simp [hsz]

theorem get?_expandEffective (m : MemState) (loc : ByteLoc) :
    (expandEffective m).get? loc =
      match m.info.get? loc.aid, m.life.get? loc.aid, m.effective.get? loc.aid with
      | some am, some .live, some E =>
        if loc.off < am.size then some E else none
      | _, _, _ => none := by
  unfold expandEffective
  rw [get?_foldl_writeConst _ _ _ _ (pairwise_ne_toList m.info)]
  have hmap := find?_toList_eq_get? m.info loc.aid
  cases hf : m.info.toList.find? (fun p => p.1 == loc.aid) with
  | none =>
    rw [hf] at hmap; simp only [Option.map_none] at hmap
    rw [← hmap]; rfl
  | some p =>
    obtain ⟨pa, am⟩ := p
    rw [hf] at hmap; simp only [Option.map_some] at hmap
    rw [← hmap]
    cases hl : m.life.get? loc.aid with
    | none => by_cases hsz : loc.off < am.size <;> simp [hsz]
    | some l =>
      cases l with
      | dead => by_cases hsz : loc.off < am.size <;> simp [hsz]
      | live =>
        cases he : m.effective.get? loc.aid with
        | none => by_cases hsz : loc.off < am.size <;> simp [hsz]
        | some E => by_cases hsz : loc.off < am.size <;> simp [hsz]

-- Mutator equations for `expandAccess` and `expandEffective`

theorem expandAccess_empty : expandAccess MemState.empty = ∅ := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, get?_expandAccess]
  simp [MemState.empty]

theorem expandEffective_empty : expandEffective MemState.empty = ∅ := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, get?_expandEffective]
  simp [MemState.empty]

theorem expandAccess_alloc (m : MemState) (aid : AllocId) (am : AllocMeta)
    (E : EffTypeState) (h : ByteHeapF (Option MemByte)) (ns nh : Nat)
    (_hfresh : m.info.get? aid = none) :
    expandAccess { heap := h, info := m.info.insert aid am,
                   life := m.life.insert aid .live,
                   effective := m.effective.insert aid E,
                   nextStack := ns, nextHeap := nh } =
      writeConstRange (expandAccess m) aid 0 am.size (accessPermOf am) := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandAccess, get?_writeConstRange, get?_expandAccess]
  dsimp only
  by_cases ha : loc.aid = aid
  · subst ha
    rw [ext_get?_insert_self, ext_get?_insert_self]
    by_cases hsz : loc.off < am.size
    · simp [hsz]
    · simp [hsz]
      rw [← Std.ExtTreeMap.get?_eq_getElem?, _hfresh]
  · rw [ext_get?_insert_ne _ _ (Ne.symm ha), ext_get?_insert_ne _ _ (Ne.symm ha)]
    simp [ha]

theorem expandEffective_alloc (m : MemState) (aid : AllocId) (am : AllocMeta)
    (E : EffTypeState) (h : ByteHeapF (Option MemByte)) (ns nh : Nat)
    (_hfresh : m.info.get? aid = none) :
    expandEffective { heap := h, info := m.info.insert aid am,
                      life := m.life.insert aid .live,
                      effective := m.effective.insert aid E,
                      nextStack := ns, nextHeap := nh } =
      writeConstRange (expandEffective m) aid 0 am.size E := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandEffective, get?_writeConstRange, get?_expandEffective]
  dsimp only
  by_cases ha : loc.aid = aid
  · subst ha
    rw [ext_get?_insert_self, ext_get?_insert_self, ext_get?_insert_self]
    by_cases hsz : loc.off < am.size
    · simp [hsz]
    · simp [hsz]
      rw [← Std.ExtTreeMap.get?_eq_getElem?, _hfresh]
  · rw [ext_get?_insert_ne _ _ (Ne.symm ha), ext_get?_insert_ne _ _ (Ne.symm ha),
        ext_get?_insert_ne _ _ (Ne.symm ha)]
    simp [ha]

theorem expandAccess_setEff (m : MemState) (aid : AllocId) (E' : EffTypeState)
    (h : ByteHeapF (Option MemByte)) :
    expandAccess { m with heap := h, effective := m.effective.insert aid E' } =
      expandAccess m := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandAccess, get?_expandAccess]

theorem expandEffective_setEff (m : MemState) (aid : AllocId) (am : AllocMeta)
    (E' : EffTypeState) (h : ByteHeapF (Option MemByte))
    (hinfo : m.info.get? aid = some am)
    (hlive : m.life.get? aid = some .live) :
    expandEffective { m with heap := h, effective := m.effective.insert aid E' } =
      writeConstRange (expandEffective m) aid 0 am.size E' := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandEffective, get?_writeConstRange, get?_expandEffective]
  dsimp only
  by_cases ha : loc.aid = aid
  · subst ha
    rw [hinfo, hlive, ext_get?_insert_self]
    by_cases hsz : loc.off < am.size
    · simp [hsz]
    · cases m.effective.get? loc.aid <;> simp [hsz]
  · rw [ext_get?_insert_ne _ _ (Ne.symm ha)]
    simp [ha]

theorem expandAccess_die (m : MemState) (aid : AllocId) (am : AllocMeta)
    (h : ByteHeapF (Option MemByte))
    (hinfo : m.info.get? aid = some am) :
    expandAccess { m with heap := h, life := m.life.insert aid .dead,
                          effective := m.effective.erase aid } =
      eraseRange (expandAccess m) aid 0 am.size := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandAccess, get?_eraseRange, get?_expandAccess]
  dsimp only
  by_cases ha : loc.aid = aid
  · subst ha
    rw [hinfo, ext_get?_insert_self]
    by_cases hsz : loc.off < am.size
    · simp [hsz]
    · cases m.life.get? loc.aid with
      | none => simp [hsz]
      | some l => cases l <;> simp [hsz]
  · rw [ext_get?_insert_ne _ _ (Ne.symm ha)]
    simp [ha]

theorem expandEffective_die (m : MemState) (aid : AllocId) (am : AllocMeta)
    (h : ByteHeapF (Option MemByte))
    (hinfo : m.info.get? aid = some am) :
    expandEffective { m with heap := h, life := m.life.insert aid .dead,
                             effective := m.effective.erase aid } =
      eraseRange (expandEffective m) aid 0 am.size := by
  apply Std.ExtTreeMap.ext_getElem?_iff.mpr
  intro loc
  rw [← Std.ExtTreeMap.get?_eq_getElem?, ← Std.ExtTreeMap.get?_eq_getElem?]
  rw [get?_expandEffective, get?_eraseRange, get?_expandEffective]
  dsimp only
  by_cases ha : loc.aid = aid
  · subst ha
    rw [hinfo, ext_get?_insert_self]
    by_cases hsz : loc.off < am.size
    · simp [hsz]
    · cases m.life.get? loc.aid with
      | none => simp [hsz]
      | some l =>
        cases l <;> cases m.effective.get? loc.aid <;> simp [hsz]
  · rw [ext_get?_insert_ne _ _ (Ne.symm ha), ext_get?_erase_ne _ (Ne.symm ha)]
    simp [ha]

-- =========================================================================
-- 11-Slot Ghost State (`C11S`), Typeclasses & State Interpretation
-- =========================================================================

class C11GpreS (hlc : outParam HasLC) (GF : BundledGFunctors) extends InvGpreS GF where
  heap_pre   : genHeapPreS ByteLoc (Option MemByte) GF ByteHeapF
  info_pre   : GhostMapG GF AllocId AllocMeta AllocMapF
  life_pre   : GhostMapG GF AllocId Life AllocMapF
  access_pre : GhostMapG GF ByteLoc AccessPerm ByteHeapF
  eff_pre    : GhostMapG GF ByteLoc EffTypeState ByteHeapF

attribute [reducible, instance] C11GpreS.heap_pre
attribute [reducible, instance] C11GpreS.info_pre
attribute [reducible, instance] C11GpreS.life_pre
attribute [reducible, instance] C11GpreS.access_pre
attribute [reducible, instance] C11GpreS.eff_pre

class C11GS (hlc : outParam HasLC) (GF : outParam BundledGFunctors) where
  -- Intentionally NOT registered as an instance to avoid diamonds with IrisGS_gen.
  [invGS  : InvGS_gen hlc GF]
  heap    : genHeapGS ByteLoc (Option MemByte) GF ByteHeapF
  infoG   : GhostMapG GF AllocId AllocMeta AllocMapF
  lifeG   : GhostMapG GF AllocId Life AllocMapF
  accessG : GhostMapG GF ByteLoc AccessPerm ByteHeapF
  effG    : GhostMapG GF ByteLoc EffTypeState ByteHeapF
  γinfo   : GName
  γlife   : GName
  γaccess : GName
  γeff    : GName
  prog    : Program
  cfg     : Config

attribute [reducible, instance] C11GS.heap
attribute [reducible, instance] C11GS.infoG
attribute [reducible, instance] C11GS.lifeG
attribute [reducible, instance] C11GS.accessG
attribute [reducible, instance] C11GS.effG

/-- Concrete 11-slot bundled functor list for ISO C11 (stock `iris-lean` functors). -/
def C11S : BundledGFunctors
  | 0  => ⟨InvMapF⟩
  | 1  => ⟨constOF CoPsetDisjL⟩
  | 2  => ⟨constOF (DisjointLeibnizSet PosSet)⟩
  | 3  => ⟨Auth.AuthURF (constOF Credit)⟩
  | 4  => ⟨constOF (HeapView ByteLoc (Agree (DiscreteO (Option MemByte))) ByteHeapF)⟩
  | 5  => ⟨constOF (HeapView ByteLoc (Agree (DiscreteO GName)) ByteHeapF)⟩
  | 6  => ⟨constOF MetaUR⟩
  | 7  => ⟨constOF (HeapView AllocId (Agree (DiscreteO AllocMeta)) AllocMapF)⟩
  | 8  => ⟨constOF (HeapView AllocId (Agree (DiscreteO Life)) AllocMapF)⟩
  | 9  => ⟨constOF (HeapView ByteLoc (Agree (DiscreteO AccessPerm)) ByteHeapF)⟩
  | 10 => ⟨constOF (HeapView ByteLoc (Agree (DiscreteO EffTypeState)) ByteHeapF)⟩
  | _  => ⟨constOF Unit⟩

instance instC11GpreS_C11S : C11GpreS HasLC.hasLC C11S where
  toWsatGpreS := by
    constructor
    · exists 0
    · exists 1
    · exists 2
  toLcGpreS := by
    constructor
    · exists 3
  heap_pre := by
    constructor
    · constructor; exists 4
    · constructor; exists 5
    · exists 6
  info_pre   := by constructor; exists 7
  life_pre   := by constructor; exists 8
  access_pre := by constructor; exists 9
  eff_pre    := by constructor; exists 10

def infoAuth {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : AllocMapF AllocMeta) : IProp GF :=
  ghost_map_auth (H := AllocMapF) (GF := GF) G.γinfo (.own 1) m

def lifeAuth {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : AllocMapF Life) : IProp GF :=
  ghost_map_auth (H := AllocMapF) (GF := GF) G.γlife (.own 1) m

def accessAuth {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : ByteHeapF AccessPerm) : IProp GF :=
  ghost_map_auth (H := ByteHeapF) (GF := GF) G.γaccess (.own 1) m

def effAuth {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    (m : ByteHeapF EffTypeState) : IProp GF :=
  ghost_map_auth (H := ByteHeapF) (GF := GF) G.γeff (.own 1) m

instance C11StateInterp [C11GS hlc GF] : StateInterp State Unit GF where
  stateInterp σ _ _ _ := iprop%
    genHeapInterp (H := ByteHeapF) σ.mem.heap ∗
    infoAuth σ.mem.info ∗
    lifeAuth σ.mem.life ∗
    accessAuth (expandAccess σ.mem) ∗
    effAuth (expandEffective σ.mem) ∗
    ⌜MemWF (C11GS.prog (hlc := hlc) (GF := GF)).tagEnv σ.mem ∧
     σ.prog = C11GS.prog (hlc := hlc) (GF := GF) ∧
     σ.cfg = C11GS.cfg (hlc := hlc) (GF := GF)⌝

theorem c11StateInterp_unfold [C11GS hlc GF] (σ : State) (ns : Nat) (obs : List Unit) (nt : Nat) :
    stateInterp (GF := GF) σ ns obs nt ⊣⊢
      genHeapInterp (H := ByteHeapF) σ.mem.heap ∗
      infoAuth σ.mem.info ∗
      lifeAuth σ.mem.life ∗
      accessAuth (expandAccess σ.mem) ∗
      effAuth (expandEffective σ.mem) ∗
      ⌜MemWF (C11GS.prog (hlc := hlc) (GF := GF)).tagEnv σ.mem ∧
       σ.prog = C11GS.prog (hlc := hlc) (GF := GF) ∧
       σ.cfg = C11GS.cfg (hlc := hlc) (GF := GF)⌝ :=
  .rfl

instance C11IrisGS [C11GS hlc GF] : IrisGS_gen hlc ExecExpr GF where
  invGS := C11GS.invGS
  numLatersPerStep _ := 0
  forkPost _ := iprop(True)
  stateInterp_mono _ _ _ _ := by
    let := @C11GS.invGS hlc GF _
    iintro $

-- =========================================================================
-- Ownership Connectives
-- =========================================================================

section Connectives

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
local bi (IProp GF)

/-- Persistent immutable allocation metadata fact (`γinfo` with `.discard`). -/
def allocInfo (aid : AllocId) (am : AllocMeta) : IProp GF :=
  ghost_map_elem (H := AllocMapF) (GF := GF) G.γinfo .discard aid am

instance allocInfo_persistent (aid : AllocId) (am : AllocMeta) :
    Persistent (allocInfo (GF := GF) aid am) := by
  unfold allocInfo
  infer_instance

/-- Exclusive or fractional lifecycle ownership token (`γlife`). -/
def lifePts (aid : AllocId) (dq : DFrac) (l : Life) : IProp GF :=
  ghost_map_elem (H := AllocMapF) (GF := GF) G.γlife dq aid l

/-- Single byte cell ownership (`GenHeap`). -/
def bytePts (loc : ByteLoc) (dq : DFrac) (mb : Option MemByte) : IProp GF :=
  @pointsTo GF ByteLoc (Option MemByte) ByteHeapF _ G.heap loc dq mb

/-- Contiguous live byte slice `[start, start + bs.length)`. -/
def rawBytes (aid : AllocId) (start : Nat) (dq : DFrac) : List MemByte → IProp GF
  | [] => iprop(emp)
  | b :: rest => iprop% bytePts ⟨aid, start⟩ dq (some b) ∗ rawBytes aid (start + 1) dq rest

/-- Contiguous tombstoned (`none`) byte slice `[start, start + sz)`. -/
def tombBytes (aid : AllocId) (start : Nat) : Nat → IProp GF
  | 0 => iprop(emp)
  | n + 1 => iprop% bytePts ⟨aid, start⟩ (.own 1) none ∗ tombBytes aid (start + 1) n

/-- Contiguous per-byte access-permission ownership `[start, start + n)`. -/
def accessPts (aid : AllocId) (start : Nat) : Nat → DFrac → AccessPerm → IProp GF
  | 0, _, _ => iprop(emp)
  | n + 1, dq, ap => iprop%
      ghost_map_elem (H := ByteHeapF) (GF := GF)
        G.γaccess dq ⟨aid, start⟩ ap ∗
      accessPts aid (start + 1) n dq ap

/-- Contiguous per-byte root effective-type ownership `[start, start + n)`. -/
def effTypePts (aid : AllocId) (start : Nat) : Nat → DFrac → EffTypeState → IProp GF
  | 0, _, _ => iprop(emp)
  | n + 1, dq, E => iprop%
      ghost_map_elem (H := ByteHeapF) (GF := GF)
        G.γeff dq ⟨aid, start⟩ E ∗
      effTypePts aid (start + 1) n dq E

/-- Fundamental spatial slice resource bundling persistent metadata, bytes,
    access permissions, and root effective-type projections. -/
def Slice (aid : AllocId) (start : Nat) (q : Qp) (am : AllocMeta) (E : EffTypeState)
    (bs : List MemByte) : IProp GF := iprop%
  allocInfo aid am ∗
  rawBytes aid start (.own q) bs ∗
  accessPts aid start bs.length (.own q) (accessPermOf am) ∗
  effTypePts aid start bs.length (.own q) E

/-- Full ownership of an entire live allocation with arbitrary byte contents
    (consumed by `free` / scope exit without requiring successful decoding). -/
def FullBlock (aid : AllocId) (am : AllocMeta) (E : EffTypeState) : IProp GF := iprop%
  ∃ bs : List MemByte, ⌜bs.length = am.size⌝ ∗ Slice aid 0 1 am E bs

/-- Exclusive live typed heap allocation token (composable with `Slice` / `PointsTo`). -/
def malloced (p : PtrVal) (τ : CType) : IProp GF := iprop%
  ∃ (aid : AllocId) (am : AllocMeta),
    ⌜p = initialHeapPtr aid (some τ) am.size ∧
     am.duration = .allocated ∧ am.origin = .heap (some τ) ∧ am.readOnly = false⌝ ∗
    allocInfo aid am ∗
    lifePts aid (.own 1) .live

/-- Exclusive live untyped heap allocation token (composable with `Slice` / `FullBlock`). -/
def mallocedRaw (p : PtrVal) (sz : Nat) : IProp GF := iprop%
  ∃ (aid : AllocId) (am : AllocMeta),
    ⌜p = initialHeapPtr aid none sz ∧
     am.duration = .allocated ∧ am.origin = .heap none ∧ am.size = sz ∧ am.readOnly = false⌝ ∗
    allocInfo aid am ∗
    lifePts aid (.own 1) .live

/-- Exclusive live automatic (stack) allocation token (covers both mutable and const locals/params). -/
def stackAlloc (p : PtrVal) (τ : CType) : IProp GF := iprop%
  ∃ (aid : AllocId) (am : AllocMeta),
    ⌜p = initialDeclaredPtr aid τ ∧
     am.duration = .automatic ∧ am.origin = .declared τ⌝ ∗
    allocInfo aid am ∗
    lifePts aid (.own 1) .live

/-- Validity predicate for typed access to `τ` through pointer `p` under `(am, E)`. -/
def validTypedAccess (te : TagEnv) (am : AllocMeta) (E : EffTypeState)
    (p : PtrVal) (τ : CType) (aid : AllocId) (off : Nat) : Prop :=
  match p with
  | .obj a dom idx =>
    a = aid ∧
    ∃ di, resolveDomain te dom = some di ∧
      idx < di.count ∧
      let sz := sizeof te τ
      sz > 0 ∧
      off = di.base + idx * di.stride ∧
      off + sz ≤ am.size ∧
      off % max 1 (alignof te τ) = 0 ∧
      (isCharacterType τ = true ∨
        match E with
        | .untyped => False
        | .declared root | .planned root | .established root =>
          ∃ subOff subTy,
            resolvePath te root (accessPathOf dom idx) = some (subOff, subTy) ∧
            subOff = off ∧
            sizeof te subTy = sz ∧
            effCompatible subTy τ = true)
  | _ => False

/-- Indexed typed C11 points-to using padding-tolerant `Represents`. -/
def PointsTo (am : AllocMeta) (E : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) : IProp GF := iprop%
  ∃ (aid : AllocId) (off : Nat) (bs : List MemByte),
    ⌜validTypedAccess G.prog.tagEnv am E p τ aid off ∧
     bs.length = sizeof G.prog.tagEnv τ ∧
     Represents G.prog.tagEnv τ bs v⌝ ∗
    Slice aid off q am E bs

/-- Writable typed C11 points-to (`am.readOnly = false`). -/
def WritablePointsTo (am : AllocMeta) (E : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) : IProp GF := iprop%
  ⌜am.readOnly = false⌝ ∗ PointsTo am E p τ q v

/-- Unindexed typed C11 points-to (existential over `am` and `E`). -/
def pointsTo (p : PtrVal) (τ : CType) (q : Qp) (v : LoadedVal) : IProp GF := iprop%
  ∃ (am : AllocMeta) (E : EffTypeState), PointsTo am E p τ q v

/-- Expected immutable metadata for a global declaration. -/
def globalMeta (te : TagEnv) (g : GlobalDef) : AllocMeta :=
  { duration := .static
    origin := .declared g.ty
    size := sizeof te g.ty
    align := max 1 (alignof te g.ty)
    readOnly := g.readOnly }

/-- Initial byte representation of a global declaration (matches `initState`). -/
def globalInitBytes (te : TagEnv) (g : GlobalDef) : List MemByte :=
  if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (.byte 0) else g.initBytes

/-- Ownership of a single initialized global declaration. -/
def globalOwn (g : GlobalDef) : IProp GF := iprop%
  lifePts (.global g.name) (.own 1) .live ∗
  Slice (.global g.name) 0 1 (globalMeta G.prog.tagEnv g) (.declared g.ty)
    (globalInitBytes G.prog.tagEnv g)

/-- Ownership of all initialized globals in a program (delivered by `c11_adequacy`). -/
def globalsListOwn : List GlobalDef → IProp GF
  | [] => iprop(emp)
  | g :: rest => iprop% globalOwn g ∗ globalsListOwn rest

def globalsOwn (P : Program) : IProp GF :=
  globalsListOwn P.globals

-- =========================================================================
-- Splitting, Combining & Agreement Combinators
-- =========================================================================

theorem rawBytes_append (aid : AllocId) (start : Nat) (dq : DFrac) (xs ys : List MemByte) :
    rawBytes (GF := GF) aid start dq (xs ++ ys) ⊣⊢
      rawBytes aid start dq xs ∗ rawBytes aid (start + xs.length) dq ys := by
  induction xs generalizing start with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.add_zero, rawBytes]
    exact emp_sep.symm
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, rawBytes]
    have hidx : start + 1 + rest.length = start + (rest.length + 1) := by omega
    refine .trans ?_ sep_assoc.symm
    refine ⟨?_, ?_⟩
    · iintro ⟨Hx, Hr⟩
      icases (ih (start + 1)).mp $$ Hr with ⟨Hxs, Hys⟩
      rw [hidx]; iframe Hx Hxs Hys
    · iintro ⟨Hx, Hxs, Hys⟩
      iframe Hx
      iapply (ih (start + 1)).mpr
      rw [← hidx]; iframe Hxs Hys

theorem accessPts_add (aid : AllocId) (start m n : Nat) (dq : DFrac) (ap : AccessPerm) :
    accessPts (GF := GF) aid start (m + n) dq ap ⊣⊢
      accessPts aid start m dq ap ∗ accessPts aid (start + m) n dq ap := by
  induction m generalizing start with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, accessPts]
    exact emp_sep.symm
  | succ k ih =>
    have hl : k + 1 + n = (k + n) + 1 := by omega
    have hr : start + 1 + k = start + (k + 1) := by omega
    rw [hl]
    simp only [accessPts]
    refine .trans ?_ sep_assoc.symm
    refine ⟨?_, ?_⟩
    · iintro ⟨Hx, Hrest⟩
      icases (ih (start + 1)).mp $$ Hrest with ⟨Hm, Hn⟩
      rw [hr]; iframe Hx Hm Hn
    · iintro ⟨Hx, Hm, Hn⟩
      iframe Hx
      iapply (ih (start + 1)).mpr
      rw [← hr]; iframe Hm Hn

theorem effTypePts_add (aid : AllocId) (start m n : Nat) (dq : DFrac) (E : EffTypeState) :
    effTypePts (GF := GF) aid start (m + n) dq E ⊣⊢
      effTypePts aid start m dq E ∗ effTypePts aid (start + m) n dq E := by
  induction m generalizing start with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, effTypePts]
    exact emp_sep.symm
  | succ k ih =>
    have hl : k + 1 + n = (k + n) + 1 := by omega
    have hr : start + 1 + k = start + (k + 1) := by omega
    rw [hl]
    simp only [effTypePts]
    refine .trans ?_ sep_assoc.symm
    refine ⟨?_, ?_⟩
    · iintro ⟨Hx, Hrest⟩
      icases (ih (start + 1)).mp $$ Hrest with ⟨Hm, Hn⟩
      rw [hr]; iframe Hx Hm Hn
    · iintro ⟨Hx, Hm, Hn⟩
      iframe Hx
      iapply (ih (start + 1)).mpr
      rw [← hr]; iframe Hm Hn

theorem Slice_append (aid : AllocId) (start : Nat) (q : Qp) (am : AllocMeta) (E : EffTypeState)
    (xs ys : List MemByte) :
    Slice (GF := GF) aid start q am E (xs ++ ys) ⊣⊢
      Slice aid start q am E xs ∗ Slice aid (start + xs.length) q am E ys := by
  unfold Slice
  refine ⟨?_, ?_⟩
  · iintro ⟨#Hi, Hb, Ha, He⟩
    icases (rawBytes_append aid start (.own q) xs ys).mp $$ Hb with ⟨Hbx, Hby⟩
    rw [List.length_append]
    icases (accessPts_add aid start xs.length ys.length (.own q) (accessPermOf am)).mp $$ Ha with ⟨Hax, Hay⟩
    icases (effTypePts_add aid start xs.length ys.length (.own q) E).mp $$ He with ⟨Hex, Hey⟩
    isplitl [Hbx Hax Hex]
    · iframe Hi Hbx Hax Hex
    · iframe Hi Hby Hay Hey
  · iintro ⟨⟨#Hi, Hbx, Hax, Hex⟩, ⟨_, Hby, Hay, Hey⟩⟩
    iframe Hi
    isplitl [Hbx Hby]
    · iapply (rawBytes_append aid start (.own q) xs ys).mpr; iframe Hbx Hby
    · rw [List.length_append]
      isplitl [Hax Hay]
      · iapply (accessPts_add aid start xs.length ys.length (.own q) (accessPermOf am)).mpr; iframe Hax Hay
      · iapply (effTypePts_add aid start xs.length ys.length (.own q) E).mpr; iframe Hex Hey

theorem Slice_split_at (aid : AllocId) (start : Nat) (q : Qp) (am : AllocMeta) (E : EffTypeState)
    (bs : List MemByte) (k : Nat) :
    Slice (GF := GF) aid start q am E bs ⊣⊢
      Slice aid start q am E (bs.take k) ∗
      Slice aid (start + (bs.take k).length) q am E (bs.drop k) := by
  have h := Slice_append (GF := GF) aid start q am E (bs.take k) (bs.drop k)
  rw [List.take_append_drop k bs] at h
  exact h

theorem allocInfo_agree {aid : AllocId} {am1 am2 : AllocMeta} :
    allocInfo (GF := GF) aid am1 -∗ allocInfo aid am2 -∗ ⌜am1 = am2⌝ := by
  unfold allocInfo
  iintro H1 H2
  iapply ghost_map_elem_agree (H := AllocMapF) $$ [H1 H2]
  iframe H1 H2

theorem rawBytes_agree {aid : AllocId} {start : Nat} {dq1 dq2 : DFrac}
    {bs1 bs2 : List MemByte} (hlen : bs1.length = bs2.length) :
    rawBytes (GF := GF) aid start dq1 bs1 -∗ rawBytes aid start dq2 bs2 -∗ ⌜bs1 = bs2⌝ := by
  induction bs1 generalizing bs2 start with
  | nil =>
    cases bs2 with
    | nil => iintro _ _; ipureintro; rfl
    | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases bs2 with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [rawBytes, bytePts]
      iintro ⟨Hb1, Hr1⟩ ⟨Hb2, Hr2⟩
      icases pointsTo_agree $$ [Hb1 Hb2] with %heq
      · iframe Hb1 Hb2
      icases ih hlen $$ Hr1 Hr2 with %hreq
      ipureintro
      injection heq with hb
      rw [hb, hreq]

theorem effTypePts_agree {aid : AllocId} {start n : Nat} {dq1 dq2 : DFrac}
    {E1 E2 : EffTypeState} (hn : n > 0) :
    effTypePts (GF := GF) aid start n dq1 E1 -∗ effTypePts aid start n dq2 E2 -∗ ⌜E1 = E2⌝ := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [effTypePts]
    iintro ⟨H1, _⟩ ⟨H2, _⟩
    iapply ghost_map_elem_agree (H := ByteHeapF) $$ [H1 H2]
    iframe H1 H2

theorem Slice_agree_bytes {aid : AllocId} {start : Nat} {q1 q2 : Qp}
    {am1 am2 : AllocMeta} {E1 E2 : EffTypeState} {bs1 bs2 : List MemByte}
    (hlen : bs1.length = bs2.length) :
    Slice (GF := GF) aid start q1 am1 E1 bs1 -∗
      Slice aid start q2 am2 E2 bs2 -∗ ⌜bs1 = bs2⌝ := by
  unfold Slice
  iintro ⟨_, Hb1, _, _⟩ ⟨_, Hb2, _, _⟩
  iapply rawBytes_agree hlen $$ Hb1 Hb2

theorem Slice_agree_eff {aid : AllocId} {start : Nat} {q1 q2 : Qp}
    {am1 am2 : AllocMeta} {E1 E2 : EffTypeState} {bs1 bs2 : List MemByte}
    (h1 : bs1.length > 0) (h2 : bs2.length > 0) :
    Slice (GF := GF) aid start q1 am1 E1 bs1 -∗
      Slice aid start q2 am2 E2 bs2 -∗ ⌜E1 = E2⌝ := by
  unfold Slice
  iintro ⟨_, _, _, He1⟩ ⟨_, _, _, He2⟩
  cases bs1 with
  | nil => simp at h1
  | cons _ _ =>
    cases bs2 with
    | nil => simp at h2
    | cons _ _ =>
      simp only [List.length_cons, effTypePts]
      icases He1 with ⟨H1, _⟩
      icases He2 with ⟨H2, _⟩
      iapply ghost_map_elem_agree (H := ByteHeapF) $$ [H1 H2]
      iframe H1 H2

theorem Slice_split_merge (aid : AllocId) (off : Nat) (am : AllocMeta) (E : EffTypeState)
    (bs : List MemByte) (q r : Qp) :
    Slice (GF := GF) aid off (q + r) am E bs ⊣⊢
      Slice aid off q am E bs ∗ Slice aid off r am E bs := by
  induction bs generalizing off with
  | nil =>
    simp only [Slice, List.length_nil, rawBytes, accessPts, effTypePts]
    exact persistent_sep_dup
  | cons b rest ih =>
    rw [show b :: rest = [b] ++ rest from rfl,
      (Slice_append aid off (q + r) am E [b] rest).to_eq,
      (Slice_append aid off q am E [b] rest).to_eq,
      (Slice_append aid off r am E [b] rest).to_eq]
    refine (sep_congr ?_ (ih _)).trans sep_sep_sep_comm
    refine @Fractional.fractional _ _ (fun q => Slice (GF := GF) aid off q am E [b]) ?_ q r
    simp only [Slice, List.length_cons, List.length_nil, rawBytes, accessPts, effTypePts, bytePts]
    infer_instance

theorem validTypedAccess_unique_loc {te : TagEnv} {am am' : AllocMeta} {E E' : EffTypeState}
    {p : PtrVal} {τ : CType} {a a' : AllocId} {off off' : Nat}
    (h : validTypedAccess te am E p τ a off) (h' : validTypedAccess te am' E' p τ a' off') :
    a = a' ∧ off = off' ∧ sizeof te τ > 0 := by
  cases p with
  | obj aid dom i =>
    obtain ⟨rfl, di, hdi, _, hsz, rfl, _⟩ := h
    obtain ⟨rfl, di', hdi', _, _, rfl, _⟩ := h'
    rw [hdi] at hdi'
    cases hdi'
    exact ⟨rfl, rfl, hsz⟩
  | _ => cases h

/-- Indexed fractional split/merge for `PointsTo` (preserving `am` and `E`). -/
theorem PointsTo_split_merge (am : AllocMeta) (E : EffTypeState)
    (p : PtrVal) (τ : CType) (v : LoadedVal) (q r : Qp) :
    PointsTo (GF := GF) am E p τ (q + r) v ⊣⊢
      PointsTo am E p τ q v ∗ PointsTo am E p τ r v := by
  unfold PointsTo
  constructor
  · iintro ⟨%aid, %off, %bs, %H, Hsl⟩
    icases (Slice_split_merge aid off am E bs q r).mp $$ Hsl with ⟨H1, H2⟩
    isplitl [H1]
    · iexists aid, off, bs
      iframe H1; ipureintro; exact H
    · iexists aid, off, bs
      iframe H2; ipureintro; exact H
  · iintro ⟨⟨%aid, %off, %bs, %H, H1⟩, ⟨%aid', %off', %bs', %H', H2⟩⟩
    obtain ⟨rfl, rfl, _⟩ := validTypedAccess_unique_loc H.1 H'.1
    have hlen := H.2.1.trans H'.2.1.symm
    icases Slice_agree_bytes hlen $$ H1 H2 with %hb
    subst bs'
    iexists aid, off, bs
    isplitr
    · ipureintro; exact H
    · iapply (Slice_split_merge aid off am E bs q r).mpr
      iframe H1 H2

theorem pointsTo_split_merge (p : PtrVal) (τ : CType) (v : LoadedVal) (q r : Qp) :
    pointsTo (GF := GF) p τ (q + r) v ⊣⊢
      pointsTo p τ q v ∗ pointsTo p τ r v := by
  unfold pointsTo PointsTo
  constructor
  · iintro ⟨%am, %E, %aid, %off, %bs, %H, Hsl⟩
    icases (Slice_split_merge aid off am E bs q r).mp $$ Hsl with ⟨H1, H2⟩
    isplitl [H1]
    · iexists am, E, aid, off, bs
      iframe H1; ipureintro; exact H
    · iexists am, E, aid, off, bs
      iframe H2; ipureintro; exact H
  · iintro ⟨⟨%am, %E, %aid, %off, %bs, %H, H1⟩, ⟨%am', %E', %aid', %off', %bs', %H', H2⟩⟩
    obtain ⟨rfl, rfl, hpos⟩ := validTypedAccess_unique_loc H.1 H'.1
    have hlen := H.2.1.trans H'.2.1.symm
    have hn : bs.length > 0 := by rw [H.2.1]; exact hpos
    have hn' : bs'.length > 0 := by rw [← hlen]; exact hn
    icases Slice_agree_bytes hlen $$ H1 H2 with %hb
    icases Slice_agree_eff hn hn' $$ H1 H2 with %he
    subst bs' E'
    iexists am, E, aid, off, bs
    isplitr
    · ipureintro; exact H
    · iapply (Slice_split_merge aid off am E bs q r).mpr
      unfold Slice
      icases H1 with ⟨#Hi1, Hb1, Ha1, He1⟩
      icases H2 with ⟨#Hi2, Hb2, Ha2, He2⟩
      icases allocInfo_agree $$ Hi1 Hi2 with %ha
      subst am'
      iframe Hi1 Hb1 Ha1 He1 Hb2 Ha2 He2

-- =========================================================================
-- Inductive Ghost Lookup & Update Helpers
-- =========================================================================

private theorem genHeap_lookup_pure {h : ByteHeapF (Option MemByte)} {l : ByteLoc}
    {dq : DFrac} {v : Option MemByte} :
    genHeapInterp (GF := GF) (H := ByteHeapF) h -∗
    bytePts l dq v -∗
    ⌜h.get? l = some v⌝ := by
  unfold genHeapInterp bytePts Iris.pointsTo
  iintro ⟨%m, -, Hh, -⟩ Hl
  icases ghost_map_lookup (H := ByteHeapF) $$ Hh Hl with %hget
  ipureintro
  simpa [ext_partialGet?_eq] using hget

theorem rawBytes_lookup_read {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {dq : DFrac} {bs : List MemByte} :
    genHeapInterp (GF := GF) (H := ByteHeapF) h -∗
    rawBytes aid start dq bs -∗
    ⌜readBytesFromHeap h aid start bs.length = some bs⌝ := by
  induction bs generalizing start with
  | nil =>
    iintro _ _; ipureintro; rfl
  | cons b rest ih =>
    simp only [rawBytes, List.length_cons]
    iintro Hh ⟨Hb, Hr⟩
    icases genHeap_lookup_pure $$ Hh Hb with %hget
    icases ih $$ Hh Hr with %hrest
    ipureintro
    simp only [readBytesFromHeap]
    rw [hget, hrest]; rfl

private theorem expandAccess_some_inv {m : MemState} {aid : AllocId} {off : Nat}
    {am : AllocMeta} {ap : AccessPerm}
    (hi : m.info.get? aid = some am)
    (hacc : (expandAccess m).get? ⟨aid, off⟩ = some ap) :
    m.life.get? aid = some .live ∧ off < am.size ∧ ap = accessPermOf am := by
  rw [get?_expandAccess] at hacc
  dsimp only at hacc
  rw [hi] at hacc
  cases hl : m.life.get? aid with
  | none => rw [hl] at hacc; cases hacc
  | some l =>
    cases l with
    | dead => rw [hl] at hacc; cases hacc
    | live =>
      rw [hl] at hacc
      by_cases hlt : off < am.size
      · simp only [hlt, ↓reduceIte, Option.some.injEq] at hacc
        exact ⟨rfl, hlt, hacc.symm⟩
      · simp [hlt] at hacc

private theorem expandEffective_some_inv {m : MemState} {aid : AllocId} {off : Nat}
    {E : EffTypeState}
    (heff : (expandEffective m).get? ⟨aid, off⟩ = some E) :
    m.effective.get? aid = some E := by
  rw [get?_expandEffective] at heff
  dsimp only at heff
  cases hi : m.info.get? aid with
  | none => rw [hi] at heff; cases heff
  | some am =>
    rw [hi] at heff
    cases hl : m.life.get? aid with
    | none => rw [hl] at heff; cases heff
    | some l =>
      cases l with
      | dead => rw [hl] at heff; cases heff
      | live =>
        rw [hl] at heff
        cases he : m.effective.get? aid with
        | none => rw [he] at heff; cases heff
        | some E0 =>
          rw [he] at heff
          by_cases hlt : off < am.size
          · simp only [hlt, ↓reduceIte, Option.some.injEq] at heff
            exact heff ▸ rfl
          · simp [hlt] at heff

theorem accessPts_lookup_live {m : MemState} {aid : AllocId} {am : AllocMeta}
    {start n : Nat} {dq : DFrac} {ap : AccessPerm} (hn : n > 0) :
    infoAuth (GF := GF) m.info -∗
    accessAuth (expandAccess m) -∗
    allocInfo aid am -∗
    accessPts aid start n dq ap -∗
    ⌜m.info.get? aid = some am ∧ m.life.get? aid = some .live ∧
     start + n ≤ am.size ∧ ap = accessPermOf am⌝ := by
  induction n generalizing start with
  | zero => omega
  | succ k ih =>
    simp only [accessPts]
    unfold infoAuth accessAuth allocInfo
    iintro Hi Ha #Hinfo ⟨Hhead, Htail⟩
    icases ghost_map_lookup (H := AllocMapF) $$ Hi Hinfo with %hi
    icases ghost_map_lookup (H := ByteHeapF) $$ Ha Hhead with %hacc
    have hi' : m.info.get? aid = some am := by simpa [ext_partialGet?_eq] using hi
    have hacc' : (expandAccess m).get? ⟨aid, start⟩ = some ap := by
      simpa [ext_partialGet?_eq] using hacc
    obtain ⟨hl, hlt, hap⟩ := expandAccess_some_inv hi' hacc'
    cases k with
    | zero =>
      ipureintro; exact ⟨hi', hl, by omega, hap⟩
    | succ k' =>
      unfold infoAuth accessAuth allocInfo at ih
      icases ih (by omega) $$ Hi Ha Hinfo Htail with %⟨_, _, hbd, _⟩
      ipureintro; exact ⟨hi', hl, by omega, hap⟩

theorem effTypePts_lookup_eff {m : MemState} {aid : AllocId}
    {start n : Nat} {dq : DFrac} {E : EffTypeState} (hn : n > 0) :
    effAuth (GF := GF) (expandEffective m) -∗
    effTypePts aid start n dq E -∗
    ⌜m.effective.get? aid = some E⌝ := by
  cases n with
  | zero => omega
  | succ k =>
    simp only [effTypePts, effAuth]
    iintro He ⟨Hhead, _⟩
    icases ghost_map_lookup (H := ByteHeapF) $$ He Hhead with %hget
    ipureintro
    exact expandEffective_some_inv (by simpa [ext_partialGet?_eq] using hget)

/-- Read all semantic facts implied by a non-empty `Slice` without needing `γlife`. -/
theorem ghost_lookup_slice {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    {aid : AllocId} {start : Nat} {q : Qp} {am : AllocMeta} {E : EffTypeState}
    {bs : List MemByte} (hne : bs.length > 0) :
    stateInterp (GF := GF) σ ns obs nt -∗
    Slice aid start q am E bs -∗
    ⌜σ.mem.info.get? aid = some am ∧
     σ.mem.life.get? aid = some .live ∧
     σ.mem.effective.get? aid = some E ∧
     start + bs.length ≤ am.size ∧
     readBytesFromHeap σ.mem.heap aid start bs.length = some bs⌝ := by
  simp only [stateInterp, Slice]
  iintro ⟨Hh, Hi, _, Ha, He, _⟩ ⟨#Hinfo, Hb, Hacc, Heff⟩
  icases rawBytes_lookup_read $$ Hh Hb with %hread
  icases accessPts_lookup_live hne $$ Hi Ha Hinfo Hacc with %⟨hinf, hlive, hbd, _⟩
  icases effTypePts_lookup_eff hne $$ He Heff with %heff
  ipureintro
  exact ⟨hinf, hlive, heff, hbd, hread⟩

private theorem rawBytes_update_gen {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {oldBs newBs : List MemByte} (hlen : oldBs.length = newBs.length) :
    genHeapInterp (GF := GF) (H := ByteHeapF) h -∗
    rawBytes aid start (.own 1) oldBs ==∗
    genHeapInterp (H := ByteHeapF) (writeBytesToHeap h aid start newBs) ∗
    rawBytes aid start (.own 1) newBs := by
  induction oldBs generalizing newBs h start with
  | nil =>
    cases newBs with
    | nil =>
      simp only [writeBytesToHeap, rawBytes]
      iintro Hh _; imodintro; iframe Hh
    | cons _ _ => simp at hlen
  | cons b1 r1 ih =>
    cases newBs with
    | nil => simp at hlen
    | cons b2 r2 =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      simp only [rawBytes, bytePts, writeBytesToHeap]
      iintro Hh ⟨Hb1, Hr1⟩
      imod genHeap_update (v₂ := some b2) $$ [Hh Hb1] with ⟨Hh', Hb2⟩
      · iframe Hh Hb1
      rw [ext_partialInsert_eq]
      imod ih hlen $$ Hh' Hr1 with ⟨Hh'', Hr2⟩
      imodintro; iframe Hh'' Hb2 Hr2

theorem ghost_update_slice_bytes {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {am : AllocMeta} {E : EffTypeState}
    {oldBs newBs : List MemByte} (hlen : oldBs.length = newBs.length) :
    genHeapInterp (GF := GF) (H := ByteHeapF) h -∗
    Slice aid start 1 am E oldBs ==∗
    genHeapInterp (H := ByteHeapF) (writeBytesToHeap h aid start newBs) ∗
    Slice aid start 1 am E newBs := by
  unfold Slice
  iintro Hh ⟨#Hinfo, Hb, Ha, He⟩
  imod rawBytes_update_gen hlen $$ Hh Hb with ⟨Hh', Hb'⟩
  rw [hlen]
  imodintro
  iframe Hh' Hinfo Hb' Ha He

private theorem effTypePts_update_range {m : ByteHeapF EffTypeState} {aid : AllocId}
    {start len : Nat} {E1 E2 : EffTypeState} :
    effAuth (GF := GF) m -∗
    effTypePts aid start len (.own 1) E1 ==∗
    effAuth (writeConstRange m aid start len E2) ∗
    effTypePts aid start len (.own 1) E2 := by
  induction len generalizing m start with
  | zero =>
    simp only [writeConstRange, effTypePts]
    iintro He _; imodintro; iframe He
  | succ k ih =>
    simp only [writeConstRange, effTypePts]
    unfold effAuth
    iintro He ⟨Hh, Ht⟩
    imod ghost_map_update (H := ByteHeapF) E2 $$ He Hh with ⟨He', Hh'⟩
    rw [ext_partialInsert_eq]
    unfold effAuth at ih
    imod ih $$ He' Ht with ⟨He'', Ht'⟩
    imodintro; iframe He'' Hh' Ht'

theorem ghost_update_eff_whole {m : MemState} {aid : AllocId} {am : AllocMeta}
    {E1 E2 : EffTypeState} {h : ByteHeapF (Option MemByte)}
    (hinfo : m.info.get? aid = some am)
    (hlive : m.life.get? aid = some .live) :
    effAuth (GF := GF) (expandEffective m) -∗
    effTypePts aid 0 am.size (.own 1) E1 ==∗
    effAuth (expandEffective { m with heap := h, effective := m.effective.insert aid E2 }) ∗
    effTypePts aid 0 am.size (.own 1) E2 := by
  rw [expandEffective_setEff m aid am E2 h hinfo hlive]
  exact effTypePts_update_range

private theorem genHeap_alloc_bytes {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {bs : List MemByte}
    (hnone : ∀ i, i < bs.length → h.get? ⟨aid, start + i⟩ = none) :
    genHeapInterp (GF := GF) (H := ByteHeapF) h ==∗
    genHeapInterp (H := ByteHeapF) (writeBytesToHeap h aid start bs) ∗
    rawBytes aid start (.own 1) bs := by
  induction bs generalizing h start with
  | nil =>
    simp only [writeBytesToHeap, rawBytes]
    iintro Hh; imodintro; iframe Hh
  | cons b rest ih =>
    simp only [writeBytesToHeap, rawBytes, bytePts]
    iintro Hh
    have h0 : Std.PartialMap.get? (M := ByteHeapF) h ⟨aid, start⟩ = none := by
      simpa [ext_partialGet?_eq] using hnone 0 (by simp)
    imod genHeap_alloc (σ := h) (l := ⟨aid, start⟩) (v := some b) h0 $$ Hh with ⟨Hh', Hb, _⟩
    rw [ext_partialInsert_eq]
    have hrest : ∀ i, i < rest.length →
        (h.insert ⟨aid, start⟩ (some b)).get? ⟨aid, start + 1 + i⟩ = none := by
      intro i hi
      rw [ext_get?_insert_ne _ _ (by intro heq; injection heq with _ ho; omega)]
      have heq_off : start + 1 + i = start + (i + 1) := by omega
      rw [heq_off]
      exact hnone (i + 1) (by simp; omega)
    imod ih hrest $$ Hh' with ⟨Hh'', Hr⟩
    imodintro; iframe Hh'' Hb Hr

private theorem access_alloc_range {m : ByteHeapF AccessPerm} {aid : AllocId}
    {start len : Nat} {ap : AccessPerm}
    (hnone : ∀ i, i < len → m.get? ⟨aid, start + i⟩ = none) :
    accessAuth (GF := GF) m ==∗
    accessAuth (writeConstRange m aid start len ap) ∗
    accessPts aid start len (.own 1) ap := by
  induction len generalizing m start with
  | zero =>
    simp only [writeConstRange, accessPts]
    iintro Ha; imodintro; iframe Ha
  | succ k ih =>
    simp only [writeConstRange, accessPts]
    unfold accessAuth
    iintro Ha
    have h0 : Std.PartialMap.get? (M := ByteHeapF) m ⟨aid, start⟩ = none := by
      simpa [ext_partialGet?_eq] using hnone 0 (by omega)
    imod ghost_map_insert (H := ByteHeapF) ⟨aid, start⟩ ap h0 $$ Ha with ⟨Ha', Hhead⟩
    rw [ext_partialInsert_eq]
    have hrest : ∀ i, i < k → (m.insert ⟨aid, start⟩ ap).get? ⟨aid, start + 1 + i⟩ = none := by
      intro i hi
      rw [ext_get?_insert_ne _ _ (by intro heq; injection heq with _ ho; omega)]
      have heq_off : start + 1 + i = start + (i + 1) := by omega
      rw [heq_off]
      exact hnone (i + 1) (by omega)
    unfold accessAuth at ih
    imod ih hrest $$ Ha' with ⟨Ha'', Htail⟩
    imodintro; iframe Ha'' Hhead Htail

private theorem eff_alloc_range {m : ByteHeapF EffTypeState} {aid : AllocId}
    {start len : Nat} {E : EffTypeState}
    (hnone : ∀ i, i < len → m.get? ⟨aid, start + i⟩ = none) :
    effAuth (GF := GF) m ==∗
    effAuth (writeConstRange m aid start len E) ∗
    effTypePts aid start len (.own 1) E := by
  induction len generalizing m start with
  | zero =>
    simp only [writeConstRange, effTypePts]
    iintro He; imodintro; iframe He
  | succ k ih =>
    simp only [writeConstRange, effTypePts]
    unfold effAuth
    iintro He
    have h0 : Std.PartialMap.get? (M := ByteHeapF) m ⟨aid, start⟩ = none := by
      simpa [ext_partialGet?_eq] using hnone 0 (by omega)
    imod ghost_map_insert (H := ByteHeapF) ⟨aid, start⟩ E h0 $$ He with ⟨He', Hhead⟩
    rw [ext_partialInsert_eq]
    have hrest : ∀ i, i < k → (m.insert ⟨aid, start⟩ E).get? ⟨aid, start + 1 + i⟩ = none := by
      intro i hi
      rw [ext_get?_insert_ne _ _ (by intro heq; injection heq with _ ho; omega)]
      have heq_off : start + 1 + i = start + (i + 1) := by omega
      rw [heq_off]
      exact hnone (i + 1) (by omega)
    unfold effAuth at ih
    imod ih hrest $$ He' with ⟨He'', Htail⟩
    imodintro; iframe He'' Hhead Htail

/-- Allocate all 5 ghost resources for a fresh allocation (`allocDeclared`, `createStack`, `mallocHeap`). -/
theorem ghost_alloc_fresh {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    {aid : AllocId} {am : AllocMeta} {E : EffTypeState} {initBs : List MemByte}
    {nextStack' nextHeap' : Nat}
    (hfresh : σ.mem.info.get? aid = none)
    (hlen : initBs.length = am.size)
    (hwf' : MemWF (C11GS.prog (hlc := hlc) (GF := GF)).tagEnv
      { heap := writeBytesToHeap σ.mem.heap aid 0 initBs
        info := σ.mem.info.insert aid am
        life := σ.mem.life.insert aid .live
        effective := σ.mem.effective.insert aid E
        nextStack := nextStack', nextHeap := nextHeap' }) :
    stateInterp (GF := GF) σ ns obs nt ==∗
    stateInterp (GF := GF)
      { σ with mem := {
          heap := writeBytesToHeap σ.mem.heap aid 0 initBs
          info := σ.mem.info.insert aid am
          life := σ.mem.life.insert aid .live
          effective := σ.mem.effective.insert aid E
          nextStack := nextStack', nextHeap := nextHeap' } } ns obs nt ∗
    lifePts aid (.own 1) .live ∗
    Slice aid 0 1 am E initBs := by
  simp only [stateInterp]
  unfold infoAuth lifeAuth lifePts
  iintro ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hprog, hcfg⟩⟩
  have hlifeNone : Std.PartialMap.get? (M := AllocMapF) σ.mem.life aid = none := by
    rw [ext_partialGet?_eq]
    have hiff := hwf.info_life_iff aid
    rw [hfresh] at hiff
    cases hl : σ.mem.life.get? aid with
    | none => rfl
    | some v => rw [hl] at hiff; simp at hiff
  have hinfoNone : Std.PartialMap.get? (M := AllocMapF) σ.mem.info aid = none := by
    simpa [ext_partialGet?_eq] using hfresh
  have hheapNone : ∀ i, i < initBs.length → σ.mem.heap.get? ⟨aid, 0 + i⟩ = none := by
    intro i _
    cases hget : σ.mem.heap.get? ⟨aid, 0 + i⟩ with
    | none => rfl
    | some v =>
      obtain ⟨am0, ham0, _⟩ := hwf.no_oob_bytes ⟨aid, 0 + i⟩ v hget
      rw [hfresh] at ham0; cases ham0
  have haccNone : ∀ i, i < am.size → (expandAccess σ.mem).get? ⟨aid, 0 + i⟩ = none := by
    intro i _; rw [get?_expandAccess]; dsimp only; rw [hfresh]
  have heffNone : ∀ i, i < am.size → (expandEffective σ.mem).get? ⟨aid, 0 + i⟩ = none := by
    intro i _; rw [get?_expandEffective]; dsimp only; rw [hfresh]
  imod genHeap_alloc_bytes hheapNone $$ Hh with ⟨Hh', Hbs⟩
  imod ghost_map_insert_persist (H := AllocMapF) aid am hinfoNone $$ Hi with ⟨Hi', #Hinfo⟩
  rw [ext_partialInsert_eq]
  imod ghost_map_insert (H := AllocMapF) aid .live hlifeNone $$ Hl with ⟨Hl', Hlife⟩
  rw [ext_partialInsert_eq]
  imod access_alloc_range (ap := accessPermOf am) haccNone $$ Ha with ⟨Ha', Hacc⟩
  imod eff_alloc_range (E := E) heffNone $$ He with ⟨He', Heff⟩
  imodintro
  rw [expandAccess_alloc σ.mem aid am E _ nextStack' nextHeap' hfresh,
      expandEffective_alloc σ.mem aid am E _ nextStack' nextHeap' hfresh]
  isplitl [Hh' Hi' Hl' Ha' He']
  · iframe Hh' Hi' Hl' Ha' He'
    ipureintro
    exact ⟨hwf', hprog, hcfg⟩
  · iframe Hlife
    unfold Slice allocInfo
    rw [hlen]
    iframe Hinfo Hbs Hacc Heff

private theorem genHeap_tombstone_bytes {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {bs : List MemByte} :
    genHeapInterp (GF := GF) (H := ByteHeapF) h -∗
    rawBytes aid start (.own 1) bs ==∗
    genHeapInterp (H := ByteHeapF) (tombstoneBytesInHeap h aid start bs.length) ∗
    tombBytes aid start bs.length := by
  induction bs generalizing h start with
  | nil =>
    simp only [List.length_nil, tombstoneBytesInHeap, rawBytes, tombBytes]
    iintro Hh _; imodintro; iframe Hh
  | cons b rest ih =>
    simp only [List.length_cons, tombstoneBytesInHeap, rawBytes, bytePts, tombBytes]
    iintro Hh ⟨Hb, Hr⟩
    imod genHeap_update (v₂ := none) $$ [Hh Hb] with ⟨Hh', Htomb⟩
    · iframe Hh Hb
    rw [ext_partialInsert_eq]
    imod ih $$ Hh' Hr with ⟨Hh'', Hrest⟩
    imodintro; iframe Hh'' Htomb Hrest

private theorem access_delete_range {m : ByteHeapF AccessPerm} {aid : AllocId}
    {start len : Nat} {ap : AccessPerm} :
    accessAuth (GF := GF) m -∗
    accessPts aid start len (.own 1) ap ==∗
    accessAuth (eraseRange m aid start len) := by
  induction len generalizing m start with
  | zero =>
    simp only [eraseRange, accessPts]
    iintro Ha _; imodintro; iexact Ha
  | succ k ih =>
    simp only [eraseRange, accessPts]
    unfold accessAuth
    iintro Ha ⟨Hhead, Htail⟩
    imod ghost_map_delete (H := ByteHeapF) ⟨aid, start⟩ ap $$ Ha Hhead with Ha'
    rw [ext_partialDelete_eq]
    unfold accessAuth at ih
    iapply ih $$ Ha' Htail

private theorem eff_delete_range {m : ByteHeapF EffTypeState} {aid : AllocId}
    {start len : Nat} {E : EffTypeState} :
    effAuth (GF := GF) m -∗
    effTypePts aid start len (.own 1) E ==∗
    effAuth (eraseRange m aid start len) := by
  induction len generalizing m start with
  | zero =>
    simp only [eraseRange, effTypePts]
    iintro He _; imodintro; iexact He
  | succ k ih =>
    simp only [eraseRange, effTypePts]
    unfold effAuth
    iintro He ⟨Hhead, Htail⟩
    imod ghost_map_delete (H := ByteHeapF) ⟨aid, start⟩ E $$ He Hhead with He'
    rw [ext_partialDelete_eq]
    unfold effAuth at ih
    iapply ih $$ He' Htail

/-- Deallocate / kill a live allocation: flips `γlife` to `.dead`, tombstones all
    `am.size` bytes, and deletes `γaccess` and `γeff` projections. -/
theorem ghost_die_free {σ : State} {ns : Nat} {obs : List Unit} {nt : Nat}
    {aid : AllocId} {am : AllocMeta} {E : EffTypeState}
    (hwf' : MemWF (C11GS.prog (hlc := hlc) (GF := GF)).tagEnv
      { σ.mem with
        heap := tombstoneBytesInHeap σ.mem.heap aid 0 am.size
        life := σ.mem.life.insert aid .dead
        effective := σ.mem.effective.erase aid }) :
    stateInterp (GF := GF) σ ns obs nt -∗
    lifePts aid (.own 1) .live -∗
    FullBlock aid am E ==∗
    stateInterp (GF := GF)
      { σ with mem := {
          σ.mem with
          heap := tombstoneBytesInHeap σ.mem.heap aid 0 am.size
          life := σ.mem.life.insert aid .dead
          effective := σ.mem.effective.erase aid } } ns obs nt ∗
    allocInfo aid am ∗
    lifePts aid (.own 1) .dead ∗
    tombBytes aid 0 am.size := by
  simp only [stateInterp]
  unfold FullBlock Slice infoAuth lifeAuth lifePts allocInfo
  iintro ⟨Hh, Hi, Hl, Ha, He, %⟨_, hprog, hcfg⟩⟩ Hlife ⟨%bs, %hlen, #Hinfo, Hbs, Hacc, Heff⟩
  icases ghost_map_lookup (H := AllocMapF) $$ Hi Hinfo with %hi
  have hi' : σ.mem.info.get? aid = some am := by simpa [ext_partialGet?_eq] using hi
  imod genHeap_tombstone_bytes $$ Hh Hbs with ⟨Hh', Htomb⟩
  rw [hlen]
  imod ghost_map_update (H := AllocMapF) .dead $$ Hl Hlife with ⟨Hl', Hdead⟩
  rw [ext_partialInsert_eq]
  imod access_delete_range $$ Ha Hacc with Ha'
  imod eff_delete_range $$ He Heff with He'
  imodintro
  rw [expandAccess_die σ.mem aid am _ hi',
      expandEffective_die σ.mem aid am _ hi']
  isplitl [Hh' Hi Hl' Ha' He']
  · iframe Hh' Hi Hl' Ha' He'
    ipureintro
    exact ⟨hwf', hprog, hcfg⟩
  · iframe Hinfo Hdead Htomb

end Connectives

end C11.IrisLogic
