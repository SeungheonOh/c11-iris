module

public import C11.Iris.State
public import C11.Iris.Rules
public import Iris.BI.Lib.Fractional
public import Iris.ProofMode

@[expose] public section

/-!
# Human-Friendly Resource Layer for C11 + Iris

Provides:
- `Place` — pure descriptor bundling `(ptr, am, eff)` without carrying ownership.
- `StoreOK` — pure capability proving a place supports stable typed writes
  (non-const access path + effective-type write preservation).
- `Writable x τ v` — full, stable writable typed ownership (`StoreOK ∗ WritablePointsTo`).
- Indexed `Fractional`, `AsFractional`, and targeted `Frame` instances for `PointsTo`,
  allowing `iframe` to recombine fractional shares for repeated reads (e.g. `x + x`).
- Generic conversions: `slice_to_wpt`, `slice_to_writable`, `pt_to_fullBlock`,
  `writable_to_fullBlock`, `writable_to_pt`, `writable_to_wpt`, `pointsTo_int_inRange`,
  `writable_int_inRange`, `encodeObj_int_ok`, `represents_int_ok`, `encodeObj_ptr_ok`,
  `represents_ptr_ok`, `storeOK_declared`, `declared_notConst`, `declared_storeEff`.
- Compositional heap ownership: `HeapObj`, `Freeable`, `wp_malloc_obj`, `wp_free_obj`.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic Iris.ProofMode
open C11 (CType IntType Qualifiers TagEnv AllocId AllocMeta EffTypeState
  PtrVal ObjVal LoadedVal Val MemByte State Footprint
  resolveDomain resolvePath accessPathOf pathIsConst checkEffectiveWrite
  isCharacterType effCompatible sizeof alignof
  encodeObj encodeInt encodePtr inRange Represents RepresentsAux
  typeDepth typeDepthAux initialDeclaredPtr initialHeapPtr)

/-- Pure descriptor bundling a pointer with its ownership indices `(am, eff)`.
    Carries no ownership itself, allowing specs to preserve indices cleanly. -/
structure Place where
  ptr : PtrVal
  am  : AllocMeta
  eff : EffTypeState
  deriving Repr

/-- Pure capability establishing that `x` supports stable typed writes at type `τ`
    (non-const access path and effective-type preservation under `checkEffectiveWrite`). -/
structure StoreOK (te : TagEnv) (strict : Bool) (x : Place) (τ : CType) : Prop where
  path :
    ∀ a d i, x.ptr = .obj a d i →
      pathIsConst te x.am.origin (accessPathOf d i) = false
  stable :
    ∀ (σ : State) a d i off,
      x.ptr = .obj a d i →
      (∃ di, resolveDomain te d = some di ∧ off = di.base + i * di.stride) →
      σ.mem.effective.get? a = some x.eff →
      checkEffectiveWrite te strict σ.mem a x.am (accessPathOf d i) off τ = .ok x.eff

/-- Encoding of an in-range integer. -/
theorem encodeObj_int_ok (te : TagEnv) (τi : IntType) (n : Int) (h : inRange τi n = true) :
    encodeObj te (.int τi) (.specified (.int τi n)) = some (encodeInt τi n) :=
  C11.encodeObj_int te τi n h

/-- Representability of an in-range encoded integer. -/
theorem represents_int_ok (te : TagEnv) (τi : IntType) (n : Int) (hin : inRange τi n = true) :
    Represents te (.int τi) (encodeInt τi n) (.specified (.int τi n)) := by
  simp [Represents, typeDepth, typeDepthAux, RepresentsAux,
    C11.encodeInt_length, sizeof, C11.sizeofInt, hin]

/-- Exact byte equality for a represented integer. -/
theorem rep_int_bytes {te : TagEnv} {τi : IntType} {bs : List MemByte} {n : Int}
    (h : Represents te (.int τi) bs (.specified (.int τi n))) : bs = encodeInt τi n := by
  simp only [Represents, typeDepth, typeDepthAux, RepresentsAux] at h
  exact h.2.2.2

/-- Exact byte representation for a represented pointer (`.null` may be encoded as 8 zero bytes). -/
theorem rep_ptr_bytes {te : TagEnv} {qual : Qualifiers} {pt : CType} {bs : List MemByte} {tgt : PtrVal}
    (h : Represents te (.ptr qual pt) bs (.specified (.ptr tgt))) :
    bs = encodePtr tgt ∨ (tgt = .null ∧ bs = List.replicate 8 (.byte 0)) := by
  simp only [Represents, typeDepth, typeDepthAux, RepresentsAux] at h
  exact h.2

/-- Exact byte equality for a represented non-null pointer. -/
theorem rep_ptr_bytes_ne_null {te : TagEnv} {qual : Qualifiers} {pt : CType} {bs : List MemByte} {tgt : PtrVal}
    (h : Represents te (.ptr qual pt) bs (.specified (.ptr tgt))) (hne : tgt ≠ .null) :
    bs = encodePtr tgt := by
  rcases rep_ptr_bytes h with heq | ⟨ht, _⟩
  · exact heq
  · exact False.elim (hne ht)

/-- Extract `inRange τi n = true` from a `Represents` proof for an integer. -/
theorem represents_int_inRange {te : TagEnv} {τi : IntType} {bs : List MemByte} {n : Int}
    (h : Represents te (.int τi) bs (.specified (.int τi n))) : inRange τi n = true := by
  simp only [Represents, typeDepth, typeDepthAux, RepresentsAux] at h
  exact h.2.2.1

/-- Encoding of a pointer value. -/
theorem encodeObj_ptr_ok (te : TagEnv) (qual : Qualifiers) (pt : CType) (tgt : PtrVal) :
    encodeObj te (.ptr qual pt) (.specified (.ptr tgt)) = some (encodePtr tgt) :=
  C11.encodeObj_ptr te qual pt tgt

/-- Representability of an encoded pointer. -/
theorem represents_ptr_ok (te : TagEnv) (qual : Qualifiers) (pt : CType) (tgt : PtrVal)
    (hsz : sizeof te (.ptr qual pt) = 8) :
    Represents te (.ptr qual pt) (encodePtr tgt) (.specified (.ptr tgt)) := by
  have htd : typeDepth te (.ptr qual pt) = 1 := by
    simp [typeDepth, typeDepthAux]
  unfold Represents
  rw [htd]
  exact ⟨by rw [C11.encodePtr_length, hsz], .inl rfl⟩

/-- Non-constness of a declared root object with `am.origin = .declared τ`. -/
theorem declared_notConst {te : TagEnv} {aid : AllocId} {τ : CType} {am : AllocMeta}
    (horig : am.origin = .declared τ) :
    ∀ a' dom idx, initialDeclaredPtr aid τ = .obj a' dom idx →
      pathIsConst te am.origin (accessPathOf dom idx) = false := by
  intro a' dom idx hp
  simp only [initialDeclaredPtr, PtrVal.obj.injEq] at hp
  rcases hp with ⟨_, rfl, rfl⟩
  simp [horig, accessPathOf, pathIsConst, pathIsConst.go]

/-- Effective-type write check for a declared root object with `Eeff = .declared τ`. -/
theorem declared_storeEff {te : TagEnv} {strict : Bool} {aid : AllocId} {τ : CType} {am : AllocMeta} :
    ∀ (σ₁ : State) a' dom idx off,
      initialDeclaredPtr aid τ = .obj a' dom idx →
      (∃ di, resolveDomain te dom = some di ∧ off = di.base + idx * di.stride) →
      σ₁.mem.effective.get? a' = some (.declared τ) →
      checkEffectiveWrite te strict σ₁.mem a' am (accessPathOf dom idx) off τ = .ok (.declared τ) := by
  intro σ₁ a' dom idx off hp hdom heff
  simp only [initialDeclaredPtr, PtrVal.obj.injEq] at hp
  rcases hp with ⟨_, rfl, rfl⟩
  obtain ⟨di, hdi, rfl⟩ := hdom
  simp only [resolveDomain, resolvePath, resolvePath.go] at hdi
  by_cases hpos : sizeof te τ > 0
  · rw [ite_eq_left hpos] at hdi
    have hdi' : ({ base := 0, elem := τ, stride := sizeof te τ, count := 1 } : C11.DomainInfo) = di :=
      Option.some.inj hdi
    subst hdi'
    unfold checkEffectiveWrite
    rw [heff]
    by_cases hch : isCharacterType τ = true <;>
      simp [hch, accessPathOf, C11.resolveEffSubobj, resolvePath, resolvePath.go, effCompatible]
  · rw [ite_eq_right hpos] at hdi
    cases hdi

/-- Construct `StoreOK` for a declared root object. -/
theorem storeOK_declared {te : TagEnv} {strict : Bool} {aid : AllocId} {τ : CType} {am : AllocMeta}
    (horig : am.origin = .declared τ) :
    StoreOK te strict ⟨initialDeclaredPtr aid τ, am, .declared τ⟩ τ :=
  ⟨declared_notConst horig, declared_storeEff⟩

/-- Construct `validTypedAccess` for a declared root object. -/
theorem validTypedAccess_declared {te : TagEnv} {aid : AllocId} {τ : CType} {am : AllocMeta}
    (hsz_pos : sizeof te τ > 0)
    (hsz_le : sizeof te τ ≤ am.size) :
    validTypedAccess te am (.declared τ) (initialDeclaredPtr aid τ) τ aid 0 := by
  refine ⟨rfl, ⟨0, τ, sizeof te τ, 1⟩, ?_, Nat.zero_lt_one, hsz_pos, by simp, by simpa using hsz_le,
    by simp, .inr ⟨0, τ, ?_, rfl, rfl, ?_⟩⟩
  · simp [resolveDomain, resolvePath, resolvePath.go, hsz_pos]
  · simp [accessPathOf, resolvePath, resolvePath.go]
  · simp [effCompatible]

section Resources

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Full, stable writable typed ownership at place `x` and type `τ`.
    Carries `StoreOK` so ordinary compatible stores need no extra side-condition plumbing. -/
def Writable (x : Place) (τ : CType) (v : LoadedVal) : IProp GF := iprop(
  ⌜StoreOK G.prog.tagEnv G.cfg.strictAliasing x τ⌝ ∗
  WritablePointsTo x.am x.eff x.ptr τ 1 v)

-- =========================================================================
-- Indexed Fractional Instances for `PointsTo`
-- =========================================================================

instance pointsTo_fractional (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (v : LoadedVal) :
    Fractional (fun q => PointsTo (GF := GF) am Eeff p τ q v) where
  fractional := PointsTo_split_merge am Eeff p τ v

instance pointsTo_asFractional (am : AllocMeta) (Eeff : EffTypeState)
    (p : PtrVal) (τ : CType) (q : Qp) (v : LoadedVal) :
    AsFractional (PointsTo (GF := GF) am Eeff p τ q v) .in
      (fun q' => PointsTo (GF := GF) am Eeff p τ q' v) .in q where
  as_fractional := .rfl
  as_fractional_fractional := inferInstance

/-- Targeted fractional framing instance for `PointsTo`, allowing `iframe` to
    recombine two shares (e.g. `q.half + q.half = q`) cleanly. -/
instance (priority := high) pointsTo_frame_fractional (b : Bool)
    (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (τ : CType)
    (v : LoadedVal) (q₁ q₂ r : Qp) [FrameFractionalQp q₁ q₂ r] :
    Iris.ProofMode.Frame b
      (PointsTo (GF := GF) am Eeff p τ q₁ v)
      (PointsTo (GF := GF) am Eeff p τ q₂ v)
      (PointsTo (GF := GF) am Eeff p τ r v) :=
  frame_fractional (fun q => PointsTo (GF := GF) am Eeff p τ q v) q₁ q₂ r

-- =========================================================================
-- Generic Ownership Conversions (`Slice` ↔ `PointsTo` ↔ `Writable` ↔ `FullBlock`)
-- =========================================================================

theorem writable_to_wpt {x : Place} {τ : CType} {v : LoadedVal} :
    Writable (GF := GF) x τ v ⊢ WritablePointsTo x.am x.eff x.ptr τ 1 v := by
  unfold Writable; iintro ⟨_, Hw⟩; iexact Hw

theorem writable_to_pt {x : Place} {τ : CType} {v : LoadedVal} :
    Writable (GF := GF) x τ v ⊢ PointsTo x.am x.eff x.ptr τ 1 v := by
  unfold Writable WritablePointsTo; iintro ⟨_, _, Hp⟩; iexact Hp

theorem wpt_to_pt {am : AllocMeta} {Eeff : EffTypeState} {p : PtrVal} {τ : CType}
    {q : Qp} {v : LoadedVal} :
    WritablePointsTo (GF := GF) am Eeff p τ q v ⊢ PointsTo am Eeff p τ q v := by
  unfold WritablePointsTo; iintro ⟨_, Hp⟩; iexact Hp

/-- Half-share bi-entailment for `Slice`. -/
theorem slice_split_half (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte) :
    Slice (GF := GF) aid off q am Eeff bs ⊣⊢
      Slice aid off (Qp.half q) am Eeff bs ∗ Slice aid off (Qp.half q) am Eeff bs := by
  have h := Slice_split_merge (GF := GF) aid off am Eeff bs (Qp.half q) (Qp.half q)
  rwa [Qp.half_add_half q] at h

/-- Half-share bi-entailment for `PointsTo`. -/
theorem pt_split_half (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) :
    PointsTo (GF := GF) am Eeff p τ q v ⊣⊢
      PointsTo am Eeff p τ (Qp.half q) v ∗ PointsTo am Eeff p τ (Qp.half q) v := by
  have h := PointsTo_split_merge (GF := GF) am Eeff p τ v (Qp.half q) (Qp.half q)
  rwa [Qp.half_add_half q] at h

/-- Half-share bi-entailment for `WritablePointsTo` (keeps writability on the left half). -/
theorem wpt_split_half (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) :
    WritablePointsTo (GF := GF) am Eeff p τ q v ⊣⊢
      WritablePointsTo am Eeff p τ (Qp.half q) v ∗ PointsTo am Eeff p τ (Qp.half q) v := by
  unfold WritablePointsTo
  have h := pt_split_half (GF := GF) am Eeff p τ q v
  constructor
  · iintro ⟨%hro, Hp⟩
    icases h.mp $$ Hp with ⟨Hp1, Hp2⟩
    isplitl [Hp1]
    · isplitr; · ipureintro; exact hro
      iexact Hp1
    · iexact Hp2
  · iintro ⟨⟨%hro, Hp1⟩, Hp2⟩
    isplitr; · ipureintro; exact hro
    iapply h.mpr; iframe Hp1 Hp2

/-- Fractional remainder of a `Writable` cell (retains `StoreOK` and `am.readOnly = false`
    while loaning out read-only `PointsTo` shares during compositional evaluation). -/
def WritableFrac (x : Place) (τ : CType) (q : Qp) (v : LoadedVal) : IProp GF := iprop(
  ⌜StoreOK G.prog.tagEnv G.cfg.strictAliasing x τ⌝ ∗
  WritablePointsTo x.am x.eff x.ptr τ q v)

theorem writable_eq_writableFrac (x : Place) (τ : CType) (v : LoadedVal) :
    Writable (GF := GF) x τ v ⊣⊢ WritableFrac x τ 1 v := .rfl

/-- Half-share bi-entailment for `WritableFrac`. -/
theorem writableFrac_split_half (x : Place) (τ : CType) (q : Qp) (v : LoadedVal) :
    WritableFrac (GF := GF) x τ q v ⊣⊢
      WritableFrac x τ (Qp.half q) v ∗ PointsTo x.am x.eff x.ptr τ (Qp.half q) v := by
  unfold WritableFrac
  have h := wpt_split_half (GF := GF) x.am x.eff x.ptr τ q v
  constructor
  · iintro ⟨%hok, Hw⟩
    icases h.mp $$ Hw with ⟨Hw1, Hp2⟩
    isplitl [Hw1]
    · isplitr; · ipureintro; exact hok
      iexact Hw1
    · iexact Hp2
  · iintro ⟨⟨%hok, Hw1⟩, Hp2⟩
    isplitr; · ipureintro; exact hok
    iapply h.mpr; iframe Hw1 Hp2

/-- Half-share bi-entailment for `Writable`. -/
theorem writable_split_half (x : Place) (τ : CType) (v : LoadedVal) :
    Writable (GF := GF) x τ v ⊣⊢
      WritableFrac x τ (Qp.half 1) v ∗ PointsTo x.am x.eff x.ptr τ (Qp.half 1) v :=
  writableFrac_split_half x τ 1 v

/-- Temporarily split a `Writable` cell into two half-share `PointsTo` facts for
    shared reads, returning a wand that restores `Writable`. -/
theorem writable_share_half {x : Place} {τ : CType} {v : LoadedVal} :
    Writable (GF := GF) x τ v ⊢
      PointsTo x.am x.eff x.ptr τ (Qp.half 1) v ∗
      PointsTo x.am x.eff x.ptr τ (Qp.half 1) v ∗
      (PointsTo x.am x.eff x.ptr τ (Qp.half 1) v -∗
       PointsTo x.am x.eff x.ptr τ (Qp.half 1) v -∗
       Writable x τ v) := by
  unfold Writable WritablePointsTo
  iintro ⟨%hok, %hro, Hp⟩
  have hs := (PointsTo_split_merge x.am x.eff x.ptr τ v (Qp.half 1) (Qp.half 1)).mp
  rw [Qp.half_add_half] at hs
  icases hs $$ Hp with ⟨H1, H2⟩
  isplitl [H1]; · iexact H1
  isplitl [H2]; · iexact H2
  iintro H1' H2'
  isplitr; · ipureintro; exact hok
  isplitr; · ipureintro; exact hro
  have hm := (PointsTo_split_merge x.am x.eff x.ptr τ v (Qp.half 1) (Qp.half 1)).mpr
  rw [Qp.half_add_half] at hm
  iapply hm; iframe H1' H2'

/-- Generic `Slice → PointsTo` conversion. -/
theorem slice_to_pt {x : Place} {a : AllocId} {off : Nat}
    {τ : CType} {v : LoadedVal} {q : Qp} {bs : List MemByte}
    (hvta : validTypedAccess G.prog.tagEnv x.am x.eff x.ptr τ a off)
    (hrep : Represents G.prog.tagEnv τ bs v) :
    Slice (GF := GF) a off q x.am x.eff bs ⊢ PointsTo x.am x.eff x.ptr τ q v := by
  unfold PointsTo
  iintro H
  iexists a, off, bs
  iframe H
  ipureintro
  refine ⟨hvta, ?_, hrep⟩
  unfold Represents RepresentsAux at hrep
  exact hrep.1

/-- Generic `Slice → WritablePointsTo` conversion. -/
theorem slice_to_wpt {x : Place} {a : AllocId} {off : Nat}
    {τ : CType} {v : LoadedVal} {q : Qp} {bs : List MemByte}
    (hvta : validTypedAccess G.prog.tagEnv x.am x.eff x.ptr τ a off)
    (hrep : Represents G.prog.tagEnv τ bs v)
    (hro : x.am.readOnly = false) :
    Slice (GF := GF) a off q x.am x.eff bs ⊢ WritablePointsTo x.am x.eff x.ptr τ q v := by
  unfold WritablePointsTo
  iintro H
  isplitr; · ipureintro; exact hro
  iapply slice_to_pt hvta hrep $$ H

/-- Generic `Slice → Writable` conversion. -/
theorem slice_to_writable {x : Place} {a : AllocId} {off : Nat}
    {τ : CType} {v : LoadedVal} {bs : List MemByte}
    (hvta : validTypedAccess G.prog.tagEnv x.am x.eff x.ptr τ a off)
    (hrep : Represents G.prog.tagEnv τ bs v)
    (hro : x.am.readOnly = false)
    (hok : StoreOK G.prog.tagEnv G.cfg.strictAliasing x τ) :
    Slice (GF := GF) a off 1 x.am x.eff bs ⊢ Writable x τ v := by
  unfold Writable
  iintro H
  isplitr; · ipureintro; exact hok
  iapply slice_to_wpt hvta hrep hro $$ H

/-- Generic `PointsTo → FullBlock` conversion for a full allocation at offset 0. -/
theorem pt_to_fullBlock {am : AllocMeta} {Eeff : EffTypeState} {p : PtrVal}
    {τ : CType} {v : LoadedVal} {aid : AllocId}
    (hvta0 : validTypedAccess G.prog.tagEnv am Eeff p τ aid 0)
    (hsz : sizeof G.prog.tagEnv τ = am.size) :
    PointsTo (GF := GF) am Eeff p τ 1 v ⊢ FullBlock aid am Eeff := by
  unfold PointsTo FullBlock
  iintro ⟨%aid', %off, %bs, %⟨hvta, hlen, _⟩, Hs⟩
  obtain ⟨ha, hoff, _⟩ := validTypedAccess_unique_loc hvta hvta0
  subst ha hoff
  iexists bs
  isplitr; · ipureintro; rw [hlen, hsz]
  iexact Hs

/-- Generic `WritablePointsTo → FullBlock` conversion. -/
theorem wpt_to_fullBlock {am : AllocMeta} {Eeff : EffTypeState} {p : PtrVal}
    {τ : CType} {v : LoadedVal} {aid : AllocId}
    (hvta0 : validTypedAccess G.prog.tagEnv am Eeff p τ aid 0)
    (hsz : sizeof G.prog.tagEnv τ = am.size) :
    WritablePointsTo (GF := GF) am Eeff p τ 1 v ⊢ FullBlock aid am Eeff := by
  unfold WritablePointsTo
  iintro ⟨_, Hp⟩
  iapply pt_to_fullBlock hvta0 hsz $$ Hp

/-- Generic `Writable → FullBlock` conversion. -/
theorem writable_to_fullBlock {x : Place} {τ : CType} {v : LoadedVal} {aid : AllocId}
    (hvta0 : validTypedAccess G.prog.tagEnv x.am x.eff x.ptr τ aid 0)
    (hsz : sizeof G.prog.tagEnv τ = x.am.size) :
    Writable (GF := GF) x τ v ⊢ FullBlock aid x.am x.eff := by
  unfold Writable
  iintro ⟨_, Hw⟩
  iapply wpt_to_fullBlock hvta0 hsz $$ Hw

/-- Extract `inRange τi n = true` purely from integer `PointsTo` ownership. -/
theorem pointsTo_int_inRange {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {τi : IntType} {q : Qp} {n : Int} :
    PointsTo (GF := GF) am Eeff p (.int τi) q (.specified (.int τi n)) ⊢
      ⌜inRange τi n = true⌝ ∗ PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) := by
  unfold PointsTo
  iintro ⟨%aid, %off, %bs, %⟨hvta, hlen, hrep⟩, Hs⟩
  isplitr
  · ipureintro; exact represents_int_inRange hrep
  · iexists aid, off, bs; iframe Hs; ipureintro; exact ⟨hvta, hlen, hrep⟩

/-- Extract `inRange τi n = true` purely from integer `Writable` ownership. -/
theorem writable_int_inRange {x : Place} {τi : IntType} {n : Int} :
    Writable (GF := GF) x (.int τi) (.specified (.int τi n)) ⊢
      ⌜inRange τi n = true⌝ ∗ Writable x (.int τi) (.specified (.int τi n)) := by
  unfold Writable WritablePointsTo
  iintro ⟨%hok, %hro, Hp⟩
  icases pointsTo_int_inRange $$ Hp with ⟨%hin, Hp'⟩
  isplitr; · ipureintro; exact hin
  isplitr; · ipureintro; exact hok
  isplitr; · ipureintro; exact hro
  iexact Hp'

/-- Compatible store rule specialized to bundled `Writable`. -/
theorem wp_store_writable (a : Activation) (x : Place) (τ : CType)
    (oldV newV : LoadedVal) (newBs : List MemByte) (ks : List Frame)
    (henc : encodeObj G.prog.tagEnv τ newV = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep_new : Represents G.prog.tagEnv τ newBs newV) :
    Writable (GF := GF) x τ oldV -∗
    ▷ (Writable x τ newV -∗ WP (finish (.loaded newV) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.expr a (.storeJoin τ .empty)) (.tuple [.ofPtr x.ptr, .loaded newV]) ks) @ s; E {{ Φ }} := by
  unfold Writable
  iintro ⟨%hok, Hw⟩ Hcont
  iapply wp_store_compat a x.am x.eff x.ptr τ oldV newV newBs ks
    hok.path henc hlen_new hrep_new hok.stable $$ Hw
  iintro !> Hw'
  iapply Hcont
  isplitr; · ipureintro; exact hok
  · iexact Hw'

-- =========================================================================
-- Compositional Heap Ownership (`HeapObj`, `Freeable`, `malloc`, `free`)
-- =========================================================================

/-- Higher-order heap object ownership bundling `malloced p τ`, persistent `allocInfo`,
    size/alignment/origin metadata, and a caller-chosen payload `owns a m`. -/
def HeapObj (p : PtrVal) (τ : CType) (owns : AllocId → AllocMeta → IProp GF) : IProp GF := iprop(
  ∃ (a : AllocId) (m : AllocMeta),
    ⌜p = initialHeapPtr a (some τ) m.size ∧
     0 < sizeof G.prog.tagEnv τ ∧
     sizeof G.prog.tagEnv τ ≤ m.size ∧
     max 1 (alignof G.prog.tagEnv τ) ≤ m.align ∧
     m.duration = .allocated ∧
     m.origin = .heap (some τ) ∧
     m.readOnly = false⌝ ∗
    malloced p τ ∗
    allocInfo a m ∗
    owns a m)

/-- A typed heap object whose entire byte block is exclusively owned and ready for `free`. -/
def Freeable (p : PtrVal) (τ : CType) : IProp GF :=
  HeapObj p τ fun a m => iprop(∃ e : EffTypeState, FullBlock a m e)

/-- Nondeterministic `malloc` adapter returning `HeapObj` with an unspecified `.planned τ` slice. -/
theorem wp_malloc_obj (a : Activation) (τ : CType) (sz al : Nat) (ks : List Frame)
    (hsz_pos : sz > 0) (hsz_ty : sizeof G.prog.tagEnv τ > 0)
    (hsz_fit : sizeof G.prog.tagEnv τ ≤ sz)
    (hal_pos : al > 0) (hal_fit : max 1 (alignof G.prog.tagEnv τ) ≤ al) :
    ▷ ((WP (finish (.ofPtr .null) ks) @ s; E {{ Φ }}) ∧
       (∀ (_aid : AllocId) (p : PtrVal) (am : AllocMeta),
         HeapObj (GF := GF) p τ
           (fun a' m' => iprop(⌜m'.size = sz ∧ m'.align = al⌝ ∗
             Slice a' 0 1 m' (.planned τ) (List.replicate sz .unspec))) -∗
         ⌜am.size = sz ∧ am.align = al⌝ -∗
         WP (finish (.ofPtr p) ks) @ s; E {{ Φ }})) ⊢
      WP (ExecExpr.expr a (.malloc (some τ) sz al) ks) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_malloc_nondet a τ sz al ks hsz_pos hal_pos hsz_ty hsz_fit hal_fit
  iintro !>
  isplit
  · iapply and_elim_l $$ Hcont
  · ihave Hok : ∀ (aid : AllocId) (p : PtrVal) (am : AllocMeta),
        HeapObj (GF := GF) p τ
          (fun a' m' => iprop(⌜m'.size = sz ∧ m'.align = al⌝ ∗
            Slice a' 0 1 m' (.planned τ) (List.replicate sz .unspec))) -∗
        ⌜am.size = sz ∧ am.align = al⌝ -∗
        WP (finish (.ofPtr p) ks) @ s; E {{ Φ }} $$ [Hcont]
    · iapply and_elim_r $$ Hcont
    iintro %aid %p %am %⟨hp, hdur, horig, hsz, hal, hro⟩ Hm Hsl
    unfold Slice
    icases Hsl with ⟨#Hinfo, Hbs, Hacc, Heff⟩
    iapply Hok $$ %aid %p %am [Hm Hbs Hacc Heff] %⟨hsz, hal⟩
    unfold HeapObj
    iexists aid, am
    isplitr
    · ipureintro
      refine ⟨hp, hsz_ty, by omega, by omega, hdur, horig, hro⟩
    · dsimp only
      iframe Hm Hinfo Hbs Hacc Heff
      ipureintro; exact ⟨hsz, hal⟩

/-- Free adapter consuming a bundled `Freeable p τ`. -/
theorem wp_free_obj (a : Activation) (p : PtrVal) (τ : CType) (ks : List Frame) :
    Freeable (GF := GF) p τ -∗
    ▷ WP (finish .unit ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.resume (.expr a .free) (.ofPtr p) ks) @ s; E {{ Φ }} := by
  unfold Freeable HeapObj
  iintro ⟨%aid, %am, %⟨hp, hsz_pos, hsz_le, _, _, _, _⟩, Hm, #Hinfo, %Eeff, Hfb⟩ Hcont
  iapply wp_free a p τ aid am Eeff ks (by omega) hsz_pos hp $$ Hm Hfb Hcont

/-- Nondeterministic `malloc` followed immediately by `(τ*)` cast (as emitted by Clang
    for `T *p = malloc(sizeof(T))`), stepping through `convPtr` on both branches. -/
theorem wp_convPtr_malloc_obj (a : Activation) (τ : CType) (sz al : Nat) (ks : List Frame)
    (hsz_pos : sz > 0) (hsz_ty : sizeof G.prog.tagEnv τ > 0)
    (hsz_fit : sizeof G.prog.tagEnv τ ≤ sz)
    (hal_pos : al > 0) (hal_fit : max 1 (alignof G.prog.tagEnv τ) ≤ al)
    (hnotChar : isCharacterType τ = false) :
    ▷ ((WP (finish (.ofPtr .null) ks) @ s; E {{ Φ }}) ∧
       (∀ (_aid : AllocId) (p : PtrVal) (am : AllocMeta),
         HeapObj (GF := GF) p τ
           (fun a' m' => iprop(⌜m'.size = sz ∧ m'.align = al⌝ ∗
             Slice a' 0 1 m' (.planned τ) (List.replicate sz .unspec))) -∗
         ⌜am.size = sz ∧ am.align = al⌝ -∗
         WP (finish (.ofPtr p) ks) @ s; E {{ Φ }})) ⊢
      WP (ExecExpr.expr a (.convPtr τ (.malloc (some τ) sz al)) ks) @ s; E {{ Φ }} := by
  have hres0 : C11.resolvePath G.prog.tagEnv τ [] = some (0, τ) := rfl
  iintro Hcont
  iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
  iintro !>
  iapply wp_malloc_obj a τ sz al (.expr a (.convPtr τ) :: ks)
    hsz_pos hsz_ty hsz_fit hal_pos hal_fit
  iintro !>
  isplit
  · dsimp only [finish]
    iapply wp_step_det_pure (e' := finish (.ofPtr .null) ks) rfl (fun _ _ _ => by
      simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
        C11.convPtr, finish])
    iintro !>
    cases ks with
    | nil =>
      dsimp only [finish] at *
      iapply and_elim_l $$ Hcont
    | cons k ks' =>
      dsimp only [finish] at *
      iapply and_elim_l $$ Hcont
  · ihave Hok : ∀ (_aid : AllocId) (p : PtrVal) (am : AllocMeta),
        HeapObj (GF := GF) p τ
          (fun a' m' => iprop(⌜m'.size = sz ∧ m'.align = al⌝ ∗
            Slice a' 0 1 m' (.planned τ) (List.replicate sz .unspec))) -∗
        ⌜am.size = sz ∧ am.align = al⌝ -∗
        WP (finish (.ofPtr p) ks) @ s; E {{ Φ }} $$ [Hcont]
    · iapply and_elim_r $$ Hcont
    iintro %aid %p %am Hheap %⟨hsz, hal⟩
    unfold HeapObj
    icases Hheap with ⟨%aid', %am', %⟨hp_eq, hsz_ty', hsz_le', hal_le', hdur', horig', hro'⟩, Hm, #Hinfo, %⟨hsz', hal'⟩, Hsl⟩
    dsimp only [finish]
    have hcv : ∀ m, C11.requireLive m aid' = .ok am' →
        C11.convPtr G.prog.tagEnv m τ p = .ok p := by
      intro m hreq
      rw [hp_eq]
      simp [C11.convPtr, C11.initialHeapPtr, hreq, C11.resolveDomain, hres0,
        hsz_ty, hnotChar]
      rfl
    iapply wp_step_det_slice (e' := finish (.ofPtr p) ks) (by simp [List.length_replicate]; exact hsz_pos) rfl
      (fun σ hp _ hreq => by
        simp [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr,
          hp, hcv σ.mem hreq, finish])
      $$ Hsl
    iintro !> Hsl
    cases ks with
    | nil =>
      dsimp only [finish] at *
      iapply Hok $$ %aid %p %am [Hm Hsl] %⟨hsz, hal⟩
      iexists aid', am'
      isplitr
      · ipureintro; exact ⟨hp_eq, hsz_ty', hsz_le', hal_le', hdur', horig', hro'⟩
      · iframe Hm Hinfo
        isplitr
        · ipureintro; exact ⟨hsz', hal'⟩
        · iexact Hsl
    | cons k ks' =>
      dsimp only [finish] at *
      iapply Hok $$ %aid %p %am [Hm Hsl] %⟨hsz, hal⟩
      iexists aid', am'
      isplitr
      · ipureintro; exact ⟨hp_eq, hsz_ty', hsz_le', hal_le', hdur', horig', hro'⟩
      · iframe Hm Hinfo
        isplitr
        · ipureintro; exact ⟨hsz', hal'⟩
        · iexact Hsl

/-- Lift a deterministic `.empty`-effect step that depends on a live allocation into
    monitored `WPΔ` using any fractional `PointsTo` for that allocation. -/
theorem wpΔ_step_det_pt {δ : Bound} {e e' : ExecExpr} {am : AllocMeta} {Eeff : EffTypeState}
    {p : PtrVal} {aid : AllocId} {dom : C11.SubobjDomain} {idx : Nat}
    {τ : CType} {q : Qp} {lv : LoadedVal}
    (hp : p = .obj aid dom idx)
    (hnone : execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → requireLive σ.mem aid = .ok am →
      stepsTagged e σ = [(.empty, e', σ)]) :
    PointsTo (GF := GF) am Eeff p τ q lv -∗
    ▷ (PointsTo am Eeff p τ q lv -∗ WPΔ (GF := GF) δ E e' Φ) -∗
    WPΔ (GF := GF) δ E e Φ := by
  unfold PointsTo
  iintro ⟨%aid', %off, %bs, %⟨hvta, hlen, hrep⟩, Hs⟩ Hcont
  subst hp
  have ha_eq : aid' = aid := hvta.1.symm
  subst aid'
  have hne : bs.length > 0 := by
    obtain ⟨_, _, _, _, hsz, _⟩ := hvta
    omega
  iapply wpΔ_step_det_slice hne hnone hnf hstep $$ Hs
  iintro !> Hs'
  iapply Hcont
  iexists aid, off, bs
  isplitr; · ipureintro; exact ⟨hvta, hlen, hrep⟩
  iexact Hs'

/-- Whole-object `.planned` / `.untyped` → `.established` store adapter for `Slice`. -/
theorem tac_c11_store_establish_slice_int {Δ Δ' Δ'' : IProp GF}
    (a : Activation) (aid : AllocId) (am : AllocMeta) (Eold : EffTypeState)
    (p : PtrVal) (τi : IntType) (oldBs : List MemByte) (n : Int) (ks : List Frame)
    (hro : am.readOnly = false)
    (holdLen : oldBs.length = am.size)
    (hsz_eq : sizeof G.prog.tagEnv (.int τi) = am.size)
    (hsz_pos : am.size > 0)
    (halign : max 1 (alignof G.prog.tagEnv (.int τi)) ≤ am.align)
    (hnotChar : isCharacterType (.int τi) = false)
    (hp_eq : p = .obj aid (.single (.int τi) []) 0 ∨ p = .obj aid (.raw am.size) 0)
    (hEold : Eold = .planned (.int τi) ∨ Eold = .untyped)
    (hin : inRange τi n = true)
    (hsplit : Δ ⊣⊢ Δ' ∗ Slice (GF := GF) aid 0 1 am Eold oldBs)
    (hlater : Δ' ⊢ ▷ Δ'')
    (hcont : Δ'' ∗ Slice (GF := GF) aid 0 1 am (.established (.int τi)) (encodeInt τi n) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.int τi) .empty))
          (.tuple [.ofPtr p, .loaded (.specified (.int τi n))]) ks) @ s; E {{ Φ }} := by
  have henc : encodeObj G.prog.tagEnv (.int τi) (.specified (.int τi n)) = some (encodeInt τi n) :=
    C11.encodeObj_int G.prog.tagEnv τi n hin
  have hlen_new : (encodeInt τi n).length = am.size := by
    rw [C11.encodeInt_length]; exact hsz_eq
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hsl⟩
  icases hlater $$ HΔ' with HΔ''
  iapply wp_store_establish a aid am Eold p (.int τi) oldBs (encodeInt τi n)
    (.specified (.int τi n)) ks hro holdLen hsz_eq hsz_pos halign hnotChar hp_eq hEold henc hlen_new $$ Hsl
  iintro !> Hsl'
  iapply hcont
  iframe HΔ'' Hsl'

theorem tac_c11_store_establish_slice_ptr {Δ Δ' Δ'' : IProp GF}
    (a : Activation) (aid : AllocId) (am : AllocMeta) (Eold : EffTypeState)
    (p tgt : PtrVal) (qual : Qualifiers) (pt : CType) (oldBs : List MemByte) (ks : List Frame)
    (hro : am.readOnly = false)
    (holdLen : oldBs.length = am.size)
    (hsz_eq : sizeof G.prog.tagEnv (.ptr qual pt) = am.size)
    (hsz_pos : am.size > 0)
    (halign : max 1 (alignof G.prog.tagEnv (.ptr qual pt)) ≤ am.align)
    (hnotChar : isCharacterType (.ptr qual pt) = false)
    (hp_eq : p = .obj aid (.single (.ptr qual pt) []) 0 ∨ p = .obj aid (.raw am.size) 0)
    (hEold : Eold = .planned (.ptr qual pt) ∨ Eold = .untyped)
    (hsplit : Δ ⊣⊢ Δ' ∗ Slice (GF := GF) aid 0 1 am Eold oldBs)
    (hlater : Δ' ⊢ ▷ Δ'')
    (hcont : Δ'' ∗ Slice (GF := GF) aid 0 1 am (.established (.ptr qual pt)) (encodePtr tgt) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.ptr qual pt) .empty))
          (.tuple [.ofPtr p, .loaded (.specified (.ptr tgt))]) ks) @ s; E {{ Φ }} := by
  have henc : encodeObj G.prog.tagEnv (.ptr qual pt) (.specified (.ptr tgt)) = some (encodePtr tgt) :=
    C11.encodeObj_ptr G.prog.tagEnv qual pt tgt
  have hlen_new : (encodePtr tgt).length = am.size := by
    rw [C11.encodePtr_length]; exact hsz_eq
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hsl⟩
  icases hlater $$ HΔ' with HΔ''
  iapply wp_store_establish a aid am Eold p (.ptr qual pt) oldBs (encodePtr tgt)
    (.specified (.ptr tgt)) ks hro holdLen hsz_eq hsz_pos halign hnotChar hp_eq hEold henc hlen_new $$ Hsl
  iintro !> Hsl'
  iapply hcont
  iframe HΔ'' Hsl'

/-- Helper: `ExecExpr.fault r` is irreducible in the C11 operational semantics. -/
private theorem fault_irreducible (r : C11.FaultReason) (σ : C11.State) :
    ∀ o e' σ' et, ¬ C11.cPrimStep (ExecExpr.fault r, σ) o (e', σ', et) := by
  intro o e' σ' et h'
  cases o <;> cases et <;> try exact False.elim h'
  have hmem : (e', σ') ∈ C11.stepList (ExecExpr.fault r) σ := h'
  simp [C11.stepList, C11.stepsTagged] at hmem

/-- Every single-step `.load` redex with empty continuation is weakly atomic
    (reduces in one step to `.val _` or `.fault _`, both irreducible). -/
instance instAtomic_load (a : Activation) (τ : CType) (v : Val) :
    Language.Atomic (State := C11.State) .WeaklyAtomic
      (ExecExpr.resume (.expr a (.load τ)) v []) where
  atomic {σ obs e' σ' eₜ} hstep := by
    cases obs <;> cases eₜ <;> try exact False.elim hstep
    have hmem : (e', σ') ∈ C11.stepList (ExecExpr.resume (.expr a (.load τ)) v []) σ := hstep
    simp only [C11.stepList, C11.stepsTagged, C11.stepResumeExpr, List.mem_map] at hmem
    match hptr : C11.valAsPtr? v with
    | none =>
      simp [hptr] at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact fault_irreducible .invalidPointer _
    | some p =>
      simp [hptr] at hmem
      cases hld : C11.loadObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ with
      | ok lv =>
        simp [hld, C11.finish] at hmem; rcases hmem with ⟨rfl, rfl⟩
        exact Language.val_irreducible (e := ExecExpr.val (.loaded lv)) rfl σ'
      | error f =>
        simp [hld] at hmem; rcases hmem with ⟨rfl, rfl⟩
        exact fault_irreducible f σ'

/-- Every single-step `.storeJoin` redex with empty continuation is weakly atomic
    (reduces in one step to `.val _` or `.fault _`, both irreducible). -/
instance instAtomic_storeJoin (a : Activation) (τ : CType) (hist : Footprint) (v : Val) :
    Language.Atomic (State := C11.State) .WeaklyAtomic
      (ExecExpr.resume (.expr a (.storeJoin τ hist)) v []) where
  atomic {σ obs e' σ' eₜ} hstep := by
    cases obs <;> cases eₜ <;> try exact False.elim hstep
    have hmem : (e', σ') ∈ C11.stepList (ExecExpr.resume (.expr a (.storeJoin τ hist)) v []) σ := hstep
    simp only [C11.stepList, C11.stepsTagged, C11.stepResumeExpr] at hmem
    cases v with
    | tuple vs =>
      cases vs with
      | cons vp rest =>
        cases rest with
        | cons vv rest2 =>
          cases rest2 with
          | nil =>
            dsimp only at hmem
            match hptr : C11.valAsPtr? vp, hlv : C11.valAsLoaded? vv with
            | some p, some lv =>
              simp only [hptr, hlv] at hmem
              split at hmem
              · simp at hmem; rcases hmem with ⟨rfl, rfl⟩
                exact fault_irreducible .unsequenced σ'
              · cases hst : C11.storeObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ lv with
                | ok mem' =>
                  simp [hst, C11.finish] at hmem; rcases hmem with ⟨rfl, rfl⟩
                  exact Language.val_irreducible (e := ExecExpr.val (.loaded lv)) rfl _
                | error f =>
                  simp [hst] at hmem; rcases hmem with ⟨rfl, rfl⟩
                  exact fault_irreducible f σ'
            | none, _ =>
              simp [hptr] at hmem; rcases hmem with ⟨rfl, rfl⟩
              exact fault_irreducible .malformedCore σ'
            | some _, none =>
              simp [hptr, hlv] at hmem; rcases hmem with ⟨rfl, rfl⟩
              exact fault_irreducible .malformedCore σ'
          | cons _ _ =>
            simp at hmem; rcases hmem with ⟨rfl, rfl⟩
            exact fault_irreducible .malformedCore σ'
        | nil =>
          simp at hmem; rcases hmem with ⟨rfl, rfl⟩
          exact fault_irreducible .malformedCore σ'
      | nil =>
        simp at hmem; rcases hmem with ⟨rfl, rfl⟩
        exact fault_irreducible .malformedCore σ'
    | _ =>
      simp at hmem; rcases hmem with ⟨rfl, rfl⟩
      exact fault_irreducible .malformedCore σ'

end Resources

/-! ## Timeless instances for C11 spatial assertions -/

section Timeless

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

instance instTimeless_allocInfo (aid : AllocId) (am : AllocMeta) :
    Timeless (allocInfo (GF := GF) aid am) := by
  unfold allocInfo; infer_instance

instance instTimeless_lifePts (aid : AllocId) (dq : DFrac) (l : Life) :
    Timeless (lifePts (GF := GF) aid dq l) := by
  unfold lifePts; infer_instance

instance instTimeless_bytePts (loc : ByteLoc) (dq : DFrac) (mb : Option MemByte) :
    Timeless (bytePts (GF := GF) loc dq mb) := by
  unfold bytePts Iris.pointsTo; infer_instance

instance instTimeless_rawBytes (aid : AllocId) (start : Nat) (dq : DFrac) (bs : List MemByte) :
    Timeless (rawBytes (GF := GF) aid start dq bs) := by
  induction bs generalizing start with
  | nil => dsimp only [rawBytes]; infer_instance
  | cons b rest ih =>
    dsimp only [rawBytes]
    have _ := ih (start + 1)
    infer_instance

instance instTimeless_accessPts (aid : AllocId) (start n : Nat) (dq : DFrac) (ap : AccessPerm) :
    Timeless (accessPts (GF := GF) aid start n dq ap) := by
  induction n generalizing start with
  | zero => dsimp only [accessPts]; infer_instance
  | succ k ih =>
    dsimp only [accessPts]
    have _ := ih (start + 1)
    infer_instance

instance instTimeless_effTypePts (aid : AllocId) (start n : Nat) (dq : DFrac) (E : EffTypeState) :
    Timeless (effTypePts (GF := GF) aid start n dq E) := by
  induction n generalizing start with
  | zero => dsimp only [effTypePts]; infer_instance
  | succ k ih =>
    dsimp only [effTypePts]
    have _ := ih (start + 1)
    infer_instance

instance instTimeless_Slice (aid : AllocId) (start : Nat) (q : Qp) (am : AllocMeta)
    (E : EffTypeState) (bs : List MemByte) :
    Timeless (Slice (GF := GF) aid start q am E bs) := by
  unfold Slice; infer_instance

instance instTimeless_PointsTo (am : AllocMeta) (E : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) :
    Timeless (PointsTo (GF := GF) am E p τ q v) := by
  unfold PointsTo; infer_instance

instance instTimeless_WritablePointsTo (am : AllocMeta) (E : EffTypeState) (p : PtrVal) (τ : CType)
    (q : Qp) (v : LoadedVal) :
    Timeless (WritablePointsTo (GF := GF) am E p τ q v) := by
  unfold WritablePointsTo; infer_instance

instance instTimeless_Writable (x : Place) (τ : CType) (v : LoadedVal) :
    Timeless (Writable (GF := GF) x τ v) := by
  unfold Writable; infer_instance

end Timeless

end C11.IrisLogic
