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

end Resources

end C11.IrisLogic
