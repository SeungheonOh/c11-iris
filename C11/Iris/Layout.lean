module

public import C11.Iris.Resources

@[expose] public section

/-!
# Generic Struct, Array & Address-Formation Library for C11 + Iris

Provides:
- Generic `Slice` split/merge helpers preserving padding and tail bytes.
- Generic symbolic array ownership (`ArraySliceFrom`, `ArraySlice`,
  `ArrayPtsFrom`, `ArrayRawFrom`, `ArrayInitLoop`) with symbolic index
  accessors (`ArraySliceFrom_acc`, `ArrayRawFrom_acc`, `ArrayInitLoop_step`)
  supporting arbitrary length, fractional sharing, and initialized-prefix loops.
- Generic `validTypedAccess` / `StoreOK` constructors for struct fields and
  array elements (works for both root and embedded subobjects).
- Address-formation lifting rules (`wpΔ_memberShift_ro`, `wpΔ_arrayDecay_ro`,
  `wpΔ_arrayShift_ro` and `_sep` variants) using a borrowed nonempty `Slice`
  for liveness.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType IntType Qualifiers TagEnv AllocId AllocMeta EffTypeState ObjPath
  PtrVal ObjVal LoadedVal Val MemByte State Activation Frame Term Bound Footprint
  DomainInfo resolveDomain resolvePath accessPathOf pathIsConst checkEffectiveWrite
  isCharacterType effCompatible sizeof alignof
  finish hasActiveCall)
open C11.IrisLogic (plugList)

section ArrayOwnership

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
local bi (IProp GF)

/-- Ownership of `n` consecutive encoded array element slices starting at index `start`. -/
def ArraySliceFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) : Nat → Nat → IProp GF
  | _, 0 => iprop(emp)
  | start, n + 1 =>
    iprop(Slice (GF := GF) aid (baseOff + start * stride) q am Eeff (encode (arr start)) ∗
          ArraySliceFrom aid am Eeff baseOff stride q encode arr (start + 1) n)

/-- Ownership of an entire `len`-element array starting at index 0. -/
def ArraySlice (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (len : Nat) (arr : Nat → Int) : IProp GF :=
  ArraySliceFrom aid am Eeff baseOff stride q encode arr 0 len

/-- Symbolic index accessor for `ArraySliceFrom`: extracts slot `idx ∈ [start, start + n)`
    and returns a closing wand that writes back any replacement value `v'`. -/
theorem ArraySliceFrom_acc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n idx : Nat)
    (hlo : start ≤ idx) (hhi : idx < start + n) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n ⊢
      Slice aid (baseOff + idx * stride) q am Eeff (encode (arr idx)) ∗
      (∀ (v' : Int),
        Slice aid (baseOff + idx * stride) q am Eeff (encode v') -∗
        ArraySliceFrom aid am Eeff baseOff stride q encode
          (fun j => if j = idx then v' else arr j) start n) := by
  induction n generalizing start with
  | zero => omega
  | succ n ih =>
    dsimp only [ArraySliceFrom]
    by_cases heq : idx = start
    · subst heq
      iintro ⟨Hhd, Htl⟩
      isplitl [Hhd]; · iexact Hhd
      iintro %v' Hhd'
      isplitl [Hhd']
      · simp only [↓reduceIte]; iexact Hhd'
      · have htl_eq :
            ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode
              (fun j => if j = idx then v' else arr j) (idx + 1) n =
            ArraySliceFrom aid am Eeff baseOff stride q encode arr (idx + 1) n := by
          have hcongr : ∀ s m, idx < s →
              ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode
                (fun j => if j = idx then v' else arr j) s m =
              ArraySliceFrom aid am Eeff baseOff stride q encode arr s m := by
            intro s m
            induction m generalizing s with
            | zero => intro _; rfl
            | succ m ihm =>
              intro hlt
              have hne : s ≠ idx := by omega
              simp only [ArraySliceFrom, hne, ↓reduceIte, ihm (s + 1) (by omega)]
          exact hcongr (idx + 1) n (by omega)
        rw [htl_eq]; iexact Htl
    · iintro ⟨Hhd, Htl⟩
      icases ih (start + 1) (by omega) (by omega) $$ Htl with ⟨Hslot, Hclose⟩
      isplitl [Hslot]; · iexact Hslot
      iintro %v' Hslot'
      isplitl [Hhd]
      · simp only [Ne.symm heq, ↓reduceIte]; iexact Hhd
      · iapply Hclose $$ Hslot'

/-- Ownership of `n` consecutive writable element slots (arbitrary `LoadedVal`). -/
def ArrayRawFrom (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (elemTy : CType) : Nat → Nat → IProp GF
  | _, 0 => iprop(emp)
  | start, n + 1 =>
    iprop((∃ lv : LoadedVal,
            WritablePointsTo (GF := GF) am Eeff (.obj aid (.array root basePath) start) elemTy 1 lv) ∗
          ArrayRawFrom aid am Eeff root basePath elemTy (start + 1) n)

/-- Split off the leading raw element slot from a non-empty `ArrayRawFrom`. -/
theorem ArrayRawFrom_head (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (elemTy : CType) (start n : Nat)
    (hpos : n > 0) :
    ArrayRawFrom (GF := GF) aid am Eeff root basePath elemTy start n ⊢
      (∃ lv : LoadedVal,
        WritablePointsTo am Eeff (.obj aid (.array root basePath) start) elemTy 1 lv) ∗
      ArrayRawFrom aid am Eeff root basePath elemTy (start + 1) (n - 1) := by
  cases n with
  | zero => omega
  | succ m =>
    simp only [ArrayRawFrom, Nat.add_sub_cancel]
    exact .rfl

/-- Prefix-initialized array loop invariant: `[0, k)` holds `Slice`s for `arr`,
    while `[k, len)` holds raw writable slots. -/
def ArrayInitLoop (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (elemTy : CType)
    (baseOff stride len : Nat) (encode : Int → List MemByte)
    (arr : Nat → Int) (k : Nat) : IProp GF :=
  iprop(ArraySliceFrom aid am Eeff baseOff stride 1 encode arr 0 k ∗
        ArrayRawFrom aid am Eeff root basePath elemTy k (len - k))

/-- Append one newly initialized element slice to the right end of `ArraySliceFrom`. -/
theorem ArraySliceFrom_snoc (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n : Nat) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n -∗
    Slice aid (baseOff + (start + n) * stride) q am Eeff (encode (arr (start + n))) -∗
    ArraySliceFrom aid am Eeff baseOff stride q encode arr start (n + 1) := by
  induction n generalizing start with
  | zero =>
    dsimp only [ArraySliceFrom]
    simp only [Nat.add_zero]
    iintro _ Hlast
    isplitl [Hlast]; · iexact Hlast
    itrivial
  | succ n ih =>
    have hidx : start + (n + 1) = start + 1 + n := by omega
    rw [hidx, ArraySliceFrom.eq_2, ArraySliceFrom.eq_2]
    iintro ⟨Hhd, Htl⟩ Hlast
    isplitl [Hhd]; · iexact Hhd
    iapply ih (start + 1) $$ Htl Hlast

/-- Fractional split/merge for `ArraySliceFrom`. -/
theorem ArraySliceFrom_split_merge (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n : Nat) (q r : Qp) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride (q + r) encode arr start n ⊣⊢
      ArraySliceFrom aid am Eeff baseOff stride q encode arr start n ∗
      ArraySliceFrom aid am Eeff baseOff stride r encode arr start n := by
  induction n generalizing start with
  | zero =>
    simp only [ArraySliceFrom]
    exact persistent_sep_dup
  | succ n ih =>
    dsimp only [ArraySliceFrom]
    refine (sep_congr
      (Slice_split_merge aid (baseOff + start * stride) am Eeff (encode (arr start)) q r)
      (ih (start + 1))).trans sep_sep_sep_comm

end ArrayOwnership

-- =========================================================================
-- Generic `validTypedAccess` and `StoreOK` Builders for Subobjects
-- =========================================================================

section SubobjectLayout

/-- Construct `validTypedAccess` for a single subobject path (e.g., struct field or
    embedded struct field) under `.declared root` or `.planned root` effective types. -/
theorem validTypedAccess_subobj {te : TagEnv} {aid : AllocId} {am : AllocMeta}
    {Eeff : EffTypeState} {root fieldTy : CType} {path : ObjPath} {off : Nat}
    (heff : Eeff = .declared root ∨ Eeff = .planned root ∨ Eeff = .established root)
    (hres : resolvePath te root path = some (off, fieldTy))
    (hsz_pos : sizeof te fieldTy > 0)
    (hfit : off + sizeof te fieldTy ≤ am.size)
    (hal : off % max 1 (alignof te fieldTy) = 0) :
    validTypedAccess te am Eeff (.obj aid (.single root path) 0) fieldTy aid off := by
  refine ⟨rfl, ⟨off, fieldTy, sizeof te fieldTy, 1⟩, ?_, Nat.zero_lt_one, hsz_pos, by simp,
    hfit, hal, .inr ?_⟩
  · simp [resolveDomain, hres, hsz_pos]
  · rcases heff with rfl | rfl | rfl <;>
      exact ⟨off, fieldTy, by simp only [accessPathOf, hres], rfl, rfl, by simp [effCompatible]⟩

/-- Construct `validTypedAccess` for element `idx` of a fixed-size array subobject
    at `basePath` inside `root`. -/
theorem validTypedAccess_array_elem {te : TagEnv} {aid : AllocId} {am : AllocMeta}
    {Eeff : EffTypeState} {root elemTy : CType} {basePath : ObjPath}
    {baseOff len idx : Nat}
    (heff : Eeff = .declared root ∨ Eeff = .planned root ∨ Eeff = .established root)
    (hres : resolvePath te root basePath = some (baseOff, .array elemTy (some len)))
    (hlt : idx < len)
    (hsz_pos : sizeof te elemTy > 0)
    (hfit : baseOff + idx * sizeof te elemTy + sizeof te elemTy ≤ am.size)
    (hal : (baseOff + idx * sizeof te elemTy) % max 1 (alignof te elemTy) = 0)
    (hstep : resolvePath te root (basePath ++ [.index idx]) =
      some (baseOff + idx * sizeof te elemTy, elemTy)) :
    validTypedAccess te am Eeff (.obj aid (.array root basePath) idx) elemTy aid
      (baseOff + idx * sizeof te elemTy) := by
  refine ⟨rfl, ⟨baseOff, elemTy, sizeof te elemTy, len⟩, ?_, hlt, hsz_pos, rfl, hfit, hal,
    .inr ?_⟩
  · simp [resolveDomain, hres, hsz_pos]
  · rcases heff with rfl | rfl | rfl <;>
      exact ⟨baseOff + idx * sizeof te elemTy, elemTy, by simp only [accessPathOf, hstep], rfl, rfl, by simp [effCompatible]⟩

/-- Construct `StoreOK` for a non-const, non-root subobject (`path ≠ []`) under a stable
    root effective type (`.declared`, `.planned`, or `.established`). -/
theorem storeOK_subobj {te : TagEnv} {strict : Bool} {aid : AllocId} {am : AllocMeta}
    {Eeff : EffTypeState} {root fieldTy : CType} {path : ObjPath} {off : Nat}
    (heff : Eeff = .declared root ∨ Eeff = .planned root ∨ Eeff = .established root)
    (hne_path : path ≠ [])
    (hnc : pathIsConst te am.origin path = false)
    (hres : resolvePath te root path = some (off, fieldTy))
    (hsz_pos : sizeof te fieldTy > 0)
    (hnonchar : isCharacterType fieldTy = false) :
    StoreOK te strict ⟨.obj aid (.single root path) 0, am, Eeff⟩ fieldTy := by
  constructor
  · intro a d i hp
    simp only [PtrVal.obj.injEq] at hp
    rcases hp with ⟨_, rfl, rfl⟩
    simpa [accessPathOf] using hnc
  · intro σ₁ a d i off' hp hdom hget
    simp only [PtrVal.obj.injEq] at hp
    rcases hp with ⟨rfl, rfl, rfl⟩
    obtain ⟨di, hdi, rfl⟩ := hdom
    simp only [resolveDomain, hres, hsz_pos, ↓reduceIte] at hdi
    have hdi' : ({ base := off, elem := fieldTy, stride := sizeof te fieldTy, count := 1 } : DomainInfo) = di :=
      Option.some.inj hdi
    subst hdi'
    have hsub : C11.resolveEffSubobj te root path off fieldTy = true := by
      simp [C11.resolveEffSubobj, hres, effCompatible]
    unfold C11.checkEffectiveWrite
    rw [hget]
    rcases heff with rfl | rfl | rfl <;>
      simp [accessPathOf, hnonchar, hsub, hne_path]

end SubobjectLayout

-- =========================================================================
-- Address-Formation Lifting Rules (Using Borrowed Nonempty `Slice`)
-- =========================================================================

section AddressFormation

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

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
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hms', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR' Hs'

theorem wpΔ_memberShift_ro (a : Activation) (ep : Term) (tag fld : String)
    (p p' : PtrVal) (aid : AllocId) (off : Nat) (q : Qp) (am : AllocMeta)
    (Eeff : EffTypeState) (bs : List MemByte)
    (hne : bs.length > 0)
    (hms : ∀ m, C11.requireLive m aid = .ok am → C11.memberShift G.prog.tagEnv m p tag fld = .ok p')
    (hep : ∀ Q, Q -∗ WPΔ (GF := GF) Bound.readOnly E (.expr a ep []) (fun v => iprop(⌜v = .ofPtr p⌝ ∗ Q))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Φ (.ofPtr p')) -∗
    WPΔ (GF := GF) Bound.readOnly E (.expr a (.memberShift ep tag fld) []) Φ := by
  iintro Hs HΦ
  iapply wpΔ_memberShift_ro_sep a ep tag fld p p' aid off q am Eeff bs iprop(emp)
    hne hms $$ [] Hs
  · itrivial
  · iapply hep iprop(emp)
  · iintro _ Hs; iapply HΦ $$ Hs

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
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, had', finish]
      rfl) $$ Hs'
    iintro !> Hs''
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ Hs''

theorem wpΔ_arrayShift_ro_sep (a : Activation) (ep ei : Term)
    (p p' : PtrVal) (τi : IntType) (idx : Int)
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
    boundIndep_readOnly (by simp [hasActiveCall])
  rw [bound_readOnly_union] at hu
  dsimp only [ExecExpr.unseqInit, plug] at hu
  iapply hu $$ [HR1 hep] [HR2 hei] [Hs HΦ]
  · iapply hep $$ HR1
  · iapply hei $$ HR2
  · iintro %x1 %x2 ⟨%hx1, HR1'⟩ ⟨%hx2, HR2'⟩
    subst hx1 hx2
    iapply wpΔ_step_det_slice hne rfl (by intro r h; cases h) (fun σ hp _ hreq => by
      have has' := has σ.mem hreq
      simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, C11.valAsInt?, Val.ofPtr, Val.ofInt, hp, has', finish]
      rfl) $$ Hs
    iintro !> Hs'
    iapply wpΔ_val
    have : Val.loaded (.specified (.ptr p')) = Val.ofPtr p' := rfl
    rw [this]
    iapply HΦ $$ HR1' HR2' Hs'

end AddressFormation

end C11.IrisLogic
