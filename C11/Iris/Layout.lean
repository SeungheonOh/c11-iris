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

/-- Half-share bi-entailment for `ArraySliceFrom`. -/
theorem arraySliceFrom_split_half (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n : Nat) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n ⊣⊢
      ArraySliceFrom aid am Eeff baseOff stride (Qp.half q) encode arr start n ∗
      ArraySliceFrom aid am Eeff baseOff stride (Qp.half q) encode arr start n := by
  have h := ArraySliceFrom_split_merge (GF := GF) aid am Eeff baseOff stride encode arr start n
    (Qp.half q) (Qp.half q)
  rwa [Qp.half_add_half q] at h

/-- Half-share bi-entailment for `ArraySlice`. -/
theorem arraySlice_split_half (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (len : Nat) (arr : Nat → Int) :
    ArraySlice (GF := GF) aid am Eeff baseOff stride q encode len arr ⊣⊢
      ArraySlice aid am Eeff baseOff stride (Qp.half q) encode len arr ∗
      ArraySlice aid am Eeff baseOff stride (Qp.half q) encode len arr :=
  arraySliceFrom_split_half aid am Eeff baseOff stride q encode arr 0 len

/-- Symbolic index accessor returning a closing wand that restores the exact original array `arr`. -/
theorem ArraySliceFrom_acc_same (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (baseOff stride : Nat) (q : Qp) (encode : Int → List MemByte)
    (arr : Nat → Int) (start n idx : Nat)
    (hlo : start ≤ idx) (hhi : idx < start + n) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n ⊢
      Slice aid (baseOff + idx * stride) q am Eeff (encode (arr idx)) ∗
      (Slice aid (baseOff + idx * stride) q am Eeff (encode (arr idx)) -∗
        ArraySliceFrom aid am Eeff baseOff stride q encode arr start n) := by
  iintro H
  icases ArraySliceFrom_acc aid am Eeff baseOff stride q encode arr start n idx hlo hhi $$ H
    with ⟨Hs, Hc⟩
  isplitl [Hs]; · iexact Hs
  iintro Hs'
  have hfun : (fun j => if j = idx then arr idx else arr j) = arr := by
    funext j; by_cases h : j = idx <;> simp [h]
  have heq : ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n =
      ArraySliceFrom aid am Eeff baseOff stride q encode (fun j => if j = idx then arr idx else arr j) start n := by
    rw [hfun]
  rw [heq]
  iapply Hc $$ %(arr idx) Hs'

/-- One-step decomposition of `ArrayInitLoop` at index `k < len`: exposes slot `k`
    as a writable element slot and returns a closing wand advancing the prefix to `k + 1`. -/
theorem ArrayInitLoop_step (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (elemTy : CType)
    (baseOff stride len : Nat) (encode : Int → List MemByte)
    (arr : Nat → Int) (k : Nat) (hlt : k < len) :
    ArrayInitLoop (GF := GF) aid am Eeff root basePath elemTy baseOff stride len encode arr k ⊢
      (∃ lv : LoadedVal,
        WritablePointsTo am Eeff (.obj aid (.array root basePath) k) elemTy 1 lv) ∗
      (∀ (v : Int),
        Slice aid (baseOff + k * stride) 1 am Eeff (encode v) -∗
        ArrayInitLoop aid am Eeff root basePath elemTy baseOff stride len encode
          (fun j => if j = k then v else arr j) (k + 1)) := by
  unfold ArrayInitLoop
  iintro ⟨Hpref, Hraw⟩
  have hrem : len - k > 0 := by omega
  icases ArrayRawFrom_head aid am Eeff root basePath elemTy k (len - k) hrem $$ Hraw
    with ⟨Hslot, Hraw'⟩
  have hstep : len - k - 1 = len - (k + 1) := by omega
  have hraw_eq : ArrayRawFrom (GF := GF) aid am Eeff root basePath elemTy (k + 1) (len - k - 1) =
      ArrayRawFrom aid am Eeff root basePath elemTy (k + 1) (len - (k + 1)) := by
    rw [hstep]
  isplitl [Hslot]; · iexact Hslot
  iintro %v Hsk
  have hpref_eq :
      ArraySliceFrom (GF := GF) aid am Eeff baseOff stride 1 encode
        (fun j => if j = k then v else arr j) 0 k =
      ArraySliceFrom aid am Eeff baseOff stride 1 encode arr 0 k := by
    have hcongr : ∀ s m, s + m ≤ k →
        ArraySliceFrom (GF := GF) aid am Eeff baseOff stride 1 encode
          (fun j => if j = k then v else arr j) s m =
        ArraySliceFrom aid am Eeff baseOff stride 1 encode arr s m := by
      intro s m
      induction m generalizing s with
      | zero => intro _; rfl
      | succ m ihm =>
        intro hle
        have hne : s ≠ k := by omega
        simp only [ArraySliceFrom, hne, ↓reduceIte, ihm (s + 1) (by omega)]
    exact hcongr 0 k (by omega)
  isplitl [Hpref Hsk]
  · iapply ArraySliceFrom_snoc aid am Eeff baseOff stride 1 encode
      (fun j => if j = k then v else arr j) 0 k $$ [Hpref] [Hsk]
    · rw [hpref_eq]; iexact Hpref
    · simp only [Nat.zero_add, ↓reduceIte]; iexact Hsk
  · rw [← hraw_eq]; iexact Hraw'

/-- One-step decomposition of `ArrayInitLoop` closing directly from an updated
    `WritablePointsTo` cell (perfect for `c11_store` inside array-init loops). -/
theorem ArrayInitLoop_step_wpt (aid : AllocId) (am : AllocMeta) (Eeff : EffTypeState)
    (root : CType) (basePath : ObjPath) (τi : IntType)
    (baseOff stride len : Nat) (arr : Nat → Int) (k : Nat) (hlt : k < len)
    (hvta : validTypedAccess G.prog.tagEnv am Eeff (.obj aid (.array root basePath) k) (.int τi) aid
      (baseOff + k * stride)) :
    ArrayInitLoop (GF := GF) aid am Eeff root basePath (.int τi) baseOff stride len (encodeInt τi) arr k ⊢
      (∃ lv : LoadedVal,
        WritablePointsTo am Eeff (.obj aid (.array root basePath) k) (.int τi) 1 lv) ∗
      (∀ (v : Int),
        WritablePointsTo am Eeff (.obj aid (.array root basePath) k) (.int τi) 1 (.specified (.int τi v)) -∗
        ArrayInitLoop aid am Eeff root basePath (.int τi) baseOff stride len (encodeInt τi)
          (fun j => if j = k then v else arr j) (k + 1)) := by
  iintro H
  icases ArrayInitLoop_step aid am Eeff root basePath (.int τi) baseOff stride len (encodeInt τi) arr k hlt $$ H
    with ⟨Hslot, Hclose⟩
  isplitl [Hslot]; · iexact Hslot
  iintro %v Hw
  iapply Hclose $$ %v [Hw]
  unfold WritablePointsTo PointsTo
  icases Hw with ⟨_, %a', %off', %bs', %⟨hv', _, hrep'⟩, Hs⟩
  have huniq := validTypedAccess_unique_loc hv' hvta
  have ha_eq : a' = aid := huniq.1
  have ho_eq : off' = baseOff + k * stride := huniq.2.1
  subst ha_eq ho_eq
  have hbs := rep_int_bytes hrep'
  subst bs'
  iexact Hs

/-- Lift a deterministic `.empty`-effect step into monitored `WPΔ` using a non-empty
    `ArraySliceFrom` as a liveness witness. -/
theorem wpΔ_step_det_arraySlice {δ : Bound} {e e' : ExecExpr} {aid : AllocId}
    {am : AllocMeta} {Eeff : EffTypeState} {baseOff stride : Nat} {q : Qp}
    {encode : Int → List MemByte} {arr : Nat → Int} {start n : Nat}
    {Φ : Val → IProp GF}
    (hpos : n > 0)
    (hne : (encode (arr start)).length > 0)
    (hnone : execToVal e = none) (hnf : ∀ r, e ≠ .fault r)
    (hstep : ∀ σ, σ.prog = G.prog → σ.cfg = G.cfg → requireLive σ.mem aid = .ok am →
      stepsTagged e σ = [(.empty, e', σ)]) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q encode arr start n -∗
    ▷ (ArraySliceFrom aid am Eeff baseOff stride q encode arr start n -∗ WPΔ (GF := GF) δ E e' Φ) -∗
    WPΔ (GF := GF) δ E e Φ := by
  cases n with
  | zero => omega
  | succ m =>
    dsimp only [ArraySliceFrom]
    iintro ⟨Hhd, Htl⟩ Hcont
    iapply wpΔ_step_det_slice hne hnone hnf hstep $$ Hhd
    iintro !> Hhd'
    iapply Hcont
    iframe Hhd' Htl

/-- Read-only load of an integer directly from a typed `Slice`. -/
theorem wpΔ_ro_load_slice_int {E : CoPset} (a : Activation) (aid : AllocId) (off : Nat)
    (q : Qp) (am : AllocMeta) (Eeff : EffTypeState) (p : PtrVal) (τi : IntType) (n : Int)
    (Ψ : Val → IProp GF)
    (hvta : validTypedAccess G.prog.tagEnv am Eeff p (.int τi) aid off)
    (hir : C11.inRange τi n = true) :
    Slice (GF := GF) aid off q am Eeff (encodeInt τi n) -∗
    (Slice aid off q am Eeff (encodeInt τi n) -∗ Ψ (.ofInt τi n)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.int τi))) (.ofPtr p) []) Ψ := by
  iintro Hs Hc
  ihave Hpt : PointsTo am Eeff p (.int τi) q (.specified (.int τi n)) $$ [Hs]
  · iapply slice_to_pt (x := ⟨p, am, Eeff⟩) hvta (represents_int_ok G.prog.tagEnv τi n hir) $$ Hs
  iapply wpΔ_load_int a am Eeff p τi q n [] $$ Hpt
  iintro !> Hpt'
  rw [show finish (.loaded (.specified (.int τi n))) [] = .val (.ofInt τi n) from rfl]
  iapply wpΔ_val
  unfold PointsTo
  icases Hpt' with ⟨%a', %o', %bs', %⟨hv', _, hr'⟩, Hs'⟩
  have huniq := validTypedAccess_unique_loc hv' hvta
  have ha_eq : a' = aid := huniq.1
  have ho_eq : o' = off := huniq.2.1
  subst ha_eq ho_eq
  have hbs := rep_int_bytes hr'
  subst bs'
  iapply Hc $$ Hs'

/-- Read-only load of a pointer directly from a typed `Slice`. -/
theorem wpΔ_ro_load_slice_ptr {E : CoPset} (a : Activation) (aid : AllocId) (off : Nat)
    (q : Qp) (am : AllocMeta) (Eeff : EffTypeState) (p tgt : PtrVal)
    (qual : Qualifiers) (pt : CType) (bs : List MemByte) (Ψ : Val → IProp GF)
    (hvta : validTypedAccess G.prog.tagEnv am Eeff p (.ptr qual pt) aid off)
    (hrep : Represents G.prog.tagEnv (.ptr qual pt) bs (.specified (.ptr tgt))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (∀ bs', ⌜Represents G.prog.tagEnv (.ptr qual pt) bs' (.specified (.ptr tgt))⌝ -∗
      Slice aid off q am Eeff bs' -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) []) Ψ := by
  iintro Hs Hc
  ihave Hpt : PointsTo am Eeff p (.ptr qual pt) q (.specified (.ptr tgt)) $$ [Hs]
  · iapply slice_to_pt (x := ⟨p, am, Eeff⟩) hvta hrep $$ Hs
  iapply wpΔ_load_ptr a am Eeff p tgt qual pt q [] $$ Hpt
  iintro !> Hpt'
  rw [show finish (.loaded (.specified (.ptr tgt))) [] = .val (.ofPtr tgt) from rfl]
  iapply wpΔ_val
  unfold PointsTo
  icases Hpt' with ⟨%a', %o', %bs', %⟨hv', _, hr'⟩, Hs'⟩
  have huniq := validTypedAccess_unique_loc hv' hvta
  have ha_eq : a' = aid := huniq.1
  have ho_eq : o' = off := huniq.2.1
  subst ha_eq ho_eq
  iapply Hc $$ %bs' %hr' Hs'

/-- Public helper unfolding `stepsTagged` on a non-value, non-fault `.monitor`. -/
theorem stepsTagged_monitor_nv (δ : Bound) (e : ExecExpr) (σ : State)
    (hnv : C11.execToVal e = none) (hnf : ∀ r, e ≠ .fault r) :
    C11.stepsTagged (.monitor δ e []) σ =
      (C11.stepsTagged e σ).map (fun (d, e', σ') =>
        if δ.allowed d then (d, watchMonitor δ e' [], σ')
        else (d, .fault .effectBound, σ')) := by
  cases e with
  | val _ => cases hnv
  | fault r => exact absurd rfl (hnf r)
  | _ => rfl

/-- Public helper to introduce a `watchMonitor` wrapper for a non-value, non-fault expression. -/
theorem wpΔ_mon_intro {E : CoPset} {δ : Bound} {e : ExecExpr} {Φ : Val → IProp GF}
    (hnv : C11.execToVal e = none) (hnf : ∀ r, e ≠ .fault r) :
    WP (ExecExpr.monitor δ e []) @ Stuckness.NotStuck; E {{ Φ }} ⊢ WPΔ (GF := GF) δ E e Φ := by
  unfold WPΔ
  cases e <;> simp_all [C11.execToVal, watchMonitor]

/-- Read-only load of a pointer directly from a `Slice`, preserving the exact byte list `bs`. -/
theorem wpΔ_ro_load_slice_ptr_eq {E : CoPset} (a : Activation) (aid : AllocId) (off : Nat)
    (q : Qp) (am : AllocMeta) (Eeff : EffTypeState) (p tgt : PtrVal)
    (qual : Qualifiers) (pt : CType) (bs : List MemByte) (Ψ : Val → IProp GF)
    (hvta : validTypedAccess G.prog.tagEnv am Eeff p (.ptr qual pt) aid off)
    (hlen : bs.length = sizeof G.prog.tagEnv (.ptr qual pt))
    (hrep : Represents G.prog.tagEnv (.ptr qual pt) bs (.specified (.ptr tgt))) :
    Slice (GF := GF) aid off q am Eeff bs -∗
    (Slice aid off q am Eeff bs -∗ Ψ (.ofPtr tgt)) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) []) Ψ := by
  iintro Hslice Hc
  have hne : bs.length > 0 := by
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj _ _ _ => obtain ⟨_, _, _, _, hsz, _⟩ := hvta; omega
  have hdec : C11.decodeObj G.prog.tagEnv (.ptr qual pt) bs = some (.specified (.ptr tgt)) :=
    C11.decodeObj_of_Represents_ptr hrep
  iapply wpΔ_mon_intro rfl (by intro r h; cases h)
  iapply wp_lift_step rfl
  iintro %σ₁ %ns %obs %obs' %nt Hσ
  icases ghost_lookup_slice hne $$ Hσ Hslice with %⟨hinfo, hlive, heff, _, hread⟩
  icases (c11StateInterp_unfold σ₁ ns (obs ++ obs') nt).mp $$ Hσ with ⟨Hh, Hi, Hl, Ha, He, %⟨hwf, hp, hc⟩⟩
  have hload : C11.loadObj σ₁.prog.tagEnv σ₁.cfg.strictAliasing σ₁.mem p (.ptr qual pt) =
      .ok (.specified (.ptr tgt)) := by
    rw [hp, hc]
    cases p with
    | null | funPtr _ | wild _ => exact False.elim hvta
    | obj a' dom idx =>
      obtain ⟨ha, di, hdom, hlt, _, hoff, hbd, halign, hcompat⟩ := hvta
      subst ha
      have hreq : C11.requireLive σ₁.mem a' = .ok am := by
        unfold C11.requireLive
        rw [hlive, hinfo]
      have hnotGt : ¬ (idx ≥ di.count) := by omega
      have hszNe : (sizeof G.prog.tagEnv (.ptr qual pt) == 0) = false := by
        cases hs : sizeof G.prog.tagEnv (.ptr qual pt) <;> simp_all
      have hnotOob : ¬ (off + sizeof G.prog.tagEnv (.ptr qual pt) > am.size) := by omega
      have hal : (off % max 1 (alignof G.prog.tagEnv (.ptr qual pt)) != 0) = false := by simp [halign]
      have hce : C11.checkEffectiveRead G.prog.tagEnv G.cfg.strictAliasing σ₁.mem a'
          (accessPathOf dom idx) off (.ptr qual pt) = .ok () := by
        unfold C11.checkEffectiveRead
        by_cases hs : (!G.cfg.strictAliasing || isCharacterType (.ptr qual pt)) = true
        · simp [hs]
        · simp only [hs, Bool.false_eq_true, ↓reduceIte, heff]
          rcases hcompat with hchar | hroot
          · simp [hchar] at hs
          · cases Eeff with
            | untyped => exact False.elim hroot
            | declared root | planned root | established root =>
              obtain ⟨subOff, subTy, hres, hsubOff, _, hcmp⟩ := hroot
              simp [C11.resolveEffSubobj, hres, hsubOff, hcmp]
      unfold C11.loadObj
      simp only [hreq, hdom, bind, Except.bind, hnotGt, ↓reduceIte, hszNe,
        ← hoff, hnotOob, hal, Bool.false_eq_true, hce]
      rw [← hlen, hread]; dsimp only; rw [hdec]
  have hallow : Bound.readOnly.allowed (C11.accessReadEffect G.prog.tagEnv p (.ptr qual pt)) = true := by
    cases p <;> simp [C11.accessReadEffect, Bound.allowed, C11.Bound.readOnly, C11.Effect.empty]
    split <;> simp
  have hstep : C11.stepList (.monitor Bound.readOnly (.resume (.expr a (.load (.ptr qual pt))) (.ofPtr p) []) []) σ₁ =
      [(watchMonitor Bound.readOnly (finish (.loaded (.specified (.ptr tgt))) []) [], σ₁)] := by
    rw [hp] at hload
    simp only [C11.stepList]
    rw [stepsTagged_monitor_nv Bound.readOnly _ σ₁ rfl (by intro r h; cases h)]
    simp [C11.stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hload, hp, hallow]
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hclose
  isplit
  · ipureintro
    exact ⟨[], watchMonitor Bound.readOnly (finish (.loaded (.specified (.ptr tgt))) []) [], σ₁, [],
      by change _ ∈ C11.stepList _ _; rw [hstep]; simp⟩
  iintro !> %e₂ %σ₂ %eₜ %hs _Hcred
  cases obs with
  | cons _ _ => exact False.elim hs
  | nil =>
    cases eₜ with
    | cons _ _ => exact False.elim hs
    | nil =>
      change (e₂, σ₂) ∈ C11.stepList _ _ at hs
      rw [hstep, List.mem_singleton] at hs
      obtain ⟨he2, hσ2⟩ := Prod.mk.inj hs
      rw [he2, hσ2]
      imod Hclose; imodintro
      isplitl [Hh Hi Hl Ha He]
      · iapply (c11StateInterp_unfold σ₁ (ns + 1) obs' nt).mpr
        iframe Hh Hi Hl Ha He; ipureintro; exact ⟨hwf, hp, hc⟩
      · isplitl [Hc Hslice]
        · rw [show watchMonitor Bound.readOnly (finish (.loaded (.specified (.ptr tgt))) []) [] =
              .val (.ofPtr tgt) from rfl]
          rw [wp_unfold.to_eq]
          simp only [wp.pre, ToVal.toVal, execToVal]
          iapply fupd_intro
          iapply Hc $$ Hslice
        · simp only [Iris.Algebra.BigOpL.bigOpL_nil]; itrivial

/-- Read-only load of element `idx` directly from `ArraySliceFrom`. -/
theorem wpΔ_ro_load_arraySlice_int {E : CoPset} (a : Activation) (aid : AllocId)
    (am : AllocMeta) (Eeff : EffTypeState) (baseOff stride : Nat) (q : Qp)
    (τi : IntType) (arr : Nat → Int) (start n idx : Nat) (p : PtrVal)
    (Ψ : Val → IProp GF)
    (hlo : start ≤ idx) (hhi : idx < start + n)
    (hvta : validTypedAccess G.prog.tagEnv am Eeff p (.int τi) aid (baseOff + idx * stride))
    (hir : C11.inRange τi (arr idx) = true) :
    ArraySliceFrom (GF := GF) aid am Eeff baseOff stride q (encodeInt τi) arr start n -∗
    (ArraySliceFrom aid am Eeff baseOff stride q (encodeInt τi) arr start n -∗ Ψ (.ofInt τi (arr idx))) -∗
    WPΔ (GF := GF) Bound.readOnly E (.resume (.expr a (.load (.int τi))) (.ofPtr p) []) Ψ := by
  iintro Harr Hc
  icases ArraySliceFrom_acc_same aid am Eeff baseOff stride q (encodeInt τi) arr start n idx hlo hhi $$ Harr
    with ⟨Hs, Hclose⟩
  iapply wpΔ_ro_load_slice_int a aid (baseOff + idx * stride) q am Eeff p τi (arr idx) Ψ hvta hir $$ Hs
  iintro Hs'
  iapply Hc
  iapply Hclose $$ Hs'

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

/-- Typed access witness for a `.raw sz` pointer at offset `0` (e.g., an established `malloc` block). -/
theorem validTypedAccess_raw {te : TagEnv} {aid : AllocId} {am : AllocMeta}
    {Eeff : EffTypeState} {sz : Nat} {τ : CType}
    (heff : Eeff = .planned τ ∨ Eeff = .established τ)
    (hsz_eq : sizeof te τ = sz)
    (hsz_pos : sz > 0)
    (hfit : sz ≤ am.size) :
    validTypedAccess te am Eeff (.obj aid (.raw sz) 0) τ aid 0 := by
  refine ⟨rfl, ⟨0, .int tUChar, 1, sz⟩, ?_, hsz_pos, by omega, by simp,
    by simpa [hsz_eq] using hfit, by simp, .inr ?_⟩
  · simp [resolveDomain, hsz_pos]
  · rcases heff with rfl | rfl <;>
      exact ⟨0, τ, by simp [accessPathOf, resolvePath, resolvePath.go], rfl, rfl, by simp [effCompatible]⟩

/-- `List.replicate 8 (.byte 0)` represents a null pointer per `C11.RepresentsAux`. -/
theorem represents_ptr_null_zeros (te : TagEnv) (qual : C11.Qualifiers) (pt : CType)
    (hsz : sizeof te (.ptr qual pt) = 8) :
    C11.Represents te (.ptr qual pt) (List.replicate 8 (.byte 0)) (.specified (.ptr .null)) := by
  unfold C11.Represents C11.RepresentsAux C11.typeDepth C11.typeDepthAux
  exact ⟨by simp [hsz], Or.inr ⟨rfl, rfl⟩⟩

theorem represents_ptr_null_zeros_eq (te : TagEnv) (qual : C11.Qualifiers) (pt : CType)
    (bs : List MemByte) (hbs : bs = List.replicate 8 (.byte 0))
    (hsz : sizeof te (.ptr qual pt) = 8) :
    C11.Represents te (.ptr qual pt) bs (.specified (.ptr .null)) := by
  subst hbs
  exact represents_ptr_null_zeros te qual pt hsz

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

/-- Construct `StoreOK` for element `idx` of a non-const fixed-size array subobject
    under a stable root effective type (`.declared`, `.planned`, or `.established`). -/
theorem storeOK_array_elem {te : TagEnv} {strict : Bool} {aid : AllocId} {am : AllocMeta}
    {Eeff : EffTypeState} {root elemTy : CType} {basePath : ObjPath}
    {baseOff len idx : Nat}
    (heff : Eeff = .declared root ∨ Eeff = .planned root ∨ Eeff = .established root)
    (hnc : pathIsConst te am.origin (basePath ++ [.index idx]) = false)
    (hres : resolvePath te root basePath = some (baseOff, .array elemTy (some len)))
    (hstep : resolvePath te root (basePath ++ [.index idx]) =
      some (baseOff + idx * sizeof te elemTy, elemTy))
    (hsz_pos : sizeof te elemTy > 0)
    (hnonchar : isCharacterType elemTy = false) :
    StoreOK te strict ⟨.obj aid (.array root basePath) idx, am, Eeff⟩ elemTy := by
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
    have hdi' : ({ base := baseOff, elem := elemTy, stride := sizeof te elemTy, count := len } : DomainInfo) = di :=
      Option.some.inj hdi
    subst hdi'
    have hsub : C11.resolveEffSubobj te root (basePath ++ [.index idx])
        (baseOff + idx * sizeof te elemTy) elemTy = true := by
      simp [C11.resolveEffSubobj, hstep, effCompatible]
    unfold C11.checkEffectiveWrite
    rw [hget]
    rcases heff with rfl | rfl | rfl <;>
      simp [accessPathOf, hnonchar, hsub]

/-- Parametric `memberShift` success lemma for struct fields. -/
theorem memberShift_ok_of_lookup {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo}
    {root : CType} {epath : ObjPath} {tag fld : String}
    {fields : List C11.FieldDef} {fam : Option (String × CType × Nat)}
    {sz al ord : Nat} {fdef : C11.FieldDef}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hep : dom.elemPath idx = some (root, epath))
    (hlt : idx < di.count)
    (helem : di.elem = .struct tag)
    (htag : C11.lookupTag te' tag = some (.structDef fields fam sz al))
    (hord : C11.findFieldOrd fields fld = some (ord, fdef)) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift te m (.obj aid dom idx) tag fld =
        .ok (.obj aid (.single root (epath ++ [.field ord])) 0) := by
  intro m hreq
  subst hte
  simp [C11.memberShift, hreq, hdom, hep, show ¬ (idx ≥ di.count) by omega, helem, htag, hord,
    bind, Except.bind]

/-- Parametric `arrayDecay` success lemma for fixed-size arrays. -/
theorem arrayDecay_ok_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo}
    {root elemTy : CType} {epath : ObjPath} {len : Nat}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hep : dom.elemPath idx = some (root, epath))
    (hlt : idx < di.count)
    (helem : di.elem = .array elemTy (some len)) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.arrayDecay te m (.obj aid dom idx) =
        .ok (.obj aid (.array root epath) 0) := by
  intro m hreq
  subst hte
  simp [C11.arrayDecay, hreq, hdom, hep, show ¬ (idx ≥ di.count) by omega, helem,
    bind, Except.bind]

/-- Parametric `arrayShift` success lemma. -/
theorem arrayShift_ok_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx newIdx : Nat} {delta : Int} {di : DomainInfo}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hlo : 0 ≤ (idx : Int) + delta)
    (hhi : (idx : Int) + delta ≤ (di.count : Int))
    (hnew : (idx : Int) + delta = (newIdx : Int)) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.arrayShift te m (.obj aid dom idx) delta = .ok (.obj aid dom newIdx) := by
  intro m hreq
  subst hte
  have h1 : ¬ ((idx : Int) + delta < 0) := by omega
  have h2 : ¬ ((idx : Int) + delta > (di.count : Int)) := by omega
  have htoNat : ((idx : Int) + delta).toNat = newIdx := by rw [hnew]; rfl
  simp [C11.arrayShift, hreq, hdom, h1, h2, htoNat, bind, Except.bind]

/-- Parametric `valAsTruthy` lemma for live object pointers. -/
theorem valAsTruthy_obj_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hle : idx ≤ di.count) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.valAsTruthy te m (.ofPtr (.obj aid dom idx)) = .ok true := by
  intro m hreq
  subst hte
  simp [C11.valAsTruthy, Val.ofPtr, hreq, hdom, hle, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live `.single` pointer to a compatible type (or itself). -/
theorem convPtr_single_compat_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {root : CType} {path : ObjPath} {off : Nat} {curTy targetElem : CType}
    (hte : te = te')
    (hres : resolvePath te' root path = some (off, curTy))
    (hsz_pos : sizeof te' curTy > 0)
    (hchar : C11.isCharacterType targetElem = false)
    (hal : off % max 1 (alignof te' targetElem) = 0)
    (hcompat : curTy = targetElem ∨ C11.typesCompatible curTy targetElem = true) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m targetElem (.obj aid (.single root path) 0) =
        .ok (.obj aid (.single root path) 0) := by
  intro m hreq
  subst hte
  simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos, hchar, hal, hcompat, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live `.single` struct pointer to `void*`
    when the first member is not `void`-compatible. -/
theorem convPtr_single_void_struct_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {root : CType} {path : ObjPath} {off : Nat} {tag : String}
    {fields : List C11.FieldDef} {fam : Option (String × CType × Nat)} {sz al : Nat}
    (hte : te = te')
    (hres : resolvePath te' root path = some (off, .struct tag))
    (hsz_pos : sizeof te' (.struct tag) > 0)
    (htag : C11.lookupTag te' tag = some (.structDef fields fam sz al))
    (hstay : match fields with
      | f0 :: _ => f0.ty ≠ .void ∧ C11.typesCompatible f0.ty .void = false
      | [] => True) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m .void (.obj aid (.single root path) 0) =
        .ok (.obj aid (.single root path) 0) := by
  intro m hreq
  subst hte
  cases fields with
  | nil =>
    simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos, htag,
      C11.isCharacterType, alignof, C11.typesCompatible, Nat.mod_one, bind, Except.bind]
    | cons f0 rest =>
      rcases hstay with ⟨hne, _⟩
      simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos, htag, hne,
        C11.isCharacterType, alignof, C11.typesCompatible, Nat.mod_one, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live non-struct `.single` pointer (e.g. `int*`) to `void*`. -/
theorem convPtr_single_void_nonstruct_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {root : CType} {path : ObjPath} {off : Nat} {curTy : CType}
    (hte : te = te')
    (hres : resolvePath te' root path = some (off, curTy))
    (hsz_pos : sizeof te' curTy > 0)
    (hnotStruct : ∀ tag, curTy ≠ .struct tag) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m .void (.obj aid (.single root path) 0) =
        .ok (.obj aid (.single root path) 0) := by
  intro m hreq
  subst hte
  cases curTy with
  | struct tag => exact absurd rfl (hnotStruct tag)
  | _ =>
    simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos,
      C11.isCharacterType, alignof, Nat.mod_one, bind, Except.bind]
    try (intro _; split <;> first | rfl | (split <;> rfl))

/-- Parametric `ptrCmp` (`==`/`!=`) for two distinct indices in the same live domain. -/
theorem ptrCmp_same_domain_diff_idx_ok {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx1 idx2 : Nat} {di : DomainInfo} {op : BinOp}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hstride : di.stride > 0)
    (hne : idx1 ≠ idx2)
    (hle1 : idx1 ≤ di.count) (hle2 : idx2 ≤ di.count)
    (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp te m op (.obj aid dom idx1) (.obj aid dom idx2) =
        .ok (if op == .ne then 1 else 0) := by
  intro m hreq
  subst hte
  have hm_ne : idx1 * di.stride ≠ idx2 * di.stride := fun hm =>
    hne (Nat.eq_of_mul_eq_mul_right hstride hm)
  rcases hop with rfl | rfl <;>
    simp [C11.ptrCmp, C11.ptrPhysOffset, hreq, hdom, hle1, hle2, hm_ne, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live `.array` pointer to `void*`. -/
theorem convPtr_array_void_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {root elemTy : CType} {path : ObjPath} {baseOff len idx : Nat}
    (hte : te = te')
    (hres : resolvePath te' root path = some (baseOff, .array elemTy (some len)))
    (hsz_pos : sizeof te' elemTy > 0)
    (hle : idx ≤ len) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m .void (.obj aid (.array root path) idx) =
        .ok (.obj aid (.array root path) idx) := by
  intro m hreq
  subst hte
  simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos, show ¬ (idx > len) by omega,
    C11.isCharacterType, alignof, Nat.mod_one, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live `.array` pointer to a compatible type. -/
theorem convPtr_array_compat_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {root elemTy targetElem : CType} {path : ObjPath} {baseOff len idx : Nat}
    (hte : te = te')
    (hres : resolvePath te' root path = some (baseOff, .array elemTy (some len)))
    (hsz_pos : sizeof te' elemTy > 0)
    (hle : idx ≤ len)
    (hchar : C11.isCharacterType targetElem = false)
    (hal : (baseOff + idx * sizeof te' elemTy) % max 1 (alignof te' targetElem) = 0) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m targetElem (.obj aid (.array root path) idx) =
        .ok (.obj aid (.array root path) idx) := by
  intro m hreq
  subst hte
  simp [C11.convPtr, hreq, resolveDomain, hres, hsz_pos, show ¬ (idx > len) by omega,
    hchar, hal, bind, Except.bind]

/-- Parametric `convPtr` lemma for casting a live `.raw` heap allocation pointer to a single typed object. -/
theorem convPtr_raw_single_of_domain {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {sz : Nat} {targetElem : CType}
    (hte : te = te')
    (hsz_eq : sizeof te' targetElem = sz)
    (hsz_pos : sz > 0)
    (hchar : C11.isCharacterType targetElem = false) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.convPtr te m targetElem (.obj aid (.raw sz) 0) =
        .ok (.obj aid (.single targetElem []) 0) := by
  intro m hreq
  subst hte
  have hne : (sz == 0) = false := by rw [beq_eq_false_iff_ne]; omega
  simp [C11.convPtr, hreq, resolveDomain, hsz_pos, hchar, hsz_eq, hne,
    Nat.div_self hsz_pos, bind, Except.bind]

/-- Parametric `ptrCmp` lemma comparing a live object pointer against `NULL`. -/
theorem ptrCmp_obj_null_ok {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo} {op : C11.BinOp}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hle : idx ≤ di.count)
    (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp te m op (.obj aid dom idx) .null =
        .ok (if op == .ne then 1 else 0) := by
  intro m hreq
  subst hte
  rcases hop with rfl | rfl <;>
    simp [C11.ptrCmp, hreq, hdom, hle, bind, Except.bind]

/-- Parametric `ptrCmp` lemma comparing `NULL` against a live object pointer. -/
theorem ptrCmp_null_obj_ok {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo} {op : C11.BinOp}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hle : idx ≤ di.count)
    (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp te m op .null (.obj aid dom idx) =
        .ok (if op == .ne then 1 else 0) := by
  intro m hreq
  subst hte
  rcases hop with rfl | rfl <;>
    simp [C11.ptrCmp, hreq, hdom, hle, bind, Except.bind]

/-- Parametric `ptrCmp` lemma comparing two live object pointers from distinct allocations. -/
theorem ptrCmp_diff_aid_ok {te te' : TagEnv} {aid1 aid2 : AllocId} {am1 am2 : AllocMeta}
    {dom1 dom2 : C11.SubobjDomain} {idx1 idx2 : Nat} {di1 di2 : DomainInfo} {op : C11.BinOp}
    (hte : te = te')
    (hne : aid1 ≠ aid2)
    (hdom1 : resolveDomain te' dom1 = some di1)
    (hdom2 : resolveDomain te' dom2 = some di2)
    (hle1 : idx1 ≤ di1.count)
    (hle2 : idx2 ≤ di2.count)
    (hop : op = .eq ∨ op = .ne) :
    ∀ m, C11.requireLive m aid1 = .ok am1 → C11.requireLive m aid2 = .ok am2 →
      C11.ptrCmp te m op (.obj aid1 dom1 idx1) (.obj aid2 dom2 idx2) =
        .ok (if op == .ne then 1 else 0) := by
  intro m hreq1 hreq2
  subst hte
  have hpo1 : C11.ptrPhysOffset te (.obj aid1 dom1 idx1) = some (aid1, di1.base + idx1 * di1.stride) := by
    simp [C11.ptrPhysOffset, hdom1, show ¬ (idx1 > di1.count) by omega]
  have hpo2 : C11.ptrPhysOffset te (.obj aid2 dom2 idx2) = some (aid2, di2.base + idx2 * di2.stride) := by
    simp [C11.ptrPhysOffset, hdom2, show ¬ (idx2 > di2.count) by omega]
  have hbeq : (aid1 == aid2) = false := beq_false_of_ne hne
  rcases hop with rfl | rfl <;>
    simp [C11.ptrCmp, hreq1, hreq2, hpo1, hpo2, hbeq, bind, Except.bind]

/-- Parametric `memberShift` lemma for union pointers. -/
theorem memberShift_union_ok_of_lookup {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx : Nat} {di : DomainInfo}
    {root : CType} {epath : ObjPath} {tag fld : String}
    {fields : List (String × CType)} {sz al ord : Nat}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (helem : dom.elemPath idx = some (root, epath))
    (hlt : idx < di.count)
    (hty : di.elem = .union tag)
    (htag : lookupTag te' tag = some (.unionDef fields sz al))
    (hord : fields.findIdx? (fun f => f.1 == fld) = some ord) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.memberShift te m (.obj aid dom idx) tag fld =
        .ok (.obj aid (.single root (epath ++ [.field ord])) 0) := by
  intro m hreq
  subst hte
  simp [C11.memberShift, hreq, hdom, helem, show ¬ (idx ≥ di.count) by omega,
    hty, htag, hord, bind, Except.bind]

/-- Parametric `ptrDiff` lemma for two live object pointers in the same allocation and domain. -/
theorem ptrDiff_same_domain_ok {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx1 idx2 : Nat} {di : DomainInfo}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hle1 : idx1 ≤ di.count) (hle2 : idx2 ≤ di.count)
    (hr : C11.inRange C11.tPtrdiff ((idx1 : Int) - (idx2 : Int)) = true) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrDiff te m (.obj aid dom idx1) (.obj aid dom idx2) =
        .ok ((idx1 : Int) - (idx2 : Int)) := by
  intro m hreq
  subst hte
  simp [C11.ptrDiff, hreq, hdom, show ¬ (idx1 > di.count) by omega, show ¬ (idx2 > di.count) by omega, hr, bind, Except.bind]

/-- Parametric relational `ptrCmp` lemma (`<`, `<=`, `>`, `>=`) on the same allocation and domain. -/
theorem ptrCmp_rel_same_domain_ok {te te' : TagEnv} {aid : AllocId} {am : AllocMeta}
    {dom : C11.SubobjDomain} {idx1 idx2 : Nat} {di : DomainInfo} {op : C11.BinOp} {r : Int}
    (hte : te = te')
    (hdom : resolveDomain te' dom = some di)
    (hle1 : idx1 ≤ di.count) (hle2 : idx2 ≤ di.count)
    (hrel : op = .lt ∨ op = .le ∨ op = .gt ∨ op = .ge)
    (hev : C11.evalOrderOp op (idx1 : Int) (idx2 : Int) = .ok r) :
    ∀ m, C11.requireLive m aid = .ok am →
      C11.ptrCmp te m op (.obj aid dom idx1) (.obj aid dom idx2) = .ok r := by
  intro m hreq
  subst hte
  rcases hrel with rfl | rfl | rfl | rfl <;>
    simp [C11.ptrCmp, hreq, hdom, hle1, hle2, hev, bind, Except.bind]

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
