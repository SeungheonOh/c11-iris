module

public import C11Aristotle.Convert
public import C11.Iris.Rules
import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section

/-!
# Aristotle Compatibility: Exact `C2lean.Public.Vocab (IProp C11S)` Adapter

Instantiates all 18 fields of `C2lean.Public.Vocab` over `iris-lean`
propositions `IProp C11S` backed by `c11-iris`.

Supported operations:
- `points_to p τ q v` (enforces `0 < q ≤ 1`; invalid fractions yield `False`).
- `ptr_well_derived p τ` (owns `allocInfo`, fractional `lifePts`, and fractional `effTypePts`
  witnessing `validTypedAccess`).
- `representation_bytes τ v bs` (pure Lean `Prop` via `C11.Represents`).
- `strictAliasing` (`G.cfg.strictAliasing = true`).
- `array_shift`, `member_shift` (pure byte-offset structural shifts preserving canonical enclosures).
- `malloced p τ` (exclusive `C11.IrisLogic.malloced` token).
- `sizeof`, `alignof` (LP64 `Int` via `C11.sizeof` / `C11.alignof`).
- `wp_ccall`, `wp_ccall0` (direct `WP` over linked `FunDef` using `.callFn`).

Unsupported operations explicitly yield `iprop(False)`:
- `points_to_misaligned`, `errno`, `device_read`, `device_write`,
- `wp_ccall0` with `variadic = true` or any `is_const` parameter qualifier,
- `wp_ccall0_cc` for non-System V calling conventions (`.ms_abi`).
-/

namespace C11Aristotle

open Iris Iris.BI
open Iris.ProgramLogic
open C11 (TagEnv GlobalDef AllocId AllocMeta EffTypeState PtrVal LoadedVal MemByte
  Term ExecExpr Activation State Program Config Represents
  lookupFunByName)
open C11.IrisLogic (C11S C11GS C11IrisGS allocInfo lifePts effTypePts validTypedAccess
  pointsTo_split_merge)
open C2lean.Public (Vocab)

def decodeCallArgs (te : TagEnv) (globals : List GlobalDef) :
    List C11.CType → List value → Option (List C11.Val)
  | [], [] => some []
  | τ :: τs, v :: vs => do
    let v' ← valOfPublic? te globals τ v
    let vs' ← decodeCallArgs te globals τs vs
    some (v' :: vs')
  | _, _ => none

/-- Build the 18-field `C2lean.Public.Vocab (IProp C11S)` adapter. -/
@[instance_reducible]
def mkVocab {hlc : HasLC} [G : C11GS hlc C11S] : Vocab (IProp C11S) where
  wp_ccall fnName args Q :=
    match lookupFunByName G.prog fnName with
    | none => iprop(False)
    | some (_, fdef) =>
      match decodeCallArgs G.prog.tagEnv G.prog.globals (fdef.params.map Prod.snd) args with
      | none => iprop(False)
      | some vargs =>
        iprop(WP (ExecExpr.resume (.expr Activation.empty (.callFn none (vargs.map Term.val)))
                (.ofPtr (.funPtr fnName)) [])
              @ Stuckness.NotStuck; ⊤ {{ fun r => Q (valToPublic G.prog.tagEnv r) }})
  wp_ccall0 retTy paramSpecs variadic fnName args Q :=
    if variadic || paramSpecs.any (·.2) then iprop(False)
    else
      match lookupFunByName G.prog fnName, ctypeOfPublic? retTy,
            paramSpecs.mapM (fun (t, _) => ctypeOfPublic? t) with
      | some (_, fdef), some retC, some paramCs =>
        if fdef.retTy == retC && fdef.params.map Prod.snd == paramCs then
          match decodeCallArgs G.prog.tagEnv G.prog.globals paramCs args with
          | none => iprop(False)
          | some vargs =>
            iprop(WP (ExecExpr.resume
                    (.expr Activation.empty (.callFn (some (retC, paramCs)) (vargs.map Term.val)))
                    (.ofPtr (.funPtr fnName)) [])
                  @ Stuckness.NotStuck; ⊤ {{ fun r => Q (valToPublic G.prog.tagEnv r) }})
        else iprop(False)
      | _, _, _ => iprop(False)
  wp_ccall0_cc _cc _retTy _paramSpecs _variadic _fnName _args _Q :=
    iprop(False)
  points_to ov τ q lv :=
    match ov, ctypeOfPublic? τ, publicFrac? q with
    | .OVpointer pv, some τ', some (.own q') =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
            loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
      | some p', some lv' =>
        C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
      | _, _ => iprop(False)
    | _, _, _ => iprop(False)
  points_to_misaligned _ _ _ _ :=
    iprop(False)
  ptr_well_derived ov τ :=
    match ov, ctypeOfPublic? τ with
    | .OVpointer pv, some τ' =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv with
      | some p' =>
        iprop(∃ (q : Qp) (aid : AllocId) (off : Nat) (am : AllocMeta) (Eeff : EffTypeState),
          ⌜validTypedAccess G.prog.tagEnv am Eeff p' τ' aid off⌝ ∗
          allocInfo (GF := C11S) aid am ∗
          lifePts (GF := C11S) aid (.own q) .live ∗
          effTypePts (GF := C11S) aid off (C11.sizeof G.prog.tagEnv τ') (.own q) Eeff)
      | none => iprop(False)
    | _, _ => iprop(False)
  representation_bytes τ v bs :=
    match ctypeOfPublic? τ, bs with
    | some τ', .LVspecified (.OVarray bvals) =>
      match loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' v with
      | some lv' =>
        ∃ mbs : List MemByte,
          bvals = mbs.map (memByteToPublic G.prog.tagEnv) ∧
          Represents G.prog.tagEnv τ' mbs lv'
      | none => False
    | _, _ => False
  strictAliasing := G.cfg.strictAliasing = true
  array_shift := publicArrayShift G.prog.tagEnv
  member_shift := publicMemberShift G.prog.tagEnv
  malloced ov τ :=
    match ov, ctypeOfPublic? τ with
    | .OVpointer pv, some τ' =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv with
      | some p' => C11.IrisLogic.malloced (GF := C11S) p' τ'
      | none => iprop(False)
    | _, _ => iprop(False)
  errno := iprop(False)
  device_read _ _ _ := iprop(False)
  device_write _ _ _ _ := iprop(False)
  sizeof τ :=
    match ctypeOfPublic? τ with
    | some τ' => Int.ofNat (C11.sizeof G.prog.tagEnv τ')
    | none => 0
  alignof τ :=
    match ctypeOfPublic? τ with
    | some τ' => Int.ofNat (C11.alignof G.prog.tagEnv τ')
    | none => 1
  libCSpecs := True
  libCIOSpecs := False

theorem public_points_to_zero_false {hlc : HasLC} [G : C11GS hlc C11S]
    (ov : object_value) (τ : Ctype.ctype) (lv : loaded_value) :
    (mkVocab (G := G)).points_to ov τ 0 lv = iprop(False) := by
  change (match ov, ctypeOfPublic? τ, publicFrac? 0 with
    | .OVpointer pv, some τ', some (.own q') =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
            loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
      | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
      | _, _ => iprop(False)
    | _, _, _ => iprop(False)) = iprop(False)
  rw [publicFrac_zero_none]
  cases ov <;> cases ctypeOfPublic? τ <;> rfl

theorem public_points_to_gt_one_false {hlc : HasLC} [G : C11GS hlc C11S]
    (ov : object_value) (τ : Ctype.ctype) (q : ℚ) (hq : 1 < q) (lv : loaded_value) :
    (mkVocab (G := G)).points_to ov τ q lv = iprop(False) := by
  change (match ov, ctypeOfPublic? τ, publicFrac? q with
    | .OVpointer pv, some τ', some (.own q') =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
            loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
      | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
      | _, _ => iprop(False)
    | _, _, _ => iprop(False)) = iprop(False)
  rw [publicFrac_gt_one_none hq]
  cases ov <;> cases ctypeOfPublic? τ <;> rfl

theorem public_points_to_neg_false {hlc : HasLC} [G : C11GS hlc C11S]
    (ov : object_value) (τ : Ctype.ctype) (q : ℚ) (hq : q < 0) (lv : loaded_value) :
    (mkVocab (G := G)).points_to ov τ q lv = iprop(False) := by
  change (match ov, ctypeOfPublic? τ, publicFrac? q with
    | .OVpointer pv, some τ', some (.own q') =>
      match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
            loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
      | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
      | _, _ => iprop(False)
    | _, _, _ => iprop(False)) = iprop(False)
  rw [publicFrac_neg_none hq]
  cases ov <;> cases ctypeOfPublic? τ <;> rfl

/-- Fractional splitting and merging of `Vocab.points_to`, bridging `C11.IrisLogic.pointsTo_split_merge`. -/
theorem public_points_to_split_merge {hlc : HasLC} [G : C11GS hlc C11S]
    (pv : pointer_value) (τ : Ctype.ctype) (lv : loaded_value)
    (q r : ℚ) (hq : 0 < q) (hr : 0 < r) (hsum : q + r ≤ 1)
    {τ' : C11.CType} (hτ : ctypeOfPublic? τ = some τ')
    {p' : PtrVal} (hp : ptrOfPublic? G.prog.tagEnv G.prog.globals pv = some p')
    {lv' : LoadedVal} (hlv : loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv = some lv') :
    let S := mkVocab (G := G)
    S.points_to (.OVpointer pv) τ (q + r) lv ⊣⊢
      S.points_to (.OVpointer pv) τ q lv ∗ S.points_to (.OVpointer pv) τ r lv := by
  have hqle : q ≤ 1 := le_trans (le_add_of_nonneg_right hr.le) hsum
  have hrle : r ≤ 1 := le_trans (le_add_of_nonneg_left hq.le) hsum
  have hpos : 0 < q + r := add_pos hq hr
  have hfq : publicFrac? q = some (.own ⟨q, hq⟩) := publicFrac_pos_le_one hq hqle
  have hfr : publicFrac? r = some (.own ⟨r, hr⟩) := publicFrac_pos_le_one hr hrle
  have hfs : publicFrac? (q + r) = some (.own ⟨q + r, hpos⟩) := publicFrac_pos_le_one hpos hsum
  have hqp : (⟨q + r, hpos⟩ : Qp) = ⟨q, hq⟩ + ⟨r, hr⟩ := rfl
  change (match (object_value.OVpointer pv), ctypeOfPublic? τ, publicFrac? (q + r) with
      | .OVpointer pv, some τ', some (.own q') =>
        match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
              loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
        | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
        | _, _ => iprop(False)
      | _, _, _ => iprop(False)) ⊣⊢
    (match (object_value.OVpointer pv), ctypeOfPublic? τ, publicFrac? q with
      | .OVpointer pv, some τ', some (.own q') =>
        match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
              loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
        | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
        | _, _ => iprop(False)
      | _, _, _ => iprop(False)) ∗
    (match (object_value.OVpointer pv), ctypeOfPublic? τ, publicFrac? r with
      | .OVpointer pv, some τ', some (.own q') =>
        match ptrOfPublic? G.prog.tagEnv G.prog.globals pv,
              loadedValOfPublic? G.prog.tagEnv G.prog.globals τ' lv with
        | some p', some lv' => C11.IrisLogic.pointsTo (GF := C11S) p' τ' q' lv'
        | _, _ => iprop(False)
      | _, _, _ => iprop(False))
  simp only [hτ, hfq, hfr, hfs, hp, hlv, hqp]
  exact pointsTo_split_merge (GF := C11S) p' τ' lv' ⟨q, hq⟩ ⟨r, hr⟩

end C11Aristotle
