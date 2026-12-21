module

public import C2lean.Public
public import C11.Iris.State
public import Iris.Algebra.Frac
import Mathlib.Algebra.Order.Ring.Rat

@[expose] public section

/-!
# Aristotle Compatibility: Lossless Value, Type, Pointer & Fraction Conversions

Provides exact conversions between the `C2lean.Public` data types
(`allocation_id`, `provenance`, `pointer_value`, `object_value`, `loaded_value`,
`value`, `Ctype.ctype`, `ℚ`) and `c11-iris` types (`AllocId`, `PtrVal`,
`ObjVal`, `LoadedVal`, `Val`, `CType`, `DFrac`).

Key guarantees:
- `publicFrac?` checks both `0 < q` and `q ≤ 1`; `0`, negative, and `> 1` return `none`
  (mapped to BI `False` in `mkVocab`, never to `.discard`).
- `allocIdToPublic` / `allocIdOfPublic?` is injective (`stack n ↦ 2n`, `heap n ↦ 2n + 1`).
- `ptrToPublic` / `ptrOfPublic?` stores physical **byte offsets** in `Prov_some` and
  preserves exact `SubobjDomain` (including `.fam`) via a canonical enclosure encoding,
  while validating exact byte-offset divisibility on decode.
- `memByteToPublic` preserves `OVpointer_fragment` for representation bytes.
- `loadedValOfPublic?` is fuel-bounded and decodes integers, `.byte`, pointers, arrays,
  structs, unions, and unspecified values.
-/

namespace C11Aristotle

open Iris
open C11 (Signedness IntRank IntType Qualifiers CType CParams TagEnv GlobalDef
  tBool tChar tSChar tUChar tShort tUShort tInt tUInt tLong tULong
  AllocId PathStep ObjPath SubobjDomain PtrVal MemByte ObjVal LoadedVal Val
  sizeof alignof lookupField lookupTag resolveDomain initialDeclaredPtr typeDepth)

-- =========================================================================
-- 1. Fractional Permission Conversion (0 < q ≤ 1)
-- =========================================================================

/-- Convert a public rational permission `q : ℚ` to Iris `DFrac`.
    Strictly enforces `0 < q ∧ q ≤ 1`. Zero, negative, and `> 1` return `none`. -/
def publicFrac? (q : ℚ) : Option DFrac :=
  if hpos : 0 < q then
    if q ≤ 1 then
      some (.own ⟨q, hpos⟩)
    else
      none
  else
    none

theorem publicFrac_zero_none : publicFrac? 0 = none := by
  simp [publicFrac?]

theorem publicFrac_neg_none {q : ℚ} (h : q < 0) : publicFrac? q = none := by
  have hn : ¬ (0 < q) := lt_asymm h
  simp [publicFrac?, hn]

theorem publicFrac_gt_one_none {q : ℚ} (h : 1 < q) : publicFrac? q = none := by
  have hpos : 0 < q := lt_trans (by decide : (0 : ℚ) < 1) h
  have hnot : ¬ (q ≤ 1) := not_le_of_gt h
  simp [publicFrac?, hpos, hnot]

theorem publicFrac_pos_le_one {q : ℚ} (hpos : 0 < q) (hle : q ≤ 1) :
    publicFrac? q = some (.own ⟨q, hpos⟩) := by
  simp [publicFrac?, hpos, hle]

theorem publicFrac_valid {q : ℚ} {dq : DFrac} (h : publicFrac? q = some dq) :
    ∃ (q' : Qp), dq = .own q' ∧ q'.val = q ∧ 0 < q ∧ q ≤ 1 := by
  unfold publicFrac? at h
  split at h
  · rename_i hpos
    split at h
    · rename_i hle
      injection h with heq
      exact ⟨⟨q, hpos⟩, heq.symm, rfl, hpos, hle⟩
    · cases h
  · cases h

-- =========================================================================
-- 2. Injective Allocation ID Conversion (stack n ↦ 2n, heap n ↦ 2n + 1)
-- =========================================================================

def allocIdToPublic : AllocId → allocation_id
  | .global s => .AllocId_global s
  | .stack n  => .AllocId_dynamic (2 * n)
  | .heap n   => .AllocId_dynamic (2 * n + 1)

def allocIdOfPublic? : allocation_id → Option AllocId
  | .AllocId_global s        => some (.global s)
  | .AllocId_dynamic d       =>
    if d % 2 == 0 then some (.stack (d / 2)) else some (.heap (d / 2))
  | .AllocId_threadLocal _ _ => none

theorem decode_encode_allocId (aid : AllocId) :
    allocIdOfPublic? (allocIdToPublic aid) = some aid := by
  cases aid with
  | global s => rfl
  | stack n => simp [allocIdToPublic, allocIdOfPublic?]
  | heap n =>
    simp [allocIdToPublic, allocIdOfPublic?]
    omega

theorem allocIdToPublic_injective {a1 a2 : AllocId}
    (h : allocIdToPublic a1 = allocIdToPublic a2) : a1 = a2 := by
  have h1 := congrArg allocIdOfPublic? h
  rw [decode_encode_allocId, decode_encode_allocId] at h1
  injection h1

-- =========================================================================
-- 3. Integer & C Type Conversion (LP64 supported subset)
-- =========================================================================

def intTypeToPublic (τi : IntType) : Ctype.integerType :=
  match τi.signedness, τi.rank, τi.isPlainChar with
  | _, .bool, _             => .Bool
  | .signed, .char, true    => .Char
  | .unsigned, .char, true  => .CharUnsigned
  | .signed, .char, false   => .Signed .Ichar
  | .unsigned, .char, false => .Unsigned .Ichar
  | .signed, .short, _      => .Signed .Short
  | .unsigned, .short, _    => .Unsigned .Short
  | .signed, .int, _        => .Signed .Int_
  | .unsigned, .int, _      => .Unsigned .Int_
  | .signed, .long, _       => .Signed .Long
  | .unsigned, .long, _     => .Unsigned .Long
  | .signed, .longLong, _   => .Signed .LongLong
  | .unsigned, .longLong, _ => .Unsigned .LongLong

def intTypeOfPublic? : Ctype.integerType → Option IntType
  | .Bool               => some tBool
  | .Char               => some tChar
  | .CharUnsigned       => some ⟨.unsigned, .char, true⟩
  | .Signed .Ichar      => some tSChar
  | .Unsigned .Ichar    => some tUChar
  | .Signed .Short      => some tShort
  | .Unsigned .Short    => some tUShort
  | .Signed .Int_       => some tInt
  | .Unsigned .Int_     => some tUInt
  | .Signed .Long       => some tLong
  | .Unsigned .Long     => some tULong
  | .Signed .LongLong   => some ⟨.signed, .longLong, false⟩
  | .Unsigned .LongLong => some ⟨.unsigned, .longLong, false⟩
  | .Size_t             => some tULong
  | .Ptrdiff_t          => some tLong
  | .Signed .Intptr_t   => some tLong
  | .Unsigned .Intptr_t => some tULong
  | _                   => none

def supportedIntType (τi : IntType) : Bool :=
  match τi.signedness, τi.rank, τi.isPlainChar with
  | .unsigned, .bool, false => true
  | .signed, .char, _       => true
  | .unsigned, .char, _     => true
  | _, .short, false        => true
  | _, .int, false          => true
  | _, .long, false         => true
  | _, .longLong, false     => true
  | _, _, _                 => false

theorem decode_encode_intType (τi : IntType) (hsup : supportedIntType τi = true) :
    intTypeOfPublic? (intTypeToPublic τi) = some τi := by
  cases τi with
  | mk s r pc =>
    cases s <;> cases r <;> cases pc <;> simp [supportedIntType] at hsup <;> rfl

mutual
  def ctypeToPublic : CType → Ctype.ctype
    | .void              => .Void
    | .int τi            => .Basic (.Integer (intTypeToPublic τi))
    | .array elem len    => .Array_ (ctypeToPublic elem) (len.map Int.ofNat)
    | .ptr _ pt          => .Pointer (ctypeToPublic pt)
    | .fn ret ps var     => .Function (ctypeToPublic ret) (cparamsToPublic ps) var
    | .struct tag        => .Struct tag
    | .union tag         => .Union tag
    | .byte              => .Byte

  def cparamsToPublic : CParams → Ctype.cparamtypes
    | .nil => .nil
    | .cons ty rest => .cons (ctypeToPublic ty) false (cparamsToPublic rest)
end

mutual
  /-- Convert public `Ctype.ctype` to `C11.CType` on the supported LP64 subset. -/
  def ctypeOfPublic? : Ctype.ctype → Option CType
    | .Void => some .void
    | .Byte => some .byte
    | .Basic (.Integer it) => (intTypeOfPublic? it).map .int
    | .Array_ elem len => do
      let e ← ctypeOfPublic? elem
      match len with
      | none => some (.array e none)
      | some n => if n ≥ 0 then some (.array e (some n.toNat)) else none
    | .Pointer pt => (ctypeOfPublic? pt).map (.ptr {})
    | .Function ret ps var => do
      let r ← ctypeOfPublic? ret
      let ps' ← cparamsOfPublic? ps
      some (.fn r ps' var)
    | .Struct tag => some (.struct tag)
    | .Union tag => some (.union tag)
    | _ => none

  def cparamsOfPublic? : Ctype.cparamtypes → Option CParams
    | .nil => some .nil
    | .cons ty _ rest => do
      let t ← ctypeOfPublic? ty
      let r ← cparamsOfPublic? rest
      some (.cons t r)
end

def isUnqualPtr : Qualifiers → Bool
  | ⟨false, false, false⟩ => true
  | _ => false

mutual
  def supportedCType : CType → Bool
    | .void => true
    | .int τi => supportedIntType τi
    | .array elem _ => supportedCType elem
    | .ptr q pt => isUnqualPtr q && supportedCType pt
    | .fn ret ps _ => supportedCType ret && supportedCParams ps
    | .struct _ => true
    | .union _ => true
    | .byte => true

  def supportedCParams : CParams → Bool
    | .nil => true
    | .cons ty rest => supportedCType ty && supportedCParams rest
end

mutual
  theorem decode_encode_ctype (τ : CType) (hsup : supportedCType τ = true) :
      ctypeOfPublic? (ctypeToPublic τ) = some τ := by
    cases τ with
    | void => rfl
    | byte => rfl
    | int τi =>
      simp only [supportedCType] at hsup
      simp [ctypeToPublic, ctypeOfPublic?, decode_encode_intType τi hsup]
    | array elem len =>
      simp only [supportedCType] at hsup
      cases len with
      | none => simp [ctypeToPublic, ctypeOfPublic?, decode_encode_ctype elem hsup]
      | some n => simp [ctypeToPublic, ctypeOfPublic?, decode_encode_ctype elem hsup]
    | ptr q pt =>
      simp only [supportedCType, Bool.and_eq_true] at hsup
      have hq : q = {} := by
        cases q with
        | mk c v r => cases c <;> cases v <;> cases r <;> simp [isUnqualPtr] at hsup ⊢
      subst hq
      simp [ctypeToPublic, ctypeOfPublic?, decode_encode_ctype pt hsup.2]
    | fn ret ps var =>
      simp only [supportedCType, Bool.and_eq_true] at hsup
      simp [ctypeToPublic, ctypeOfPublic?, decode_encode_ctype ret hsup.1,
        decode_encode_cparams ps hsup.2]
    | struct tag => rfl
    | union tag => rfl

  theorem decode_encode_cparams (ps : CParams) (hsup : supportedCParams ps = true) :
      cparamsOfPublic? (cparamsToPublic ps) = some ps := by
    cases ps with
    | nil => rfl
    | cons ty rest =>
      simp only [supportedCParams, Bool.and_eq_true] at hsup
      simp [cparamsToPublic, cparamsOfPublic?, decode_encode_ctype ty hsup.1,
        decode_encode_cparams rest hsup.2]
end

-- =========================================================================
-- 4. Canonical Pointer & Subobject-Domain Conversion (Byte Offsets)
-- =========================================================================

def encodePathStep : PathStep → Ctype.ctype × Int
  | .field ord => (.Void, Int.ofNat (2 * ord))
  | .index i   => (.Void, Int.ofNat (2 * i + 1))

def decodePathStep? : Ctype.ctype × Int → Option PathStep
  | (.Void, k) =>
    if k ≥ 0 then
      let n := k.toNat
      if n % 2 == 0 then some (.field (n / 2)) else some (.index (n / 2))
    else none
  | _ => none

theorem decode_encode_pathStep (s : PathStep) :
    decodePathStep? (encodePathStep s) = some s := by
  cases s with
  | field ord =>
    unfold encodePathStep decodePathStep?
    dsimp only
    have h1 : Int.ofNat (2 * ord) ≥ 0 := Int.natCast_nonneg _
    have h2 : (Int.ofNat (2 * ord)).toNat = 2 * ord := Int.toNat_natCast _
    rw [ite_eq_left h1, h2]
    have hmod : ((2 * ord) % 2 == 0) = true := by
      simp [Nat.mul_mod_right]
    have hdiv : (2 * ord) / 2 = ord := by omega
    rw [ite_eq_left hmod, hdiv]
  | index i =>
    unfold encodePathStep decodePathStep?
    dsimp only
    have h1 : Int.ofNat (2 * i + 1) ≥ 0 := Int.natCast_nonneg _
    have h2 : (Int.ofNat (2 * i + 1)).toNat = 2 * i + 1 := Int.toNat_natCast _
    rw [ite_eq_left h1, h2]
    have hmod : ¬ (((2 * i + 1) % 2 == 0) = true) := by
      intro h; have := beq_iff_eq.mp h; omega
    have hdiv : (2 * i + 1) / 2 = i := by omega
    rw [ite_eq_right hmod, hdiv]

def encodePath : ObjPath → List (Ctype.ctype × Int)
  | [] => []
  | s :: rest => encodePathStep s :: encodePath rest

def decodePath? : List (Ctype.ctype × Int) → Option ObjPath
  | [] => some []
  | e :: rest => do
    let s ← decodePathStep? e
    let r ← decodePath? rest
    some (s :: r)

theorem decode_encode_path (p : ObjPath) :
    decodePath? (encodePath p) = some p := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    simp [encodePath, decodePath?, decode_encode_pathStep, ih]

def encodeDomain : SubobjDomain → List (Ctype.ctype × Int)
  | .single root path        => (ctypeToPublic root, 0) :: encodePath path
  | .array root path         => (ctypeToPublic root, 1) :: encodePath path
  | .repr root path          => (ctypeToPublic root, 2) :: encodePath path
  | .raw size                => [(.Void, Int.ofNat (size + 3))]
  | .fam root path elem cnt  => (ctypeToPublic root, -1) :: (ctypeToPublic elem, Int.ofNat cnt) :: encodePath path

def decodeDomain? : List (Ctype.ctype × Int) → Option SubobjDomain
  | [(r, k)] =>
    if k == 0 then do let root ← ctypeOfPublic? r; some (.single root [])
    else if k == 1 then do let root ← ctypeOfPublic? r; some (.array root [])
    else if k == 2 then do let root ← ctypeOfPublic? r; some (.repr root [])
    else if r == .Void && k ≥ 3 then some (.raw (k.toNat - 3))
    else none
  | (r, k) :: (e, cnt) :: rest =>
    if k == -1 then
      if cnt ≥ 0 then do
        let root ← ctypeOfPublic? r
        let elem ← ctypeOfPublic? e
        let path ← decodePath? rest
        some (.fam root path elem cnt.toNat)
      else none
    else if k == 0 then do
      let root ← ctypeOfPublic? r
      let path ← decodePath? ((e, cnt) :: rest)
      some (.single root path)
    else if k == 1 then do
      let root ← ctypeOfPublic? r
      let path ← decodePath? ((e, cnt) :: rest)
      some (.array root path)
    else if k == 2 then do
      let root ← ctypeOfPublic? r
      let path ← decodePath? ((e, cnt) :: rest)
      some (.repr root path)
    else none
  | [] => none

def supportedDomain : SubobjDomain → Bool
  | .single root _ | .array root _ | .repr root _ => supportedCType root
  | .fam root _ elem _ => supportedCType root && supportedCType elem
  | .raw _ => true

theorem decode_encode_domain (d : SubobjDomain) (hsup : supportedDomain d = true) :
    decodeDomain? (encodeDomain d) = some d := by
  cases d with
  | single root path =>
    cases path with
    | nil => simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup]
    | cons s rest =>
      simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup,
        decodePath?, decode_encode_pathStep, decode_encode_path]
  | array root path =>
    cases path with
    | nil => simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup]
    | cons s rest =>
      simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup,
        decodePath?, decode_encode_pathStep, decode_encode_path]
  | repr root path =>
    cases path with
    | nil => simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup]
    | cons s rest =>
      simp [encodeDomain, encodePath, decodeDomain?, decode_encode_ctype root hsup,
        decodePath?, decode_encode_pathStep, decode_encode_path]
  | fam root path elem cnt =>
    simp only [supportedDomain, Bool.and_eq_true] at hsup
    simp [encodeDomain, decodeDomain?, decode_encode_ctype root hsup.1,
      decode_encode_ctype elem hsup.2, decode_encode_path]
  | raw size =>
    simp [encodeDomain, decodeDomain?]
    have h0 : ¬ ((size : Int) + 3 = 0) := by omega
    have h1 : ¬ ((size : Int) + 3 = 1) := by omega
    have h2 : ¬ ((size : Int) + 3 = 2) := by omega
    have hto : ((size : Int) + 3).toNat - 3 = size := by omega
    simp [h0, h1, h2, hto]

/-- Encode a `C11.PtrVal` into `pointer_value` storing the physical **byte offset**
    from the allocation base inside `Prov_some`. -/
def ptrToPublic (te : TagEnv) : PtrVal → pointer_value
  | .null            => .PVnull
  | .obj aid dom idx =>
    let byteOff := match resolveDomain te dom with
      | some di => di.base + idx * di.stride
      | none    => idx
    .PVloc (.Prov_some (allocIdToPublic aid) (Int.ofNat byteOff) (encodeDomain dom))
  | .funPtr name     => .PVfunptr name
  | .wild addr       =>
    if h : 0 < addr ∧ addr < 18446744073709551616 then
      .PVloc (.Prov_empty ⟨Int.ofNat addr,
        ⟨Int.ofNat_lt.mpr h.1, Int.ofNat_lt.mpr h.2⟩⟩)
    else
      .PVnull

/-- Decode a public `pointer_value` into `C11.PtrVal`, resolving bare global pointers
    via `globals` and enforcing exact byte-offset divisibility by the domain stride. -/
def ptrOfPublic? (te : TagEnv) (globals : List GlobalDef) : pointer_value → Option PtrVal
  | .PVnull => some .null
  | .PVfunptr name => some (.funPtr name)
  | .PVloc (.Prov_empty a) => some (.wild a.val.toNat)
  | .PVloc (.Prov_some (.AllocId_global name) off []) =>
    if off == 0 then
      (globals.find? (fun g => g.name == name)).map (fun g => initialDeclaredPtr (.global name) g.ty)
    else none
  | .PVloc (.Prov_some aid off encs) => do
    let a ← allocIdOfPublic? aid
    let d ← decodeDomain? encs
    let di ← resolveDomain te d
    if off ≥ 0 && di.stride > 0 then
      let b := off.toNat
      if b ≥ di.base && (b - di.base) % di.stride == 0 then
        some (.obj a d ((b - di.base) / di.stride))
      else none
    else none
  | .PVloc (.Prov_int _ _) => none

theorem decode_encode_pointer_obj (te : TagEnv) (globals : List GlobalDef)
    (aid : AllocId) (dom : SubobjDomain) (idx : Nat)
    (hsup : supportedDomain dom = true)
    (hres : ∃ di, resolveDomain te dom = some di ∧ di.stride > 0) :
    ptrOfPublic? te globals (ptrToPublic te (.obj aid dom idx)) = some (.obj aid dom idx) := by
  obtain ⟨di, hdi, hstr⟩ := hres
  have hne : encodeDomain dom ≠ [] := by cases dom <;> simp [encodeDomain]
  have hbody : (match resolveDomain te dom with
      | some di => di.base + idx * di.stride
      | none => idx) = di.base + idx * di.stride := by rw [hdi]
  have hsub : di.base + idx * di.stride - di.base = idx * di.stride := Nat.add_sub_cancel_left _ _
  have hmod : (idx * di.stride) % di.stride = 0 := Nat.mul_mod_left idx di.stride
  have hdiv : (idx * di.stride) / di.stride = idx := Nat.mul_div_cancel idx hstr
  have hmatch : ptrOfPublic? te globals
      (.PVloc (.Prov_some (allocIdToPublic aid) (Int.ofNat (di.base + idx * di.stride)) (encodeDomain dom))) =
      (do
        let a ← allocIdOfPublic? (allocIdToPublic aid)
        let d ← decodeDomain? (encodeDomain dom)
        let di' ← resolveDomain te d
        if Int.ofNat (di.base + idx * di.stride) ≥ 0 && di'.stride > 0 then
          let b := (Int.ofNat (di.base + idx * di.stride)).toNat
          if b ≥ di'.base && (b - di'.base) % di'.stride == 0 then
            some (.obj a d ((b - di'.base) / di'.stride))
          else none
        else none) := by
    cases aid with
    | global name =>
      cases hdom : encodeDomain dom with
      | nil => exact absurd hdom hne
      | cons hd tl => rfl
    | stack _ => rfl
    | heap _ => rfl
  simp only [ptrToPublic, hbody]
  rw [hmatch, decode_encode_allocId, decode_encode_domain dom hsup]
  dsimp only [bind, Option.bind]
  rw [hdi]
  have h0 : (0 : Int) ≤ ↑(di.base + idx * di.stride) := Int.natCast_nonneg _
  have hto : (↑(di.base + idx * di.stride) : Int).toNat = di.base + idx * di.stride := Int.toNat_natCast _
  have hle : di.base ≤ di.base + idx * di.stride := Nat.le_add_right _ _
  simp only [Int.ofNat_eq_natCast, h0, hstr, hto, hle, hsub, hmod, hdiv,
    decide_true, Bool.and_self, ↓reduceIte, beq_self_eq_true, Nat.zero_lt_of_ne_zero]

theorem decode_encode_pointer_null (te : TagEnv) (globals : List GlobalDef) :
    ptrOfPublic? te globals (ptrToPublic te .null) = some .null := rfl

theorem decode_encode_pointer_funPtr (te : TagEnv) (globals : List GlobalDef) (nm : String) :
    ptrOfPublic? te globals (ptrToPublic te (.funPtr nm)) = some (.funPtr nm) := rfl

-- =========================================================================
-- 5. Object Value, Loaded Value & Value Conversions
-- =========================================================================

mutual
  def objValToPublic (te : TagEnv) : ObjVal → object_value
    | .int _ n        => .OVinteger n
    | .ptr p          => .OVpointer (ptrToPublic te p)
    | .array xs       => .OVarray (loadedListToPublic te xs)
    | .struct xs      => .OVstruct (loadedListToPublic te xs)
    | .union act v    => .OVunion act (loadedValToPublic te v)

  def loadedValToPublic (te : TagEnv) : LoadedVal → loaded_value
    | .specified v    => .LVspecified (objValToPublic te v)
    | .unspecified τ  => .LVunspecified (ctypeToPublic τ)

  def loadedListToPublic (te : TagEnv) : List LoadedVal → List loaded_value
    | [] => []
    | x :: xs => loadedValToPublic te x :: loadedListToPublic te xs
end

/-- Convert a `MemByte` (including provenance-preserving pointer fragments)
    into the corresponding public `loaded_value` representation byte. -/
def memByteToPublic (te : TagEnv) : MemByte → loaded_value
  | .byte b        => .LVspecified (.OVinteger b.toNat)
  | .ptrFrag p idx => .LVspecified (.OVpointer_fragment (ptrToPublic te p) idx)
  | .unspec        => .LVunspecified (ctypeToPublic (.int tUChar))

/-- Fuel-bounded, type-directed decoding of public `loaded_value` to `C11.LoadedVal`. -/
def loadedValOfPublicAux (te : TagEnv) (globals : List GlobalDef) :
    Nat → CType → loaded_value → Option LoadedVal
  | 0, _, _ => none
  | _ + 1, _, .LVunspecified τ' => (ctypeOfPublic? τ').map .unspecified
  | _ + 1, .int τi, .LVspecified (.OVinteger n) =>
    if C11.inRange τi n then some (.specified (.int τi n)) else none
  | _ + 1, .byte, .LVspecified (.OVinteger n) =>
    if C11.inRange tUChar n then some (.specified (.int tUChar n)) else none
  | _ + 1, .ptr _ _, .LVspecified (.OVpointer p) =>
    (ptrOfPublic? te globals p).map (fun p' => .specified (.ptr p'))
  | f + 1, .array elem (some n), .LVspecified (.OVarray vs) =>
    if vs.length == n then
      (vs.mapM (loadedValOfPublicAux te globals f elem)).map (fun ls => .specified (.array ls))
    else none
  | f + 1, .struct tag, .LVspecified (.OVstruct vs) =>
    match lookupTag te tag with
    | some (.structDef fields _ _ _) =>
      if vs.length == fields.length then
        let pair := List.zip fields vs
        (pair.mapM (fun ((fd : C11.FieldDef), v) => loadedValOfPublicAux te globals f fd.ty v)).map
          (fun ls => .specified (.struct ls))
      else none
    | _ => none
  | f + 1, .union tag, .LVspecified (.OVunion act v) =>
    match lookupTag te tag with
    | some (.unionDef fields _ _) =>
      match fields.find? (fun (nm, _) => nm == act) with
      | some (_, fty) =>
        (loadedValOfPublicAux te globals f fty v).map (fun lv => .specified (.union act lv))
      | none => none
    | _ => none
  | _, _, _ => none

/-- Type-directed decoding of public `loaded_value` to `C11.LoadedVal`. -/
def loadedValOfPublic? (te : TagEnv) (globals : List GlobalDef)
    (τ : CType) (lv : loaded_value) : Option LoadedVal :=
  loadedValOfPublicAux te globals (typeDepth te τ + 1) τ lv

theorem decode_encode_loaded_int (te : TagEnv) (globals : List GlobalDef)
    (τi : IntType) (n : Int) (hrange : C11.inRange τi n = true) :
    loadedValOfPublic? te globals (.int τi) (loadedValToPublic te (.specified (.int τi n))) =
      some (.specified (.int τi n)) := by
  simp [loadedValOfPublic?, loadedValOfPublicAux, loadedValToPublic, objValToPublic, typeDepth,
    C11.typeDepthAux, hrange]

theorem decode_encode_loaded_ptr (te : TagEnv) (globals : List GlobalDef)
    (q : Qualifiers) (pt : CType) (aid : AllocId) (dom : SubobjDomain) (idx : Nat)
    (hsup : supportedDomain dom = true)
    (hres : ∃ di, resolveDomain te dom = some di ∧ di.stride > 0) :
    loadedValOfPublic? te globals (.ptr q pt)
      (loadedValToPublic te (.specified (.ptr (.obj aid dom idx)))) =
      some (.specified (.ptr (.obj aid dom idx))) := by
  simp [loadedValOfPublic?, loadedValOfPublicAux, loadedValToPublic, objValToPublic, typeDepth,
    C11.typeDepthAux, decode_encode_pointer_obj te globals aid dom idx hsup hres]

def valToPublic (te : TagEnv) : Val → value
  | .unit      => .Vunit
  | .loaded lv => .Vloaded (loadedValToPublic te lv)
  | .tuple vs  => .Vtuple (vs.map (valToPublic te))

def valOfPublic? (te : TagEnv) (globals : List GlobalDef) (τ : CType) : value → Option Val
  | .Vunit      => some .unit
  | .Vloaded lv => (loadedValOfPublic? te globals τ lv).map .loaded
  | _           => none

-- =========================================================================
-- 6. Pure Structural Pointer Shifts (Byte Offsets)
-- =========================================================================

/-- Shift a public pointer by `k` elements of type `τ`, advancing its byte offset
    by `k * sizeof te τ`. -/
def publicArrayShift (te : TagEnv) (p : object_value) (τ : Ctype.ctype) (k : object_value) :
    object_value :=
  match p, k with
  | .OVpointer (.PVloc (.Prov_some aid off encs)), .OVinteger idx =>
    let stride := match ctypeOfPublic? τ with
      | some τ' => sizeof te τ'
      | none    => 1
    .OVpointer (.PVloc (.Prov_some aid (off + idx * Int.ofNat stride) encs))
  | _, _ => p

/-- Shift a public struct or union pointer to member `fld` of tag `tag`, advancing
    its byte offset by the field's layout offset and refining the canonical enclosure.
    Handles `.single` and `.array` base domains (including `&a[i].field`). -/
def publicMemberShift (te : TagEnv) (p : object_value) (tag fld : String) : object_value :=
  match p with
  | .OVpointer (.PVloc (.Prov_some aid off encs)) =>
    if off < 0 then p
    else
      match decodeDomain? encs with
      | none => p
      | some dom =>
        match resolveDomain te dom with
        | none => p
        | some di =>
          let b := off.toNat
          let basePath? : Option (CType × ObjPath) :=
            match dom with
            | .single root path =>
              if b == di.base then some (root, path) else none
            | .array root path =>
              if di.stride > 0 && b ≥ di.base && (b - di.base) % di.stride == 0 then
                some (root, path ++ [.index ((b - di.base) / di.stride)])
              else none
            | _ => none
          match basePath? with
          | none => p
          | some (root, bp) =>
            match lookupTag te tag with
            | some (.structDef fields fam _ _) =>
              match C11.findFieldOrd fields fld with
              | some (ord, fd) =>
                .OVpointer (.PVloc (.Prov_some aid (off + Int.ofNat fd.offset)
                  (encodeDomain (.single root (bp ++ [.field ord])))))
              | none =>
                match fam with
                | some (famName, elemTy, famOff) =>
                  if famName == fld then
                    .OVpointer (.PVloc (.Prov_some aid (off + Int.ofNat famOff)
                      (encodeDomain (.fam root (bp ++ [.field fields.length]) elemTy 0))))
                  else p
                | none => p
            | some (.unionDef fields _ _) =>
              match fields.findIdx? (fun f => f.1 == fld) with
              | some ord =>
                .OVpointer (.PVloc (.Prov_some aid off
                  (encodeDomain (.single root (bp ++ [.field ord])))))
              | none => p
            | none => p
  | _ => p

theorem array_shift_commutes (te : TagEnv) (aid : AllocId) (dom : SubobjDomain) (idx k : Nat)
    (τ : CType) (hsup : supportedCType τ = true)
    (hres : ∃ di, resolveDomain te dom = some di ∧ di.stride = sizeof te τ) :
    publicArrayShift te (.OVpointer (ptrToPublic te (.obj aid dom idx)))
      (ctypeToPublic τ) (.OVinteger k) =
      .OVpointer (ptrToPublic te (.obj aid dom (idx + k))) := by
  obtain ⟨di, hdi, hstr⟩ := hres
  simp only [publicArrayShift, ptrToPublic, hdi, decode_encode_ctype τ hsup]
  congr 2
  rw [hstr]
  simp only [Int.ofNat_eq_natCast, Nat.add_mul, Int.natCast_add, Int.natCast_mul]
  exact congrArg (fun z => provenance.Prov_some (allocIdToPublic aid) z (encodeDomain dom))
    (Int.add_assoc _ _ _)

end C11Aristotle
