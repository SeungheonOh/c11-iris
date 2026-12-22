module

public import C11.Types
public import C11.Layout
public import C11.IntArith

@[expose] public section

/-!
# ISO C11 Memory Model: Subobjects, Lifetimes, Root Effective Types & Representation Copy

Defines the byte-level memory model:
- Structural `SubobjDomain` / `ObjPath` resolution (no flat-offset OOB leaks).
- Checked `resolveDomain`, `memberShift`, `arrayDecay`, `arrayShift`, `ptrDiff`, `ptrCmp`, `convPtr`.
- Separated immutable `AllocMeta`, mutable `Life`, and root `EffTypeState`.
- Padding-tolerant `Represents` relation + generic integer & provenance-preserving pointer codecs.
- Explicit `Except FaultReason _` error reporting on every operation.
- Explicit `memcpyBytes` (overlap-checked) and `memmoveBytes` (snapshot-based) preserving `ptrFrag`.
- Strengthened `MemWF` invariant with preservation proofs for every state-mutating operation.
-/

namespace C11


-- =========================================================================
-- ExtTreeMap Helpers
-- =========================================================================

theorem ext_get?_insert_self {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) (k : K) (v : V) :
    (m.insert k v).get? k = some v := by
  simp [Std.ExtTreeMap.get?_eq_getElem?]

theorem ext_get?_insert_ne {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) {k1 k2 : K} (v : V) (hne : k1 ≠ k2) :
    (m.insert k1 v).get? k2 = m.get? k2 := by
  simp [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, hne]

theorem ext_get?_insert {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [DecidableEq K]
    (m : Std.ExtTreeMap K V compare) (k1 k2 : K) (v : V) :
    (m.insert k1 v).get? k2 = if k1 = k2 then some v else m.get? k2 := by
  by_cases h : k1 = k2
  · subst h; simp
  · simp [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_insert, h]

theorem ext_get?_erase_self {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) (k : K) :
    (m.erase k).get? k = none := by
  simp [Std.ExtTreeMap.get?_eq_getElem?]

theorem ext_get?_erase_ne {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K]
    (m : Std.ExtTreeMap K V compare) {k1 k2 : K} (hne : k1 ≠ k2) :
    (m.erase k1).get? k2 = m.get? k2 := by
  simp [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase, hne]

theorem ext_get?_erase {K V : Type _} [Ord K] [Std.TransOrd K] [Std.LawfulEqOrd K] [DecidableEq K]
    (m : Std.ExtTreeMap K V compare) (k1 k2 : K) :
    (m.erase k1).get? k2 = if k1 = k2 then none else m.get? k2 := by
  by_cases h : k1 = k2
  · subst h; simp
  · simp [Std.ExtTreeMap.get?_eq_getElem?, Std.ExtTreeMap.getElem?_erase, h]

-- =========================================================================
-- Layout-Derived Depth & Path / Domain Resolution
-- =========================================================================

/-- Find a field's ordinal index and definition inside a struct field list. -/
def findFieldOrd (fields : List FieldDef) (name : String) (idx : Nat := 0) :
    Option (Nat × FieldDef) :=
  match fields with
  | [] => none
  | f :: rest => if f.name == name then some (idx, f) else findFieldOrd rest name (idx + 1)

/-- Maximum tag-expansion depth computed from `te` (no fixed magic constant). -/
def typeDepthAux (tagFuel : Nat) (te : TagEnv) : CType → Nat
  | .array elem _ => 1 + typeDepthAux tagFuel te elem
  | .struct tag =>
    match tagFuel, lookupTag te tag with
    | f + 1, some (.structDef fields _ _ _) =>
      1 + fields.foldl (fun acc fd => max acc (typeDepthAux f te fd.ty)) 0
    | _, _ => 1
  | .union tag =>
    match tagFuel, lookupTag te tag with
    | f + 1, some (.unionDef fields _ _) =>
      1 + fields.foldl (fun acc (_, ty) => max acc (typeDepthAux f te ty)) 0
    | _, _ => 1
  | _ => 1

def typeDepth (te : TagEnv) (τ : CType) : Nat :=
  typeDepthAux (te.length + 1) te τ

/-- Resolve an `ObjPath` relative to `root`, returning `(byteOffset, subobjectType)`. -/
def resolvePath (te : TagEnv) (root : CType) (path : ObjPath) : Option (Nat × CType) :=
  let rec go (off : Nat) (cur : CType) (ps : ObjPath) : Option (Nat × CType) :=
    match ps with
    | [] => some (off, cur)
    | .field ord :: rest =>
      match cur with
      | .struct tag =>
        match lookupTag te tag with
        | some (.structDef fields fam _ _) =>
          match fields[ord]? with
          | some fd => go (off + fd.offset) fd.ty rest
          | none =>
            match fam with
            | some (_, elemTy, famOff) =>
              if ord == fields.length then
                match rest with
                | [.index i] => some (off + famOff + i * sizeof te elemTy, elemTy)
                | [] => some (off + famOff, .array elemTy none)
                | _ => none
              else none
            | none => none
        | _ => none
      | .union tag =>
        match lookupTag te tag with
        | some (.unionDef fields _ _) =>
          match fields[ord]? with
          | some (_, fty) => go off fty rest
          | none => none
        | _ => none
      | _ => none
    | .index i :: rest =>
      match cur with
      | .array elem (some n) =>
        if i < n then go (off + i * sizeof te elem) elem rest else none
      | _ => none
  go 0 root path

/-- Resolve a `SubobjDomain` to its exact physical geometry `(base, elem, stride, count)`. -/
def resolveDomain (te : TagEnv) (dom : SubobjDomain) : Option DomainInfo :=
  match dom with
  | .single root path =>
    match resolvePath te root path with
    | some (off, elem) =>
      let sz := sizeof te elem
      if sz > 0 then some { base := off, elem, stride := sz, count := 1 } else none
    | none => none
  | .array root path =>
    match resolvePath te root path with
    | some (off, .array elem (some n)) =>
      let sz := sizeof te elem
      if sz > 0 then some { base := off, elem, stride := sz, count := n } else none
    | _ => none
  | .fam root path elem count =>
    match resolvePath te root path with
    | some (famOff, .array elem' none) =>
      let sz := sizeof te elem
      if elem == elem' && sz > 0 then
        some { base := famOff, elem, stride := sz, count }
      else none
    | _ => none
  | .repr root path =>
    match resolvePath te root path with
    | some (off, τ) =>
      let sz := sizeof te τ
      if sz > 0 then some { base := off, elem := .int tUChar, stride := 1, count := sz } else none
    | none => none
  | .raw sz =>
    if sz > 0 then some { base := 0, elem := .int tUChar, stride := 1, count := sz } else none

/-- Base path of a domain for constructing child subobject paths. -/
def SubobjDomain.basePath : SubobjDomain → Option (CType × ObjPath)
  | .single root path   => some (root, path)
  | .array root path    => some (root, path)
  | .fam root path _ _  => some (root, path)
  | .repr root path     => some (root, path)
  | .raw _              => none

/-- Element path for a dereferenceable index `idx < di.count`. -/
def SubobjDomain.elemPath (dom : SubobjDomain) (idx : Nat) : Option (CType × ObjPath) :=
  match dom with
  | .single root path  => if idx = 0 then some (root, path) else none
  | .array root path   => some (root, path ++ [.index idx])
  | .fam root path _ _ => some (root, path ++ [.index idx])
  | .repr root path    => some (root, path)
  | .raw _             => none

/-- Compute physical `(aid, offset)` for an in-range or one-past object pointer. -/
def ptrPhysOffset (te : TagEnv) (p : PtrVal) : Option (AllocId × Nat) :=
  match p with
  | .obj aid dom idx =>
    match resolveDomain te dom with
    | some di => if idx ≤ di.count then some (aid, di.base + idx * di.stride) else none
    | none => none
  | _ => none

/-- Compute the initial object pointer for a declared object of type `τ`. -/
def initialDeclaredPtr (aid : AllocId) (τ : CType) : PtrVal :=
  .obj aid (.single τ []) 0

/-- Initial pointer for a heap allocation (typed plan vs raw byte size). -/
def initialHeapPtr (aid : AllocId) (plan? : Option CType) (sz : Nat) : PtrVal :=
  match plan? with
  | some τ => .obj aid (.single τ []) 0
  | none   => .obj aid (.raw sz) 0

-- =========================================================================
-- Little-Endian Integer & Provenance-Preserving Pointer Codecs
-- =========================================================================

def encodeNatLE (n : Nat) : Nat → List UInt8
  | 0 => []
  | k + 1 => UInt8.ofNat (n % 256) :: encodeNatLE (n / 256) k

def decodeNatLE : List UInt8 → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * decodeNatLE bs

theorem encodeNatLE_length (n k : Nat) : (encodeNatLE n k).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [encodeNatLE, ih]

theorem decodeNatLE_encodeNatLE (n k : Nat) (h : n < 256 ^ k) :
    decodeNatLE (encodeNatLE n k) = n := by
  induction k generalizing n with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    simp only [encodeNatLE, decodeNatLE]
    have hpow : 256 ^ (k + 1) = 256 * 256 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have hdiv : n / 256 < 256 ^ k := by omega
    rw [ih (n / 256) hdiv]
    have hmod : (UInt8.ofNat (n % 256)).toNat = n % 256 := by
      simp
    rw [hmod]
    omega

def encodeInt (τi : IntType) (v : Int) : List MemByte :=
  let sz := sizeofInt τi
  let bits := 8 * sz
  let u := (wrapUnsigned bits v).toNat
  (encodeNatLE u sz).map MemByte.byte

def extractBytes : List MemByte → Option (List UInt8)
  | [] => some []
  | .byte b :: rest => (extractBytes rest).map (b :: ·)
  | .ptrFrag _ _ :: _ => none
  | .unspec :: _ => none

/-- Deterministic abstract representation byte for inspecting a pointer fragment
    through a character type (ISO C11 §6.2.6.1p4). Writing these bytes back as
    ordinary bytes does not forge pointer provenance. -/
def ptrFragByte (idx : Nat) : UInt8 :=
  UInt8.ofNat ((idx * 37 + 1) % 256)

def decodeInt (τi : IntType) (bs : List MemByte) : Option LoadedVal :=
  if bs.length != sizeofInt τi then none
  else
    match extractBytes bs with
    | some raw =>
      let u : Int := decodeNatLE raw
      if τi.rank == .bool && τi.signedness == .unsigned && u > 1 then
        none
      else
        let val := match τi.signedness with
          | .unsigned => u
          | .signed   => wrapSigned (8 * sizeofInt τi) u
        some (.specified (.int τi val))
    | none =>
      if bs.all (· == .unspec) then
        some (.unspecified (.int τi))
      else if τi.rank == .char then
        match bs with
        | [.ptrFrag _ idx] =>
          some (.specified (.int τi (convInt τi (ptrFragByte idx).toNat)))
        | _ => none
      else
        none

private theorem extractBytes_map_byte (raw : List UInt8) :
    extractBytes (raw.map MemByte.byte) = some raw := by
  induction raw with
  | nil => rfl
  | cons b rest ih => simp [extractBytes, ih]

theorem encodeInt_length (τi : IntType) (v : Int) :
    (encodeInt τi v).length = sizeofInt τi := by
  simp [encodeInt, encodeNatLE_length]

private theorem two_pow_8_mul (k : Nat) : (2 : Int) ^ (8 * k) = ((256 ^ k : Nat) : Int) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : 8 * (k + 1) = 8 * k + 8 := by omega
    rw [this, Int.pow_add, ih]
    have h8 : (2 : Int) ^ 8 = 256 := by decide
    rw [h8, Nat.pow_succ]
    simp [Int.natCast_mul]

private theorem wrapUnsigned_bounds (bits : Nat) (n : Int) :
    0 ≤ wrapUnsigned bits n ∧ wrapUnsigned bits n < (2 : Int) ^ bits := by
  unfold wrapUnsigned
  have hm : (0 : Int) < (2 : Int) ^ bits := Int.pow_pos (by decide)
  have hmod_lt : n % (2 : Int) ^ bits < (2 : Int) ^ bits := Int.emod_lt_of_pos n hm
  have hmod_ge : 0 ≤ n % (2 : Int) ^ bits := Int.emod_nonneg n (by omega)
  dsimp only
  split <;> omega

private theorem wrapUnsigned_of_bounds (bits : Nat) (n : Int)
    (h0 : 0 ≤ n) (h1 : n < (2 : Int) ^ bits) :
    wrapUnsigned bits n = n := by
  unfold wrapUnsigned
  have : n % (2 : Int) ^ bits = n := Int.emod_eq_of_lt h0 h1
  simp [this]
  omega

theorem decodeInt_encodeInt (τi : IntType) (v : Int) (hin : inRange τi v = true) :
    decodeInt τi (encodeInt τi v) = some (.specified (.int τi v)) := by
  have hlen : (encodeInt τi v).length = sizeofInt τi := encodeInt_length τi v
  unfold decodeInt
  have hne : ((encodeInt τi v).length != sizeofInt τi) = false := by simp [hlen]
  rw [hne]
  simp only [Bool.false_eq_true, ↓reduceIte, encodeInt]
  rw [extractBytes_map_byte]
  dsimp only
  have hbu := wrapUnsigned_bounds (8 * sizeofInt τi) v
  have hpow : (2 : Int) ^ (8 * sizeofInt τi) = ((256 ^ sizeofInt τi : Nat) : Int) :=
    two_pow_8_mul (sizeofInt τi)
  have hlt_nat : (wrapUnsigned (8 * sizeofInt τi) v).toNat < 256 ^ sizeofInt τi := by omega
  rw [decodeNatLE_encodeNatLE _ _ hlt_nat]
  have htoNat : (((wrapUnsigned (8 * sizeofInt τi) v).toNat : Nat) : Int) =
      wrapUnsigned (8 * sizeofInt τi) v := by omega
  rw [htoNat]
  unfold inRange intMin intMax at hin
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hin
  cases τi with
  | mk s r pc =>
    cases s with
    | unsigned =>
      cases r <;> simp [sizeofInt, intWidthBits] at hin ⊢
      · have hv : v = 0 ∨ v = 1 := by omega
        rcases hv with rfl | rfl <;> simp [wrapUnsigned]
      · exact wrapUnsigned_of_bounds 8 v hin.1 (by omega)
      · exact wrapUnsigned_of_bounds 16 v hin.1 (by omega)
      · exact wrapUnsigned_of_bounds 32 v hin.1 (by omega)
      · exact wrapUnsigned_of_bounds 64 v hin.1 (by omega)
      · exact wrapUnsigned_of_bounds 64 v hin.1 (by omega)
    | signed =>
      have hwrap_signed : ∀ (bits : Nat), 0 < bits →
          -((2 : Int) ^ (bits - 1)) ≤ v → v ≤ (2 : Int) ^ (bits - 1) - 1 →
          wrapSigned bits (wrapUnsigned bits v) = v := by
        intro bits hpos hlo hhi
        unfold wrapSigned wrapUnsigned
        have hhalf_eq : (2 : Int) ^ bits = 2 * (2 : Int) ^ (bits - 1) := by
          have hb : bits = (bits - 1) + 1 := by omega
          calc (2 : Int) ^ bits = (2 : Int) ^ ((bits - 1) + 1) := by rw [← hb]
            _ = (2 : Int) ^ (bits - 1) * 2 := by rw [Int.pow_succ]
            _ = 2 * (2 : Int) ^ (bits - 1) := Int.mul_comm _ _
        have hm_pos : (0 : Int) < (2 : Int) ^ bits := Int.pow_pos (by decide)
        have hr_ge : 0 ≤ v % (2 : Int) ^ bits := Int.emod_nonneg v (by omega)
        have hr_lt : v % (2 : Int) ^ bits < (2 : Int) ^ bits := Int.emod_lt_of_pos v hm_pos
        have hif1 : ¬ (v % (2 : Int) ^ bits < 0) := by omega
        simp only [hif1, ↓reduceIte]
        have hmod2 : (v % (2 : Int) ^ bits) % (2 : Int) ^ bits = v % (2 : Int) ^ bits :=
          Int.emod_eq_of_lt hr_ge hr_lt
        simp only [hmod2, hif1]
        by_cases hv : 0 ≤ v
        · have : v % (2 : Int) ^ bits = v := Int.emod_eq_of_lt hv (by omega)
          simp [this]; omega
        · have : v % (2 : Int) ^ bits = v + (2 : Int) ^ bits := by
            have h1 : (v + (2 : Int) ^ bits) % (2 : Int) ^ bits = v % (2 : Int) ^ bits :=
              Int.add_emod_right v _
            rw [← h1, Int.emod_eq_of_lt (by omega) (by omega)]
          simp [this]; omega
      cases r <;> simp only [sizeofInt, intWidthBits] at hin ⊢
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .bool, pc⟩ x))) (hwrap_signed 8 (by omega) (by omega) (by omega))
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .char, pc⟩ x))) (hwrap_signed 8 (by omega) (by simpa using hin.1) (by simpa using hin.2))
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .short, pc⟩ x))) (hwrap_signed 16 (by omega) (by simpa using hin.1) (by simpa using hin.2))
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .int, pc⟩ x))) (hwrap_signed 32 (by omega) (by simpa using hin.1) (by simpa using hin.2))
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .long, pc⟩ x))) (hwrap_signed 64 (by omega) (by simpa using hin.1) (by simpa using hin.2))
      · exact congrArg (fun x => some (LoadedVal.specified (ObjVal.int ⟨.signed, .longLong, pc⟩ x))) (hwrap_signed 64 (by omega) (by simpa using hin.1) (by simpa using hin.2))

def encodePtr (p : PtrVal) : List MemByte :=
  (List.range 8).map (fun i => MemByte.ptrFrag p i)

def decodePtrTyped (τ : CType) (bs : List MemByte) : Option LoadedVal :=
  match bs with
  | [.ptrFrag p0 0, .ptrFrag p1 1, .ptrFrag p2 2, .ptrFrag p3 3,
     .ptrFrag p4 4, .ptrFrag p5 5, .ptrFrag p6 6, .ptrFrag p7 7] =>
    if p0 == p1 && p1 == p2 && p2 == p3 && p3 == p4 &&
       p4 == p5 && p5 == p6 && p6 == p7 then
      some (.specified (.ptr p0))
    else
      none
  | [.byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0, .byte 0] =>
    some (.specified (.ptr .null))
  | _ =>
    if bs.length == 8 && bs.all (· == .unspec) then
      some (.unspecified τ)
    else
      none

def decodePtr (bs : List MemByte) : Option LoadedVal :=
  decodePtrTyped (.ptr {} .void) bs

theorem encodePtr_length (p : PtrVal) : (encodePtr p).length = 8 := by
  simp [encodePtr]

theorem decodePtr_encodePtr (p : PtrVal) :
    decodePtr (encodePtr p) = some (.specified (.ptr p)) := by
  simp [encodePtr, decodePtr, decodePtrTyped, List.range_succ]

/-- Raw non-zero integer bytes cannot forge a non-null pointer! -/
theorem raw_bytes_cannot_forge_ptr (b0 b1 b2 b3 b4 b5 b6 b7 : UInt8)
    (hnz : ¬(b0 = 0 ∧ b1 = 0 ∧ b2 = 0 ∧ b3 = 0 ∧ b4 = 0 ∧ b5 = 0 ∧ b6 = 0 ∧ b7 = 0)) :
    decodePtr [.byte b0, .byte b1, .byte b2, .byte b3,
               .byte b4, .byte b5, .byte b6, .byte b7] = none := by
  unfold decodePtr decodePtrTyped
  by_cases h0 : b0 = 0 <;> by_cases h1 : b1 = 0 <;> by_cases h2 : b2 = 0 <;>
  by_cases h3 : b3 = 0 <;> by_cases h4 : b4 = 0 <;> by_cases h5 : b5 = 0 <;>
  by_cases h6 : b6 = 0 <;> by_cases h7 : b7 = 0 <;>
  simp_all

-- =========================================================================
-- Aggregate Object Encoding, Decoding & Padding-Tolerant `Represents`
-- =========================================================================

def encodeArrayAux (enc : CType → LoadedVal → Option (List MemByte))
    (elem : CType) : List LoadedVal → Option (List MemByte)
  | [] => some []
  | v :: vs => do
    let bs ← enc elem v
    let rest ← encodeArrayAux enc elem vs
    pure (bs ++ rest)

def encodeStructFieldsAux (enc : CType → LoadedVal → Option (List MemByte))
    (curOff : Nat) : List FieldDef → List LoadedVal → Nat → Option (List MemByte)
  | [], [], totalSz =>
    if curOff ≤ totalSz then some (List.replicate (totalSz - curOff) .unspec) else none
  | f :: fs, v :: vs, totalSz => do
    if f.offset < curOff then none
    let pad := List.replicate (f.offset - curOff) .unspec
    let fbs ← enc f.ty v
    let rest ← encodeStructFieldsAux enc (f.offset + fbs.length) fs vs totalSz
    pure (pad ++ fbs ++ rest)
  | _, _, _ => none

def encodeObjAux (fuel : Nat) (te : TagEnv) (τ : CType) (lv : LoadedVal) :
    Option (List MemByte) :=
  let sz := sizeof te τ
  match lv with
  | .unspecified _ => some (List.replicate sz .unspec)
  | .specified ov =>
    match fuel with
    | 0 => none
    | f + 1 =>
      match τ, ov with
      | .int τi, .int _ n =>
        if inRange τi n then some (encodeInt τi n) else none
      | .ptr .., .ptr p => some (encodePtr p)
      | .byte, .int _ n => some [.byte (UInt8.ofNat (wrapUnsigned 8 n).toNat)]
      | .array elem (some n), .array elems =>
        if elems.length == n then encodeArrayAux (encodeObjAux f te) elem elems else none
      | .struct tag, .struct fvals =>
        match lookupTag te tag with
        | some (.structDef fields _ totalSz _) =>
          encodeStructFieldsAux (encodeObjAux f te) 0 fields fvals totalSz
        | _ => none
      | .union tag, .union active uv =>
        match lookupTag te tag with
        | some (.unionDef fields totalSz _) =>
          match fields.find? (fun p => p.1 == active) with
          | some (_, fty) =>
            match encodeObjAux f te fty uv with
            | some fbs =>
              if fbs.length ≤ totalSz then
                some (fbs ++ List.replicate (totalSz - fbs.length) .unspec)
              else none
            | none => none
          | none => none
        | _ => none
      | _, _ => none

def encodeObj (te : TagEnv) (τ : CType) (lv : LoadedVal) : Option (List MemByte) :=
  encodeObjAux (typeDepth te τ) te τ lv

def decodeArrayAux (dec : CType → List MemByte → Option LoadedVal)
    (elem : CType) (elemSz : Nat) : Nat → List MemByte → Option (List LoadedVal)
  | 0, [] => some []
  | n + 1, bs => do
    if bs.length < elemSz then none
    let hd ← dec elem (bs.take elemSz)
    let tl ← decodeArrayAux dec elem elemSz n (bs.drop elemSz)
    pure (hd :: tl)
  | _, _ => none

def decodeStructFieldsAux (dec : CType → List MemByte → Option LoadedVal)
    (te : TagEnv) (base : List MemByte) : List FieldDef → Option (List LoadedVal)
  | [] => some []
  | f :: fs => do
    let fsz := sizeof te f.ty
    let slice := (base.drop f.offset).take fsz
    if slice.length != fsz then none
    let v ← dec f.ty slice
    let rest ← decodeStructFieldsAux dec te base fs
    pure (v :: rest)

def decodeObjAux (fuel : Nat) (te : TagEnv) (τ : CType) (bs : List MemByte) :
    Option LoadedVal :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match τ with
    | .int τi => decodeInt τi bs
    | .ptr q pt => decodePtrTyped (.ptr q pt) bs
    | .byte =>
      match bs with
      | [.byte b] => some (.specified (.int tUChar b.toNat))
      | [.ptrFrag _ idx] => some (.specified (.int tUChar (ptrFragByte idx).toNat))
      | [.unspec] => some (.unspecified .byte)
      | _ => none
    | .array elem (some n) =>
      if bs.length == n * sizeof te elem then
        (decodeArrayAux (decodeObjAux f te) elem (sizeof te elem) n bs).map
          (fun vs => .specified (.array vs))
      else none
    | .struct tag =>
      match lookupTag te tag with
      | some (.structDef fields _ totalSz _) =>
        if bs.length == totalSz then
          (decodeStructFieldsAux (decodeObjAux f te) te bs fields).map
            (fun vs => .specified (.struct vs))
        else none
      | _ => none
    | .union tag =>
      match lookupTag te tag with
      | some (.unionDef fields totalSz _) =>
        if bs.length == totalSz then
          if bs.all (· == .unspec) then some (.unspecified (.union tag))
          else
            match fields with
            | (fname, fty) :: _ =>
              let fsz := sizeof te fty
              (decodeObjAux f te fty (bs.take fsz)).map
                (fun fv => .specified (.union fname fv))
            | [] => none
        else none
      | _ => none
    | _ => none

def decodeObj (te : TagEnv) (τ : CType) (bs : List MemByte) : Option LoadedVal :=
  decodeObjAux (typeDepth te τ) te τ bs

/-- Padding-tolerant semantic representation relation used by Iris `PointsTo`.
    Unlike raw `encodeObj = some bs`, struct padding bytes are unconstrained! -/
def RepresentsAux (fuel : Nat) (te : TagEnv) (τ : CType) (bs : List MemByte) (lv : LoadedVal) : Prop :=
  bs.length = sizeof te τ ∧
  match lv with
  | .unspecified τ' => τ' = τ ∧ ∀ b ∈ bs, b = .unspec
  | .specified ov =>
    match fuel with
    | 0 => False
    | f + 1 =>
      match τ, ov with
      | .int τi, .int τi' n => τi = τi' ∧ inRange τi n = true ∧ bs = encodeInt τi n
      | .ptr .., .ptr p =>
        bs = encodePtr p ∨ (p = .null ∧ bs = List.replicate 8 (.byte 0))
      | .byte, .int τi' n =>
        τi' = tUChar ∧ inRange tUChar n = true ∧ bs = [.byte (UInt8.ofNat n.toNat)]
      | .array elem (some n), .array elems =>
        elems.length = n ∧
        ∀ (i : Nat) (_ : i < n),
          match elems[i]? with
          | some ev =>
            RepresentsAux f te elem ((bs.drop (i * sizeof te elem)).take (sizeof te elem)) ev
          | none => False
      | .struct tag, .struct fvals =>
        match lookupTag te tag with
        | some (.structDef fields _ totalSz _) =>
          fvals.length = fields.length ∧
          bs.length = totalSz ∧
          ∀ (i : Nat),
            match fields[i]?, fvals[i]? with
            | some fd, some fv =>
              RepresentsAux f te (FieldDef.ty fd) ((bs.drop (FieldDef.offset fd)).take (sizeof te (FieldDef.ty fd))) fv
            | none, none => True
            | _, _ => False
        | _ => False
      | .union tag, .union active uv =>
        match lookupTag te tag with
        | some (.unionDef fields totalSz _) =>
          bs.length = totalSz ∧
          match fields.find? (fun p => p.1 == active) with
          | some (_, fty) =>
            RepresentsAux f te fty (bs.take (sizeof te fty)) uv
          | none => False
        | _ => False
      | _, _ => False

def Represents (te : TagEnv) (τ : CType) (bs : List MemByte) (lv : LoadedVal) : Prop :=
  RepresentsAux (typeDepth te τ) te τ bs lv

/-- Helper: `encodeObj` succeeds with length equal to `sizeof te τ` for supported scalar types. -/
theorem decodeObj_of_Represents_int {te : TagEnv} {τi : IntType} {bs : List MemByte} {n : Int}
    (h : Represents te (.int τi) bs (.specified (.int τi n))) :
    decodeObj te (.int τi) bs = some (.specified (.int τi n)) := by
  unfold Represents RepresentsAux typeDepth typeDepthAux at h
  rcases h with ⟨_, _, hin, hbs⟩
  subst hbs
  unfold decodeObj typeDepth typeDepthAux decodeObjAux
  exact decodeInt_encodeInt τi n hin

theorem decodeObj_of_Represents_ptr {te : TagEnv} {q : Qualifiers} {pt : CType}
    {bs : List MemByte} {p : PtrVal}
    (h : Represents te (.ptr q pt) bs (.specified (.ptr p))) :
    decodeObj te (.ptr q pt) bs = some (.specified (.ptr p)) := by
  unfold Represents RepresentsAux typeDepth typeDepthAux at h
  rcases h with ⟨_, hdisj⟩
  unfold decodeObj typeDepth typeDepthAux decodeObjAux
  rcases hdisj with rfl | ⟨rfl, rfl⟩
  · exact decodePtr_encodePtr p
  · rfl

-- =========================================================================
-- Heap Byte Primitives
-- =========================================================================

def readBytesFromHeap (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    Nat → Option (List MemByte)
  | 0 => some []
  | n + 1 =>
    match h.get? ⟨aid, start⟩ with
    | some (some b) => (readBytesFromHeap h aid (start + 1) n).map (b :: ·)
    | _ => none

def writeBytesToHeap (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    List MemByte → ByteHeapF (Option MemByte)
  | [] => h
  | b :: rest => writeBytesToHeap (h.insert ⟨aid, start⟩ (some b)) aid (start + 1) rest

def tombstoneBytesInHeap (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    Nat → ByteHeapF (Option MemByte)
  | 0 => h
  | n + 1 => tombstoneBytesInHeap (h.insert ⟨aid, start⟩ none) aid (start + 1) n

theorem get?_writeBytesToHeap (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat)
    (bs : List MemByte) (loc : ByteLoc) :
    (writeBytesToHeap h aid start bs).get? loc =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + bs.length then
        some (some (bs[loc.off - start]!))
      else
        h.get? loc := by
  induction bs generalizing h start with
  | nil =>
    simp only [writeBytesToHeap, List.length_nil, Nat.add_zero]
    have hfalse : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start) := by
      rintro ⟨_, h1, h2⟩; omega
    simp [hfalse]
  | cons b rest ih =>
    simp only [writeBytesToHeap, List.length_cons]
    rw [ih]
    by_cases hrest : loc.aid = aid ∧ start + 1 ≤ loc.off ∧ loc.off < start + 1 + rest.length
    · have hall : loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (rest.length + 1) :=
        ⟨hrest.1, by omega, by omega⟩
      rw [ite_eq_left hrest, ite_eq_left hall]
      have hidx : loc.off - start = (loc.off - (start + 1)) + 1 := by omega
      rw [hidx]; simp
    · simp only [hrest, ↓reduceIte]
      rw [ext_get?_insert]
      by_cases heq : (⟨aid, start⟩ : ByteLoc) = loc
      · subst heq
        have hlt : start < start + (rest.length + 1) := by omega
        simp only [Nat.le_refl, hlt, and_self, Nat.sub_self, List.getElem!_cons_zero, ↓reduceIte]
      · have hnot : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + (rest.length + 1)) := by
          rintro ⟨ha, hlo, hhi⟩
          have hoff : loc.off = start := by
            by_cases hne : loc.off = start
            · exact hne
            · exact absurd ⟨ha, by omega, by omega⟩ hrest
          exact heq (by cases loc; simp_all)
        simp only [hnot, ↓reduceIte]
        have hloc_ne : (⟨aid, start⟩ : ByteLoc) ≠ loc := heq
        simp only [hloc_ne, ↓reduceIte]

theorem get?_tombstoneBytesInHeap (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start sz : Nat)
    (loc : ByteLoc) :
    (tombstoneBytesInHeap h aid start sz).get? loc =
      if loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start + sz then
        some none
      else
        h.get? loc := by
  induction sz generalizing h start with
  | zero =>
    simp only [tombstoneBytesInHeap, Nat.add_zero]
    have hfalse : ¬ (loc.aid = aid ∧ start ≤ loc.off ∧ loc.off < start) := by
      rintro ⟨_, h1, h2⟩; omega
    simp [hfalse]
  | succ n ih =>
    simp only [tombstoneBytesInHeap]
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
        simp only [hnot, ↓reduceIte]
        have hloc_ne : (⟨aid, start⟩ : ByteLoc) ≠ loc := heq
        simp only [hloc_ne, ↓reduceIte]

-- =========================================================================
-- Liveness & Pointer Operations (`Except FaultReason _`)
-- =========================================================================

def requireLive (m : MemState) (aid : AllocId) : Except FaultReason AllocMeta :=
  match m.life.get? aid with
  | some .live =>
    match m.info.get? aid with
    | some am => .ok am
    | none => .error .invalidPointer
  | some .dead => .error .deadAllocation
  | none => .error .invalidPointer

/-- Step into a named member of a struct or union pointer (including flexible array members). -/
def memberShift (te : TagEnv) (m : MemState) (p : PtrVal) (tag fld : String) :
    Except FaultReason PtrVal :=
  match p with
  | .obj aid dom idx => do
    let am ← requireLive m aid
    match resolveDomain te dom, dom.elemPath idx with
    | some di, some (root, epath) =>
      if idx ≥ di.count then .error .outOfBounds
      else
        match di.elem with
        | .struct tag' =>
          if tag' != tag then .error .invalidPointer
          else
            match lookupTag te tag with
            | some (.structDef fields fam _ _) =>
              match findFieldOrd fields fld with
              | some (ord, _) =>
                .ok (.obj aid (.single root (epath ++ [.field ord])) 0)
              | none =>
                match fam with
                | some (fn, elemTy, famOff) =>
                  if fn == fld then
                    let elemSz := sizeof te elemTy
                    let structOff := di.base + idx * di.stride
                    if elemSz == 0 || structOff + famOff > am.size then .error .outOfBounds
                    else
                      let count := (am.size - (structOff + famOff)) / elemSz
                      .ok (.obj aid (.fam root (epath ++ [.field fields.length]) elemTy count) 0)
                  else .error .invalidPointer
                | none => .error .invalidPointer
            | _ => .error .invalidPointer
        | .union tag' =>
          if tag' != tag then .error .invalidPointer
          else
            match lookupTag te tag with
            | some (.unionDef fields _ _) =>
              match fields.findIdx? (fun f => f.1 == fld) with
              | some ord =>
                .ok (.obj aid (.single root (epath ++ [.field ord])) 0)
              | none => .error .invalidPointer
            | _ => .error .invalidPointer
        | _ => .error .invalidPointer
    | _, _ => .error .invalidPointer
  | .null => .error .invalidPointer
  | .funPtr _ => .error .invalidPointer
  | .wild _ => .error .invalidPointer

/-- Decay an array lvalue pointer into a fresh `.array` domain for that exact array object.
    Crucial for multidimensional arrays: decaying `a[1]` of `int a[4][5]` creates a new
    domain with `count = 5`, so `a[1][7]` faults with `.outOfBounds`. -/
def arrayDecay (te : TagEnv) (m : MemState) (p : PtrVal) : Except FaultReason PtrVal :=
  match p with
  | .obj aid dom idx => do
    let _ ← requireLive m aid
    match resolveDomain te dom, dom.elemPath idx with
    | some di, some (root, epath) =>
      if idx ≥ di.count then .error .outOfBounds
      else
        match di.elem with
        | .array _ (some _) => .ok (.obj aid (.array root epath) 0)
        | _ => .error .invalidPointer
    | _, _ => .error .invalidPointer
  | _ => .error .invalidPointer

/-- Pointer arithmetic constrained strictly to `[0, di.count]` (one-past allowed, no deref). -/
def arrayShift (te : TagEnv) (m : MemState) (p : PtrVal) (delta : Int) :
    Except FaultReason PtrVal :=
  match p with
  | .obj aid dom idx => do
    let _ ← requireLive m aid
    match resolveDomain te dom with
    | some di =>
      let idx' : Int := (idx : Int) + delta
      if idx' < 0 || idx' > (di.count : Int) then
        .error .outOfBounds
      else
        .ok (.obj aid dom idx'.toNat)
    | none => .error .invalidPointer
  | _ => .error .invalidPointer

/-- Pointer subtraction (ISO C11 §6.5.6p9): requires identical allocation AND identical domain. -/
def ptrDiff (te : TagEnv) (m : MemState) (p1 p2 : PtrVal) : Except FaultReason Int :=
  match p1, p2 with
  | .obj aid1 dom1 idx1, .obj aid2 dom2 idx2 => do
    let _ ← requireLive m aid1
    let _ ← requireLive m aid2
    if aid1 != aid2 || dom1 != dom2 then .error .invalidPointer
    else
      match resolveDomain te dom1 with
      | some di =>
        if idx1 > di.count || idx2 > di.count then .error .outOfBounds
        else
          let d : Int := (idx1 : Int) - (idx2 : Int)
          if inRange tPtrdiff d then .ok d else .error .signedOverflow
      | none => .error .invalidPointer
  | _, _ => .error .invalidPointer

/-- Check whether two singleton pointers are direct fields of the same struct instance. -/
def directSiblings (dom1 dom2 : SubobjDomain) : Option (Nat × Nat) :=
  match dom1, dom2 with
  | .single root1 p1, .single root2 p2 =>
    if root1 != root2 then none
    else
      match p1.reverse, p2.reverse with
      | .field o1 :: rp1, .field o2 :: rp2 =>
        if rp1 == rp2 then some (o1, o2) else none
      | _, _ => none
  | _, _ => none

def evalOrderOp (op : BinOp) (a b : Int) : Except FaultReason Int :=
  match op with
  | .eq => .ok (if a == b then 1 else 0)
  | .ne => .ok (if a != b then 1 else 0)
  | .lt => .ok (if a < b then 1 else 0)
  | .le => .ok (if a ≤ b then 1 else 0)
  | .gt => .ok (if a > b then 1 else 0)
  | .ge => .ok (if a ≥ b then 1 else 0)
  | _   => .error .malformedCore

/-- Pointer comparison (ISO C11 §§6.5.8–6.5.9): validates liveness FIRST even for `==`/`!=`. -/
def ptrCmp (te : TagEnv) (m : MemState) (op : BinOp) (p1 p2 : PtrVal) :
    Except FaultReason Int :=
  match op with
  | .eq | .ne =>
    let eqCheck : Except FaultReason Bool :=
      match p1, p2 with
      | .null, .null => .ok true
      | .funPtr f1, .funPtr f2 => .ok (f1 == f2)
      | .null, .funPtr _ | .funPtr _, .null => .ok false
      | .wild _, _ | _, .wild _ => .error .invalidPointer
      | .obj aid1 dom1 idx1, .null => do
        let _ ← requireLive m aid1
        match resolveDomain te dom1 with
        | some di => if idx1 ≤ di.count then .ok false else .error .outOfBounds
        | none => .error .invalidPointer
      | .null, .obj aid2 dom2 idx2 => do
        let _ ← requireLive m aid2
        match resolveDomain te dom2 with
        | some di => if idx2 ≤ di.count then .ok false else .error .outOfBounds
        | none => .error .invalidPointer
      | .obj aid1 dom1 idx1, .funPtr _ => do
        let _ ← requireLive m aid1
        match resolveDomain te dom1 with
        | some di => if idx1 ≤ di.count then .ok false else .error .outOfBounds
        | none => .error .invalidPointer
      | .funPtr _, .obj aid2 dom2 idx2 => do
        let _ ← requireLive m aid2
        match resolveDomain te dom2 with
        | some di => if idx2 ≤ di.count then .ok false else .error .outOfBounds
        | none => .error .invalidPointer
      | .obj aid1 dom1 idx1, .obj aid2 dom2 idx2 => do
        let _ ← requireLive m aid1
        let _ ← requireLive m aid2
        match ptrPhysOffset te (.obj aid1 dom1 idx1), ptrPhysOffset te (.obj aid2 dom2 idx2) with
        | some (a1, o1), some (a2, o2) => .ok (a1 == a2 && o1 == o2)
        | _, _ => .error .outOfBounds
    match eqCheck with
    | .error e => .error e
    | .ok b =>
      let res := match op with | .eq => b | _ => !b
      .ok (if res then 1 else 0)
  | .lt | .le | .gt | .ge =>
    match p1, p2 with
    | .obj aid1 dom1 idx1, .obj aid2 dom2 idx2 => do
      let _ ← requireLive m aid1
      let _ ← requireLive m aid2
      if aid1 != aid2 then .error .invalidPointer
      else
        if dom1 == dom2 then
          match resolveDomain te dom1 with
          | some di =>
            if idx1 > di.count || idx2 > di.count then .error .outOfBounds
            else evalOrderOp op (idx1 : Int) (idx2 : Int)
          | none => .error .invalidPointer
        else
          match directSiblings dom1 dom2 with
          | some (o1, o2) =>
            if idx1 == 0 && idx2 == 0 then evalOrderOp op (o1 : Int) (o2 : Int)
            else .error .invalidPointer
          | none => .error .invalidPointer
    | _, _ => .error .invalidPointer
  | _ => .error .malformedCore

/-- Pointer conversion enforcing liveness, target alignment, representation-byte
    round-trips, struct first-member interconvertibility, and heap array sizing
    (ISO C11 §§6.3.2.3p7, 6.7.2.1p15). -/
def convPtr (te : TagEnv) (m : MemState) (targetElem : CType) (p : PtrVal) :
    Except FaultReason PtrVal :=
  match p with
  | .null => .ok .null
  | .funPtr name => .ok (.funPtr name)
  | .wild _ => .error .invalidPointer
  | .obj aid dom idx => do
    let _am ← requireLive m aid
    match resolveDomain te dom with
    | none => .error .invalidPointer
    | some di =>
      if idx > di.count then .error .outOfBounds
      else
        let physOff := di.base + idx * di.stride
        if isCharacterType targetElem then
          match dom with
          | .repr _ _ | .raw _ => .ok (.obj aid dom idx)
          | .single root path =>
            .ok (.obj aid (.repr root path) (idx * di.stride))
          | .array root path =>
            .ok (.obj aid (.repr root path) (idx * di.stride))
          | .fam _ _ _ _ =>
            .ok (.obj aid (.raw _am.size) physOff)
        else
          let al := max 1 (alignof te targetElem)
          if physOff % al != 0 then .error .misaligned
          else
            match dom with
            | .raw sz =>
              let esz := sizeof te targetElem
              if esz == 0 then .error .invalidPointer
              else if physOff % esz != 0 || physOff > sz then .error .outOfBounds
              else
                let count := sz / esz
                let newIdx := physOff / esz
                if count == 0 || newIdx > count then .error .outOfBounds
                else if count == 1 then .ok (.obj aid (.single targetElem []) newIdx)
                else .ok (.obj aid (.array (.array targetElem (some count)) []) newIdx)
            | .repr root path =>
              match resolvePath te root path with
              | some (_, .array elem (some n)) =>
                let esz := sizeof te elem
                if esz > 0 && idx % esz == 0 && (elem == targetElem || typesCompatible elem targetElem) then
                  let newIdx := idx / esz
                  if newIdx ≤ n then .ok (.obj aid (.array root path) newIdx)
                  else .error .outOfBounds
                else .ok (.obj aid dom idx)
              | some (_, curTy) =>
                if idx == 0 && (curTy == targetElem || typesCompatible curTy targetElem) then
                  .ok (.obj aid (.single root path) 0)
                else
                  match curTy with
                  | .struct tag =>
                    match lookupTag te tag with
                    | some (.structDef (f0 :: _) _ _ _) =>
                      if idx == 0 && (f0.ty == targetElem || typesCompatible f0.ty targetElem) then
                        .ok (.obj aid (.single root (path ++ [.field 0])) 0)
                      else .ok (.obj aid dom idx)
                    | _ => .ok (.obj aid dom idx)
                  | _ => .ok (.obj aid dom idx)
              | none => .ok (.obj aid dom idx)
            | .single root path =>
              if idx == 0 then
                match resolvePath te root path with
                | some (_, curTy) =>
                  if curTy == targetElem || typesCompatible curTy targetElem then
                    .ok (.obj aid dom idx)
                  else
                    -- Struct-to-first-member cast (§6.7.2.1p15).
                    match curTy with
                    | .struct tag =>
                      match lookupTag te tag with
                      | some (.structDef (f0 :: _) _ _ _) =>
                        if f0.ty == targetElem || typesCompatible f0.ty targetElem then
                          .ok (.obj aid (.single root (path ++ [.field 0])) 0)
                        else .ok (.obj aid dom idx)
                      | _ => .ok (.obj aid dom idx)
                    | _ =>
                      -- First-member-to-enclosing-struct cast (§6.7.2.1p15).
                      match path.reverse with
                      | .field 0 :: revParent =>
                        let parentPath := revParent.reverse
                        match resolvePath te root parentPath with
                        | some (_, .struct parentTag) =>
                          if targetElem == .struct parentTag then
                            .ok (.obj aid (.single root parentPath) 0)
                          else .ok (.obj aid dom idx)
                        | _ => .ok (.obj aid dom idx)
                      | _ => .ok (.obj aid dom idx)
                | none => .ok (.obj aid dom idx)
              else .ok (.obj aid dom idx)
            | _ => .ok (.obj aid dom idx)

-- =========================================================================
-- Allocation, Deallocation & Root Effective Types
-- =========================================================================

def allocDeclared (te : TagEnv) (m : MemState) (aid : AllocId) (dur : StorageDuration)
    (τ : CType) (initBytes : List MemByte) (readOnly : Bool) : Except FaultReason MemState :=
  if ¬ allocMatchesDuration aid dur then .error .malformedCore
  else if (m.info.get? aid).isSome then .error .malformedCore
  else
    let sz := sizeof te τ
    let al := max 1 (alignof te τ)
    if sz == 0 || initBytes.length != sz then .error .malformedCore
    else
      let am : AllocMeta := { duration := dur, origin := .declared τ, size := sz, align := al, readOnly }
      .ok { m with
        heap      := writeBytesToHeap m.heap aid 0 initBytes
        info      := m.info.insert aid am
        life      := m.life.insert aid .live
        effective := m.effective.insert aid (.declared τ)
        nextStack := match aid with | .stack n => max m.nextStack (n + 1) | _ => m.nextStack
        nextHeap  := match aid with | .heap n  => max m.nextHeap (n + 1)  | _ => m.nextHeap
      }

def createStack (te : TagEnv) (m : MemState) (τ : CType) (readOnly : Bool := false) :
    Except FaultReason (AllocId × PtrVal × MemState) :=
  let sz := sizeof te τ
  if sz == 0 then .error .malformedCore
  else
    let aid := AllocId.stack m.nextStack
    let al := max 1 (alignof te τ)
    let am : AllocMeta := { duration := .automatic, origin := .declared τ, size := sz, align := al, readOnly }
    let m' : MemState := { m with
      heap      := writeBytesToHeap m.heap aid 0 (List.replicate sz .unspec)
      info      := m.info.insert aid am
      life      := m.life.insert aid .live
      effective := m.effective.insert aid (.declared τ)
      nextStack := m.nextStack + 1
    }
    .ok (aid, initialDeclaredPtr aid τ, m')

def mallocHeap (te : TagEnv) (m : MemState) (plan? : Option CType) (sz al : Nat) :
    Except FaultReason (AllocId × PtrVal × MemState) :=
  if sz == 0 || al == 0 then .error .malformedCore
  else
    match plan? with
    | some τ =>
      if sizeof te τ == 0 || sizeof te τ > sz || max 1 (alignof te τ) > al then .error .malformedCore
      else
        let aid := AllocId.heap m.nextHeap
        let am : AllocMeta := { duration := .allocated, origin := .heap (some τ), size := sz, align := al, readOnly := false }
        let m' : MemState := { m with
          heap      := writeBytesToHeap m.heap aid 0 (List.replicate sz .unspec)
          info      := m.info.insert aid am
          life      := m.life.insert aid .live
          effective := m.effective.insert aid (.planned τ)
          nextHeap  := m.nextHeap + 1
        }
        .ok (aid, initialHeapPtr aid (some τ) sz, m')
    | none =>
      let aid := AllocId.heap m.nextHeap
      let am : AllocMeta := { duration := .allocated, origin := .heap none, size := sz, align := al, readOnly := false }
      let m' : MemState := { m with
        heap      := writeBytesToHeap m.heap aid 0 (List.replicate sz .unspec)
        info      := m.info.insert aid am
        life      := m.life.insert aid .live
        effective := m.effective.insert aid .untyped
        nextHeap  := m.nextHeap + 1
      }
      .ok (aid, initialHeapPtr aid none sz, m')

/-- Nondeterministic `malloc` outcomes: either `NULL` or a fresh live block. -/
def mallocHeapOutcomes (te : TagEnv) (m : MemState) (plan? : Option CType) (sz al : Nat) :
    Except FaultReason (List (PtrVal × MemState)) := do
  let (_, p, m') ← mallocHeap te m plan? sz al
  pure [(.null, m), (p, m')]

def freeHeap (te : TagEnv) (m : MemState) (p : PtrVal) : Except FaultReason MemState :=
  match p with
  | .null => .ok m  -- ISO C11 §7.22.3.3p2: free(NULL) is a no-op!
  | .obj aid dom idx => do
    let am ← requireLive m aid
    if am.duration != .allocated then .error .invalidFree
    else
      match ptrPhysOffset te (.obj aid dom idx) with
      | some (_, 0) =>
        .ok { m with
          heap      := tombstoneBytesInHeap m.heap aid 0 am.size
          life      := m.life.insert aid .dead
          effective := m.effective.erase aid
        }
      | _ => .error .invalidFree
  | _ => .error .invalidFree

def killStack (m : MemState) (aid : AllocId) : Except FaultReason MemState := do
  let am ← requireLive m aid
  if am.duration != .automatic then .error .invalidFree
  else
    .ok { m with
      heap      := tombstoneBytesInHeap m.heap aid 0 am.size
      life      := m.life.insert aid .dead
      effective := m.effective.erase aid
    }

/-- Strict-aliasing compatibility (ISO C11 §6.5p7). -/
def effCompatible (effTy accessTy : CType) : Bool :=
  if effTy == accessTy then true
  else if isCharacterType accessTy then true
  else
    match effTy, accessTy with
    | .int t1, .int t2 => t1.rank == t2.rank && t1.rank != .bool
    | .ptr _ p1, .ptr _ p2 => p1 == p2
    | _, _ => false

/-- Check whether any struct field step along `path` from the allocation's origin
    type is declared `const`. -/
def pathIsConst (te : TagEnv) (origin : AllocOrigin) (path : ObjPath) : Bool :=
  let rec go (cur : CType) : ObjPath → Bool
    | [] => false
    | .field ord :: rest =>
      match cur with
      | .struct tag =>
        match lookupTag te tag with
        | some (.structDef fields _ _ _) =>
          match fields[ord]? with
          | some fd => fd.isConst || go fd.ty rest
          | none => false
        | _ => false
      | .union tag =>
        match lookupTag te tag with
        | some (.unionDef fields _ _) =>
          match fields[ord]? with
          | some (_, fty) => go fty rest
          | none => false
        | _ => false
      | _ => false
    | .index _ :: rest =>
      match cur with
      | .array elem _ => go elem rest
      | _ => false
  match origin with
  | .declared root => go root path
  | .heap (some root) => go root path
  | .heap none => false

/-- Extract the effective-type access path for a pointer at dereference index `idx`. -/
def accessPathOf (dom : SubobjDomain) (idx : Nat) : ObjPath :=
  match dom with
  | .single _ path  => path
  | .array _ path   => path ++ [.index idx]
  | .fam _ path _ _ => path ++ [.index idx]
  | .repr _ path    => path
  | .raw _          => []

/-- Match `path` against effective type `root` at the exact byte offset `off`.
    Enforces strict offset equality so incompatible structs with identical field
    ordinals cannot alias. Also allows struct first-member interconvertibility
    (§6.7.2.1p15) and union member access at offset 0. -/
def resolveEffSubobj (te : TagEnv) (root : CType) (path : ObjPath)
    (off : Nat) (accessTy : CType) : Bool :=
  let matchesTy (subOff : Nat) (subTy : CType) : Bool :=
    subOff == off &&
    (effCompatible subTy accessTy ||
      match subTy with
      | .struct tag =>
        match lookupTag te tag with
        | some (.structDef (f0 :: _) _ _ _) => effCompatible f0.ty accessTy
        | _ => false
      | .union tag =>
        match lookupTag te tag with
        | some (.unionDef fields _ _) =>
          fields.any (fun (_, fty) => effCompatible fty accessTy)
        | _ => false
      | _ => false)
  match resolvePath te root path with
  | some (subOff, subTy) =>
    if matchesTy subOff subTy then true
    else
      match path.reverse with
      | .field 0 :: revParent =>
        match resolvePath te root revParent.reverse with
        | some (pOff, pTy) => matchesTy pOff pTy
        | none => false
      | _ => false
  | none =>
    -- Also allow first-member prefix when accessing via a struct pointer whose path ended one step deeper.
    match path.reverse with
    | .field 0 :: revParent =>
      match resolvePath te root revParent.reverse with
      | some (pOff, pTy) => matchesTy pOff pTy
      | none => false
    | _ => false

def checkEffectiveRead (te : TagEnv) (strict : Bool) (m : MemState)
    (aid : AllocId) (path : ObjPath) (off : Nat) (accessTy : CType) : Except FaultReason Unit :=
  if !strict || isCharacterType accessTy then .ok ()
  else
    match m.effective.get? aid with
    | some (.declared root) | some (.established root) | some (.planned root) =>
      if resolveEffSubobj te root path off accessTy then .ok () else .error .effectiveType
    | some .untyped => .error .effectiveType
    | none => .error .deadAllocation

/-- Check effective-type permission on write and return the updated root `EffTypeState`. -/
def checkEffectiveWrite (te : TagEnv) (strict : Bool) (m : MemState)
    (aid : AllocId) (am : AllocMeta) (path : ObjPath) (off : Nat) (accessTy : CType) :
    Except FaultReason EffTypeState :=
  match m.effective.get? aid with
  | none => .error .deadAllocation
  | some cur =>
    if isCharacterType accessTy then .ok cur
    else
      match cur with
      | .declared root =>
        if !strict then .ok cur
        else if resolveEffSubobj te root path off accessTy then .ok cur
        else .error .effectiveType
      | .untyped =>
        if path.isEmpty && off == 0 then
          let sz := sizeof te accessTy
          let al := max 1 (alignof te accessTy)
          if sz > 0 && sz ≤ am.size && al ≤ am.align then .ok (.established accessTy)
          else .error .outOfBounds
        else if !strict then .ok cur
        else .error .effectiveType
      | .planned root =>
        if path.isEmpty && off == 0 then
          let sz := sizeof te accessTy
          let al := max 1 (alignof te accessTy)
          if sz > 0 && sz ≤ am.size && al ≤ am.align then .ok (.established accessTy)
          else .error .outOfBounds
        else if !strict then .ok cur
        else if resolveEffSubobj te root path off accessTy then .ok cur
        else .error .effectiveType
      | .established root =>
        if path.isEmpty && off == 0 && accessTy != root then
          let sz := sizeof te accessTy
          let al := max 1 (alignof te accessTy)
          if sz > 0 && sz ≤ am.size && al ≤ am.align then .ok (.established accessTy)
          else .error .outOfBounds
        else if !strict then .ok cur
        else if resolveEffSubobj te root path off accessTy then .ok cur
        else .error .effectiveType

def isNonCharScalar : CType → Bool
  | .int τi => !isCharacterType (.int τi)
  | .ptr .. => true
  | _ => false

def loadObj (te : TagEnv) (strict : Bool) (m : MemState) (p : PtrVal) (τ : CType) :
    Except FaultReason LoadedVal :=
  match p with
  | .obj aid dom idx => do
    let am ← requireLive m aid
    match resolveDomain te dom with
    | none => .error .invalidPointer
    | some di =>
      if idx ≥ di.count then .error .outOfBounds
      else
        let off := di.base + idx * di.stride
        let sz := sizeof te τ
        let al := max 1 (alignof te τ)
        if sz == 0 then .error .invalidPointer
        else if off + sz > am.size then .error .outOfBounds
        else if off % al != 0 then .error .misaligned
        else do
          checkEffectiveRead te strict m aid (accessPathOf dom idx) off τ
          match readBytesFromHeap m.heap aid off sz with
          | none => .error .deadAllocation
          | some bs =>
            match decodeObj te τ bs with
            | some (.unspecified _) =>
              if isNonCharScalar τ then .error .indeterminate
              else .ok (.unspecified τ)
            | some lv => .ok lv
            | none => .error .indeterminate
  | _ => .error .invalidPointer

def storeObj (te : TagEnv) (strict : Bool) (m : MemState) (p : PtrVal) (τ : CType) (lv : LoadedVal)
    (allowInit : Bool := false) : Except FaultReason MemState :=
  match p with
  | .obj aid dom idx => do
    let am ← requireLive m aid
    let ap := accessPathOf dom idx
    if !allowInit && (am.readOnly || pathIsConst te am.origin ap) then .error .readOnly
    else
      match resolveDomain te dom with
      | none => .error .invalidPointer
      | some di =>
        if idx ≥ di.count then .error .outOfBounds
        else
          let off := di.base + idx * di.stride
          let sz := sizeof te τ
          let al := max 1 (alignof te τ)
          if sz == 0 then .error .invalidPointer
          else if off + sz > am.size then .error .outOfBounds
          else if off % al != 0 then .error .misaligned
          else do
            let eff' ← checkEffectiveWrite te strict m aid am ap off τ
            match encodeObj te τ lv with
            | none => .error .invalidPointer
            | some bs =>
              if bs.length != sz then .error .malformedCore
              else
                .ok { m with
                  heap      := writeBytesToHeap m.heap aid off bs
                  effective := m.effective.insert aid eff'
                }
  | _ => .error .invalidPointer

def copyEffFor (te : TagEnv) (m : MemState) (dstAid srcAid : AllocId)
    (dstMeta srcMeta : AllocMeta) (srcDom : SubobjDomain) (srcIdx : Nat)
    (dstOff srcOff n : Nat) : Option EffTypeState :=
  match dstMeta.origin with
  | .declared _ => m.effective.get? dstAid
  | .heap _ =>
    if dstOff == 0 && n == dstMeta.size then
      match m.effective.get? srcAid with
      | some (.declared r) | some (.established r) =>
        if srcOff == 0 && n == srcMeta.size then
          if sizeof te r > 0 && sizeof te r ≤ dstMeta.size && max 1 (alignof te r) ≤ dstMeta.align then
            some (.established r)
          else m.effective.get? dstAid
        else
          match resolvePath te r (accessPathOf srcDom srcIdx) with
          | some (subOff, subTy) =>
            if subOff == srcOff && sizeof te subTy == n && n > 0 &&
               sizeof te subTy ≤ dstMeta.size && max 1 (alignof te subTy) ≤ dstMeta.align then
              some (.established subTy)
            else m.effective.get? dstAid
          | none => m.effective.get? dstAid
      | _ => m.effective.get? dstAid
    else m.effective.get? dstAid

/-- Explicit representation copy (`memmove`): validates liveness and subobject domain bounds
    even for `n == 0` (rejecting `NULL` per ISO C11 §7.24.1p1), allows overlap, preserves `ptrFrag`. -/
def memmoveBytes (te : TagEnv) (m : MemState) (dst src : PtrVal) (n : Nat) :
    Except FaultReason MemState :=
  match dst, src with
  | .obj dstAid dstDom dstIdx, .obj srcAid srcDom srcIdx => do
    let dstMeta ← requireLive m dstAid
    let srcMeta ← requireLive m srcAid
    match resolveDomain te dstDom, resolveDomain te srcDom with
    | some dstDi, some srcDi =>
      if dstIdx > dstDi.count || srcIdx > srcDi.count then .error .outOfBounds
      else
        let dstOff := dstDi.base + dstIdx * dstDi.stride
        let srcOff := srcDi.base + srcIdx * srcDi.stride
        let dstEnd := dstDi.base + dstDi.count * dstDi.stride
        let srcEnd := srcDi.base + srcDi.count * srcDi.stride
        if dstOff + n > dstEnd || srcOff + n > srcEnd ||
           dstOff + n > dstMeta.size || srcOff + n > srcMeta.size then
          .error .outOfBounds
        else if n == 0 then .ok m
        else if dstMeta.readOnly then .error .readOnly
        else
          match readBytesFromHeap m.heap srcAid srcOff n with
          | none => .error .deadAllocation
          | some snap =>
            let effMap := match copyEffFor te m dstAid srcAid dstMeta srcMeta srcDom srcIdx dstOff srcOff n with
              | some e => m.effective.insert dstAid e
              | none => m.effective
            .ok { m with
              heap      := writeBytesToHeap m.heap dstAid dstOff snap
              effective := effMap
            }
    | _, _ => .error .invalidPointer
  | _, _ => .error .invalidPointer

/-- Explicit representation copy (`memcpy`): rejects `NULL` even when `n == 0`, enforces
    subobject domain bounds, rejects overlap, preserves `ptrFrag`. -/
def memcpyBytes (te : TagEnv) (m : MemState) (dst src : PtrVal) (n : Nat) :
    Except FaultReason MemState :=
  match dst, src with
  | .obj dstAid dstDom dstIdx, .obj srcAid srcDom srcIdx => do
    match ptrPhysOffset te (.obj dstAid dstDom dstIdx),
          ptrPhysOffset te (.obj srcAid srcDom srcIdx) with
    | some (_, dstOff), some (_, srcOff) =>
      if n > 0 && dstAid == srcAid && rangesOverlap dstOff srcOff n then .error .invalidPointer
      else memmoveBytes te m dst src n
    | _, _ => .error .outOfBounds
  | _, _ => .error .invalidPointer

-- =========================================================================
-- Strengthened Memory Well-Formedness (`MemWF`) & Preservation Theorems
-- =========================================================================

def effMatchesOrigin (te : TagEnv) (am : AllocMeta) (e : EffTypeState) : Prop :=
  match am.origin, e with
  | .declared ty, .declared ty' =>
    ty = ty' ∧ sizeof te ty > 0 ∧ am.size = sizeof te ty ∧ am.align = max 1 (alignof te ty)
  | .declared _,  _              => False
  | .heap _,      .declared _    => False
  | .heap _,      .untyped       => True
  | .heap _,      .planned ty    =>
    sizeof te ty > 0 ∧ sizeof te ty ≤ am.size ∧ max 1 (alignof te ty) ≤ am.align
  | .heap _,      .established ty =>
    sizeof te ty > 0 ∧ sizeof te ty ≤ am.size ∧ max 1 (alignof te ty) ≤ am.align

structure MemWF (te : TagEnv) (m : MemState) : Prop where
  info_life_iff : ∀ aid, (m.info.get? aid).isSome ↔ (m.life.get? aid).isSome
  aid_duration : ∀ aid am, m.info.get? aid = some am → allocMatchesDuration aid am.duration
  static_always_live : ∀ aid am,
    m.info.get? aid = some am → am.duration = .static → m.life.get? aid = some .live
  live_bytes_some : ∀ aid am off,
    m.info.get? aid = some am → m.life.get? aid = some .live →
    off < am.size → ∃ b, m.heap.get? ⟨aid, off⟩ = some (some b)
  dead_bytes_none : ∀ aid am off,
    m.info.get? aid = some am → m.life.get? aid = some .dead →
    off < am.size → m.heap.get? ⟨aid, off⟩ = some none
  no_oob_bytes : ∀ loc v,
    m.heap.get? loc = some v → ∃ am, m.info.get? loc.aid = some am ∧ loc.off < am.size
  eff_live_iff : ∀ aid, (m.effective.get? aid).isSome ↔ m.life.get? aid = some .live
  eff_origin : ∀ aid am e,
    m.info.get? aid = some am → m.effective.get? aid = some e → effMatchesOrigin te am e
  counters_fresh : ∀ aid, (m.info.get? aid).isSome → allocLtCounters aid m.nextStack m.nextHeap

theorem MemWF_empty (te : TagEnv) : MemWF te MemState.empty where
  info_life_iff _ := by simp [MemState.empty]
  aid_duration _ _ h := by simp [MemState.empty] at h
  static_always_live _ _ h _ := by simp [MemState.empty] at h
  live_bytes_some _ _ _ h _ _ := by simp [MemState.empty] at h
  dead_bytes_none _ _ _ h _ _ := by simp [MemState.empty] at h
  no_oob_bytes _ _ h := by simp [MemState.empty] at h
  eff_live_iff _ := by simp [MemState.empty]
  eff_origin _ _ _ h _ := by simp [MemState.empty] at h
  counters_fresh _ h := by simp [MemState.empty] at h

theorem MemWF_writeBytes_same {te : TagEnv} {m : MemState} {aid : AllocId}
    {am : AllocMeta} {off : Nat} {bs : List MemByte}
    (hwf : MemWF te m)
    (hinfo : m.info.get? aid = some am)
    (hlive : m.life.get? aid = some .live)
    (hbound : off + bs.length ≤ am.size) :
    MemWF te { m with heap := writeBytesToHeap m.heap aid off bs } where
  info_life_iff := hwf.info_life_iff
  aid_duration := hwf.aid_duration
  static_always_live := hwf.static_always_live
  live_bytes_some a ma o ha hl ho := by
    rw [get?_writeBytesToHeap]
    split
    · exact ⟨bs[o - off]!, rfl⟩
    · exact hwf.live_bytes_some a ma o ha hl ho
  dead_bytes_none a ma o ha hd ho := by
    rw [get?_writeBytesToHeap]
    split
    · next hcond =>
      have : a = aid := hcond.1
      subst this; rw [hlive] at hd; cases hd
    · exact hwf.dead_bytes_none a ma o ha hd ho
  no_oob_bytes loc v hv := by
    rw [get?_writeBytesToHeap] at hv
    split at hv
    · next hcond =>
      refine ⟨am, ?_, by omega⟩
      cases loc; dsimp only at hcond ⊢; rw [hcond.1]; exact hinfo
    · exact hwf.no_oob_bytes loc v hv
  eff_live_iff := hwf.eff_live_iff
  eff_origin := hwf.eff_origin
  counters_fresh := hwf.counters_fresh

theorem MemWF_allocFresh {te : TagEnv} {m : MemState} {aid : AllocId}
    {dur : StorageDuration} {orig : AllocOrigin} {eff : EffTypeState}
    {sz al : Nat} {bs : List MemByte} {ro : Bool} {ns nh : Nat}
    (hwf : MemWF te m)
    (hfresh : m.info.get? aid = none)
    (hdur : allocMatchesDuration aid dur)
    (hlen : bs.length = sz)
    (horig : effMatchesOrigin te ⟨dur, orig, sz, al, ro⟩ eff)
    (hns : m.nextStack ≤ ns)
    (hnh : m.nextHeap ≤ nh)
    (hlt : allocLtCounters aid ns nh) :
    MemWF te {
      heap      := writeBytesToHeap m.heap aid 0 bs
      info      := m.info.insert aid ⟨dur, orig, sz, al, ro⟩
      life      := m.life.insert aid .live
      effective := m.effective.insert aid eff
      nextStack := ns
      nextHeap  := nh
    } where
  info_life_iff a := by
    change ((m.info.insert aid _).get? a).isSome ↔ ((m.life.insert aid _).get? a).isSome
    rw [ext_get?_insert, ext_get?_insert]
    by_cases h : aid = a
    · simp [h]
    · simp only [h, ↓reduceIte]; exact hwf.info_life_iff a
  aid_duration a ma ha := by
    rw [ext_get?_insert] at ha
    split at ha
    · next heq => subst heq; cases ha; exact hdur
    · exact hwf.aid_duration a ma ha
  static_always_live a ma ha hs := by
    rw [ext_get?_insert] at ha ⊢
    split at ha
    · next heq => subst heq; simp
    · next hne =>
      simp only [hne, ↓reduceIte]
      exact hwf.static_always_live a ma ha hs
  live_bytes_some a ma o ha hl ho := by
    rw [ext_get?_insert] at ha
    rw [get?_writeBytesToHeap]
    split at ha
    · next heq =>
      cases heq; cases ha
      have hcond : aid = aid ∧ 0 ≤ o ∧ o < 0 + bs.length := ⟨rfl, Nat.zero_le o, by rw [Nat.zero_add, hlen]; exact ho⟩
      exact ⟨bs[o - 0]!, by rw [ite_eq_left hcond]⟩
    · next hne =>
      have hl' : m.life.get? a = some .live := by
        rw [ext_get?_insert] at hl; simp [hne] at hl; exact hl
      have hnot : ¬ (a = aid ∧ 0 ≤ o ∧ o < 0 + bs.length) := fun h => hne h.1.symm
      simp only [hnot, ↓reduceIte]
      exact hwf.live_bytes_some a ma o ha hl' ho
  dead_bytes_none a ma o ha hd ho := by
    rw [ext_get?_insert] at ha
    rw [ext_get?_insert] at hd
    rw [get?_writeBytesToHeap]
    split at ha
    · next heq => subst heq; simp at hd
    · next hne =>
      simp only [hne, ↓reduceIte] at hd
      have hnot : ¬ (a = aid ∧ 0 ≤ o ∧ o < 0 + bs.length) := fun h => hne h.1.symm
      simp only [hnot, ↓reduceIte]
      exact hwf.dead_bytes_none a ma o ha hd ho
  no_oob_bytes loc v hv := by
    rw [get?_writeBytesToHeap] at hv
    split at hv
    · next hcond =>
      refine ⟨⟨dur, orig, sz, al, ro⟩, ?_, ?_⟩
      · rw [ext_get?_insert]; simp [hcond.1]
      · have hlt := hcond.2.2; rw [Nat.zero_add, hlen] at hlt; exact hlt
    · obtain ⟨ma, hma, ho⟩ := hwf.no_oob_bytes loc v hv
      refine ⟨ma, ?_, ho⟩
      rw [ext_get?_insert]
      have hne : aid ≠ loc.aid := fun heq => by rw [← heq, hfresh] at hma; cases hma
      simp only [hne, ↓reduceIte]
      exact hma
  eff_live_iff a := by
    change ((m.effective.insert aid _).get? a).isSome ↔ (m.life.insert aid _).get? a = some .live
    rw [ext_get?_insert, ext_get?_insert]
    by_cases h : aid = a
    · simp [h]
    · simp only [h, ↓reduceIte]; exact hwf.eff_live_iff a
  eff_origin a ma e ha he := by
    rw [ext_get?_insert] at ha he
    split at ha
    · next heq => subst heq; simp at he; cases ha; cases he; exact horig
    · next hne =>
      simp only [hne, ↓reduceIte] at he
      exact hwf.eff_origin a ma e ha he
  counters_fresh a ha := by
    rw [ext_get?_insert] at ha
    split at ha
    · next heq => subst heq; exact hlt
    · have h0 := hwf.counters_fresh a ha
      cases a <;> simp only [allocLtCounters] at h0 ⊢ <;> omega

theorem MemWF_allocDeclared {te : TagEnv} {m m' : MemState} {aid : AllocId}
    {dur : StorageDuration} {τ : CType} {initBytes : List MemByte} {ro : Bool}
    (hwf : MemWF te m)
    (h : allocDeclared te m aid dur τ initBytes ro = .ok m') :
    MemWF te m' := by
  unfold allocDeclared at h
  by_cases hdur : allocMatchesDuration aid dur
  · simp only [hdur, not_true_eq_false, ↓reduceIte] at h
    cases hget : m.info.get? aid with
    | some _ => simp only [hget, Option.isSome_some, ↓reduceIte] at h; cases h
    | none =>
      simp only [hget, Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at h
      by_cases hsz : (sizeof te τ == 0 || initBytes.length != sizeof te τ) = true
      · simp [hsz] at h
      · simp only [hsz, Bool.false_eq_true, ↓reduceIte] at h
        cases h
        simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne, ne_eq, not_or] at hsz
        have hpos : sizeof te τ > 0 := Nat.pos_of_ne_zero hsz.1
        have hlen : initBytes.length = sizeof te τ := Classical.byContradiction hsz.2
        refine MemWF_allocFresh hwf hget hdur hlen ⟨rfl, hpos, rfl, rfl⟩ ?_ ?_ ?_
        · cases aid <;> simp <;> omega
        · cases aid <;> simp <;> omega
        · cases aid <;> simp [allocLtCounters] <;> omega
  · simp [hdur] at h

theorem MemWF_createStack {te : TagEnv} {m m' : MemState} {aid : AllocId} {p : PtrVal}
    {τ : CType} {ro : Bool}
    (hwf : MemWF te m) (h : createStack te m τ ro = .ok (aid, p, m')) :
    MemWF te m' := by
  unfold createStack at h
  dsimp only at h
  split at h
  · cases h
  · next hnz =>
    cases h
    have hpos : sizeof te τ > 0 := Nat.pos_of_ne_zero (by simpa using hnz)
    have hfresh : m.info.get? (.stack m.nextStack) = none := by
      cases hget : m.info.get? (.stack m.nextStack) with
      | none => rfl
      | some _ =>
        have hlt := hwf.counters_fresh (.stack m.nextStack) (by simp only [hget, Option.isSome_some])
        simp [allocLtCounters] at hlt
    exact MemWF_allocFresh hwf hfresh trivial (by simp) ⟨rfl, hpos, rfl, rfl⟩ (Nat.le_succ _) (Nat.le_refl _) (by simp [allocLtCounters])

theorem MemWF_mallocHeap {te : TagEnv} {m m' : MemState} {aid : AllocId} {p : PtrVal}
    {plan? : Option CType} {sz al : Nat}
    (hwf : MemWF te m) (h : mallocHeap te m plan? sz al = .ok (aid, p, m')) :
    MemWF te m' := by
  unfold mallocHeap at h
  split at h
  · cases h
  · have hfresh : m.info.get? (.heap m.nextHeap) = none := by
      cases hget : m.info.get? (.heap m.nextHeap) with
      | none => rfl
      | some _ =>
        have hlt := hwf.counters_fresh (.heap m.nextHeap) (by simp only [hget, Option.isSome_some])
        simp [allocLtCounters] at hlt
    cases plan? with
    | some τ =>
      dsimp only at h
      split at h
      · cases h
      · next hfit =>
        cases h
        have hfit' : sizeof te τ > 0 ∧ sizeof te τ ≤ sz ∧ max 1 (alignof te τ) ≤ al := by
          simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq, not_or] at hfit
          omega
        exact MemWF_allocFresh hwf hfresh trivial (by simp) hfit' (Nat.le_refl _) (Nat.le_succ _) (by simp [allocLtCounters])
    | none =>
      cases h
      exact MemWF_allocFresh hwf hfresh trivial (by simp) trivial (Nat.le_refl _) (Nat.le_succ _) (by simp [allocLtCounters])

theorem MemWF_die {te : TagEnv} {m : MemState} {aid : AllocId} {am : AllocMeta}
    (hwf : MemWF te m)
    (hinfo : m.info.get? aid = some am)
    (hnonStatic : am.duration ≠ .static) :
    MemWF te { m with
      heap      := tombstoneBytesInHeap m.heap aid 0 am.size
      life      := m.life.insert aid .dead
      effective := m.effective.erase aid
    } where
  info_life_iff a := by
    change (m.info.get? a).isSome ↔ ((m.life.insert aid .dead).get? a).isSome
    rw [ext_get?_insert]
    by_cases h : aid = a
    · subst h; simp only [↓reduceIte, hinfo, Option.isSome_some]
    · simp only [h, ↓reduceIte]; exact hwf.info_life_iff a
  aid_duration := hwf.aid_duration
  static_always_live a ma ha hs := by
    rw [ext_get?_insert]
    split
    · next heq => subst heq; rw [hinfo] at ha; cases ha; exact absurd hs hnonStatic
    · exact hwf.static_always_live a ma ha hs
  live_bytes_some a ma o ha hl ho := by
    rw [ext_get?_insert] at hl
    split at hl
    · cases hl
    · next hne =>
      rw [get?_tombstoneBytesInHeap]
      have hnot : ¬ (a = aid ∧ 0 ≤ o ∧ o < 0 + am.size) := fun hc => hne hc.1.symm
      simp only [hnot, ↓reduceIte]
      exact hwf.live_bytes_some a ma o ha hl ho
  dead_bytes_none a ma o ha hd ho := by
    rw [ext_get?_insert] at hd
    rw [get?_tombstoneBytesInHeap]
    split at hd
    · next heq =>
      subst heq; rw [hinfo] at ha; cases ha
      have hcond : aid = aid ∧ 0 ≤ o ∧ o < 0 + am.size := ⟨rfl, Nat.zero_le o, by rw [Nat.zero_add]; exact ho⟩
      rw [ite_eq_left hcond]
    · next hne =>
      have hnot : ¬ (a = aid ∧ 0 ≤ o ∧ o < 0 + am.size) := fun hc => hne hc.1.symm
      simp only [hnot, ↓reduceIte]
      exact hwf.dead_bytes_none a ma o ha hd ho
  no_oob_bytes loc v hv := by
    rw [get?_tombstoneBytesInHeap] at hv
    split at hv
    · next hc =>
      refine ⟨am, ?_, by omega⟩
      cases loc; dsimp only at hc ⊢; rw [hc.1]; exact hinfo
    · exact hwf.no_oob_bytes loc v hv
  eff_live_iff a := by
    rw [ext_get?_erase, ext_get?_insert]
    split
    · simp
    · exact hwf.eff_live_iff a
  eff_origin a ma e ha he := by
    rw [ext_get?_erase] at he
    split at he
    · cases he
    · exact hwf.eff_origin a ma e ha he
  counters_fresh := hwf.counters_fresh

theorem requireLive_ok {m : MemState} {aid : AllocId} {am : AllocMeta}
    (h : requireLive m aid = .ok am) :
    m.life.get? aid = some .live ∧ m.info.get? aid = some am := by
  unfold requireLive at h
  cases hl : m.life.get? aid with
  | none => rw [hl] at h; cases h
  | some l =>
    cases l with
    | dead => rw [hl] at h; cases h
    | live =>
      rw [hl] at h
      cases hi : m.info.get? aid with
      | none => rw [hi] at h; cases h
      | some ma => rw [hi] at h; cases h; exact ⟨rfl, rfl⟩

theorem MemWF_freeHeap {te : TagEnv} {m m' : MemState} {p : PtrVal}
    (hwf : MemWF te m) (h : freeHeap te m p = .ok m') :
    MemWF te m' := by
  cases p with
  | null => cases h; exact hwf
  | funPtr _ => cases h
  | wild _ => cases h
  | obj aid dom idx =>
    simp only [freeHeap, bind, Except.bind] at h
    cases hr : requireLive m aid with
    | error e => rw [hr] at h; cases h
    | ok am =>
      rw [hr] at h; dsimp only at h
      obtain ⟨_, hinfo⟩ := requireLive_ok hr
      split at h; · cases h
      next hdur =>
      have hnonStatic : am.duration ≠ .static := by
        intro hs; simp [hs] at hdur
      cases hp : ptrPhysOffset te (.obj aid dom idx) with
      | none => rw [hp] at h; cases h
      | some pair =>
        rw [hp] at h; cases pair with
        | mk a o =>
          cases o with
          | zero => cases h; exact MemWF_die hwf hinfo hnonStatic
          | succ _ => cases h

theorem MemWF_killStack {te : TagEnv} {m m' : MemState} {aid : AllocId}
    (hwf : MemWF te m) (h : killStack m aid = .ok m') :
    MemWF te m' := by
  simp only [killStack, bind, Except.bind] at h
  cases hr : requireLive m aid with
  | error e => rw [hr] at h; cases h
  | ok am =>
    rw [hr] at h; dsimp only at h
    obtain ⟨_, hinfo⟩ := requireLive_ok hr
    split at h; · cases h
    next hdur =>
    have hnonStatic : am.duration ≠ .static := by
      intro hs; simp [hs] at hdur
    cases h; exact MemWF_die hwf hinfo hnonStatic

private theorem checkEffectiveWrite_origin {te : TagEnv} {strict : Bool} {m : MemState}
    {aid : AllocId} {am : AllocMeta} {path : ObjPath} {off : Nat} {accessTy : CType} {eff' : EffTypeState}
    (hwf : MemWF te m)
    (hinfo : m.info.get? aid = some am)
    (h : checkEffectiveWrite te strict m aid am path off accessTy = .ok eff') :
    effMatchesOrigin te am eff' := by
  unfold checkEffectiveWrite at h
  cases he : m.effective.get? aid with
  | none => rw [he] at h; cases h
  | some cur =>
    rw [he] at h
    dsimp only at h
    have hcur := hwf.eff_origin aid am cur hinfo he
    by_cases hchar : isCharacterType accessTy = true
    · simp only [hchar, ↓reduceIte] at h
      cases h; exact hcur
    · simp only [hchar, Bool.false_eq_true, ↓reduceIte] at h
      cases cur with
      | declared root =>
        by_cases hst : strict = false
        · simp [hst] at h; subst h; exact hcur
        · have hst' : strict = true := by cases strict <;> simp_all
          simp only [hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
          split at h <;> cases h; exact hcur
      | untyped =>
        cases horig : am.origin with
        | declared _ => simp [effMatchesOrigin, horig] at hcur
        | heap _ =>
          by_cases hpe : (path.isEmpty && off == 0) = true
          · simp only [hpe, ↓reduceIte] at h
            by_cases hok : (sizeof te accessTy > 0 && sizeof te accessTy ≤ am.size && max 1 (alignof te accessTy) ≤ am.align) = true
            · simp only [hok, ↓reduceIte] at h
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              simp only [effMatchesOrigin, horig]; exact ⟨hok.1.1, hok.1.2, hok.2⟩
            · simp [hok] at h
          · simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hst : strict = false
            · simp [hst] at h; subst h; exact hcur
            · simp [show strict = true by cases strict <;> simp_all] at h
      | planned root =>
        cases horig : am.origin with
        | declared _ => simp [effMatchesOrigin, horig] at hcur
        | heap _ =>
          by_cases hpe : (path.isEmpty && off == 0) = true
          · simp only [hpe, ↓reduceIte] at h
            by_cases hok : (sizeof te accessTy > 0 && sizeof te accessTy ≤ am.size && max 1 (alignof te accessTy) ≤ am.align) = true
            · simp only [hok, ↓reduceIte] at h
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              simp only [effMatchesOrigin, horig]; exact ⟨hok.1.1, hok.1.2, hok.2⟩
            · simp [hok] at h
          · simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hst : strict = false
            · simp [hst] at h; subst h; exact hcur
            · have hst' : strict = true := by cases strict <;> simp_all
              simp only [hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              split at h <;> cases h; exact hcur
      | established root =>
        cases horig : am.origin with
        | declared _ => simp [effMatchesOrigin, horig] at hcur
        | heap _ =>
          by_cases hpe : (path.isEmpty && off == 0 && accessTy != root) = true
          · simp only [hpe, ↓reduceIte] at h
            by_cases hok : (sizeof te accessTy > 0 && sizeof te accessTy ≤ am.size && max 1 (alignof te accessTy) ≤ am.align) = true
            · simp only [hok, ↓reduceIte] at h
              cases h
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
              simp only [effMatchesOrigin, horig]; exact ⟨hok.1.1, hok.1.2, hok.2⟩
            · simp [hok] at h
          · simp only [hpe, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hst : strict = false
            · simp [hst] at h; subst h; exact hcur
            · have hst' : strict = true := by cases strict <;> simp_all
              simp only [hst', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
              split at h <;> cases h; exact hcur

theorem MemWF_storeObj {te : TagEnv} {strict : Bool} {m m' : MemState}
    {p : PtrVal} {τ : CType} {lv : LoadedVal} {allowInit : Bool}
    (hwf : MemWF te m) (h : storeObj te strict m p τ lv allowInit = .ok m') :
    MemWF te m' := by
  cases p with
  | null => cases h
  | funPtr _ => cases h
  | wild _ => cases h
  | obj aid dom idx =>
    simp only [storeObj, bind, Except.bind] at h
    cases hr : requireLive m aid with
    | error e => rw [hr] at h; cases h
    | ok am =>
      rw [hr] at h; dsimp only at h
      obtain ⟨hlive, hinfo⟩ := requireLive_ok hr
      split at h; · cases h
      cases hd : resolveDomain te dom with
      | none => rw [hd] at h; cases h
      | some di =>
        rw [hd] at h; dsimp only at h
        split at h; · cases h
        split at h; · cases h
        split at h; · cases h
        next hbound =>
        split at h; · cases h
        cases hc : checkEffectiveWrite te strict m aid am (accessPathOf dom idx) (di.base + idx * di.stride) τ with
        | error e => rw [hc] at h; cases h
        | ok eff' =>
          rw [hc] at h; dsimp only at h
          cases henc : encodeObj te τ lv with
          | none => rw [henc] at h; cases h
          | some bs =>
            rw [henc] at h; dsimp only at h
            split at h; · cases h
            next hlen =>
            cases h
            have hbs_len : bs.length = sizeof te τ :=
              Classical.byContradiction (fun hne => hlen (by simp [hne]))
            have hbound' : di.base + idx * di.stride + bs.length ≤ am.size := by
              rw [hbs_len]; omega
            have h1 := MemWF_writeBytes_same hwf hinfo hlive hbound'
            have horig := checkEffectiveWrite_origin hwf hinfo hc
            exact {
              info_life_iff := h1.info_life_iff
              aid_duration := h1.aid_duration
              static_always_live := h1.static_always_live
              live_bytes_some := h1.live_bytes_some
              dead_bytes_none := h1.dead_bytes_none
              no_oob_bytes := h1.no_oob_bytes
              eff_live_iff := fun a => by
                rw [ext_get?_insert]
                split
                · next heq => subst heq; simp only [Option.isSome_some, true_iff]; exact hlive
                · exact h1.eff_live_iff a
              eff_origin := fun a ma e ha he => by
                rw [ext_get?_insert] at he
                split at he
                · next heq => subst heq; simp only [hinfo, Option.some.injEq] at ha; subst ha; cases he; exact horig
                · exact h1.eff_origin a ma e ha he
              counters_fresh := h1.counters_fresh
            }

private theorem readBytesFromHeap_length {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {start n : Nat} {bs : List MemByte}
    (hr : readBytesFromHeap h aid start n = some bs) :
    bs.length = n := by
  induction n generalizing start bs with
  | zero => simp [readBytesFromHeap] at hr; subst hr; rfl
  | succ k ih =>
    unfold readBytesFromHeap at hr
    cases hg : h.get? ⟨aid, start⟩ with
    | none => rw [hg] at hr; cases hr
    | some ob =>
      cases ob with
      | none => rw [hg] at hr; cases hr
      | some b =>
        rw [hg] at hr
        cases ht : readBytesFromHeap h aid (start + 1) k with
        | none => rw [ht] at hr; cases hr
        | some rest =>
          rw [ht] at hr; simp at hr; subst hr
          simp [ih ht]

private theorem copyEffFor_origin {te : TagEnv} {m : MemState} {dstAid srcAid : AllocId}
    {dstMeta srcMeta : AllocMeta} {srcDom : SubobjDomain} {srcIdx dstOff srcOff n : Nat} {e : EffTypeState}
    (hwf : MemWF te m) (hdstInfo : m.info.get? dstAid = some dstMeta)
    (heq : copyEffFor te m dstAid srcAid dstMeta srcMeta srcDom srcIdx dstOff srcOff n = some e) :
    effMatchesOrigin te dstMeta e := by
  unfold copyEffFor at heq
  cases ho : dstMeta.origin with
  | declared _ =>
    rw [ho] at heq
    exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
  | heap _ =>
    rw [ho] at heq
    by_cases hfull : (dstOff == 0 && n == dstMeta.size) = true
    · simp only [hfull, ↓reduceIte] at heq
      cases hs : m.effective.get? srcAid with
      | none =>
        simp only [hs] at heq
        exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
      | some se =>
        cases se with
        | untyped | planned _ =>
          simp only [hs] at heq
          exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
        | declared r | established r =>
          simp only [hs] at heq
          by_cases hsrcFull : (srcOff == 0 && n == srcMeta.size) = true
          · simp only [hsrcFull, ↓reduceIte] at heq
            by_cases hfit : (sizeof te r > 0 && sizeof te r ≤ dstMeta.size && max 1 (alignof te r) ≤ dstMeta.align) = true
            · simp only [hfit, ↓reduceIte, Option.some.injEq] at heq
              subst heq
              simp only [Bool.and_eq_true, decide_eq_true_eq] at hfit
              simp only [effMatchesOrigin, ho]; exact ⟨hfit.1.1, hfit.1.2, hfit.2⟩
            · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at heq
              exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
          · simp only [hsrcFull, Bool.false_eq_true, ↓reduceIte] at heq
            cases hrp : resolvePath te r (accessPathOf srcDom srcIdx) with
            | none =>
              simp only [hrp] at heq
              exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
            | some pair =>
              simp only [hrp] at heq
              by_cases hfit : (pair.1 == srcOff && sizeof te pair.2 == n && n > 0 &&
                  sizeof te pair.2 ≤ dstMeta.size && max 1 (alignof te pair.2) ≤ dstMeta.align) = true
              · simp only [hfit, ↓reduceIte, Option.some.injEq] at heq
                subst heq
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hfit
                simp only [effMatchesOrigin, ho]
                exact ⟨by omega, hfit.1.2, hfit.2⟩
              · simp only [hfit, Bool.false_eq_true, ↓reduceIte] at heq
                exact hwf.eff_origin dstAid dstMeta e hdstInfo heq
    · simp only [hfull, Bool.false_eq_true, ↓reduceIte] at heq
      exact hwf.eff_origin dstAid dstMeta e hdstInfo heq

theorem MemWF_memmoveBytes {te : TagEnv} {m m' : MemState} {dst src : PtrVal} {n : Nat}
    (hwf : MemWF te m) (h : memmoveBytes te m dst src n = .ok m') :
    MemWF te m' := by
  unfold memmoveBytes at h
  cases dst with
  | null | funPtr _ | wild _ => cases h
  | obj dstAid dstDom dstIdx =>
    cases src with
    | null | funPtr _ | wild _ => cases h
    | obj srcAid srcDom srcIdx =>
      simp only [bind, Except.bind] at h
      cases hrd : requireLive m dstAid with
      | error _ => rw [hrd] at h; cases h
      | ok dstMeta =>
        rw [hrd] at h; dsimp only at h
        obtain ⟨hdstLive, hdstInfo⟩ := requireLive_ok hrd
        cases hrs : requireLive m srcAid with
        | error _ => rw [hrs] at h; cases h
        | ok srcMeta =>
          rw [hrs] at h; dsimp only at h
          cases hd1 : resolveDomain te dstDom with
          | none => simp [hd1] at h
          | some dstDi =>
            cases hd2 : resolveDomain te srcDom with
            | none => simp [hd1, hd2] at h
            | some srcDi =>
              simp only [hd1, hd2] at h
              split at h; · cases h
              split at h; · cases h
              next hbounds =>
              split at h
              · cases h; exact hwf
              · split at h; · cases h
                cases hrb : readBytesFromHeap m.heap srcAid (srcDi.base + srcIdx * srcDi.stride) n with
                | none => simp [hrb] at h
                | some snap =>
                  simp only [hrb] at h
                  have hsnap_len : snap.length = n := readBytesFromHeap_length hrb
                  have hdstBound : dstDi.base + dstIdx * dstDi.stride + snap.length ≤ dstMeta.size := by
                    rw [hsnap_len]
                    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or] at hbounds
                    omega
                  have h1 := MemWF_writeBytes_same hwf hdstInfo hdstLive hdstBound
                  cases h
                  cases heff : copyEffFor te m dstAid srcAid dstMeta srcMeta srcDom srcIdx
                      (dstDi.base + dstIdx * dstDi.stride) (srcDi.base + srcIdx * srcDi.stride) n with
                  | none => exact h1
                  | some e =>
                    have horig := copyEffFor_origin hwf hdstInfo heff
                    exact {
                      info_life_iff := h1.info_life_iff
                      aid_duration := h1.aid_duration
                      static_always_live := h1.static_always_live
                      live_bytes_some := h1.live_bytes_some
                      dead_bytes_none := h1.dead_bytes_none
                      no_oob_bytes := h1.no_oob_bytes
                      eff_live_iff := fun a => by
                        rw [ext_get?_insert]
                        split
                        · next heq => subst heq; simp only [Option.isSome_some, true_iff]; exact hdstLive
                        · exact h1.eff_live_iff a
                      eff_origin := fun a ma e' ha he => by
                        rw [ext_get?_insert] at he
                        split at he
                        · next heq =>
                          subst heq; simp only [hdstInfo, Option.some.injEq] at ha
                          subst ha; cases he; exact horig
                        · exact h1.eff_origin a ma e' ha he
                      counters_fresh := h1.counters_fresh
                    }

theorem MemWF_memcpyBytes {te : TagEnv} {m m' : MemState} {dst src : PtrVal} {n : Nat}
    (hwf : MemWF te m) (h : memcpyBytes te m dst src n = .ok m') :
    MemWF te m' := by
  unfold memcpyBytes at h
  cases dst with
  | null | funPtr _ | wild _ => cases h
  | obj dstAid dstDom dstIdx =>
    cases src with
    | null | funPtr _ | wild _ => cases h
    | obj srcAid srcDom srcIdx =>
      cases hpo1 : ptrPhysOffset te (.obj dstAid dstDom dstIdx) with
      | none => simp [hpo1] at h
      | some p1 =>
        cases hpo2 : ptrPhysOffset te (.obj srcAid srcDom srcIdx) with
        | none => simp [hpo1, hpo2] at h
        | some p2 =>
          simp only [hpo1, hpo2] at h
          split at h
          · cases h
          · exact MemWF_memmoveBytes hwf h

-- =========================================================================
-- Codec & Heap Reading Lemmas
-- =========================================================================

theorem encodeObj_int (te : TagEnv) (τi : IntType) (n : Int) (hin : inRange τi n = true) :
    encodeObj te (.int τi) (.specified (.int τi n)) = some (encodeInt τi n) := by
  simp [encodeObj, typeDepth, typeDepthAux, encodeObjAux, hin]

theorem decodeObj_int (te : TagEnv) (τi : IntType) (bs : List MemByte) :
    decodeObj te (.int τi) bs = decodeInt τi bs := by
  simp [decodeObj, typeDepth, typeDepthAux, decodeObjAux]

theorem encodeObj_ptr (te : TagEnv) (q : Qualifiers) (pt : CType) (p : PtrVal) :
    encodeObj te (.ptr q pt) (.specified (.ptr p)) = some (encodePtr p) := by
  simp [encodeObj, typeDepth, typeDepthAux, encodeObjAux]

theorem decodeObj_ptr (te : TagEnv) (q : Qualifiers) (pt : CType) (bs : List MemByte) :
    decodeObj te (.ptr q pt) bs = decodePtrTyped (.ptr q pt) bs := by
  simp [decodeObj, typeDepth, typeDepthAux, decodeObjAux]

theorem readBytesFromHeap_eq {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {bs : List MemByte}
    (hall : ∀ i (hi : i < bs.length), h.get? ⟨aid, start + i⟩ = some (some bs[i])) :
    readBytesFromHeap h aid start bs.length = some bs := by
  induction bs generalizing start with
  | nil => rfl
  | cons b rest ih =>
    simp only [List.length_cons, readBytesFromHeap]
    have h0 : h.get? ⟨aid, start⟩ = some (some b) := by
      have := hall 0 (by simp)
      simpa using this
    rw [h0]
    have hrest : readBytesFromHeap h aid (start + 1) rest.length = some rest := by
      apply ih
      intro i hi
      have := hall (i + 1) (by simp; omega)
      have heq : start + (i + 1) = (start + 1) + i := by omega
      rw [heq] at this
      simpa using this
    rw [hrest]; rfl

theorem readBytesFromHeap_some_get? {h : ByteHeapF (Option MemByte)} {aid : AllocId}
    {start : Nat} {bs : List MemByte}
    (hread : readBytesFromHeap h aid start bs.length = some bs) :
    ∀ i (hi : i < bs.length), h.get? ⟨aid, start + i⟩ = some (some bs[i]) := by
  induction bs generalizing start with
  | nil => intro i hi; simp at hi
  | cons b rest ih =>
    simp only [List.length_cons, readBytesFromHeap] at hread
    cases h0 : h.get? ⟨aid, start⟩ with
    | none => rw [h0] at hread; cases hread
    | some ob =>
      cases ob with
      | none => rw [h0] at hread; cases hread
      | some b0 =>
        rw [h0] at hread
        cases hr : readBytesFromHeap h aid (start + 1) rest.length with
        | none => rw [hr] at hread; cases hread
        | some rs =>
          rw [hr] at hread
          simp only [Option.map_some, Option.some.injEq, List.cons.injEq] at hread
          obtain ⟨rfl, rfl⟩ := hread
          intro i hi
          cases i with
          | zero => simpa using h0
          | succ j =>
            have hj : j < rs.length := by simp at hi; omega
            have := ih hr j hj
            have heq : start + (j + 1) = start + 1 + j := by omega
            rw [heq]; simpa using this

theorem readBytesFromHeap_writeBytesToHeap {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {start : Nat} {bs : List MemByte} :
    readBytesFromHeap (writeBytesToHeap h aid start bs) aid start bs.length = some bs := by
  apply readBytesFromHeap_eq
  intro i hi
  rw [get?_writeBytesToHeap]
  have hcond : (⟨aid, start + i⟩ : ByteLoc).aid = aid ∧
      start ≤ (⟨aid, start + i⟩ : ByteLoc).off ∧
      (⟨aid, start + i⟩ : ByteLoc).off < start + bs.length :=
    ⟨rfl, Nat.le_add_right _ _, by dsimp; omega⟩
  rw [ite_eq_left hcond]
  have hsub : start + i - start = i := by omega
  simp [hsub, hi]

theorem writeBytesToHeap_nil (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    writeBytesToHeap h aid start [] = h := rfl

theorem tombstoneBytesInHeap_zero (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    tombstoneBytesInHeap h aid start 0 = h := rfl

theorem readBytesFromHeap_zero (h : ByteHeapF (Option MemByte)) (aid : AllocId) (start : Nat) :
    readBytesFromHeap h aid start 0 = some [] := rfl

theorem readBytesFromHeap_writeBytesToHeap_len {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {start n : Nat} {bs : List MemByte} (hn : n = bs.length) :
    readBytesFromHeap (writeBytesToHeap h aid start bs) aid start n = some bs := by
  subst hn
  exact readBytesFromHeap_writeBytesToHeap

theorem readBytesFromHeap_split (h : ByteHeapF (Option MemByte)) (aid : AllocId)
    (start m n : Nat) :
    readBytesFromHeap h aid start (m + n) =
      (readBytesFromHeap h aid start m).bind (fun xs =>
        (readBytesFromHeap h aid (start + m) n).map (xs ++ ·)) := by
  induction m generalizing start with
  | zero =>
    simp only [Nat.zero_add, Nat.add_zero, readBytesFromHeap_zero, Option.bind_some,
      List.nil_append]
    cases readBytesFromHeap h aid start n <;> rfl
  | succ m ih =>
    have hadd : m + 1 + n = (m + n) + 1 := by omega
    rw [hadd]
    simp only [readBytesFromHeap]
    cases hg : h.get? ⟨aid, start⟩ with
    | none => simp
    | some ob =>
      cases ob with
      | none => simp
      | some b =>
        simp only [ih (start + 1)]
        have hidx : start + 1 + m = start + (m + 1) := by omega
        rw [hidx]
        cases readBytesFromHeap h aid (start + 1) m with
        | none => simp
        | some xs =>
          cases readBytesFromHeap h aid (start + (m + 1)) n <;> simp

theorem readBytesFromHeap_writeBytesToHeap_inside {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {w s n : Nat} {bs : List MemByte}
    (hlo : w ≤ s) (hhi : s + n ≤ w + bs.length) :
    readBytesFromHeap (writeBytesToHeap h aid w bs) aid s n =
      some ((bs.drop (s - w)).take n) := by
  let sub := (bs.drop (s - w)).take n
  have hlen : sub.length = n := by
    simp only [sub, List.length_take, List.length_drop]
    omega
  rw [show readBytesFromHeap (writeBytesToHeap h aid w bs) aid s n =
      readBytesFromHeap (writeBytesToHeap h aid w bs) aid s sub.length from by rw [hlen]]
  change readBytesFromHeap (writeBytesToHeap h aid w bs) aid s sub.length = some sub
  apply readBytesFromHeap_eq
  intro i hi
  rw [get?_writeBytesToHeap]
  have hi' : i < n := by omega
  have hcond : (⟨aid, s + i⟩ : ByteLoc).aid = aid ∧
      w ≤ (⟨aid, s + i⟩ : ByteLoc).off ∧
      (⟨aid, s + i⟩ : ByteLoc).off < w + bs.length :=
    ⟨rfl, by dsimp; omega, by dsimp; omega⟩
  rw [ite_eq_left hcond]
  have hsub : s + i - w = (s - w) + i := by omega
  have hlt : (s - w) + i < bs.length := by omega
  dsimp only
  rw [hsub]
  simp [sub, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hlt,
    List.getElem_take, List.getElem_drop]

theorem readBytesFromHeap_writeBytesToHeap_disjoint' {h : ByteHeapF (Option MemByte)}
    {aid1 aid2 : AllocId} {off1 off2 n : Nat} {bs : List MemByte}
    (hdisj : aid1 ≠ aid2 ∨ off1 + n ≤ off2 ∨ off2 + bs.length ≤ off1 ∨ bs.length = 0) :
    readBytesFromHeap (writeBytesToHeap h aid2 off2 bs) aid1 off1 n =
      readBytesFromHeap h aid1 off1 n := by
  induction n generalizing off1 with
  | zero => rfl
  | succ n ih =>
    have hcell : (writeBytesToHeap h aid2 off2 bs).get? ⟨aid1, off1⟩ = h.get? ⟨aid1, off1⟩ := by
      rw [get?_writeBytesToHeap]
      have hneg : ¬ (aid1 = aid2 ∧ off2 ≤ off1 ∧ off1 < off2 + bs.length) := by
        rintro ⟨rfl, h1, h2⟩
        rcases hdisj with hne | hle | hge | h0
        · exact hne rfl
        · omega
        · omega
        · omega
      exact ite_eq_right hneg
    have hdisj' : aid1 ≠ aid2 ∨ (off1 + 1) + n ≤ off2 ∨ off2 + bs.length ≤ off1 + 1 ∨ bs.length = 0 := by
      rcases hdisj with hne | hle | hge | h0
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr h0))
    simp only [readBytesFromHeap, hcell, ih hdisj']

theorem readBytesFromHeap_writeBytesToHeap_overlap {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {w s n L U : Nat} {bs : List MemByte}
    (hl : L = max s w) (hu : U = min (s + n) (w + bs.length)) (hit : L < U) :
    readBytesFromHeap (writeBytesToHeap h aid w bs) aid s n =
      (readBytesFromHeap h aid s (L - s)).bind (fun xs =>
        (readBytesFromHeap h aid U (s + n - U)).map (fun ys =>
          xs ++ (((bs.drop (L - w)).take (U - L)) ++ ys))) := by
  have hn : n = (L - s) + ((U - L) + (s + n - U)) := by omega
  rw [show readBytesFromHeap (writeBytesToHeap h aid w bs) aid s n =
      readBytesFromHeap (writeBytesToHeap h aid w bs) aid s ((L - s) + ((U - L) + (s + n - U)))
      from by rw [← hn]]
  rw [readBytesFromHeap_split]
  have hdisjL : readBytesFromHeap (writeBytesToHeap h aid w bs) aid s (L - s) =
      readBytesFromHeap h aid s (L - s) := by
    by_cases hsw : s ≤ w
    · exact readBytesFromHeap_writeBytesToHeap_disjoint' (Or.inr (Or.inl (by omega)))
    · have h0 : L - s = 0 := by omega
      rw [h0, readBytesFromHeap_zero, readBytesFromHeap_zero]
  rw [hdisjL]
  cases hleft : readBytesFromHeap h aid s (L - s) with
  | none => rfl
  | some xs =>
    simp only [Option.bind_some]
    have hsm : s + (L - s) = L := by omega
    rw [hsm, readBytesFromHeap_split]
    have hins : readBytesFromHeap (writeBytesToHeap h aid w bs) aid L (U - L) =
        some ((bs.drop (L - w)).take (U - L)) :=
      readBytesFromHeap_writeBytesToHeap_inside (by omega) (by omega)
    rw [hins]
    simp only [Option.bind_some]
    have hlu : L + (U - L) = U := by omega
    rw [hlu]
    have hdisjR : readBytesFromHeap (writeBytesToHeap h aid w bs) aid U (s + n - U) =
        readBytesFromHeap h aid U (s + n - U) := by
      by_cases hwe : w + bs.length ≤ s + n
      · exact readBytesFromHeap_writeBytesToHeap_disjoint' (Or.inr (Or.inr (Or.inl (by omega))))
      · have h0 : s + n - U = 0 := by omega
        rw [h0, readBytesFromHeap_zero, readBytesFromHeap_zero]
    rw [hdisjR]
    cases readBytesFromHeap h aid U (s + n - U) <;> simp

theorem readBytesFromHeap_tombstone_disjoint {h : ByteHeapF (Option MemByte)}
    {aid1 aid2 : AllocId} {w s n k : Nat}
    (hdisj : aid1 ≠ aid2 ∨ s + n ≤ w ∨ w + k ≤ s ∨ k = 0) :
    readBytesFromHeap (tombstoneBytesInHeap h aid2 w k) aid1 s n =
      readBytesFromHeap h aid1 s n := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have hcell : (tombstoneBytesInHeap h aid2 w k).get? ⟨aid1, s⟩ = h.get? ⟨aid1, s⟩ := by
      rw [get?_tombstoneBytesInHeap]
      have hneg : ¬ (aid1 = aid2 ∧ w ≤ s ∧ s < w + k) := by
        rintro ⟨rfl, h1, h2⟩
        rcases hdisj with hne | hle | hge | h0
        · exact hne rfl
        · omega
        · omega
        · omega
      exact ite_eq_right hneg
    have hdisj' : aid1 ≠ aid2 ∨ (s + 1) + n ≤ w ∨ w + k ≤ s + 1 ∨ k = 0 := by
      rcases hdisj with hne | hle | hge | h0
      · exact Or.inl hne
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl (by omega)))
      · exact Or.inr (Or.inr (Or.inr h0))
    simp only [readBytesFromHeap, hcell, ih hdisj']

theorem readBytesFromHeap_tombstone_hit {h : ByteHeapF (Option MemByte)}
    {aid : AllocId} {w s n k : Nat}
    (hhit : max s w < min (s + n) (w + k)) :
    readBytesFromHeap (tombstoneBytesInHeap h aid w k) aid s n = none := by
  let L := max s w
  have hn : n = (L - s) + ((s + n - (L + 1)) + 1) := by omega
  rw [show readBytesFromHeap (tombstoneBytesInHeap h aid w k) aid s n =
      readBytesFromHeap (tombstoneBytesInHeap h aid w k) aid s ((L - s) + ((s + n - (L + 1)) + 1))
      from by rw [← hn]]
  rw [readBytesFromHeap_split]
  have hsm : s + (L - s) = L := by omega
  rw [hsm]
  have hcell : (tombstoneBytesInHeap h aid w k).get? ⟨aid, L⟩ = some none := by
    rw [get?_tombstoneBytesInHeap]
    have hcond : (⟨aid, L⟩ : ByteLoc).aid = aid ∧
        w ≤ (⟨aid, L⟩ : ByteLoc).off ∧ (⟨aid, L⟩ : ByteLoc).off < w + k :=
      ⟨rfl, by dsimp [L]; omega, by dsimp [L]; omega⟩
    exact ite_eq_left hcond
  have hnone : readBytesFromHeap (tombstoneBytesInHeap h aid w k) aid L ((s + n - (L + 1)) + 1) = none := by
    simp only [readBytesFromHeap, hcell]
  rw [hnone]
  cases readBytesFromHeap (tombstoneBytesInHeap h aid w k) aid s (L - s) <;> rfl

theorem decodePtrTyped_encodePtr (τ : CType) (p : PtrVal) :
    decodePtrTyped τ (encodePtr p) = some (.specified (.ptr p)) := by
  simp [encodePtr, decodePtrTyped, List.range_succ]

theorem getElem?_encodePtr (p : PtrVal) (i : Nat) :
    (encodePtr p)[i]? = if i < 8 then some (.ptrFrag p i) else none := by
  simp only [encodePtr, List.getElem?_map]
  by_cases hi : i < 8
  · rw [List.getElem?_range hi, ite_eq_left hi]; rfl
  · rw [List.getElem?_eq_none (by simp; omega), ite_eq_right hi]; rfl

theorem checkEffectiveRead_of_strict_ok {te : TagEnv} {strict : Bool} {m : MemState}
    {aid : AllocId} {path : ObjPath} {off : Nat} {τ : CType}
    (h : checkEffectiveRead te true m aid path off τ = .ok ()) :
    checkEffectiveRead te strict m aid path off τ = .ok () := by
  cases strict
  · simp [checkEffectiveRead]
  · exact h

theorem checkEffectiveWrite_of_strict_ok {te : TagEnv} {strict : Bool} {m : MemState}
    {aid : AllocId} {am : AllocMeta} {path : ObjPath} {off : Nat} {τ : CType}
    {eff' : EffTypeState}
    (h : checkEffectiveWrite te true m aid am path off τ = .ok eff') :
    checkEffectiveWrite te strict m aid am path off τ = .ok eff' := by
  cases strict
  · unfold checkEffectiveWrite at h ⊢
    cases hg : m.effective.get? aid with
    | none => rw [hg] at h; cases h
    | some cur =>
      rw [hg] at h
      by_cases hc : isCharacterType τ = true
      · simp [hc] at h ⊢; exact h
      · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases cur with
        | declared root =>
          dsimp only at h ⊢
          by_cases hr : resolveEffSubobj te root path off τ = true
          · simp [hr] at h ⊢; exact h
          · simp [hr] at h
        | untyped =>
          dsimp only at h ⊢
          by_cases hp : (path.isEmpty && off == 0) = true
          · simp [hp] at h ⊢; exact h
          · simp [hp] at h ⊢
        | planned root =>
          dsimp only at h ⊢
          by_cases hp : (path.isEmpty && off == 0) = true
          · simp [hp] at h ⊢; exact h
          · simp [hp] at h ⊢
            by_cases hr : resolveEffSubobj te root path off τ = true
            · simp [hr] at h ⊢; exact h
            · simp [hr] at h
        | established root =>
          dsimp only at h ⊢
          by_cases hp : (path.isEmpty && off == 0 && τ != root) = true
          · simp [hp] at h ⊢; exact h
          · simp [hp] at h ⊢
            by_cases hr : resolveEffSubobj te root path off τ = true
            · simp [hr] at h ⊢; exact h
            · simp [hr] at h
  · exact h

end C11
