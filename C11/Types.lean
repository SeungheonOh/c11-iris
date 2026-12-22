module

public import Std.Data.ExtTreeMap

@[expose] public section

/-!
# ISO C11 (LP64 `x86_64-linux-gnu`) Types, Faults, Subobject Domains, and Memory State

Defines C types, aggregate tags, storage durations, allocation/byte locations with
`Ord`/`LawfulEqOrd` instances for `Iris.BI.Lib.GenHeap`, fault reasons, structural
subobject domains, pointers, the three-tier value hierarchy (`ObjVal` -> `LoadedVal`
-> `Val`), and the physical memory state separating immutable metadata (`info`),
mutable liveness (`life`), and root effective types (`effective`).
-/

namespace C11

inductive Signedness where
  | signed
  | unsigned
  deriving DecidableEq, Repr, Inhabited

inductive IntRank where
  | bool
  | char
  | short
  | int
  | long
  | longLong
  deriving DecidableEq, Repr, Inhabited

structure IntType where
  signedness : Signedness
  rank : IntRank
  isPlainChar : Bool := false
  deriving DecidableEq, Repr, Inhabited

-- Standard LP64 x86-64 integer types
def tBool    : IntType := ⟨.unsigned, .bool, false⟩
def tChar    : IntType := ⟨.signed, .char, true⟩
def tSChar   : IntType := ⟨.signed, .char, false⟩
def tUChar   : IntType := ⟨.unsigned, .char, false⟩
def tShort   : IntType := ⟨.signed, .short, false⟩
def tUShort  : IntType := ⟨.unsigned, .short, false⟩
def tInt     : IntType := ⟨.signed, .int, false⟩
def tUInt    : IntType := ⟨.unsigned, .int, false⟩
def tLong    : IntType := ⟨.signed, .long, false⟩
def tULong   : IntType := ⟨.unsigned, .long, false⟩
def tLLong   : IntType := ⟨.signed, .longLong, false⟩
def tULLong  : IntType := ⟨.unsigned, .longLong, false⟩
def tSize    : IntType := tULong
def tPtrdiff : IntType := tLong
def tIntptr  : IntType := tLong
def tUintptr : IntType := tULong
def tInt8    : IntType := tSChar
def tUint8   : IntType := tUChar
def tInt16   : IntType := tShort
def tUint16  : IntType := tUShort
def tInt32   : IntType := tInt
def tUint32  : IntType := tUInt
def tInt64   : IntType := tLong
def tUint64  : IntType := tULong

structure Qualifiers where
  isConst : Bool := false
  isVolatile : Bool := false
  isRestrict : Bool := false
  deriving DecidableEq, Repr, Inhabited

abbrev qNone : Qualifiers := {}

mutual
  inductive CType where
    | void
    | int (τi : IntType)
    | array (elem : CType) (len : Option Nat)
    | ptr (q : Qualifiers) (pointee : CType)
    | fn (ret : CType) (params : CParams) (variadic : Bool)
    | struct (tag : String)
    | union (tag : String)
    | byte
    deriving Repr

  inductive CParams where
    | nil
    | cons (ty : CType) (rest : CParams)
    deriving Repr
end

deriving instance DecidableEq for CType, CParams

instance : Inhabited CType := ⟨.void⟩

def CParams.ofList : List CType → CParams
  | [] => .nil
  | t :: ts => .cons t (CParams.ofList ts)

def CParams.toList : CParams → List CType
  | .nil => []
  | .cons t ts => t :: ts.toList

def CType.voidPtr : CType := .ptr {} .void
def CType.ptrOf (τ : CType) : CType := .ptr {} τ
def CType.intTy : CType := .int tInt
def CType.uintTy : CType := .int tUInt
def CType.longTy : CType := .int tLong
def CType.sizeTy : CType := .int tSize
def CType.charTy : CType := .int tChar
def CType.ucharTy : CType := .int tUChar
def CType.boolTy : CType := .int tBool

structure FieldDef where
  name    : String
  ty      : CType
  offset  : Nat
  isConst : Bool := false
  deriving DecidableEq, Repr

inductive TagDef where
  | structDef (fields : List FieldDef) (fam : Option (String × CType × Nat)) (size align : Nat)
  | unionDef (fields : List (String × CType)) (size align : Nat)
  deriving DecidableEq, Repr

inductive StorageDuration where
  | static
  | automatic
  | allocated
  deriving DecidableEq, Repr, Inhabited

/-- Unique allocation identifier distinguishing static, stack, and heap lifetimes. -/
inductive AllocId where
  | global (name : String)
  | stack (id : Nat)
  | heap (id : Nat)
  deriving DecidableEq, Repr, Inhabited

def AllocId.cmp : AllocId → AllocId → Ordering
  | .global s1, .global s2 => compare s1 s2
  | .global _,  _          => .lt
  | _,          .global _  => .gt
  | .stack n1,  .stack n2  => compare n1 n2
  | .stack _,   .heap _    => .lt
  | .heap _,    .stack _   => .gt
  | .heap n1,   .heap n2   => compare n1 n2

instance : Ord AllocId := ⟨AllocId.cmp⟩

instance : Std.TransOrd AllocId where
  eq_swap {a b} := by
    show AllocId.cmp a b = (AllocId.cmp b a).swap
    cases a <;> cases b <;> unfold AllocId.cmp
    · exact Std.OrientedOrd.eq_swap (α := String)
    · rfl
    · rfl
    · rfl
    · exact Std.OrientedOrd.eq_swap (α := Nat)
    · rfl
    · rfl
    · rfl
    · exact Std.OrientedOrd.eq_swap (α := Nat)
  isLE_trans {a b c} h1 h2 := by
    change (AllocId.cmp a b).isLE = true at h1
    change (AllocId.cmp b c).isLE = true at h2
    change (AllocId.cmp a c).isLE = true
    cases a <;> cases b <;> cases c <;> simp only [AllocId.cmp, Ordering.isLE] at h1 h2 ⊢
    all_goals first
      | exact Std.TransOrd.isLE_trans (α := String) h1 h2
      | exact Std.TransOrd.isLE_trans (α := Nat) h1 h2
      | rfl
      | exact absurd h1 Bool.false_ne_true
      | exact absurd h2 Bool.false_ne_true

instance : Std.LawfulEqOrd AllocId where
  eq_of_compare {a b} h := by
    change AllocId.cmp a b = .eq at h
    cases a <;> cases b <;> unfold AllocId.cmp at h
    · exact congrArg AllocId.global (Std.LawfulEqOrd.eq_of_compare (α := String) h)
    · cases h
    · cases h
    · cases h
    · exact congrArg AllocId.stack (Std.LawfulEqOrd.eq_of_compare (α := Nat) h)
    · cases h
    · cases h
    · cases h
    · exact congrArg AllocId.heap (Std.LawfulEqOrd.eq_of_compare (α := Nat) h)

/-- Physical byte address within an allocation: `(aid, off)`. -/
structure ByteLoc where
  aid : AllocId
  off : Nat
  deriving DecidableEq, Repr, Inhabited

def ByteLoc.cmp (a b : ByteLoc) : Ordering :=
  match compare a.aid b.aid with
  | .eq => compare a.off b.off
  | o   => o

instance : Ord ByteLoc := ⟨ByteLoc.cmp⟩

instance : Std.TransOrd ByteLoc where
  eq_swap {a b} := by
    show ByteLoc.cmp a b = (ByteLoc.cmp b a).swap
    unfold ByteLoc.cmp
    have h := Std.OrientedOrd.eq_swap (α := AllocId) (a := a.aid) (b := b.aid)
    cases h1 : compare a.aid b.aid <;> cases h2 : compare b.aid a.aid
    all_goals rw [h1, h2] at h; try cases h
    · rfl
    · exact Std.OrientedOrd.eq_swap (α := Nat) (a := a.off) (b := b.off)
    · rfl
  isLE_trans {a b c} h1 h2 := by
    change (ByteLoc.cmp a b).isLE = true at h1
    change (ByteLoc.cmp b c).isLE = true at h2
    change (ByteLoc.cmp a c).isLE = true
    unfold ByteLoc.cmp at h1 h2 ⊢
    cases hab : compare a.aid b.aid <;> rw [hab] at h1 <;> dsimp only at h1
    · cases hbc : compare b.aid c.aid <;> rw [hbc] at h2 <;> dsimp only at h2
      · have hac := Std.TransOrd.isLE_trans (α := AllocId) (a := a.aid) (b := b.aid) (c := c.aid)
          (by rw [hab]; rfl) (by rw [hbc]; rfl)
        cases hc : compare a.aid c.aid
        · rfl
        · have heq := Std.LawfulEqOrd.eq_of_compare (α := AllocId) hc
          have hba := Std.OrientedOrd.eq_swap (α := AllocId) (a := a.aid) (b := b.aid)
          rw [hab, heq, hbc] at hba; cases hba
        · rw [hc] at hac; cases hac
      · have heq : b.aid = c.aid := Std.LawfulEqOrd.eq_of_compare (α := AllocId) hbc
        rw [← heq, hab]; rfl
      · cases h2
    · cases hbc : compare b.aid c.aid <;> rw [hbc] at h2 <;> dsimp only at h2
      · have heq : a.aid = b.aid := Std.LawfulEqOrd.eq_of_compare (α := AllocId) hab
        rw [heq, hbc]; rfl
      · have heq1 : a.aid = b.aid := Std.LawfulEqOrd.eq_of_compare (α := AllocId) hab
        have heq2 : b.aid = c.aid := Std.LawfulEqOrd.eq_of_compare (α := AllocId) hbc
        rw [heq1, heq2, Std.ReflOrd.compare_self (α := AllocId)]
        exact Std.TransOrd.isLE_trans (α := Nat) h1 h2
      · cases h2
    · cases h1

instance : Std.LawfulEqOrd ByteLoc where
  eq_of_compare {a b} h := by
    change ByteLoc.cmp a b = .eq at h
    unfold ByteLoc.cmp at h
    cases ha : compare a.aid b.aid
    · rw [ha] at h; cases h
    · rw [ha] at h
      have hAid := Std.LawfulEqOrd.eq_of_compare (α := AllocId) ha
      have hOff := Std.LawfulEqOrd.eq_of_compare (α := Nat) h
      cases a; cases b; simp_all
    · rw [ha] at h; cases h


/-- Explicit undefined-behavior / machine-fault reasons. -/
inductive FaultReason where
  | divZero
  | signedOverflow
  | invalidShift
  | invalidPointer
  | deadAllocation
  | outOfBounds
  | misaligned
  | readOnly
  | effectiveType
  | indeterminate
  | invalidFree
  | unsequenced
  | badCall
  | malformedCore
  | effectBound
  deriving DecidableEq, Repr, Inhabited

/-- A single step in a structural subobject path from an allocation root. -/
inductive PathStep where
  | field (ordinal : Nat)
  | index (i : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev ObjPath := List PathStep

/-- Arithmetic domain constraining pointer arithmetic, bounds, subtraction, and ordering. -/
inductive SubobjDomain where
  /-- Singleton object (count = 1) at `path` inside `root`. -/
  | single (root : CType) (path : ObjPath)
  /-- Array object (count = array length) at `path` inside `root`. -/
  | array (root : CType) (path : ObjPath)
  /-- Flexible array member (count determined from enclosing allocation size). -/
  | fam (root : CType) (path : ObjPath) (elem : CType) (count : Nat)
  /-- Raw byte representation view (stride = 1, count = sizeof target) at `path` inside `root`. -/
  | repr (root : CType) (path : ObjPath)
  /-- Raw untyped byte allocation view (stride = 1, count = size). -/
  | raw (size : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Geometry computed from a checked `SubobjDomain` and `TagEnv`. -/
structure DomainInfo where
  base   : Nat
  elem   : CType
  stride : Nat
  count  : Nat
  deriving DecidableEq, Repr, Inhabited

/-- Pointer value separating null, object pointers with structural domain,
    function pointers, and wild/integer-derived addresses. -/
inductive PtrVal where
  | null
  | obj (aid : AllocId) (dom : SubobjDomain) (index : Nat)
  | funPtr (name : String)
  | wild (address : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Physical memory byte: ordinary byte, provenance-preserving pointer fragment, or unspec. -/
inductive MemByte where
  | byte (b : UInt8)
  | ptrFrag (p : PtrVal) (idx : Nat)
  | unspec
  deriving DecidableEq, Repr, Inhabited

mutual
  inductive ObjVal where
    | int (τi : IntType) (n : Int)
    | ptr (p : PtrVal)
    | array (elems : List LoadedVal)
    | struct (fields : List LoadedVal)
    | union (active : String) (v : LoadedVal)
    deriving Repr

  inductive LoadedVal where
    | specified (v : ObjVal)
    | unspecified (τ : CType)
    deriving Repr
end

instance : Inhabited ObjVal := ⟨.int tInt 0⟩
instance : Inhabited LoadedVal := ⟨.specified (.int tInt 0)⟩

mutual
  def objValBeq : ObjVal → ObjVal → Bool
    | .int t1 n1, .int t2 n2 => decide (t1 = t2) && n1 == n2
    | .ptr p1, .ptr p2 => decide (p1 = p2)
    | .array xs, .array ys => loadedListBeq xs ys
    | .struct xs, .struct ys => loadedListBeq xs ys
    | .union m1 v1, .union m2 v2 => m1 == m2 && loadedValBeq v1 v2
    | _, _ => false

  def loadedValBeq : LoadedVal → LoadedVal → Bool
    | .specified a, .specified b => objValBeq a b
    | .unspecified t1, .unspecified t2 => decide (t1 = t2)
    | _, _ => false

  def loadedListBeq : List LoadedVal → List LoadedVal → Bool
    | [], [] => true
    | x :: xs, y :: ys => loadedValBeq x y && loadedListBeq xs ys
    | _, _ => false
end

instance : BEq ObjVal := ⟨objValBeq⟩
instance : BEq LoadedVal := ⟨loadedValBeq⟩

/-- Computational value domain. -/
inductive Val where
  | unit
  | loaded (lv : LoadedVal)
  | tuple (vs : List Val)
  deriving Repr, Inhabited

def Val.ofInt (τi : IntType) (n : Int) : Val := .loaded (.specified (.int τi n))
def Val.ofPtr (p : PtrVal) : Val := .loaded (.specified (.ptr p))

def valAsInt? : Val → Option (IntType × Int)
  | .loaded (.specified (.int τi n)) => some (τi, n)
  | _ => none

def valAsPtr? : Val → Option PtrVal
  | .loaded (.specified (.ptr p)) => some p
  | _ => none

def valAsLoaded? : Val → Option LoadedVal
  | .loaded lv => some lv
  | _ => none

/-- Origin of an allocation (immutable for the allocation's entire lifetime). -/
inductive AllocOrigin where
  | declared (ty : CType)
  | heap (plan : Option CType)
  deriving DecidableEq, Repr, Inhabited

/-- Immutable allocation metadata stored in `MemState.info` (and persistent `γinfo`). -/
structure AllocMeta where
  duration : StorageDuration
  origin   : AllocOrigin
  size     : Nat
  align    : Nat
  readOnly : Bool
  deriving DecidableEq, Repr, Inhabited

/-- Mutable allocation liveness stored in `MemState.life` (and exclusive `γlife`). -/
inductive Life where
  | live
  | dead
  deriving DecidableEq, Repr, Inhabited

/-- Root effective-type commitment for strict aliasing (ISO C11 §6.5p6–7). -/
inductive EffTypeState where
  | declared (ty : CType)
  | untyped
  | planned (ty : CType)
  | established (ty : CType)
  deriving DecidableEq, Repr, Inhabited

def EffTypeState.rootType? : EffTypeState → Option CType
  | .declared ty => some ty
  | .established ty => some ty
  | .planned _ => none
  | .untyped => none

def EffTypeState.layoutType? : EffTypeState → Option CType
  | .declared ty => some ty
  | .planned ty => some ty
  | .established ty => some ty
  | .untyped => none

abbrev ByteHeapF := fun V => Std.ExtTreeMap ByteLoc V compare
abbrev AllocMapF := fun V => Std.ExtTreeMap AllocId V compare

/-- Physical memory state with separated immutable metadata, liveness, and effective types. -/
structure MemState where
  heap      : ByteHeapF (Option MemByte) := {}
  info      : AllocMapF AllocMeta := {}
  life      : AllocMapF Life := {}
  effective : AllocMapF EffTypeState := {}
  nextHeap  : Nat := 1
  nextStack : Nat := 1

def MemState.empty : MemState := {}

instance : Inhabited MemState := ⟨MemState.empty⟩

/-- Helper matching `AllocId` constructor with its required `StorageDuration`. -/
def allocMatchesDuration : AllocId → StorageDuration → Prop
  | .global _, .static    => True
  | .stack _,  .automatic => True
  | .heap _,   .allocated => True
  | _,         _          => False

instance (aid : AllocId) (d : StorageDuration) : Decidable (allocMatchesDuration aid d) := by
  cases aid <;> cases d <;> unfold allocMatchesDuration <;> infer_instance

/-- Strictly-increasing bound on issued stack/heap IDs. -/
def allocLtCounters (aid : AllocId) (nextStack nextHeap : Nat) : Prop :=
  match aid with
  | .global _ => True
  | .stack n  => n < nextStack
  | .heap n   => n < nextHeap

instance (aid : AllocId) (ns nh : Nat) : Decidable (allocLtCounters aid ns nh) := by
  cases aid <;> unfold allocLtCounters <;> infer_instance

/-- Check whether two byte intervals `[off1, off1 + n)` and `[off2, off2 + n)` overlap. -/
def rangesOverlap (off1 off2 n : Nat) : Bool :=
  n > 0 && off1 < off2 + n && off2 < off1 + n

end C11
