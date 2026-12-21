module

public import C11.Types

@[expose] public section

/-!
# LP64 (`x86_64-linux-gnu`) ABI Layout & Effective-Type Compatibility
-/

namespace C11

abbrev TagEnv := List (String × TagDef)

def lookupTag (te : TagEnv) (tag : String) : Option TagDef :=
  match te with
  | [] => none
  | (k, v) :: rest => if k == tag then some v else lookupTag rest tag

def sizeofInt (τi : IntType) : Nat :=
  match τi.rank with
  | .bool     => 1
  | .char     => 1
  | .short    => 2
  | .int      => 4
  | .long     => 8
  | .longLong => 8

def alignofInt (τi : IntType) : Nat := sizeofInt τi

def sizeof (te : TagEnv) (τ : CType) : Nat :=
  match τ with
  | .void | .fn .. => 0
  | .int τi => sizeofInt τi
  | .array elem (some n) => n * sizeof te elem
  | .array _ none => 0
  | .ptr .. => 8
  | .struct tag =>
    match lookupTag te tag with
    | some (.structDef _ _ sz _) => sz
    | _ => 0
  | .union tag =>
    match lookupTag te tag with
    | some (.unionDef _ sz _) => sz
    | _ => 0
  | .byte => 1

def alignof (te : TagEnv) (τ : CType) : Nat :=
  match τ with
  | .void | .fn .. => 1
  | .int τi => alignofInt τi
  | .array elem _ => alignof te elem
  | .ptr .. => 8
  | .struct tag =>
    match lookupTag te tag with
    | some (.structDef _ _ _ al) => al
    | _ => 1
  | .union tag =>
    match lookupTag te tag with
    | some (.unionDef _ _ al) => al
    | _ => 1
  | .byte => 1

def alignUp (off align : Nat) : Nat :=
  if align ≤ 1 then off
  else
    let rem := off % align
    if rem == 0 then off else off + (align - rem)

/-- Compute natural LP64 struct layout (member offsets, optional trailing flexible
    array member, max alignment, and tail padding). -/
def computeStructLayout (te : TagEnv) (members : List (String × CType)) : TagDef :=
  let rec go (ms : List (String × CType)) (cur maxAlign : Nat) (acc : List FieldDef) :
      List FieldDef × Option (String × CType × Nat) × Nat × Nat :=
    match ms with
    | [] => (acc.reverse, none, alignUp cur maxAlign, maxAlign)
    | [(name, .array elem none)] =>
      let al := max 1 (alignof te elem)
      let famOff := alignUp cur al
      let totalAlign := max maxAlign al
      (acc.reverse, some (name, elem, famOff), alignUp famOff totalAlign, totalAlign)
    | (name, τ) :: rest =>
      let al := max 1 (alignof te τ)
      let off := alignUp cur al
      let sz := sizeof te τ
      go rest (off + sz) (max maxAlign al) ({ name, ty := τ, offset := off } :: acc)
  let (fields, fam, totalSize, totalAlign) := go members 0 1 []
  .structDef fields fam totalSize totalAlign

/-- Compute natural LP64 struct layout preserving per-member `const` qualifiers. -/
def computeStructLayoutQ (te : TagEnv) (members : List (String × CType × Bool)) : TagDef :=
  let rec go (ms : List (String × CType × Bool)) (cur maxAlign : Nat) (acc : List FieldDef) :
      List FieldDef × Option (String × CType × Nat) × Nat × Nat :=
    match ms with
    | [] => (acc.reverse, none, alignUp cur maxAlign, maxAlign)
    | [(name, .array elem none, _)] =>
      let al := max 1 (alignof te elem)
      let famOff := alignUp cur al
      let totalAlign := max maxAlign al
      (acc.reverse, some (name, elem, famOff), alignUp famOff totalAlign, totalAlign)
    | (name, τ, isConst) :: rest =>
      let al := max 1 (alignof te τ)
      let off := alignUp cur al
      let sz := sizeof te τ
      go rest (off + sz) (max maxAlign al) ({ name, ty := τ, offset := off, isConst } :: acc)
  let (fields, fam, totalSize, totalAlign) := go members 0 1 []
  .structDef fields fam totalSize totalAlign

/-- Compute natural LP64 union layout (all fields at offset 0). -/
def computeUnionLayout (te : TagEnv) (members : List (String × CType)) : TagDef :=
  let maxSize := members.foldl (fun acc (_, τ) => max acc (sizeof te τ)) 0
  let maxAlign := members.foldl (fun acc (_, τ) => max acc (max 1 (alignof te τ))) 1
  .unionDef members (alignUp maxSize maxAlign) maxAlign

def lookupFieldInList (fields : List FieldDef) (name : String) : Option (Nat × CType) :=
  match fields with
  | [] => none
  | f :: rest => if f.name == name then some (f.offset, f.ty) else lookupFieldInList rest name

def lookupUnionField (fields : List (String × CType)) (name : String) : Option (Nat × CType) :=
  match fields with
  | [] => none
  | (k, τ) :: rest => if k == name then some (0, τ) else lookupUnionField rest name

def lookupField (te : TagEnv) (tag field : String) : Option (Nat × CType) :=
  match lookupTag te tag with
  | some (.structDef fields fam _ _) =>
    match lookupFieldInList fields field with
    | some info => some info
    | none =>
      match fam with
      | some (fn, elemTy, foff) =>
        if fn == field then some (foff, .array elemTy none) else none
      | none => none
  | some (.unionDef fields _ _) => lookupUnionField fields field
  | none => none

/-- Character types may alias any object under ISO C11 §6.5p7. -/
def isCharacterType (τ : CType) : Bool :=
  match τ with
  | .int τi => τi.rank == .char
  | .byte => true
  | _ => false

/-- Effective-type compatibility under ISO C11 §6.5p7 (strict aliasing). -/
def typesCompatible (eff access : CType) : Bool :=
  if eff == access then true
  else if isCharacterType access then true
  else
    match eff, access with
    | .int t1, .int t2 => t1.rank == t2.rank && t1.rank != .bool
    | .ptr _ _, .ptr _ _ => eff == access
    | _, _ => false

/-- Unwrap an `array` type to its element type if needed for indexing. -/
def arrayElemType? : CType → Option CType
  | .array elem _ => some elem
  | _ => none

end C11
