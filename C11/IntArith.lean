module

public import C11.Types

@[expose] public section

/-!
# ISO C11 LP64 Integer Arithmetic & Conversions (N1570 §6.3.1, §6.5)

Models:
- exact LP64 ranges (`intMin`, `intMax`),
- integer promotions (`promoteInt`),
- usual arithmetic conversions (`usualArithConv`),
- signed overflow **UB** (`none`),
- unsigned wraparound modulo $2^N$,
- division/remainder toward zero with `/ 0` and `INT_MIN / -1` **UB**,
- shift count bounds and signed left-shift **UB**,
- exact two's-complement bitwise operations.
-/

namespace C11

def intWidthBits (τi : IntType) : Nat :=
  match τi.rank with
  | .bool     => 1
  | .char     => 8
  | .short    => 16
  | .int      => 32
  | .long     => 64
  | .longLong => 64

def intMod (τi : IntType) : Int := (2 : Int) ^ (intWidthBits τi)

def intMin (τi : IntType) : Int :=
  match τi.signedness with
  | .unsigned => 0
  | .signed   => -((2 : Int) ^ (intWidthBits τi - 1))

def intMax (τi : IntType) : Int :=
  match τi.signedness with
  | .unsigned => (2 : Int) ^ (intWidthBits τi) - 1
  | .signed   => (2 : Int) ^ (intWidthBits τi - 1) - 1

def inRange (τi : IntType) (n : Int) : Bool :=
  intMin τi ≤ n && n ≤ intMax τi

def rankOrder : IntRank → Nat
  | .bool     => 0
  | .char     => 1
  | .short    => 2
  | .int      => 3
  | .long     => 4
  | .longLong => 5

/-- N1570 §6.3.1.1 integer promotions (LP64: `bool`, `char`, `short` promote to `int`). -/
def promoteInt (τi : IntType) : IntType :=
  if rankOrder τi.rank < rankOrder .int then tInt else τi

/-- N1570 §6.3.1.8 usual arithmetic conversions on integer types (LP64). -/
def usualArithConv (a b : IntType) : IntType :=
  let pa := promoteInt a
  let pb := promoteInt b
  if pa == pb then pa
  else if pa.signedness == pb.signedness then
    if rankOrder pa.rank ≥ rankOrder pb.rank then pa else pb
  else
    let (u, s) := if pa.signedness == .unsigned then (pa, pb) else (pb, pa)
    if rankOrder u.rank ≥ rankOrder s.rank then u
    else if intWidthBits s > intWidthBits u then s
    else ⟨.unsigned, s.rank, false⟩

/-- Normalize `n` modulo `2^bits` into `[0, 2^bits)`. -/
def wrapUnsigned (bits : Nat) (n : Int) : Int :=
  let m : Int := (2 : Int) ^ bits
  let r := n % m
  if r < 0 then r + m else r

/-- GCC LP64 two's-complement conversion to signed type (implementation-defined wrap). -/
def wrapSigned (bits : Nat) (n : Int) : Int :=
  let m : Int := (2 : Int) ^ bits
  let half : Int := (2 : Int) ^ (bits - 1)
  let u := wrapUnsigned bits n
  if u ≥ half then u - m else u

/-- Integer conversion per C11 §6.3.1.3 (GCC LP64 two's-complement). -/
def convInt (dst : IntType) (n : Int) : Int :=
  match dst.rank, dst.signedness with
  | .bool, _        => if n == 0 then 0 else 1
  | _,    .unsigned => wrapUnsigned (intWidthBits dst) n
  | _,    .signed   => wrapSigned (intWidthBits dst) n

inductive UnOp where
  | neg
  | plus
  | bitNot
  | logNot
  deriving DecidableEq, Repr

inductive BinOp where
  | add | sub | mul | div | rem
  | shl | shr
  | bitAnd | bitOr | bitXor
  | eq | ne | lt | le | gt | ge
  deriving DecidableEq, Repr

def evalUnOp (op : UnOp) (τi : IntType) (v : Int) : Option Int :=
  match op with
  | .plus =>
    let p := promoteInt τi
    some (convInt p v)
  | .logNot =>
    some (if v == 0 then 1 else 0)
  | .neg =>
    let p := promoteInt τi
    match p.signedness with
    | .unsigned => some (wrapUnsigned (intWidthBits p) (-v))
    | .signed =>
      let res := -v
      if inRange p res then some res else none  -- e.g., -INT_MIN is UB!
  | .bitNot =>
    let p := promoteInt τi
    let bits := intWidthBits p
    let u := (wrapUnsigned bits v).toNat
    let res := (BitVec.ofNat bits u).not.toNat
    some (convInt p res)

/-- Evaluate a binary operator on operands already converted to `τi`.
    Returns `none` on ISO C11 undefined behavior. -/
def evalBinOp (op : BinOp) (τi : IntType) (a b : Int) : Option Int :=
  let bits := intWidthBits τi
  match op with
  | .add =>
    let r := a + b
    match τi.signedness with
    | .unsigned => some (wrapUnsigned bits r)
    | .signed   => if inRange τi r then some r else none
  | .sub =>
    let r := a - b
    match τi.signedness with
    | .unsigned => some (wrapUnsigned bits r)
    | .signed   => if inRange τi r then some r else none
  | .mul =>
    let r := a * b
    match τi.signedness with
    | .unsigned => some (wrapUnsigned bits r)
    | .signed   => if inRange τi r then some r else none
  | .div =>
    if b == 0 then none
    else if τi.signedness == .signed && a == intMin τi && b == -1 then none
    else some (Int.tdiv a b)
  | .rem =>
    if b == 0 then none
    else if τi.signedness == .signed && a == intMin τi && b == -1 then none
    else some (Int.tmod a b)
  | .shl =>
    if b < 0 || b ≥ bits then none
    else
      let shift := b.toNat
      match τi.signedness with
      | .unsigned => some (wrapUnsigned bits (a * (2 : Int) ^ shift))
      | .signed =>
        if a < 0 then none
        else
          let r := a * (2 : Int) ^ shift
          if r ≤ intMax τi then some r else none
  | .shr =>
    if b < 0 || b ≥ bits then none
    else
      let shift := b.toNat
      match τi.signedness with
      | .unsigned => some ((wrapUnsigned bits a).toNat >>> shift : Nat)
      | .signed =>
        if a < 0 then
          -- GCC implementation-defined arithmetic right shift
          some (Int.fdiv a ((2 : Int) ^ shift))
        else
          some (Int.tdiv a ((2 : Int) ^ shift))
  | .bitAnd =>
    let va := BitVec.ofNat bits (wrapUnsigned bits a).toNat
    let vb := BitVec.ofNat bits (wrapUnsigned bits b).toNat
    some (convInt τi (va &&& vb).toNat)
  | .bitOr =>
    let va := BitVec.ofNat bits (wrapUnsigned bits a).toNat
    let vb := BitVec.ofNat bits (wrapUnsigned bits b).toNat
    some (convInt τi (va ||| vb).toNat)
  | .bitXor =>
    let va := BitVec.ofNat bits (wrapUnsigned bits a).toNat
    let vb := BitVec.ofNat bits (wrapUnsigned bits b).toNat
    some (convInt τi (va ^^^ vb).toNat)
  | .eq => some (if a == b then 1 else 0)
  | .ne => some (if a != b then 1 else 0)
  | .lt => some (if a < b  then 1 else 0)
  | .le => some (if a ≤ b  then 1 else 0)
  | .gt => some (if a > b  then 1 else 0)
  | .ge => some (if a ≥ b  then 1 else 0)

-- Key ISO C11 arithmetic verification lemmas
theorem signed_add_overflow_ub : evalBinOp .add tInt 2147483647 1 = none := by rfl
theorem unsigned_add_wraps : evalBinOp .add tUInt 4294967295 1 = some 0 := by rfl
theorem div_zero_ub : evalBinOp .div tInt 10 0 = none := by rfl
theorem int_min_div_neg1_ub : evalBinOp .div tInt (-2147483648) (-1) = none := by rfl
theorem neg_shift_ub : evalBinOp .shl tInt 1 (-1) = none := by rfl
theorem overshift_ub : evalBinOp .shl tInt 1 32 = none := by rfl
theorem signed_shl_neg_ub : evalBinOp .shl tInt (-1) 1 = none := by rfl
theorem signed_shl_overflow_ub : evalBinOp .shl tInt 1073741824 1 = none := by rfl
theorem neg_int_min_ub : evalUnOp .neg tInt (-2147483648) = none := by rfl

end C11
