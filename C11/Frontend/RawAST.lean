module

public import C11.Machine
public import Lean.Data.Json

@[expose] public section

/-!
# ISO C11 Frontend: Typed Raw AST (`schema = 2`)

Defines the external typed C AST consumed by the total checked lowering pass
(`C11.Frontend.Lower`).

Design note (Lean 4.36.0):
- JSON parsing (`Lean.Data.Json.Parser`) internally uses `partial def`, so
  `FromJson` / `ToJson` are strictly for the CLI / external tooling boundary.
- Closed Lean `RawTU` literals use transparent constructors and reduce cleanly
  in the kernel by pure reduction.
-/

namespace C11.Frontend

open C11 (Signedness IntRank IntType Qualifiers CType CParams BinOp UnOp
  tBool tChar tSChar tUChar tShort tUShort tInt tUInt tLong tULong)
open C11 (DeclId FunId ScopeId BlockId MemByte)
open Lean (Json FromJson ToJson fromJson? toJson)

structure Span where
  file : String := ""
  line : Nat := 0
  col  : Nat := 0
  deriving DecidableEq, Repr, Inhabited

structure Diagnostic where
  code    : String
  message : String
  span?   : Option Span := none
  deriving DecidableEq, Repr, Inhabited

def Diagnostic.mkErr (code message : String) (span? : Option Span := none) : Diagnostic :=
  { code, message, span? }

instance : ToString Diagnostic where
  toString d :=
    match d.span? with
    | some s => s!"[{d.code}] {s.file}:{s.line}:{s.col}: {d.message}"
    | none   => s!"[{d.code}] {d.message}"

/-- Typed C AST types (self-contained, using `CType` directly for exact LP64 correspondence). -/
abbrev RawType := CType

structure RawField where
  name    : String
  ty      : RawType
  isConst : Bool := false
  deriving DecidableEq, Repr

structure RawTagDef where
  id      : Nat
  name    : String
  isUnion : Bool := false
  fields  : List RawField
  deriving DecidableEq, Repr

structure RawGlobal where
  id        : Nat
  name      : String
  ty        : RawType
  readOnly  : Bool := false
  initBytes : List UInt8 := []
  deriving DecidableEq, Repr

/-- Typed C expressions preserving lvalue/rvalue distinction, explicit casts,
    subobject shifts, and checked library intrinsics. -/
inductive RawExpr where
  | intLit (τi : IntType) (val : Int)
  | nullLit (pointee : RawType)
  | varAddr (decl : DeclId)
  | globalAddr (name : String) (ty : RawType)
  | funRef (name : String)
  | castInt (dst : IntType) (e : RawExpr)
  | castPtr (targetElem : RawType) (e : RawExpr)
  | unOp (op : UnOp) (τi : IntType) (e : RawExpr)
  | binOp (op : BinOp) (τi : IntType) (e1 e2 : RawExpr)
  | ptrDiff (e1 e2 : RawExpr)
  | ptrCmp (op : BinOp) (e1 e2 : RawExpr)
  | arrayDecay (e : RawExpr)
  | arrayShift (base idx : RawExpr)
  | memberShift (base : RawExpr) (tag fld : String)
  | load (ty : RawType) (addr : RawExpr)
  | store (ty : RawType) (addr val : RawExpr)
  | malloc (plan? : Option RawType) (sz al : Nat)
  | free (p : RawExpr)
  | memcpy (dst src : RawExpr) (n : Nat)
  | memmove (dst src : RawExpr) (n : Nat)
  | ite (cond t f : RawExpr)
  | seq (e1 e2 : RawExpr)
  | unseq (e1 e2 : RawExpr)
  | call (fn : RawExpr) (args : List RawExpr) (expectedSig? : Option (RawType × List RawType) := none)
  | constStruct (fields : List RawExpr)
  | constArray (elems : List RawExpr)
  | span (s : Span) (e : RawExpr)
  deriving Repr

/-- Typed C statements compiled to a flat CFG with explicit scope cleanup. -/
inductive RawStmt where
  | skip
  | block (scopeId : ScopeId) (stmts : List RawStmt)
  | decl (declId : DeclId) (name : String) (ty : RawType) (init? : Option RawExpr) (isConst : Bool := false)
  | expr (e : RawExpr)
  | ifStmt (cond : RawExpr) (thenS : RawStmt) (elseS? : Option RawStmt)
  | whileStmt (cond : RawExpr) (body : RawStmt)
  | forStmt (init? : Option RawStmt) (cond? : Option RawExpr) (step? : Option RawExpr) (body : RawStmt)
  | returnStmt (val? : Option RawExpr)
  | breakStmt
  | continueStmt
  | labelStmt (label : String) (body : RawStmt)
  | gotoStmt (label : String)
  | span (s : Span) (s' : RawStmt)
  deriving Repr

structure RawParam where
  declId  : DeclId
  name    : String
  ty      : RawType
  isConst : Bool := false
  deriving DecidableEq, Repr

structure RawFun where
  id     : FunId
  name   : String
  retTy  : RawType
  params : List RawParam
  body?  : Option RawStmt
  deriving Repr

structure RawTU where
  schema  : Nat := 2
  target  : String := "x86_64-linux-gnu"
  tags    : List RawTagDef := []
  globals : List RawGlobal := []
  funs    : List RawFun := []
  deriving Repr

-- =========================================================================
-- JSON Serialization (strictly outside kernel reduction path)
-- =========================================================================

def signednessToStr : Signedness → String
  | .signed => "signed"
  | .unsigned => "unsigned"

def signednessOfStr : String → Except String Signedness
  | "signed" => .ok .signed
  | "unsigned" => .ok .unsigned
  | s => .error s!"unknown signedness: {s}"

def rankToStr : IntRank → String
  | .bool => "bool" | .char => "char" | .short => "short"
  | .int => "int" | .long => "long" | .longLong => "longLong"

def rankOfStr : String → Except String IntRank
  | "bool" => .ok .bool | "char" => .ok .char | "short" => .ok .short
  | "int" => .ok .int | "long" => .ok .long | "longLong" => .ok .longLong
  | s => .error s!"unknown int rank: {s}"

def unOpToStr : UnOp → String
  | .neg => "neg" | .plus => "plus" | .bitNot => "bitNot" | .logNot => "logNot"

def unOpOfStr : String → Except String UnOp
  | "neg" => .ok .neg | "plus" => .ok .plus
  | "bitNot" => .ok .bitNot | "logNot" => .ok .logNot
  | s => .error s!"unknown unary op: {s}"

def binOpToStr : BinOp → String
  | .add => "add" | .sub => "sub" | .mul => "mul" | .div => "div" | .rem => "rem"
  | .shl => "shl" | .shr => "shr"
  | .bitAnd => "bitAnd" | .bitOr => "bitOr" | .bitXor => "bitXor"
  | .eq => "eq" | .ne => "ne" | .lt => "lt" | .le => "le" | .gt => "gt" | .ge => "ge"

def binOpOfStr : String → Except String BinOp
  | "add" => .ok .add | "sub" => .ok .sub | "mul" => .ok .mul | "div" => .ok .div | "rem" => .ok .rem
  | "shl" => .ok .shl | "shr" => .ok .shr
  | "bitAnd" => .ok .bitAnd | "bitOr" => .ok .bitOr | "bitXor" => .ok .bitXor
  | "eq" => .ok .eq | "ne" => .ok .ne | "lt" => .ok .lt | "le" => .ok .le | "gt" => .ok .gt | "ge" => .ok .ge
  | s => .error s!"unknown binary op: {s}"

instance : ToJson IntType where
  toJson τi := Json.mkObj [
    ("signedness", Json.str (signednessToStr τi.signedness)),
    ("rank", Json.str (rankToStr τi.rank)),
    ("isPlainChar", Json.bool τi.isPlainChar)
  ]

instance : FromJson IntType where
  fromJson? j := do
    let s ← j.getObjValAs? String "signedness"
    let r ← j.getObjValAs? String "rank"
    let pc := (j.getObjValAs? Bool "isPlainChar").toOption.getD false
    pure { signedness := ← signednessOfStr s, rank := ← rankOfStr r, isPlainChar := pc }

instance : ToJson Qualifiers where
  toJson q := Json.mkObj [
    ("const", Json.bool q.isConst),
    ("volatile", Json.bool q.isVolatile),
    ("restrict", Json.bool q.isRestrict)
  ]

instance : FromJson Qualifiers where
  fromJson? j := do
    let c := (j.getObjValAs? Bool "const").toOption.getD false
    let v := (j.getObjValAs? Bool "volatile").toOption.getD false
    let r := (j.getObjValAs? Bool "restrict").toOption.getD false
    pure { isConst := c, isVolatile := v, isRestrict := r }

def cparamsToList : CParams → List CType
  | .nil => []
  | .cons t rest => t :: cparamsToList rest

def listToCParams : List CType → CParams
  | [] => .nil
  | t :: rest => .cons t (listToCParams rest)

partial def ctypeToJson : CType → Json
  | .void => Json.mkObj [("kind", Json.str "void")]
  | .byte => Json.mkObj [("kind", Json.str "byte")]
  | .int τi => Json.mkObj [("kind", Json.str "int"), ("intType", toJson τi)]
  | .array elem len =>
    Json.mkObj [("kind", Json.str "array"), ("elem", ctypeToJson elem),
      ("len", match len with | some n => toJson n | none => Json.null)]
  | .ptr q pt =>
    Json.mkObj [("kind", Json.str "ptr"), ("qual", toJson q), ("pointee", ctypeToJson pt)]
  | .fn ret ps variadic =>
    Json.mkObj [("kind", Json.str "fn"), ("ret", ctypeToJson ret),
      ("params", Json.arr ((cparamsToList ps).map ctypeToJson).toArray),
      ("variadic", Json.bool variadic)]
  | .struct tag => Json.mkObj [("kind", Json.str "struct"), ("tag", Json.str tag)]
  | .union tag => Json.mkObj [("kind", Json.str "union"), ("tag", Json.str tag)]

partial def ctypeFromJson (j : Json) : Except String CType := do
  let kind ← j.getObjValAs? String "kind"
  match kind with
  | "void" => pure .void
  | "byte" => pure .byte
  | "int" => pure (.int (← j.getObjValAs? IntType "intType"))
  | "array" =>
    let elem ← ctypeFromJson (← j.getObjVal? "elem")
    let len ← match j.getObjVal? "len" with
      | .ok Json.null | .error _ => pure none
      | .ok l => pure (some (← fromJson? l))
    pure (.array elem len)
  | "ptr" =>
    let q := (j.getObjValAs? Qualifiers "qual").toOption.getD {}
    let pt ← ctypeFromJson (← j.getObjVal? "pointee")
    pure (.ptr q pt)
  | "fn" =>
    let ret ← ctypeFromJson (← j.getObjVal? "ret")
    let psJson ← (← j.getObjVal? "params").getArr?
    let ps ← psJson.toList.mapM ctypeFromJson
    let variadic := (j.getObjValAs? Bool "variadic").toOption.getD false
    pure (.fn ret (listToCParams ps) variadic)
  | "struct" => pure (.struct (← j.getObjValAs? String "tag"))
  | "union" => pure (.union (← j.getObjValAs? String "tag"))
  | k => .error s!"unknown CType kind: {k}"

instance : ToJson CType := ⟨ctypeToJson⟩
instance : FromJson CType := ⟨ctypeFromJson⟩

/-- Parse an optional boolean field: missing or `null` defaults to `false`,
    any other non-boolean value fails closed. -/
def optBoolField (j : Json) (key : String) : Except String Bool :=
  match j.getObjVal? key with
  | .error _ | .ok Json.null => .ok false
  | .ok v => fromJson? v

/-- Parse an optional list field: missing or `null` defaults to `[]`,
    any malformed value fails closed. -/
def optListField [FromJson α] (j : Json) (key : String) : Except String (List α) :=
  match j.getObjVal? key with
  | .error _ | .ok Json.null => .ok []
  | .ok v => fromJson? v

instance : ToJson RawField where
  toJson f := Json.mkObj [
    ("name", Json.str f.name),
    ("ty", toJson f.ty),
    ("isConst", Json.bool f.isConst)
  ]

instance : FromJson RawField where
  fromJson? j := do
    pure {
      name := ← j.getObjValAs? String "name"
      ty := ← j.getObjValAs? RawType "ty"
      isConst := ← optBoolField j "isConst"
    }

instance : ToJson RawTagDef where
  toJson td := Json.mkObj [
    ("id", toJson td.id),
    ("name", Json.str td.name),
    ("isUnion", Json.bool td.isUnion),
    ("fields", toJson td.fields)
  ]

instance : FromJson RawTagDef where
  fromJson? j := do
    pure {
      id := ← j.getObjValAs? Nat "id"
      name := ← j.getObjValAs? String "name"
      isUnion := (j.getObjValAs? Bool "isUnion").toOption.getD false
      fields := ← j.getObjValAs? (List RawField) "fields"
    }

instance : ToJson RawGlobal where
  toJson g := Json.mkObj [
    ("id", toJson g.id),
    ("name", Json.str g.name),
    ("ty", toJson g.ty),
    ("readOnly", Json.bool g.readOnly),
    ("initBytes", toJson (g.initBytes.map (·.toNat)))
  ]

instance : FromJson RawGlobal where
  fromJson? j := do
    let rawBs : List Int ← optListField j "initBytes"
    let bs ← rawBs.mapM fun n =>
      if 0 ≤ n && n ≤ 255 then .ok (UInt8.ofNat n.toNat)
      else .error s!"initBytes entry out of range [0, 255]: {n}"
    pure {
      id := ← j.getObjValAs? Nat "id"
      name := ← j.getObjValAs? String "name"
      ty := ← j.getObjValAs? RawType "ty"
      readOnly := ← optBoolField j "readOnly"
      initBytes := bs
    }

partial def rawExprToJson : RawExpr → Json
  | .intLit τi n => Json.mkObj [("k", Json.str "intLit"), ("ty", toJson τi), ("v", Json.str (toString n))]
  | .nullLit pt => Json.mkObj [("k", Json.str "nullLit"), ("pt", toJson pt)]
  | .varAddr d => Json.mkObj [("k", Json.str "varAddr"), ("decl", toJson d)]
  | .globalAddr nm ty => Json.mkObj [("k", Json.str "globalAddr"), ("name", Json.str nm), ("ty", toJson ty)]
  | .funRef nm => Json.mkObj [("k", Json.str "funRef"), ("name", Json.str nm)]
  | .castInt dst e => Json.mkObj [("k", Json.str "castInt"), ("dst", toJson dst), ("e", rawExprToJson e)]
  | .castPtr dst e => Json.mkObj [("k", Json.str "castPtr"), ("dst", toJson dst), ("e", rawExprToJson e)]
  | .unOp op τi e => Json.mkObj [("k", Json.str "unOp"), ("op", Json.str (unOpToStr op)), ("ty", toJson τi), ("e", rawExprToJson e)]
  | .binOp op τi e1 e2 => Json.mkObj [("k", Json.str "binOp"), ("op", Json.str (binOpToStr op)), ("ty", toJson τi), ("e1", rawExprToJson e1), ("e2", rawExprToJson e2)]
  | .ptrDiff e1 e2 => Json.mkObj [("k", Json.str "ptrDiff"), ("e1", rawExprToJson e1), ("e2", rawExprToJson e2)]
  | .ptrCmp op e1 e2 => Json.mkObj [("k", Json.str "ptrCmp"), ("op", Json.str (binOpToStr op)), ("e1", rawExprToJson e1), ("e2", rawExprToJson e2)]
  | .arrayDecay e => Json.mkObj [("k", Json.str "arrayDecay"), ("e", rawExprToJson e)]
  | .arrayShift b i => Json.mkObj [("k", Json.str "arrayShift"), ("base", rawExprToJson b), ("idx", rawExprToJson i)]
  | .memberShift b t f => Json.mkObj [("k", Json.str "memberShift"), ("base", rawExprToJson b), ("tag", Json.str t), ("fld", Json.str f)]
  | .load ty a => Json.mkObj [("k", Json.str "load"), ("ty", toJson ty), ("addr", rawExprToJson a)]
  | .store ty a v => Json.mkObj [("k", Json.str "store"), ("ty", toJson ty), ("addr", rawExprToJson a), ("val", rawExprToJson v)]
  | .malloc plan? sz al => Json.mkObj [("k", Json.str "malloc"), ("plan", match plan? with | some t => toJson t | none => Json.null), ("sz", toJson sz), ("al", toJson al)]
  | .free p => Json.mkObj [("k", Json.str "free"), ("p", rawExprToJson p)]
  | .memcpy d s n => Json.mkObj [("k", Json.str "memcpy"), ("dst", rawExprToJson d), ("src", rawExprToJson s), ("n", toJson n)]
  | .memmove d s n => Json.mkObj [("k", Json.str "memmove"), ("dst", rawExprToJson d), ("src", rawExprToJson s), ("n", toJson n)]
  | .ite c t f => Json.mkObj [("k", Json.str "ite"), ("c", rawExprToJson c), ("t", rawExprToJson t), ("f", rawExprToJson f)]
  | .seq e1 e2 => Json.mkObj [("k", Json.str "seq"), ("e1", rawExprToJson e1), ("e2", rawExprToJson e2)]
  | .unseq e1 e2 => Json.mkObj [("k", Json.str "unseq"), ("e1", rawExprToJson e1), ("e2", rawExprToJson e2)]
  | .call fn args sig? =>
    Json.mkObj [("k", Json.str "call"), ("fn", rawExprToJson fn),
      ("args", Json.arr (args.map rawExprToJson).toArray),
      ("sig", match sig? with
        | none => Json.null
        | some (r, ps) => Json.mkObj [("ret", toJson r), ("params", toJson ps)])]
  | .constStruct fields =>
    Json.mkObj [("k", Json.str "constStruct"), ("fields", Json.arr (fields.map rawExprToJson).toArray)]
  | .constArray elems =>
    Json.mkObj [("k", Json.str "constArray"), ("elems", Json.arr (elems.map rawExprToJson).toArray)]
  | .span _ e => rawExprToJson e

partial def rawExprFromJson (j : Json) : Except String RawExpr := do
  let k ← j.getObjValAs? String "k"
  match k with
  | "intLit" =>
    let τi ← j.getObjValAs? IntType "ty"
    let vs ← j.getObjValAs? String "v"
    let some n := vs.toInt? | .error s!"bad integer literal: {vs}"
    pure (.intLit τi n)
  | "nullLit" => pure (.nullLit (← j.getObjValAs? RawType "pt"))
  | "varAddr" => pure (.varAddr (← j.getObjValAs? DeclId "decl"))
  | "globalAddr" => pure (.globalAddr (← j.getObjValAs? String "name") (← j.getObjValAs? RawType "ty"))
  | "funRef" => pure (.funRef (← j.getObjValAs? String "name"))
  | "castInt" => pure (.castInt (← j.getObjValAs? IntType "dst") (← rawExprFromJson (← j.getObjVal? "e")))
  | "castPtr" => pure (.castPtr (← j.getObjValAs? RawType "dst") (← rawExprFromJson (← j.getObjVal? "e")))
  | "unOp" =>
    let op ← unOpOfStr (← j.getObjValAs? String "op")
    pure (.unOp op (← j.getObjValAs? IntType "ty") (← rawExprFromJson (← j.getObjVal? "e")))
  | "binOp" =>
    let op ← binOpOfStr (← j.getObjValAs? String "op")
    pure (.binOp op (← j.getObjValAs? IntType "ty") (← rawExprFromJson (← j.getObjVal? "e1")) (← rawExprFromJson (← j.getObjVal? "e2")))
  | "ptrDiff" => pure (.ptrDiff (← rawExprFromJson (← j.getObjVal? "e1")) (← rawExprFromJson (← j.getObjVal? "e2")))
  | "ptrCmp" =>
    let op ← binOpOfStr (← j.getObjValAs? String "op")
    pure (.ptrCmp op (← rawExprFromJson (← j.getObjVal? "e1")) (← rawExprFromJson (← j.getObjVal? "e2")))
  | "arrayDecay" => pure (.arrayDecay (← rawExprFromJson (← j.getObjVal? "e")))
  | "arrayShift" => pure (.arrayShift (← rawExprFromJson (← j.getObjVal? "base")) (← rawExprFromJson (← j.getObjVal? "idx")))
  | "memberShift" =>
    pure (.memberShift (← rawExprFromJson (← j.getObjVal? "base")) (← j.getObjValAs? String "tag") (← j.getObjValAs? String "fld"))
  | "load" => pure (.load (← j.getObjValAs? RawType "ty") (← rawExprFromJson (← j.getObjVal? "addr")))
  | "store" => pure (.store (← j.getObjValAs? RawType "ty") (← rawExprFromJson (← j.getObjVal? "addr")) (← rawExprFromJson (← j.getObjVal? "val")))
  | "malloc" =>
    let plan? ← match j.getObjVal? "plan" with
      | .ok Json.null | .error _ => pure none
      | .ok p => pure (some (← fromJson? p))
    pure (.malloc plan? (← j.getObjValAs? Nat "sz") (← j.getObjValAs? Nat "al"))
  | "free" => pure (.free (← rawExprFromJson (← j.getObjVal? "p")))
  | "memcpy" => pure (.memcpy (← rawExprFromJson (← j.getObjVal? "dst")) (← rawExprFromJson (← j.getObjVal? "src")) (← j.getObjValAs? Nat "n"))
  | "memmove" => pure (.memmove (← rawExprFromJson (← j.getObjVal? "dst")) (← rawExprFromJson (← j.getObjVal? "src")) (← j.getObjValAs? Nat "n"))
  | "ite" => pure (.ite (← rawExprFromJson (← j.getObjVal? "c")) (← rawExprFromJson (← j.getObjVal? "t")) (← rawExprFromJson (← j.getObjVal? "f")))
  | "seq" => pure (.seq (← rawExprFromJson (← j.getObjVal? "e1")) (← rawExprFromJson (← j.getObjVal? "e2")))
  | "unseq" => pure (.unseq (← rawExprFromJson (← j.getObjVal? "e1")) (← rawExprFromJson (← j.getObjVal? "e2")))
  | "call" =>
    let fn ← rawExprFromJson (← j.getObjVal? "fn")
    let argsArr ← (← j.getObjVal? "args").getArr?
    let args ← argsArr.toList.mapM rawExprFromJson
    let sig? ← match j.getObjVal? "sig" with
      | .ok Json.null | .error _ => pure none
      | .ok sj =>
        let r ← sj.getObjValAs? RawType "ret"
        let ps ← sj.getObjValAs? (List RawType) "params"
        pure (some (r, ps))
    pure (.call fn args sig?)
  | "constStruct" => do
    let arr ← (← j.getObjVal? "fields").getArr?
    pure (.constStruct (← arr.toList.mapM rawExprFromJson))
  | "constArray" => do
    let arr ← (← j.getObjVal? "elems").getArr?
    pure (.constArray (← arr.toList.mapM rawExprFromJson))
  | other => .error s!"unknown RawExpr kind: {other}"

instance : ToJson RawExpr := ⟨rawExprToJson⟩
instance : FromJson RawExpr := ⟨rawExprFromJson⟩

partial def rawStmtToJson : RawStmt → Json
  | .skip => Json.mkObj [("k", Json.str "skip")]
  | .block sid ss => Json.mkObj [("k", Json.str "block"), ("scopeId", toJson sid), ("stmts", Json.arr (ss.map rawStmtToJson).toArray)]
  | .decl d nm ty init? isConst =>
    Json.mkObj [("k", Json.str "decl"), ("declId", toJson d), ("name", Json.str nm),
      ("ty", toJson ty), ("init", match init? with | some e => toJson e | none => Json.null),
      ("isConst", Json.bool isConst)]
  | .expr e => Json.mkObj [("k", Json.str "expr"), ("e", toJson e)]
  | .ifStmt c t e? =>
    Json.mkObj [("k", Json.str "if"), ("cond", toJson c), ("then", rawStmtToJson t),
      ("else", match e? with | some s => rawStmtToJson s | none => Json.null)]
  | .whileStmt c b => Json.mkObj [("k", Json.str "while"), ("cond", toJson c), ("body", rawStmtToJson b)]
  | .forStmt i? c? s? b =>
    Json.mkObj [("k", Json.str "for"),
      ("init", match i? with | some s => rawStmtToJson s | none => Json.null),
      ("cond", match c? with | some e => toJson e | none => Json.null),
      ("step", match s? with | some e => toJson e | none => Json.null),
      ("body", rawStmtToJson b)]
  | .returnStmt v? =>
    Json.mkObj [("k", Json.str "return"), ("val", match v? with | some e => toJson e | none => Json.null)]
  | .breakStmt => Json.mkObj [("k", Json.str "break")]
  | .continueStmt => Json.mkObj [("k", Json.str "continue")]
  | .labelStmt l b => Json.mkObj [("k", Json.str "label"), ("label", Json.str l), ("body", rawStmtToJson b)]
  | .gotoStmt l => Json.mkObj [("k", Json.str "goto"), ("label", Json.str l)]
  | .span _ s => rawStmtToJson s

partial def rawStmtFromJson (j : Json) : Except String RawStmt := do
  let k ← j.getObjValAs? String "k"
  match k with
  | "skip" => pure .skip
  | "block" =>
    let sid ← j.getObjValAs? ScopeId "scopeId"
    let ssArr ← (← j.getObjVal? "stmts").getArr?
    pure (.block sid (← ssArr.toList.mapM rawStmtFromJson))
  | "decl" =>
    let init? ← match j.getObjVal? "init" with
      | .ok Json.null | .error _ => pure none
      | .ok e => pure (some (← fromJson? e))
    let isConst ← optBoolField j "isConst"
    pure (.decl (← j.getObjValAs? DeclId "declId") (← j.getObjValAs? String "name") (← j.getObjValAs? RawType "ty") init? isConst)
  | "expr" => pure (.expr (← j.getObjValAs? RawExpr "e"))
  | "if" =>
    let e? ← match j.getObjVal? "else" with
      | .ok Json.null | .error _ => pure none
      | .ok s => pure (some (← rawStmtFromJson s))
    pure (.ifStmt (← j.getObjValAs? RawExpr "cond") (← rawStmtFromJson (← j.getObjVal? "then")) e?)
  | "while" => pure (.whileStmt (← j.getObjValAs? RawExpr "cond") (← rawStmtFromJson (← j.getObjVal? "body")))
  | "for" =>
    let i? ← match j.getObjVal? "init" with
      | .ok Json.null | .error _ => pure none
      | .ok s => pure (some (← rawStmtFromJson s))
    let c? ← match j.getObjVal? "cond" with
      | .ok Json.null | .error _ => pure none
      | .ok e => pure (some (← fromJson? e))
    let s? ← match j.getObjVal? "step" with
      | .ok Json.null | .error _ => pure none
      | .ok e => pure (some (← fromJson? e))
    pure (.forStmt i? c? s? (← rawStmtFromJson (← j.getObjVal? "body")))
  | "return" =>
    let v? ← match j.getObjVal? "val" with
      | .ok Json.null | .error _ => pure none
      | .ok e => pure (some (← fromJson? e))
    pure (.returnStmt v?)
  | "break" => pure .breakStmt
  | "continue" => pure .continueStmt
  | "label" => pure (.labelStmt (← j.getObjValAs? String "label") (← rawStmtFromJson (← j.getObjVal? "body")))
  | "goto" => pure (.gotoStmt (← j.getObjValAs? String "label"))
  | other => .error s!"unknown RawStmt kind: {other}"

instance : ToJson RawStmt := ⟨rawStmtToJson⟩
instance : FromJson RawStmt := ⟨rawStmtFromJson⟩

instance : ToJson RawParam where
  toJson p := Json.mkObj [
    ("declId", toJson p.declId),
    ("name", Json.str p.name),
    ("ty", toJson p.ty),
    ("isConst", Json.bool p.isConst)
  ]

instance : FromJson RawParam where
  fromJson? j := do
    pure {
      declId := ← j.getObjValAs? DeclId "declId"
      name := ← j.getObjValAs? String "name"
      ty := ← j.getObjValAs? RawType "ty"
      isConst := ← optBoolField j "isConst"
    }

instance : ToJson RawFun where
  toJson f := Json.mkObj [
    ("id", toJson f.id),
    ("name", Json.str f.name),
    ("retTy", toJson f.retTy),
    ("params", toJson f.params),
    ("body", match f.body? with | some s => toJson s | none => Json.null)
  ]

instance : FromJson RawFun where
  fromJson? j := do
    let body? ← match j.getObjVal? "body" with
      | .ok Json.null | .error _ => pure none
      | .ok s => pure (some (← fromJson? s))
    pure {
      id := ← j.getObjValAs? FunId "id"
      name := ← j.getObjValAs? String "name"
      retTy := ← j.getObjValAs? RawType "retTy"
      params := ← j.getObjValAs? (List RawParam) "params"
      body?
    }

instance : ToJson RawTU where
  toJson tu := Json.mkObj [
    ("schema", toJson tu.schema),
    ("target", Json.str tu.target),
    ("tags", toJson tu.tags),
    ("globals", toJson tu.globals),
    ("funs", toJson tu.funs)
  ]

instance : FromJson RawTU where
  fromJson? j := do
    pure {
      schema := ← j.getObjValAs? Nat "schema"
      target := ← j.getObjValAs? String "target"
      tags := ← optListField j "tags"
      globals := ← optListField j "globals"
      funs := ← optListField j "funs"
    }

end C11.Frontend
