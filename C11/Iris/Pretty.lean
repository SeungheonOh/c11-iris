module

public import C11.Iris.Variables
public import C11.Iris.Layout
public import C11.Iris.ReadOnly
public import C11.Iris.Rules
public import Lean.PrettyPrinter.Parenthesizer
public meta import Lean

@[expose] public section

/-!
# Pretty-Printing Delaborators for C11 + Iris Proof Goals

Registers default-on `@[app_delab]` pretty-printers in the InfoView using
strictly `scoped syntax` so NO C keyword or display token ever leaks into
Lean's `term` parser or clashes with user identifiers (`[]`, `f`, `fn`, `int`, ...).

Options:
- `set_option pp.c11 false`        — revert to raw Lean AST printing
- `set_option pp.c11.verbose true` — include allocation metadata and full activation slots
- `set_option pp.explicit true`    — always show raw explicit Lean terms
-/

public meta section

namespace C11.IrisLogic.Pretty

open Lean Lean.PrettyPrinter Lean.PrettyPrinter.Delaborator Lean.PrettyPrinter.Delaborator.SubExpr

register_option pp.c11 : Bool := {
  defValue := true
  descr := "Pretty-print C11 types, values, expressions, and Iris ownership assertions"
}

register_option pp.c11.verbose : Bool := {
  defValue := false
  descr := "Include allocation metadata and full activation slots in C11 pretty-printing"
}

def getPPC11 (o : Options) : Bool := pp.c11.get o
def getPPC11Verbose (o : Options) : Bool := pp.c11.verbose.get o

def guardC11PP : DelabM Unit := do
  if !(← getPPOption getPPC11) then failure
  if ← getPPOption getPPExplicit then failure

-- =========================================================================
-- Display-Only Scoped Syntax Categories & Boundary Wrappers
-- =========================================================================

declare_syntax_cat c11Ty
declare_syntax_cat c11Val
declare_syntax_cat c11Term
declare_syntax_cat c11Frame
declare_syntax_cat c11Exec
declare_syntax_cat c11Act

namespace Display

scoped syntax:max "c11_ty[" c11Ty "]"     : term
scoped syntax:max "c11_val[" c11Val "]"   : term
scoped syntax:max "c11_term[" c11Term "]" : term
scoped syntax:max "c11[" c11Exec "]"      : term
scoped syntax:max "act[" c11Act "]"       : term

-- Escapes for arbitrary Lean terms inside display categories
scoped syntax "{" term "}" : c11Ty
scoped syntax "{" term "}" : c11Val
scoped syntax "{" term "}" : c11Term
scoped syntax "{" term "}" : c11Frame
scoped syntax "{" term "}" : c11Exec
scoped syntax "{" term "}" : c11Act

-- Bare identifiers (e.g. local Lean variables `a`, `a1`, `sl`, `p`, `v`)
scoped syntax ident : c11Ty
scoped syntax ident : c11Val
scoped syntax ident : c11Term
scoped syntax ident : c11Act

-- Types (`c11Ty`)
scoped syntax:max "void"                    : c11Ty
scoped syntax:max "byte"                    : c11Ty
scoped syntax:max "bool"                    : c11Ty
scoped syntax:max "char"                    : c11Ty
scoped syntax:max "schar"                   : c11Ty
scoped syntax:max "uchar"                   : c11Ty
scoped syntax:max "short"                   : c11Ty
scoped syntax:max "ushort"                  : c11Ty
scoped syntax:max "int"                     : c11Ty
scoped syntax:max "uint"                    : c11Ty
scoped syntax:max "long"                    : c11Ty
scoped syntax:max "ulong"                   : c11Ty
scoped syntax:max "llong"                   : c11Ty
scoped syntax:max "ullong"                  : c11Ty
scoped syntax:max "struct " ident           : c11Ty
scoped syntax:max "union " ident            : c11Ty
scoped syntax:max "struct " str             : c11Ty
scoped syntax:max "union " str              : c11Ty
scoped syntax:80 c11Ty:80 noWs "*"          : c11Ty
scoped syntax:80 c11Ty:80 " const" noWs "*" : c11Ty
scoped syntax:80 c11Ty:80 " volatile" noWs "*" : c11Ty
scoped syntax:80 c11Ty:80 " restrict" noWs "*" : c11Ty
scoped syntax:85 c11Ty:85 noWs "[" term "]" : c11Ty
scoped syntax:85 c11Ty:85 noWs "[]"         : c11Ty
scoped syntax:max "…"                      : c11Ty
scoped syntax:max "fn(" c11Ty,* ")" "→" c11Ty : c11Ty

-- Values / pointers (`c11Val`)
scoped syntax:max "()"                                 : c11Val
scoped syntax:max "NULL"                               : c11Val
scoped syntax:max term:max "ᵢ"                         : c11Val
scoped syntax:max "(" c11Ty ")" noWs term              : c11Val
scoped syntax:max "@" noWs str                         : c11Val
scoped syntax:max "wild(" term ")"                     : c11Val
scoped syntax:max "&" noWs term:max ":" c11Ty          : c11Val
scoped syntax:max "heap#" noWs term:max ":" c11Ty      : c11Val
scoped syntax:max "heap#" noWs term:max                : c11Val
scoped syntax:max "unspec(" c11Ty ")"                  : c11Val
scoped syntax:max "(" c11Val,* ")"                     : c11Val

-- Activations (`c11Act`)
scoped syntax:max "∅"                                                    : c11Act
scoped syntax:max "f#" noWs term:max                                     : c11Act
scoped syntax:max "f#" noWs term:max "[" term,* "]"                      : c11Act
scoped syntax:max "f#" noWs term:max "[" term,* "]" "(" term,* ")"       : c11Act

-- Terms (`c11Term`)
scoped syntax:max "(" c11Term ")"                              : c11Term
scoped syntax:max c11Val                                       : c11Term
scoped syntax:max "&%" noWs term                               : c11Term
scoped syntax:max "&@" noWs str                                : c11Term
scoped syntax:max "&@" noWs term                               : c11Term
scoped syntax:75 "*(" c11Ty ")" noWs c11Term:75                : c11Term
scoped syntax:30 "*(" c11Ty ")" noWs c11Term:75 " := " c11Term:30 : c11Term
scoped syntax:75 "-" noWs c11Term:75                           : c11Term
scoped syntax:75 "+" noWs c11Term:75                           : c11Term
scoped syntax:75 "~" noWs c11Term:75                           : c11Term
scoped syntax:75 "!" noWs c11Term:75                           : c11Term
scoped syntax:60 c11Term:60 " * " c11Term:61                   : c11Term
scoped syntax:60 c11Term:60 " / " c11Term:61                   : c11Term
scoped syntax:60 c11Term:60 " % " c11Term:61                   : c11Term
scoped syntax:55 c11Term:55 " + " c11Term:56                   : c11Term
scoped syntax:55 c11Term:55 " - " c11Term:56                   : c11Term
scoped syntax:55 c11Term:55 " +ₚ " c11Term:56                  : c11Term
scoped syntax:55 c11Term:55 " -ₚ " c11Term:56                  : c11Term
scoped syntax:50 c11Term:50 " << " c11Term:51                  : c11Term
scoped syntax:50 c11Term:50 " >> " c11Term:51                  : c11Term
scoped syntax:45 c11Term:45 " < " c11Term:46                   : c11Term
scoped syntax:45 c11Term:45 " <= " c11Term:46                  : c11Term
scoped syntax:45 c11Term:45 " > " c11Term:46                   : c11Term
scoped syntax:45 c11Term:45 " >= " c11Term:46                  : c11Term
scoped syntax:40 c11Term:40 " == " c11Term:41                  : c11Term
scoped syntax:40 c11Term:40 " != " c11Term:41                  : c11Term
scoped syntax:38 c11Term:38 " & " c11Term:39                   : c11Term
scoped syntax:36 c11Term:36 " ^ " c11Term:37                   : c11Term
scoped syntax:34 c11Term:34 " | " c11Term:35                   : c11Term
scoped syntax:75 "(" c11Ty ")" noWs c11Term:75                 : c11Term
scoped syntax:85 c11Term:85 noWs "→" noWs ident                : c11Term
scoped syntax:85 c11Term:85 noWs "→" noWs str                  : c11Term
scoped syntax:max "decay(" c11Term ")"                         : c11Term
scoped syntax:max "malloc(" c11Ty ", " term ")"                : c11Term
scoped syntax:max "malloc(" term ")"                           : c11Term
scoped syntax:max "free(" c11Term ")"                          : c11Term
scoped syntax:max "memcpy(" c11Term ", " c11Term ", " term ")" : c11Term
scoped syntax:max "memmove(" c11Term ", " c11Term ", " term ")" : c11Term
scoped syntax:25 c11Term:26 " ? " c11Term:25 " : " c11Term:25  : c11Term
scoped syntax:20 c11Term:20 "; " c11Term:21                    : c11Term
scoped syntax:20 c11Term:20 " ‖ " c11Term:21                   : c11Term
scoped syntax:85 c11Term:85 noWs "." noWs term:max             : c11Term
scoped syntax:85 ident noWs "(" c11Term,* ")"                  : c11Term
scoped syntax:85 c11Term:85 noWs "(" c11Term,* ")"             : c11Term

-- Continuation frames (`c11Frame`)
scoped syntax:max "→ " "@" noWs term                            : c11Frame
scoped syntax:max "init " "%" noWs term:max " → " "@" noWs term:max : c11Frame
scoped syntax:max "if " "? " "@" noWs term " : " "@" noWs term  : c11Frame
scoped syntax:max "return"                                      : c11Frame
scoped syntax:max "ret" "→" noWs c11Act                         : c11Frame
scoped syntax:max "*(" c11Ty ")" noWs "□"                       : c11Frame
scoped syntax:max "□ " ":=" "[" c11Ty "]" " □"                  : c11Frame
scoped syntax:max "□" "→" noWs ident                            : c11Frame
scoped syntax:max "□" "→" noWs str                              : c11Frame
scoped syntax:max "free(" "□" ")"                               : c11Frame
scoped syntax:max "(" c11Ty ")" noWs "□"                        : c11Frame
scoped syntax:max "decay(" "□" ")"                              : c11Frame
scoped syntax:max "□" " +ₚ " "□"                                : c11Frame
scoped syntax:max "□" " -ₚ " "□"                                : c11Frame
scoped syntax:max "memcpy(" "□" ", " "□" ", " term ")"          : c11Frame
scoped syntax:max "memmove(" "□" ", " "□" ", " term ")"         : c11Frame
scoped syntax:max "□" " ? " c11Term " : " c11Term               : c11Frame
scoped syntax:max "□; " c11Term                                 : c11Frame
scoped syntax:max "□" "." noWs term                             : c11Frame
scoped syntax:max "□ " ident " □"                               : c11Frame
scoped syntax:max ident " □"                                    : c11Frame
scoped syntax:max "call(" term ")"                              : c11Frame
scoped syntax:max "call(" c11Val ", " term ")"                  : c11Frame
scoped syntax:max "callFn(" term ")"                            : c11Frame

-- Executable states (`c11Exec`)
scoped syntax:max c11Act " ⊢ " c11Term                          : c11Exec
scoped syntax:max c11Act " ⊢ " c11Term " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max c11Act " ⊢ " "@" noWs term:max                : c11Exec
scoped syntax:max c11Act " ⊢ " "@" noWs term:max " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max c11Act " ⊢ " "goto " "@" noWs term:max        : c11Exec
scoped syntax:max c11Act " ⊢ " "goto " "@" noWs term:max " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max c11Act " ⊢ " "return " c11Val                 : c11Exec
scoped syntax:max c11Act " ⊢ " "return " c11Val " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max c11Act " ⊢ " "enterScope " "@" noWs term:max " (" term ")" : c11Exec
scoped syntax:max c11Act " ⊢ " "enterScope " "@" noWs term:max " (" term ")" " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max "bindParams(" term:max " → " "@" noWs term:max ")" : c11Exec
scoped syntax:max "bindParams(" term:max " → " "@" noWs term:max ")" " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max "resume(" c11Frame ", " c11Val ")"            : c11Exec
scoped syntax:max "resume(" c11Frame ", " c11Val ")" " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max "(" c11Exec " ‖ " c11Exec ")"                 : c11Exec
scoped syntax:max "(" c11Exec " ‖ " c11Exec ")" " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max "mon(" term ", " c11Exec ")"                  : c11Exec
scoped syntax:max "mon(" term ", " c11Exec ")" " ▸ " "[" c11Frame,* "]" : c11Exec
scoped syntax:max "val(" c11Val ")"                             : c11Exec
scoped syntax:max "fault(" term ")"                             : c11Exec

-- Ownership & WP display syntax (`term` level, non-conflicting Unicode symbols)
scoped syntax:50 "var(" term ")" " ↦ " c11Val                      : term
scoped syntax:50 "var(" term ")" " ↦ " "?"                         : term
scoped syntax:50 "life(" term ")"                                  : term
scoped syntax:50 term:51 " ↦w[" c11Ty "] " c11Val                  : term
scoped syntax:50 term:51 " ↦w[" c11Ty ", " term "] " c11Val        : term
scoped syntax:50 term:51 " ↦[" c11Ty "] " c11Val                   : term
scoped syntax:50 term:51 " ↦[" c11Ty ", " term "] " c11Val         : term
scoped syntax:50 term:51 " ↦? " c11Ty                              : term
scoped syntax:50 "slice(#" noWs term:max " + " term:max " ↦ " term ")" : term
scoped syntax:50 "slice(#" noWs term:max " + " term:max " @" noWs term:max " ↦ " term ")" : term
scoped syntax:50 "fullBlock(#" noWs term ")"                       : term
scoped syntax:50 "malloced(" c11Val " : " c11Ty ")"                : term
scoped syntax:50 "ROEval(" c11Act " ⊢ " c11Term " ⇓ " c11Val " | " term ")" : term
scoped syntax:20 "WPΔ[" term "] " c11Exec " {{ " term " }}"        : term

end Display

-- =========================================================================
-- Raw `Expr` Decoders & SubExpr List Helpers (no `Display` scope!)
-- =========================================================================

def isSimpleIdentStr (s : String) : Bool :=
  !s.isEmpty && s.toList.all (fun c => c.isAlphanum || c == '_') &&
  !(s.front.isDigit)

def mkTagIdentOrNone (s : String) : Option Ident :=
  if isSimpleIdentStr s then some (mkIdent (Name.mkSimple s)) else none

def decodeStr? (e : Expr) : Option String :=
  match e with
  | .lit (.strVal s) => some s
  | _ => none

def decodeNat? (e : Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ =>
    if e.isConstOf ``Nat.zero then some 0
    else if e.isAppOfArity ``OfNat.ofNat 3 then
      match e.getAppArgs[1]! with
      | .lit (.natVal k) => some k
      | _ => none
    else none

def decodeBool? (e : Expr) : Option Bool :=
  if e.isConstOf ``Bool.true then some true
  else if e.isConstOf ``Bool.false then some false
  else none

partial def decodeList? (e : Expr) : Option (List Expr) :=
  if e.isAppOfArity ``List.nil 1 then some []
  else if e.isAppOfArity ``List.cons 3 then
    let args := e.getAppArgs
    match decodeList? args[2]! with
    | some tl => some (args[1]! :: tl)
    | none => none
  else none

def decodeQpIsOne? (e : Expr) : Bool :=
  if e.isAppOfArity ``OfNat.ofNat 3 then
    decodeNat? e.getAppArgs[1]! == some 1
  else false

def decodeIntTypeName? (e : Expr) : Option String :=
  if e.isConstOf ``C11.tBool then some "bool"
  else if e.isConstOf ``C11.tChar then some "char"
  else if e.isConstOf ``C11.tSChar then some "schar"
  else if e.isConstOf ``C11.tUChar then some "uchar"
  else if e.isConstOf ``C11.tShort then some "short"
  else if e.isConstOf ``C11.tUShort then some "ushort"
  else if e.isConstOf ``C11.tInt then some "int"
  else if e.isConstOf ``C11.tUInt then some "uint"
  else if e.isConstOf ``C11.tLong then some "long"
  else if e.isConstOf ``C11.tULong then some "ulong"
  else if e.isConstOf ``C11.tLLong then some "llong"
  else if e.isConstOf ``C11.tULLong then some "ullong"
  else if e.isConstOf ``C11.tSize then some "ulong"
  else if e.isConstOf ``C11.tPtrdiff then some "long"
  else if e.isConstOf ``C11.tIntptr then some "long"
  else if e.isConstOf ``C11.tUintptr then some "ulong"
  else if e.isConstOf ``C11.tInt8 then some "schar"
  else if e.isConstOf ``C11.tUint8 then some "uchar"
  else if e.isConstOf ``C11.tInt16 then some "short"
  else if e.isConstOf ``C11.tUint16 then some "ushort"
  else if e.isConstOf ``C11.tInt32 then some "int"
  else if e.isConstOf ``C11.tUint32 then some "uint"
  else if e.isConstOf ``C11.tInt64 then some "long"
  else if e.isConstOf ``C11.tUint64 then some "ulong"
  else if e.isAppOfArity ``C11.IntType.mk 3 then
    let args := e.getAppArgs
    let s := args[0]!
    let r := args[1]!
    let pc := decodeBool? args[2]!
    if s.isConstOf ``C11.Signedness.unsigned && r.isConstOf ``C11.IntRank.bool then some "bool"
    else if r.isConstOf ``C11.IntRank.char then
      if s.isConstOf ``C11.Signedness.unsigned then some "uchar"
      else if pc == some true then some "char"
      else some "schar"
    else if r.isConstOf ``C11.IntRank.short then
      if s.isConstOf ``C11.Signedness.unsigned then some "ushort" else some "short"
    else if r.isConstOf ``C11.IntRank.int then
      if s.isConstOf ``C11.Signedness.unsigned then some "uint" else some "int"
    else if r.isConstOf ``C11.IntRank.long then
      if s.isConstOf ``C11.Signedness.unsigned then some "ulong" else some "long"
    else if r.isConstOf ``C11.IntRank.longLong then
      if s.isConstOf ``C11.Signedness.unsigned then some "ullong" else some "llong"
    else none
  else none

def decodeQualifiers? (e : Expr) : Option (Bool × Bool × Bool) :=
  if e.isConstOf ``C11.qNone then some (false, false, false)
  else if e.isAppOfArity ``C11.Qualifiers.mk 3 then
    let args := e.getAppArgs
    match decodeBool? args[0]!, decodeBool? args[1]!, decodeBool? args[2]! with
    | some c, some v, some r => some (c, v, r)
    | _, _, _ => none
  else none

def decodeBinOpName? (e : Expr) : Option String :=
  if e.isConstOf ``C11.BinOp.add then some "+"
  else if e.isConstOf ``C11.BinOp.sub then some "-"
  else if e.isConstOf ``C11.BinOp.mul then some "*"
  else if e.isConstOf ``C11.BinOp.div then some "/"
  else if e.isConstOf ``C11.BinOp.rem then some "%"
  else if e.isConstOf ``C11.BinOp.shl then some "<<"
  else if e.isConstOf ``C11.BinOp.shr then some ">>"
  else if e.isConstOf ``C11.BinOp.bitAnd then some "&"
  else if e.isConstOf ``C11.BinOp.bitOr then some "|"
  else if e.isConstOf ``C11.BinOp.bitXor then some "^"
  else if e.isConstOf ``C11.BinOp.eq then some "=="
  else if e.isConstOf ``C11.BinOp.ne then some "!="
  else if e.isConstOf ``C11.BinOp.lt then some "<"
  else if e.isConstOf ``C11.BinOp.le then some "<="
  else if e.isConstOf ``C11.BinOp.gt then some ">"
  else if e.isConstOf ``C11.BinOp.ge then some ">="
  else none

def extractDirectFunName? (fnExpr : Expr) : Option String :=
  match fnExpr with
  | .app (.const ``C11.Term.val _) vExpr =>
    let pExpr? :=
      if vExpr.isAppOfArity ``C11.Val.ofPtr 1 then some vExpr.getAppArgs[0]!
      else if vExpr.isAppOfArity ``C11.Val.loaded 1 then
        let lv := vExpr.getAppArgs[0]!
        if lv.isAppOfArity ``C11.LoadedVal.specified 1 then
          let ov := lv.getAppArgs[0]!
          if ov.isAppOfArity ``C11.ObjVal.ptr 1 then some ov.getAppArgs[0]! else none
        else none
      else none
    match pExpr? with
    | some p =>
      if p.isAppOfArity ``C11.PtrVal.funPtr 1 then decodeStr? p.getAppArgs[0]! else none
    | none => none
  | _ => none

/-- Walk a literal `List` expression in `SubExpr`, running `act` on each head element. -/
partial def mapListSubExpr {α : Type} (act : DelabM α) : DelabM (Option (Array α)) := do
  let e ← getExpr
  if e.isAppOfArity ``List.nil 1 then
    return some #[]
  else if e.isAppOfArity ``List.cons 3 then
    let hd ← withNaryArg 1 act
    let some tl ← withNaryArg 2 (mapListSubExpr act) | return none
    return some (#[hd] ++ tl)
  else
    return none

/-- Walk a literal `C11.CParams` expression in `SubExpr`. -/
partial def mapCParamsSubExpr {α : Type} (act : DelabM α) : DelabM (Option (Array α)) := do
  let e ← getExpr
  if e.isConstOf ``C11.CParams.nil then
    return some #[]
  else if e.isAppOfArity ``C11.CParams.cons 2 then
    let hd ← withNaryArg 0 act
    let some tl ← withNaryArg 1 (mapCParamsSubExpr act) | return none
    return some (#[hd] ++ tl)
  else
    return none

-- =========================================================================
-- Delaborator Rules (scoped `Display` syntax active only here!)
-- =========================================================================

section Rules
open scoped C11.IrisLogic.Pretty.Display

def unpackTy (t : Lean.Term) : DelabM (TSyntax `c11Ty) := do
  match t with
  | `(c11_ty[$ty]) => return ty
  | `($x:ident) => `(c11Ty| $x:ident)
  | _ => `(c11Ty| { $t })

def unpackVal (t : Lean.Term) : DelabM (TSyntax `c11Val) := do
  match t with
  | `(c11_val[$v]) => return v
  | `($x:ident) => `(c11Val| $x:ident)
  | _ => `(c11Val| { $t })

def unpackTerm (t : Lean.Term) : DelabM (TSyntax `c11Term) := do
  match t with
  | `(c11_term[$e]) => return e
  | `(c11_val[$v]) => `(c11Term| $v:c11Val)
  | `($x:ident) => `(c11Term| $x:ident)
  | _ => `(c11Term| { $t })

def unpackAct (t : Lean.Term) : DelabM (TSyntax `c11Act) := do
  match t with
  | `(act[$a]) => return a
  | `($x:ident) => `(c11Act| $x:ident)
  | _ => `(c11Act| { $t })

def unpackExec (t : Lean.Term) : DelabM (TSyntax `c11Exec) := do
  match t with
  | `(c11[$e]) => return e
  | _ => `(c11Exec| { $t })

def intTypeSyntax (name : String) : DelabM (TSyntax `c11Ty) :=
  match name with
  | "bool"   => `(c11Ty| bool)
  | "char"   => `(c11Ty| char)
  | "schar"  => `(c11Ty| schar)
  | "uchar"  => `(c11Ty| uchar)
  | "short"  => `(c11Ty| short)
  | "ushort" => `(c11Ty| ushort)
  | "int"    => `(c11Ty| int)
  | "uint"   => `(c11Ty| uint)
  | "long"   => `(c11Ty| long)
  | "ulong"  => `(c11Ty| ulong)
  | "llong"  => `(c11Ty| llong)
  | "ullong" => `(c11Ty| ullong)
  | _        => `(c11Ty| int)

def mkBinTerm (op : String) (e1 e2 : TSyntax `c11Term) : DelabM (TSyntax `c11Term) :=
  match op with
  | "+"  => `(c11Term| $e1 + $e2)
  | "-"  => `(c11Term| $e1 - $e2)
  | "*"  => `(c11Term| $e1 * $e2)
  | "/"  => `(c11Term| $e1 / $e2)
  | "%"  => `(c11Term| $e1 % $e2)
  | "<<" => `(c11Term| $e1 << $e2)
  | ">>" => `(c11Term| $e1 >> $e2)
  | "&"  => `(c11Term| $e1 & $e2)
  | "|"  => `(c11Term| $e1 | $e2)
  | "^"  => `(c11Term| $e1 ^ $e2)
  | "==" => `(c11Term| $e1 == $e2)
  | "!=" => `(c11Term| $e1 != $e2)
  | "<"  => `(c11Term| $e1 < $e2)
  | "<=" => `(c11Term| $e1 <= $e2)
  | ">"  => `(c11Term| $e1 > $e2)
  | ">=" => `(c11Term| $e1 >= $e2)
  | _    => `(c11Term| $e1 + $e2)

def mkIntValSyntax (tiExpr : Expr) (nTerm : Lean.Term) : DelabM (TSyntax `c11Val) := do
  match decodeIntTypeName? tiExpr with
  | some "int" => `(c11Val| $nTerm:term ᵢ)
  | some nm =>
    let tyStx ← intTypeSyntax nm
    `(c11Val| ($tyStx)$nTerm)
  | none => `(c11Val| $nTerm:term ᵢ)

-- 1. Types

@[app_delab C11.IntType.mk]
def delabIntTypeMk : Delab := do
  guardC11PP
  let e ← getExpr
  match decodeIntTypeName? e with
  | some nm => `(c11_ty[$(← intTypeSyntax nm)])
  | none => failure

@[app_delab C11.CType.void]
def delabCTypeVoid : Delab := do
  guardC11PP
  `(c11_ty[void])

@[app_delab C11.CType.byte]
def delabCTypeByte : Delab := do
  guardC11PP
  `(c11_ty[byte])

@[app_delab C11.CType.int]
def delabCTypeInt : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.int ti := e | failure
  match decodeIntTypeName? ti with
  | some nm => `(c11_ty[$(← intTypeSyntax nm)])
  | none =>
    let tiT ← withNaryArg 0 delab
    `(c11_ty[{ $tiT }])

@[app_delab C11.CType.ptr]
def delabCTypePtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.ptr q _pt := e | failure
  let ptStx ← unpackTy (← withNaryArg 1 delab)
  match decodeQualifiers? q with
  | some (false, false, false) => `(c11_ty[$ptStx*])
  | some (true,  false, false) => `(c11_ty[$ptStx const*])
  | some (false, true,  false) => `(c11_ty[$ptStx volatile*])
  | some (false, false, true)  => `(c11_ty[$ptStx restrict*])
  | _ => `(c11_ty[$ptStx*])

@[app_delab C11.CType.array]
def delabCTypeArray : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.array _elem len := e | failure
  let elemStx ← unpackTy (← withNaryArg 0 delab)
  if len.isAppOfArity ``Option.none 1 then
    `(c11_ty[$elemStx[]])
  else if len.isAppOfArity ``Option.some 2 then
    let nStx ← withNaryArg 1 <| withNaryArg 1 delab
    `(c11_ty[$elemStx[$nStx]])
  else
    failure

@[app_delab C11.CType.struct]
def delabCTypeStruct : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.struct tag := e | failure
  match decodeStr? tag with
  | some s =>
    match mkTagIdentOrNone s with
    | some id => `(c11_ty[struct $id:ident])
    | none =>
      let stx := Syntax.mkStrLit s
      `(c11_ty[struct $stx:str])
  | none => failure

@[app_delab C11.CType.union]
def delabCTypeUnion : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.union tag := e | failure
  match decodeStr? tag with
  | some s =>
    match mkTagIdentOrNone s with
    | some id => `(c11_ty[union $id:ident])
    | none =>
      let stx := Syntax.mkStrLit s
      `(c11_ty[union $stx:str])
  | none => failure

@[app_delab C11.CType.fn]
def delabCTypeFn : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.CType.fn _ret _params variadic := e | failure
  let retStx ← unpackTy (← withNaryArg 0 delab)
  let some psStx ← withNaryArg 1 (mapCParamsSubExpr (do unpackTy (← delab))) | failure
  if decodeBool? variadic == some true then
    let psVar := psStx.push (← `(c11Ty| …))
    `(c11_ty[fn($psVar,*)→$retStx])
  else
    `(c11_ty[fn($psStx,*)→$retStx])

-- 2. Pointers & Values

@[app_delab C11.PtrVal.null]
def delabPtrNull : Delab := do
  guardC11PP
  `(c11_val[NULL])

@[app_delab C11.PtrVal.funPtr]
def delabPtrFun : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.PtrVal.funPtr name := e | failure
  match decodeStr? name with
  | some s =>
    let stx := Syntax.mkStrLit s
    `(c11_val[@$stx])
  | none => failure

@[app_delab C11.PtrVal.wild]
def delabPtrWild : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.PtrVal.wild _addr := e | failure
  let addrStx ← withNaryArg 0 delab
  `(c11_val[wild($addrStx)])

@[app_delab C11.initialDeclaredPtr]
def delabInitDeclaredPtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.initialDeclaredPtr _aid _ty := e | failure
  let aidStx ← withNaryArg 0 delab
  let tyStx ← unpackTy (← withNaryArg 1 delab)
  `(c11_val[&$aidStx:term:$tyStx])

@[app_delab C11.initialHeapPtr]
def delabInitHeapPtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.initialHeapPtr _aid plan? _sz := e | failure
  let aidStx ← withNaryArg 0 delab
  if plan?.isAppOfArity ``Option.some 2 then
    let tyStx ← unpackTy (← withNaryArg 1 <| withNaryArg 1 delab)
    `(c11_val[heap#$aidStx:term:$tyStx])
  else
    `(c11_val[heap#$aidStx:term])

@[app_delab C11.ObjVal.int]
def delabObjInt : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ObjVal.int ti _n := e | failure
  let nStx ← withNaryArg 1 delab
  let vStx ← mkIntValSyntax ti nStx
  `(c11_val[$vStx])

@[app_delab C11.ObjVal.ptr]
def delabObjPtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ObjVal.ptr _p := e | failure
  let pStx ← unpackVal (← withNaryArg 0 delab)
  `(c11_val[$pStx])

@[app_delab C11.LoadedVal.specified]
def delabLoadedSpec : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.LoadedVal.specified _ov := e | failure
  let ovStx ← unpackVal (← withNaryArg 0 delab)
  `(c11_val[$ovStx])

@[app_delab C11.LoadedVal.unspecified]
def delabLoadedUnspec : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.LoadedVal.unspecified _ty := e | failure
  let tyStx ← unpackTy (← withNaryArg 0 delab)
  `(c11_val[unspec($tyStx)])

@[app_delab C11.Val.unit]
def delabValUnit : Delab := do
  guardC11PP
  `(c11_val[()])

@[app_delab C11.Val.loaded]
def delabValLoaded : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Val.loaded _lv := e | failure
  let lvStx ← unpackVal (← withNaryArg 0 delab)
  `(c11_val[$lvStx])

@[app_delab C11.Val.tuple]
def delabValTuple : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Val.tuple _vs := e | failure
  let some out ← withNaryArg 0 (mapListSubExpr (do unpackVal (← delab))) | failure
  `(c11_val[($out,*)])

@[app_delab C11.Val.ofInt]
def delabValOfInt : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Val.ofInt ti _n := e | failure
  let nStx ← withNaryArg 1 delab
  let vStx ← mkIntValSyntax ti nStx
  `(c11_val[$vStx])

@[app_delab C11.Val.ofPtr]
def delabValOfPtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Val.ofPtr _p := e | failure
  let pStx ← unpackVal (← withNaryArg 0 delab)
  `(c11_val[$pStx])

-- 3. Activations

@[app_delab C11.Activation.empty]
def delabActEmpty : Delab := do
  guardC11PP
  `(act[∅])

@[app_delab C11.Activation.mk]
def delabActMk : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Activation.mk func scopes params := e | failure
  let verbose ← getPPOption getPPC11Verbose
  let some scList := decodeList? scopes | failure
  let some _prList := decodeList? params | failure
  if func.isAppOfArity ``Option.none 1 && scList.isEmpty && _prList.isEmpty then
    return ← `(act[∅])
  if func.isAppOfArity ``Option.some 2 then
    let fidStx ← withNaryArg 0 <| withNaryArg 1 delab
    if verbose then
      let some scStx ← withNaryArg 1 (mapListSubExpr delab) | failure
      let some prStx ← withNaryArg 2 (mapListSubExpr delab) | failure
      `(act[f#$fidStx:term [$scStx,*] ($prStx,*)])
    else if scList.isEmpty then
      `(act[f#$fidStx:term])
    else
      let some sidStx ← withNaryArg 1 (mapListSubExpr (do
        let sc ← getExpr
        if sc.isAppOfArity ``C11.LiveScope.mk 2 then withNaryArg 0 delab else delab)) | failure
      `(act[f#$fidStx:term [$sidStx,*]])
  else
    failure

-- 4. Terms

@[app_delab C11.Term.val]
def delabTermVal : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.val _v := e | failure
  let vStx ← unpackVal (← withNaryArg 0 delab)
  `(c11_term[$vStx:c11Val])

@[app_delab C11.Term.localAddr]
def delabTermLocalAddr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.localAddr _d := e | failure
  let dStx ← withNaryArg 0 delab
  `(c11_term[&%$dStx])

@[app_delab C11.Term.globalAddr]
def delabTermGlobalAddr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.globalAddr name _ty := e | failure
  match decodeStr? name with
  | some s =>
    let stx := Syntax.mkStrLit s
    `(c11_term[&@$stx:str])
  | none =>
    let gStx ← withNaryArg 0 delab
    `(c11_term[&@$gStx:term])

@[app_delab C11.Term.load]
def delabTermLoad : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.load _ty _ep := e | failure
  let tyStx ← unpackTy (← withNaryArg 0 delab)
  let epStx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[*($tyStx)$epStx])

@[app_delab C11.Term.store]
def delabTermStore : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.store _ty _ep _ev := e | failure
  let tyStx ← unpackTy (← withNaryArg 0 delab)
  let epStx ← unpackTerm (← withNaryArg 1 delab)
  let evStx ← unpackTerm (← withNaryArg 2 delab)
  `(c11_term[*($tyStx)$epStx := $evStx])

@[app_delab C11.Term.unOp]
def delabTermUnOp : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.unOp op _ti _e1 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 2 delab)
  if op.isConstOf ``C11.UnOp.neg then `(c11_term[-$e1Stx])
  else if op.isConstOf ``C11.UnOp.plus then `(c11_term[+$e1Stx])
  else if op.isConstOf ``C11.UnOp.bitNot then `(c11_term[~$e1Stx])
  else if op.isConstOf ``C11.UnOp.logNot then `(c11_term[!$e1Stx])
  else failure

@[app_delab C11.Term.binOp]
def delabTermBinOp : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.binOp op _ti _e1 _e2 := e | failure
  let some opStr := decodeBinOpName? op | failure
  let e1Stx ← unpackTerm (← withNaryArg 2 delab)
  let e2Stx ← unpackTerm (← withNaryArg 3 delab)
  `(c11_term[$(← mkBinTerm opStr e1Stx e2Stx)])

@[app_delab C11.Term.convInt]
def delabTermConvInt : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.convInt dst _e1 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 1 delab)
  match decodeIntTypeName? dst with
  | some nm =>
    let tyStx ← intTypeSyntax nm
    `(c11_term[($tyStx)$e1Stx:c11Term])
  | none =>
    let dstStx ← unpackTy (← withNaryArg 0 delab)
    `(c11_term[($dstStx)$e1Stx:c11Term])

@[app_delab C11.Term.convPtr]
def delabTermConvPtr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.convPtr _ty _e1 := e | failure
  let tyStx ← unpackTy (← withNaryArg 0 delab)
  let e1Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[($tyStx*)$e1Stx:c11Term])

@[app_delab C11.Term.memberShift]
def delabTermMemberShift : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.memberShift _e1 _tag fld := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  match decodeStr? fld with
  | some s =>
    match mkTagIdentOrNone s with
    | some id => `(c11_term[$e1Stx→$id:ident])
    | none =>
      let stx := Syntax.mkStrLit s
      `(c11_term[$e1Stx→$stx:str])
  | none => failure

@[app_delab C11.Term.arrayDecay]
def delabTermArrayDecay : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.arrayDecay _e1 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  `(c11_term[decay($e1Stx)])

@[app_delab C11.Term.arrayShift]
def delabTermArrayShift : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.arrayShift _e1 _e2 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  let e2Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[$e1Stx +ₚ $e2Stx])

@[app_delab C11.Term.ptrDiff]
def delabTermPtrDiff : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.ptrDiff _e1 _e2 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  let e2Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[$e1Stx -ₚ $e2Stx])

@[app_delab C11.Term.ptrCmp]
def delabTermPtrCmp : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.ptrCmp op _e1 _e2 := e | failure
  let some opStr := decodeBinOpName? op | failure
  let e1Stx ← unpackTerm (← withNaryArg 1 delab)
  let e2Stx ← unpackTerm (← withNaryArg 2 delab)
  `(c11_term[$(← mkBinTerm opStr e1Stx e2Stx)])

@[app_delab C11.Term.malloc]
def delabTermMalloc : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.malloc plan? _sz _al := e | failure
  let szStx ← withNaryArg 1 delab
  if plan?.isAppOfArity ``Option.some 2 then
    let tyStx ← unpackTy (← withNaryArg 0 <| withNaryArg 1 delab)
    `(c11_term[malloc($tyStx, $szStx)])
  else
    `(c11_term[malloc($szStx)])

@[app_delab C11.Term.free]
def delabTermFree : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.free _e1 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  `(c11_term[free($e1Stx)])

@[app_delab C11.Term.memcpy]
def delabTermMemcpy : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.memcpy _dst _src _n := e | failure
  let dstStx ← unpackTerm (← withNaryArg 0 delab)
  let srcStx ← unpackTerm (← withNaryArg 1 delab)
  let nStx ← withNaryArg 2 delab
  `(c11_term[memcpy($dstStx, $srcStx, $nStx)])

@[app_delab C11.Term.memmove]
def delabTermMemmove : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.memmove _dst _src _n := e | failure
  let dstStx ← unpackTerm (← withNaryArg 0 delab)
  let srcStx ← unpackTerm (← withNaryArg 1 delab)
  let nStx ← withNaryArg 2 delab
  `(c11_term[memmove($dstStx, $srcStx, $nStx)])

@[app_delab C11.Term.ite]
def delabTermIte : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.ite _c _t _f := e | failure
  let cStx ← unpackTerm (← withNaryArg 0 delab)
  let tStx ← unpackTerm (← withNaryArg 1 delab)
  let fStx ← unpackTerm (← withNaryArg 2 delab)
  `(c11_term[$cStx ? $tStx : $fStx])

@[app_delab C11.Term.seq]
def delabTermSeq : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.seq _e1 _e2 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  let e2Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[$e1Stx; $e2Stx])

@[app_delab C11.Term.unseq]
def delabTermUnseq : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.unseq _e1 _e2 := e | failure
  let e1Stx ← unpackTerm (← withNaryArg 0 delab)
  let e2Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[$e1Stx ‖ $e2Stx])

@[app_delab C11.Term.proj]
def delabTermProj : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.proj _idx _e1 := e | failure
  let iStx ← withNaryArg 0 delab
  let e1Stx ← unpackTerm (← withNaryArg 1 delab)
  `(c11_term[$e1Stx.$iStx])

@[app_delab C11.Term.call]
def delabTermCall : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.Term.call callee _args _sig? := e | failure
  let some argStx ← withNaryArg 1 (mapListSubExpr (do unpackTerm (← delab))) | failure
  match extractDirectFunName? callee with
  | some nm =>
    match mkTagIdentOrNone nm with
    | some id => `(c11_term[$id:ident($argStx,*)])
    | none =>
      let fnStx ← unpackTerm (← withNaryArg 0 delab)
      `(c11_term[$fnStx($argStx,*)])
  | none =>
    let fnStx ← unpackTerm (← withNaryArg 0 delab)
    `(c11_term[$fnStx($argStx,*)])

-- 5. Continuation Frames & `ExecExpr`

def delabStmtContHere : DelabM (TSyntax `c11Frame) := do
  let k ← getExpr
  if k.isAppOfArity ``C11.StmtCont.next 1 then
    let pc ← withNaryArg 0 delab
    `(c11Frame| → @$pc)
  else if k.isAppOfArity ``C11.StmtCont.initDecl 2 then
    let d ← withNaryArg 0 delab
    let pc ← withNaryArg 1 delab
    `(c11Frame| init %$d:term → @$pc:term)
  else if k.isAppOfArity ``C11.StmtCont.branch 2 then
    let y ← withNaryArg 0 delab
    let n ← withNaryArg 1 delab
    `(c11Frame| if ? @$y : @$n)
  else if k.isConstOf ``C11.StmtCont.ret then
    `(c11Frame| return)
  else
    let t ← delab
    `(c11Frame| { $t })

def delabEItemHere : DelabM (TSyntax `c11Frame) := do
  let k ← getExpr
  if k.isAppOfArity ``C11.EItem.load 1 then
    let ty ← unpackTy (← withNaryArg 0 delab)
    `(c11Frame| *($ty)□)
  else if k.isAppOfArity ``C11.EItem.storeJoin 2 then
    let ty ← unpackTy (← withNaryArg 0 delab)
    `(c11Frame| □ :=[$ty] □)
  else if k.isAppOfArity ``C11.EItem.memberShift 2 then
    match decodeStr? k.getAppArgs[1]! with
    | some s =>
      match mkTagIdentOrNone s with
      | some id => `(c11Frame| □→$id:ident)
      | none =>
        let stx := Syntax.mkStrLit s
        `(c11Frame| □→$stx:str)
    | none =>
      let t ← delab
      `(c11Frame| { $t })
  else if k.isConstOf ``C11.EItem.free then
    `(c11Frame| free(□))
  else if k.isAppOfArity ``C11.EItem.convInt 1 then
    match decodeIntTypeName? k.getAppArgs[0]! with
    | some nm =>
      let ty ← intTypeSyntax nm
      `(c11Frame| ($ty)□)
    | none =>
      let ty ← unpackTy (← withNaryArg 0 delab)
      `(c11Frame| ($ty)□)
  else if k.isAppOfArity ``C11.EItem.convPtr 1 then
    let ty ← unpackTy (← withNaryArg 0 delab)
    `(c11Frame| ($ty*)□)
  else if k.isConstOf ``C11.EItem.arrayDecay then
    `(c11Frame| decay(□))
  else if k.isConstOf ``C11.EItem.arrayShiftJoin then
    `(c11Frame| □ +ₚ □)
  else if k.isConstOf ``C11.EItem.ptrDiffJoin then
    `(c11Frame| □ -ₚ □)
  else if k.isAppOfArity ``C11.EItem.ptrCmpJoin 1 then
    match decodeBinOpName? k.getAppArgs[0]! with
    | some op =>
      let id := mkIdent (Name.mkSimple op)
      `(c11Frame| □ $id □)
    | none =>
      let t ← delab
      `(c11Frame| { $t })
  else if k.isAppOfArity ``C11.EItem.binOpJoin 2 then
    match decodeBinOpName? k.getAppArgs[0]! with
    | some op =>
      let id := mkIdent (Name.mkSimple op)
      `(c11Frame| □ $id □)
    | none =>
      let t ← delab
      `(c11Frame| { $t })
  else if k.isAppOfArity ``C11.EItem.unOp 2 then
    let op := k.getAppArgs[0]!
    let s :=
      if op.isConstOf ``C11.UnOp.neg then "-"
      else if op.isConstOf ``C11.UnOp.plus then "+"
      else if op.isConstOf ``C11.UnOp.bitNot then "~"
      else if op.isConstOf ``C11.UnOp.logNot then "!"
      else "unop"
    let id := mkIdent (Name.mkSimple s)
    `(c11Frame| $id:ident □)
  else if k.isAppOfArity ``C11.EItem.memcpyJoin 1 then
    let n ← withNaryArg 0 delab
    `(c11Frame| memcpy(□, □, $n))
  else if k.isAppOfArity ``C11.EItem.memmoveJoin 1 then
    let n ← withNaryArg 0 delab
    `(c11Frame| memmove(□, □, $n))
  else if k.isAppOfArity ``C11.EItem.ite 2 then
    let t ← unpackTerm (← withNaryArg 0 delab)
    let e2 ← unpackTerm (← withNaryArg 1 delab)
    `(c11Frame| □ ? $t : $e2)
  else if k.isAppOfArity ``C11.EItem.seq 1 then
    let e2 ← unpackTerm (← withNaryArg 0 delab)
    `(c11Frame| □; $e2)
  else if k.isAppOfArity ``C11.EItem.proj 1 then
    let i ← withNaryArg 0 delab
    `(c11Frame| □.$i)
  else if k.isAppOfArity ``C11.EItem.callTuple 2 then
    let n ← withNaryArg 1 delab
    `(c11Frame| call($n))
  else if k.isAppOfArity ``C11.EItem.callArgs 4 then
    let fv ← unpackVal (← withNaryArg 0 delab)
    let n := match decodeList? k.getAppArgs[3]! with | some rs => rs.length | none => 0
    let nStx := Syntax.mkNumLit (toString n)
    `(c11Frame| call($fv, $nStx))
  else if k.isAppOfArity ``C11.EItem.callFn 2 then
    let n := match decodeList? k.getAppArgs[1]! with | some rs => rs.length | none => 0
    let nStx := Syntax.mkNumLit (toString n)
    `(c11Frame| callFn($nStx))
  else
    let t ← delab
    `(c11Frame| { $t })

def delabFrameHere : DelabM (TSyntax `c11Frame) := do
  let fr ← getExpr
  if fr.isAppOfArity ``C11.Frame.stmt 2 then
    withNaryArg 1 delabStmtContHere
  else if fr.isAppOfArity ``C11.Frame.expr 2 then
    withNaryArg 1 delabEItemHere
  else if fr.isAppOfArity ``C11.Frame.call 1 then
    let a ← unpackAct (← withNaryArg 0 delab)
    `(c11Frame| ret→$a)
  else
    let t ← delab
    `(c11Frame| { $t })

@[app_delab C11.ExecExpr.expr]
def delabExecExpr : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.expr _a _t _ks := e | failure
  let aStx ← unpackAct (← withNaryArg 0 delab)
  let tStx ← unpackTerm (← withNaryArg 1 delab)
  match ← withNaryArg 2 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[$aStx:c11Act ⊢ $tStx:c11Term])
  | some fs  => `(c11[$aStx:c11Act ⊢ $tStx:c11Term ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 2 delab
    `(c11[$aStx:c11Act ⊢ $tStx:c11Term ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.stmt]
def delabExecStmt : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.stmt _a _pc _ks := e | failure
  let aStx ← unpackAct (← withNaryArg 0 delab)
  let pcStx ← withNaryArg 1 delab
  match ← withNaryArg 2 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[$aStx:c11Act ⊢ @$pcStx:term])
  | some fs  => `(c11[$aStx:c11Act ⊢ @$pcStx:term ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 2 delab
    `(c11[$aStx:c11Act ⊢ @$pcStx:term ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.transfer]
def delabExecTransfer : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.transfer _a dst _ks := e | failure
  let aStx ← unpackAct (← withNaryArg 0 delab)
  let fs? ← withNaryArg 2 (mapListSubExpr delabFrameHere)
  if dst.isAppOfArity ``C11.Target.block 1 then
    let pcStx ← withNaryArg 1 <| withNaryArg 0 delab
    match fs? with
    | some #[] => `(c11[$aStx:c11Act ⊢ goto @$pcStx:term])
    | some fs  => `(c11[$aStx:c11Act ⊢ goto @$pcStx:term ▸ [$fs,*]])
    | none     =>
      let ksT ← withNaryArg 2 delab
      `(c11[$aStx:c11Act ⊢ goto @$pcStx:term ▸ [{ $ksT }]])
  else if dst.isAppOfArity ``C11.Target.ret 1 then
    let vStx ← unpackVal (← withNaryArg 1 <| withNaryArg 0 delab)
    match fs? with
    | some #[] => `(c11[$aStx:c11Act ⊢ return $vStx:c11Val])
    | some fs  => `(c11[$aStx:c11Act ⊢ return $vStx:c11Val ▸ [$fs,*]])
    | none     =>
      let ksT ← withNaryArg 2 delab
      `(c11[$aStx:c11Act ⊢ return $vStx:c11Val ▸ [{ $ksT }]])
  else
    failure

@[app_delab C11.ExecExpr.enterScope]
def delabExecEnterScope : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.enterScope _a _sid rem _cr _dst _ks _cd := e | failure
  let aStx ← unpackAct (← withNaryArg 0 delab)
  let sidStx ← withNaryArg 1 delab
  let nStx : Lean.Term := match decodeList? rem with
    | some rs => Syntax.mkNumLit (toString rs.length)
    | none => mkIdent (Name.mkSimple "?")
  match ← withNaryArg 5 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[$aStx:c11Act ⊢ enterScope @$sidStx:term ($nStx:term)])
  | some fs  => `(c11[$aStx:c11Act ⊢ enterScope @$sidStx:term ($nStx:term) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 5 delab
    `(c11[$aStx:c11Act ⊢ enterScope @$sidStx:term ($nStx:term) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.bindParams]
def delabExecBindParams : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.bindParams _fid _rem _cr _entry _ks _cp := e | failure
  let fidStx ← withNaryArg 0 delab
  let entryStx ← withNaryArg 3 delab
  match ← withNaryArg 4 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[bindParams($fidStx:term → @$entryStx:term)])
  | some fs  => `(c11[bindParams($fidStx:term → @$entryStx:term) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 4 delab
    `(c11[bindParams($fidStx:term → @$entryStx:term) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.resume]
def delabExecResume : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.resume _k _v _ks := e | failure
  let kStx ← withNaryArg 0 delabFrameHere
  let vStx ← unpackVal (← withNaryArg 1 delab)
  match ← withNaryArg 2 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[resume($kStx, $vStx)])
  | some fs  => `(c11[resume($kStx, $vStx) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 2 delab
    `(c11[resume($kStx, $vStx) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.unseq]
def delabExecUnseq : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.unseq _l _r _hl _hr _ks _pl _pr _st := e | failure
  let lStx ← unpackExec (← withNaryArg 0 delab)
  let rStx ← unpackExec (← withNaryArg 1 delab)
  match ← withNaryArg 4 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[($lStx ‖ $rStx)])
  | some fs  => `(c11[($lStx ‖ $rStx) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 4 delab
    `(c11[($lStx ‖ $rStx) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.unseqInit]
def delabExecUnseqInit : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.unseqInit _l _r _ks := e | failure
  let lStx ← unpackExec (← withNaryArg 0 delab)
  let rStx ← unpackExec (← withNaryArg 1 delab)
  match ← withNaryArg 2 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[($lStx ‖ $rStx)])
  | some fs  => `(c11[($lStx ‖ $rStx) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 2 delab
    `(c11[($lStx ‖ $rStx) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.monitor]
def delabExecMonitor : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.monitor δ _inner _ks := e | failure
  let δStx : Lean.Term ← if δ.isConstOf ``C11.Bound.readOnly then pure (mkIdent `ro) else withNaryArg 0 delab
  let innerStx ← unpackExec (← withNaryArg 1 delab)
  match ← withNaryArg 2 (mapListSubExpr delabFrameHere) with
  | some #[] => `(c11[mon($δStx, $innerStx)])
  | some fs  => `(c11[mon($δStx, $innerStx) ▸ [$fs,*]])
  | none     =>
    let ksT ← withNaryArg 2 delab
    `(c11[mon($δStx, $innerStx) ▸ [{ $ksT }]])

@[app_delab C11.ExecExpr.val]
def delabExecVal : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.val _v := e | failure
  let vStx ← unpackVal (← withNaryArg 0 delab)
  `(c11[val($vStx)])

@[app_delab C11.ExecExpr.fault]
def delabExecFault : Delab := do
  guardC11PP
  let e ← getExpr
  let_expr C11.ExecExpr.fault _r := e | failure
  let rStx ← withNaryArg 0 delab
  `(c11[fault($rStx)])

-- 6. Iris Ownership & WP Assertions

@[app_delab C11.IrisLogic.Var]
def delabIrisVar : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 5 then failure
  let slStx ← withNaryArg 3 delab
  let vStx ← unpackVal (← withNaryArg 4 delab)
  `(var($slStx) ↦ $vStx)

@[app_delab C11.IrisLogic.VarRaw]
def delabIrisVarRaw : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 4 then failure
  let slStx ← withNaryArg 3 delab
  `(var($slStx) ↦ ?)

@[app_delab C11.IrisLogic.SlotLife]
def delabIrisSlotLife : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 4 then failure
  let slStx ← withNaryArg 3 delab
  `(life($slStx))

@[app_delab C11.IrisLogic.Writable]
def delabIrisWritable : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 6 then failure
  let xStx ← withNaryArg 3 delab
  let tyStx ← unpackTy (← withNaryArg 4 delab)
  let lv := args[5]!
  if lv.isAppOfArity ``C11.LoadedVal.unspecified 1 then
    `($xStx ↦? $tyStx)
  else
    let vStx ← unpackVal (← withNaryArg 5 delab)
    `($xStx ↦w[$tyStx] $vStx)

@[app_delab C11.IrisLogic.WritablePointsTo]
def delabIrisWritablePT : Delab := do
  guardC11PP
  if ← getPPOption getPPC11Verbose then failure
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 9 then failure
  let pStx ← withNaryArg 5 delab
  let tyStx ← unpackTy (← withNaryArg 6 delab)
  let vStx ← unpackVal (← withNaryArg 8 delab)
  if decodeQpIsOne? args[7]! then
    `($pStx ↦w[$tyStx] $vStx)
  else
    let qStx ← withNaryArg 7 delab
    `($pStx ↦w[$tyStx, $qStx] $vStx)

@[app_delab C11.IrisLogic.PointsTo]
def delabIrisPT : Delab := do
  guardC11PP
  if ← getPPOption getPPC11Verbose then failure
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 9 then failure
  let pStx ← withNaryArg 5 delab
  let tyStx ← unpackTy (← withNaryArg 6 delab)
  let vStx ← unpackVal (← withNaryArg 8 delab)
  if decodeQpIsOne? args[7]! then
    `($pStx ↦[$tyStx] $vStx)
  else
    let qStx ← withNaryArg 7 delab
    `($pStx ↦[$tyStx, $qStx] $vStx)

@[app_delab C11.IrisLogic.Slice]
def delabIrisSlice : Delab := do
  guardC11PP
  if ← getPPOption getPPC11Verbose then failure
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 9 then failure
  let aidStx ← withNaryArg 3 delab
  let offStx ← withNaryArg 4 delab
  let bsStx ← withNaryArg 8 delab
  if decodeQpIsOne? args[5]! then
    `(slice(#$aidStx:term + $offStx:term ↦ $bsStx:term))
  else
    let qStx ← withNaryArg 5 delab
    `(slice(#$aidStx:term + $offStx:term @$qStx:term ↦ $bsStx:term))

@[app_delab C11.IrisLogic.FullBlock]
def delabIrisFullBlock : Delab := do
  guardC11PP
  if ← getPPOption getPPC11Verbose then failure
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 6 then failure
  let aidStx ← withNaryArg 3 delab
  `(fullBlock(#$aidStx))

@[app_delab C11.IrisLogic.malloced]
def delabIrisMalloced : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 5 then failure
  let pStx ← unpackVal (← withNaryArg 3 delab)
  let tyStx ← unpackTy (← withNaryArg 4 delab)
  `(malloced($pStx : $tyStx))

@[app_delab C11.IrisLogic.ROEval]
def delabIrisROEval : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 8 then failure
  let aStx ← unpackAct (← withNaryArg 4 delab)
  let tStx ← unpackTerm (← withNaryArg 5 delab)
  let vStx ← unpackVal (← withNaryArg 6 delab)
  let rStx ← withNaryArg 7 delab
  `(ROEval($aStx ⊢ $tStx ⇓ $vStx | $rStx))

@[app_delab C11.IrisLogic.WPΔ]
def delabIrisWPΔ : Delab := do
  guardC11PP
  let e ← getExpr
  let args := e.getAppArgs
  if args.size != 7 then failure
  let δ := args[3]!
  let δStx : Lean.Term ← if δ.isConstOf ``C11.Bound.readOnly then pure (mkIdent `ro) else withNaryArg 3 delab
  let execStx ← unpackExec (← withNaryArg 5 delab)
  let phiStx ← withNaryArg 6 delab
  `(WPΔ[$δStx] $execStx {{ $phiStx }})

end Rules

end C11.IrisLogic.Pretty
end
