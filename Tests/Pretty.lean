module

public import C11.Iris.Pretty
public import Iris.ProofMode
public meta import Lean

@[expose] public section

/-!
# Pretty-Printer Verification (`C11.Iris.Pretty`)

Renders representative C11 types, values, activations, terms, continuation frames,
`ExecExpr` states, and Iris ownership/WP assertions under `pp.c11 = true`,
`pp.c11 = false`, `pp.c11.verbose = true`, and `pp.explicit = true`.
-/

namespace Tests.Pretty

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType IntType tInt tUInt tLong qNone PtrVal ObjVal LoadedVal Val
  Activation LiveScope Target StmtCont EItem Frame ExecExpr Term BinOp Bound
  AllocId AllocMeta EffTypeState MemByte initialDeclaredPtr initialHeapPtr)
open C11.IrisLogic (C11GS Slot Var VarRaw SlotLife Place Writable WritablePointsTo
  PointsTo Slice FullBlock malloced ROEval WPΔ)

section Samples

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

def sTyInt : CType := .int { signedness := .signed, rank := .int, isPlainChar := false }
def sTyIntPtr : CType := .ptr {} (.int tInt)
def sTyNodePtr : CType := .ptr {} (.struct "Node")
def sTyConstCharPtr : CType := .ptr { isConst := true } (.int { signedness := .signed, rank := .char, isPlainChar := true })

def sVal42 : Val := .loaded (.specified (.int { signedness := .signed, rank := .int, isPlainChar := false } 42))
def sValNull : Val := .ofPtr .null

def sActLit : Activation := ⟨some 0, [⟨19, [(1, .stack 100), (2, .stack 101)]⟩, ⟨18, []⟩], [(0, .stack 99)]⟩

def sTermStore : Term :=
  .store (.int tInt) (.localAddr 2)
    (.binOp .add tInt (.load (.int tInt) (.localAddr 2)) (.val (.ofInt tInt 1)))

def sTermCall : Term :=
  .call (.val (.ofPtr (.funPtr "attach_last")))
    [.memberShift (.localAddr 16) "Scene" "root", .load sTyNodePtr (.localAddr 18)] none

def sExecExpr : ExecExpr :=
  .expr sActLit sTermStore [.stmt sActLit (.next 3), .call .empty]

def sExecExprInline : ExecExpr :=
  .expr ⟨some 0, [⟨19, [(1, .stack 100)]⟩], []⟩
    (.store (.int tInt) (.localAddr 2)
      (.binOp .add tInt (.load (.int tInt) (.localAddr 2)) (.val (.ofInt tInt 1))))
    [.stmt sActLit (.next 3), .call .empty]

def sExecResume : ExecExpr :=
  .resume (.expr sActLit (.load (.int tInt))) (.ofPtr .null) [.stmt sActLit (.branch 4 2)]

def sExecTransfer : ExecExpr :=
  .transfer sActLit (.block 5) [.stmt sActLit .ret]

def sPropVar (sl : Slot) : IProp GF :=
  Var sl (.specified (.int tInt 42))

def sPropVarRaw (sl : Slot) : IProp GF :=
  VarRaw sl

def sPropRO (a : Activation) (sl : Slot) : IProp GF :=
  ROEval ⊤ a (.load (.int tInt) (.localAddr 2)) (.ofInt tInt 42) (Var sl (.specified (.int tInt 42)))

def sPropWPΔ (a : Activation) (e : Term) (Φ : Val → IProp GF) : IProp GF :=
  WPΔ Bound.readOnly ⊤ (.expr a e []) Φ

def sPropPT (am : AllocMeta) (eff : EffTypeState) (p : PtrVal) : IProp GF :=
  PointsTo am eff p (.int tInt) 1 (.specified (.int tInt 7))

def sPropPTHalf (am : AllocMeta) (eff : EffTypeState) (p : PtrVal) : IProp GF :=
  PointsTo am eff p (.int tInt) (Qp.half 1) (.specified (.int tInt 7))

def sPropWPT (am : AllocMeta) (eff : EffTypeState) (p : PtrVal) : IProp GF :=
  WritablePointsTo am eff p (.int tInt) 1 (.specified (.int tInt 7))

def sPropWritable (x : Place) : IProp GF :=
  Writable x (.int tInt) (.specified (.int tInt 9))

def sPropSlice (aid : AllocId) (am : AllocMeta) (eff : EffTypeState) (bs : List MemByte) : IProp GF :=
  Slice aid 0 1 am eff bs

def sPropFullBlock (aid : AllocId) (am : AllocMeta) (eff : EffTypeState) : IProp GF :=
  FullBlock aid am eff

def sPropMalloced (aid : AllocId) : IProp GF :=
  malloced (initialHeapPtr aid (some (.struct "Node")) 56) (.struct "Node")

end Samples

end Tests.Pretty

public meta section

open Lean Meta Elab Command PrettyPrinter in
#eval show CommandElabM Unit from do
  let env ← getEnv
  let checkPP (label : String) (declName : Name) (optsMod : Options → Options)
      (mustContain : List String) (mustNotContain : List String) : CommandElabM Unit := do
    let some info := env.find? declName
      | throwError "Missing declaration {declName}"
    let some val := info.value?
      | throwError "No value for {declName}"
    let body := val.getAppArgs |> fun _ =>
      let rec stripLam : Expr → Expr
        | .lam _ _ b _ => stripLam b
        | e => e
      stripLam val
    let opts := optsMod (← getOptions)
    let fmt ← liftTermElabM <| withOptions (fun _ => opts) <|
      lambdaTelescope val fun _ b => do
        PrettyPrinter.ppExpr b
    let _ := body
    let rendered := fmt.pretty 100
    logInfo m!"[{label}] {rendered}"
    for s in mustContain do
      if !((rendered.splitOn s).length > 1) then
        throwError "[{label}] expected substring {repr s} in:\n{rendered}"
    for s in mustNotContain do
      if (rendered.splitOn s).length > 1 then
        throwError "[{label}] unexpected substring {repr s} in:\n{rendered}"

  let ppOn : Options → Options := fun o =>
    (o.setBool `pp.c11 true).setBool `pp.c11.verbose false |>.setBool `pp.explicit false
  let ppOff : Options → Options := fun o =>
    (o.setBool `pp.c11 false).setBool `pp.explicit false
  let ppVerbose : Options → Options := fun o =>
    (o.setBool `pp.c11 true).setBool `pp.c11.verbose true |>.setBool `pp.explicit false
  let ppExpl : Options → Options := fun o =>
    (o.setBool `pp.c11 true).setBool `pp.explicit true

  -- 1. Types
  checkPP "ty:int" ``Tests.Pretty.sTyInt ppOn ["int"] ["Signedness.signed", "CType.int"]
  checkPP "ty:int*" ``Tests.Pretty.sTyIntPtr ppOn ["int", "*"] ["CType.ptr"]
  checkPP "ty:Node*" ``Tests.Pretty.sTyNodePtr ppOn ["struct Node", "*"] ["CType.struct"]
  checkPP "ty:const char*" ``Tests.Pretty.sTyConstCharPtr ppOn ["char", "const*"] ["isConst"]

  -- 2. Values
  checkPP "val:42" ``Tests.Pretty.sVal42 ppOn ["42", "ᵢ"] ["LoadedVal.specified", "ObjVal.int"]
  checkPP "val:NULL" ``Tests.Pretty.sValNull ppOn ["NULL"] ["PtrVal.null", "Val.ofPtr"]

  -- 3. Activation
  checkPP "act:compact" ``Tests.Pretty.sActLit ppOn ["f#0", "19", "18"] ["LiveScope", "100"]
  checkPP "act:verbose" ``Tests.Pretty.sActLit ppVerbose ["f#0", "100", "99"] []

  -- 4. Terms
  checkPP "term:store" ``Tests.Pretty.sTermStore ppOn ["&%2", ":=", "+", "1ᵢ"] ["Term.store", "Term.binOp", "Term.load"]
  checkPP "term:call" ``Tests.Pretty.sTermCall ppOn ["attach_last(", "→root"] ["Term.call", "Term.memberShift"]

  -- 5. ExecExpr & Frames
  checkPP "exec:expr" ``Tests.Pretty.sExecExpr ppOn ["c11[", "⊢", "▸", "→ @3", "ret→∅"] ["ExecExpr.expr", "StmtCont.next", "Activation.empty"]
  checkPP "exec:inline" ``Tests.Pretty.sExecExprInline ppOn ["c11[f#0[19]", "*(int)&%2 := *(int)&%2 + 1ᵢ", "→ @3", "ret→∅"] ["ExecExpr.expr", "StmtCont.next", "Activation.empty", "LiveScope"]
  checkPP "exec:resume" ``Tests.Pretty.sExecResume ppOn ["resume(", "*(int)□", "NULL", "if ? @4 : @2"] ["ExecExpr.resume", "EItem.load", "StmtCont.branch"]
  checkPP "exec:transfer" ``Tests.Pretty.sExecTransfer ppOn ["goto @5", "return"] ["ExecExpr.transfer", "Target.block", "StmtCont.ret"]

  -- 6. Iris Ownership & WP
  checkPP "iris:Var" ``Tests.Pretty.sPropVar ppOn ["var(sl) ↦", "42ᵢ"] ["LoadedVal.specified"]
  checkPP "iris:VarRaw" ``Tests.Pretty.sPropVarRaw ppOn ["var(sl) ↦ ?"] []
  checkPP "iris:ROEval" ``Tests.Pretty.sPropRO ppOn ["ROEval(", "⇓", "var(sl) ↦ 42ᵢ"] ["ExecExpr.expr", "Bound.readOnly"]
  checkPP "iris:WPΔ" ``Tests.Pretty.sPropWPΔ ppOn ["WPΔ[ro]", "a ⊢ e", "{{ Φ }}"] ["Bound.readOnly", "ExecExpr.expr"]
  checkPP "iris:PT" ``Tests.Pretty.sPropPT ppOn ["↦[int]", "7ᵢ"] ["PointsTo", "LoadedVal.specified"]
  checkPP "iris:PT-half" ``Tests.Pretty.sPropPTHalf ppOn ["↦[int,", "7ᵢ"] ["PointsTo"]
  checkPP "iris:WPT" ``Tests.Pretty.sPropWPT ppOn ["↦w[int]", "7ᵢ"] ["WritablePointsTo"]
  checkPP "iris:Writable" ``Tests.Pretty.sPropWritable ppOn ["↦w[int]", "9ᵢ"] ["Writable"]
  checkPP "iris:Slice" ``Tests.Pretty.sPropSlice ppOn ["slice(#"] []
  checkPP "iris:FullBlock" ``Tests.Pretty.sPropFullBlock ppOn ["fullBlock(#"] []
  checkPP "iris:malloced" ``Tests.Pretty.sPropMalloced ppOn ["malloced(", "heap#", "struct Node"] ["initialHeapPtr"]

  -- 7. Fallback switches
  checkPP "off:exec" ``Tests.Pretty.sExecExpr ppOff ["ExecExpr.expr", "StmtCont.next"] ["c11["]
  checkPP "off:ty" ``Tests.Pretty.sTyInt ppOff ["CType.int"] []
  checkPP "explicit:exec" ``Tests.Pretty.sExecExpr ppExpl ["ExecExpr.expr"] ["c11["]
  checkPP "verbose:PT" ``Tests.Pretty.sPropPT ppVerbose ["PointsTo"] []

end
