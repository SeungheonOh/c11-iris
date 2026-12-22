module

public import C11.Frontend.Lower
public import C11.Iris.Adequacy
public import C11.Iris.Rules
public meta import Lean
public meta import C11.Frontend.Lower

@[expose] public section

/-!
# C11 Frontend Macros, Clang Loader & Proof Helpers

Provides compile-time commands backed by the real Clang ISO C11 frontend so
users do not have to hand-write `RawTU`, `FunDef`, `Block`, or `Program`
boilerplate in Lean:

- `#c11_load_json <name> "<path>"` (and `#c11_load_json! <name> "<path>"` to
  print the lowered CFG) loads any schema-2 `.raw.json` file at elaboration
  time, runs `C11.Frontend.lower`, emits `<name>_tu`, `<name>`, per-function
  `<name>_fn_<f>` / `<name>_lookup_<f>`, kernel-checked `<name>_lower` (`rfl`),
  and `<name>_wf : ProgramWF <name>`.
- `#c11_load_c <name> "<path.c>"` (and `#c11_load_c!`) invokes real `clang`
  (`-std=c11 -target x86_64-linux-gnu -fsyntax-only -Xclang -ast-dump=json`)
  and `tools/clang_ast_to_raw.py` at elaboration time and emits the same
  kernel-checked definitions and proofs.
- `#c11_c <name> r#" ... "#` (and `#c11_c!`) compiles inline real ISO C11 code
  through the exact same `clang` + `tools/clang_ast_to_raw.py` pipeline.
- Iris proof helpers (`callFn0`, `wp_enter_fn0`, `wp_ret_const_val`,
  `adequate_of_main_wp`) compress entry/return/adequacy boilerplate into
  single-line steps.
-/

namespace C11.Frontend.Macros

open Iris Iris.BI
open Iris.ProgramLogic
open C11 (CType IntType Qualifiers tInt tLong Program FunDef Block ScopeDef ScopeId
  ExecExpr Activation Frame Val Config State initState finish)
open C11.IrisLogic (C11S C11GS c11_adequacy_C11S globalsOwn
  wp_call_direct wp_step_det_pure wp_transfer_block wp_enterScope_nil wp_transfer_pop_empty
  wp_stmt_ret_some wp_term_val wp_resume_stmt_ret wp_transfer_ret_done wp_resume_call wp_val)
open C11.Frontend (RawTU lower lower_ok_wf ProgramWF)

-- =========================================================================
-- Section 1: Iris Proof Helpers for Compiled Programs
-- =========================================================================

/-- Canonical entry expression calling a zero-argument C function by name. -/
def callFn0 (name : String) : ExecExpr :=
  .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr name)) []

/-- Pack evaluated argument values into the right-nested tuple format expected by `flattenTupleN`. -/
def packArgsTuple : List Val → Val
  | [] => .unit
  | [v] => v
  | v :: rest => .tuple [v, packArgsTuple rest]

/-- Canonical entry expression calling any C function by name with evaluated argument values. -/
def callFn (name : String) (args : List Val) : ExecExpr :=
  match args with
  | [] => .resume (.expr Activation.empty (.callFn none [])) (.ofPtr (.funPtr name)) []
  | _ => .resume (.expr Activation.empty (.callTuple none args.length))
           (.tuple [.ofPtr (.funPtr name), packArgsTuple args]) []

/-- Enter a zero-argument C function in one step (combines `wp_call_direct` and
    empty `bindParams`). -/
theorem wp_enter_fn0 {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
    (name : String) (fid : FunId) (fdef : FunDef)
    (hlk : C11.lookupFunByName G.prog name = some (fid, fdef))
    (hnp : fdef.params = []) :
    ▷ ▷ WP (ExecExpr.transfer ⟨some fid, [], []⟩ (.block fdef.entry) [Frame.call Activation.empty])
          @ s; E {{ Φ }} ⊢
      WP (callFn0 name) @ s; E {{ Φ }} := by
  iintro Hcont
  unfold callFn0
  iapply wp_call_direct Activation.empty name fid fdef none [] hlk rfl hnp
  iintro !>
  iapply (wp_step_det_pure
    (e := ExecExpr.bindParams fid [] [] fdef.entry [Frame.call Activation.empty] fdef.constParams)
    (e' := ExecExpr.transfer ⟨some fid, [], []⟩ (.block fdef.entry) [Frame.call Activation.empty])
    rfl (fun _ _ _ => rfl))
  iexact Hcont

/-- Return a constant value `v` directly from a scope-free entry block of a
    zero-argument top-level function call. -/
theorem wp_ret_const_val {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
    (fid : FunId) (fdef : FunDef) (v : Val)
    (hfn : C11.lookupFunById G.prog fid = some fdef)
    (hblk : fdef.blocks[fdef.entry]? = some { scopes := [], instr := .ret (some (.val v)) }) :
    ▷ ▷ ▷ ▷ ▷ ▷ Φ v ⊢
      WP (ExecExpr.transfer ⟨some fid, [], []⟩ (.block fdef.entry) [Frame.call Activation.empty])
        @ s; E {{ Φ }} := by
  iintro Hφ
  iapply wp_transfer_block ⟨some fid, [], []⟩ fdef.entry [Frame.call Activation.empty] fdef
    { scopes := [], instr := .ret (some (.val v)) } hfn hblk rfl
  iintro !>
  iapply wp_stmt_ret_some ⟨some fid, [], []⟩ fdef.entry (.val v) [Frame.call Activation.empty] fdef
    { scopes := [], instr := .ret (some (.val v)) } hfn hblk rfl
  iintro !>
  iapply wp_term_val
  iintro !>
  dsimp only [finish]
  iapply wp_resume_stmt_ret
  iintro !>
  iapply wp_transfer_ret_done ⟨some fid, [], []⟩ v [Frame.call Activation.empty] rfl rfl
  iintro !>
  dsimp only [finish]
  iapply wp_resume_call
  iintro !>
  dsimp only [finish]
  iapply wp_val
  iexact Hφ

/-- Return a constant value `v` directly from an entry block whose single
    enclosing scope `sid` is empty (the standard shape emitted by Clang
    `CompoundStmt` bodies with no local variables). -/
theorem wp_ret_const_val_scope {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
    {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
    (fid : FunId) (fdef : FunDef) (sid : ScopeId) (v : Val)
    (hfn : C11.lookupFunById G.prog fid = some fdef)
    (hblk : fdef.blocks[fdef.entry]? = some { scopes := [sid], instr := .ret (some (.val v)) })
    (hsdef : C11.lookupScopeDef fdef sid = some { id := sid, decls := [], constDecls := [] }) :
    ▷ ▷ ▷ ▷ ▷ ▷ ▷ ▷ ▷ Φ v ⊢
      WP (ExecExpr.transfer ⟨some fid, [], []⟩ (.block fdef.entry) [Frame.call Activation.empty])
        @ s; E {{ Φ }} := by
  iintro Hφ
  iapply (wp_step_det_pure
    (e := ExecExpr.transfer ⟨some fid, [], []⟩ (.block fdef.entry) [Frame.call Activation.empty])
    (e' := ExecExpr.enterScope ⟨some fid, [], []⟩ sid [] [] (.block fdef.entry) [Frame.call Activation.empty])
    rfl (fun σ hp _ => by
      simp [C11.stepList, C11.stepsTagged, hp, hfn, hblk, hsdef, C11.Activation.scopePath,
        C11.commonPrefixLen]))
  iintro !>
  iapply wp_enterScope_nil
  iintro !>
  iapply wp_transfer_block ⟨some fid, [⟨sid, []⟩], []⟩ fdef.entry [Frame.call Activation.empty] fdef
    { scopes := [sid], instr := .ret (some (.val v)) } hfn hblk rfl
  iintro !>
  iapply wp_stmt_ret_some ⟨some fid, [⟨sid, []⟩], []⟩ fdef.entry (.val v) [Frame.call Activation.empty] fdef
    { scopes := [sid], instr := .ret (some (.val v)) } hfn hblk rfl
  iintro !>
  iapply wp_term_val
  iintro !>
  dsimp only [finish]
  iapply wp_resume_stmt_ret
  iintro !>
  iapply wp_transfer_pop_empty ⟨some fid, [⟨sid, []⟩], []⟩ sid [] (.ret v) [Frame.call Activation.empty]
    fdef [] hfn rfl rfl (by simp [C11.Activation.scopePath, C11.commonPrefixLen])
  iintro !>
  iapply wp_transfer_ret_done ⟨some fid, [], []⟩ v [Frame.call Activation.empty] rfl rfl
  iintro !>
  dsimp only [finish]
  iapply wp_resume_call
  iintro !>
  dsimp only [finish]
  iapply wp_val
  iexact Hφ

/-- Derive closed operational adequacy for `main()` directly from a weakest
    precondition theorem over `C11GS`. -/
theorem adequate_of_main_wp {prog : Program} {φ : Val → Prop}
    (hwp : ∀ {hlc : HasLC} [G : C11GS hlc C11S],
      G.prog = prog →
      (emp : IProp C11S) ⊢
        WP (callFn0 "main") @ Stuckness.NotStuck; ⊤ {{ v, ⌜φ v⌝ }}) :
    ∀ (cfg : Config) (σ0 : State),
      initState prog cfg = .ok σ0 →
      adequate Stuckness.NotStuck (callFn0 "main") σ0 (fun v _ => φ v) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S prog cfg σ0 hinit
  intro G hp _hcfg
  exact (Affine.affine (P := globalsOwn (GF := C11S) prog)).trans (hwp (G := G) hp)

end C11.Frontend.Macros

-- =========================================================================
-- Section 2: Meta Quoters, CFG Formatter & Emitter
-- =========================================================================

public meta section

namespace C11.Frontend.Macros.Meta

open Lean Elab Command
open C11 (Signedness IntRank IntType Qualifiers CType CParams FieldDef TagDef
  AllocId PathStep SubobjDomain PtrVal MemByte ObjVal LoadedVal Val BinOp UnOp
  ScopeDef Instr Block FunDef GlobalDef Program TagEnv)
open C11.Frontend (Span RawField RawTagDef RawGlobal RawExpr RawStmt RawParam RawFun RawTU)

-- Helper combinators for quoting basic containers into Lean terms.
def qBool (b : Bool) : MacroM Lean.Term :=
  if b then `(true) else `(false)

def qNat (n : Nat) : MacroM Lean.Term :=
  pure (Syntax.mkNatLit n)

def qInt (i : Int) : MacroM Lean.Term := do
  match i with
  | .ofNat n => pure (Syntax.mkNatLit n)
  | .negSucc n =>
    let k := Syntax.mkNatLit (n + 1)
    `(-(($k : Int)))

def qUInt8 (u : UInt8) : MacroM Lean.Term := do
  let k := Syntax.mkNatLit u.toNat
  `(($k : UInt8))

def qStr (s : String) : MacroM Lean.Term :=
  pure (Syntax.mkStrLit s)

def qOption (f : α → MacroM Lean.Term) : Option α → MacroM Lean.Term
  | none => `(Option.none)
  | some a => do
    let t ← f a
    `(Option.some $t)

def qList (f : α → MacroM Lean.Term) (xs : List α) : MacroM Lean.Term := do
  let ts ← xs.toArray.mapM f
  `([$ts,*])

def qPair (f : α → MacroM Lean.Term) (g : β → MacroM Lean.Term) (p : α × β) : MacroM Lean.Term := do
  let a ← f p.1
  let b ← g p.2
  `(($a, $b))

def qSignedness : Signedness → MacroM Lean.Term
  | .signed => `(C11.Signedness.signed)
  | .unsigned => `(C11.Signedness.unsigned)

def qIntRank : IntRank → MacroM Lean.Term
  | .bool => `(C11.IntRank.bool)
  | .char => `(C11.IntRank.char)
  | .short => `(C11.IntRank.short)
  | .int => `(C11.IntRank.int)
  | .long => `(C11.IntRank.long)
  | .longLong => `(C11.IntRank.longLong)

def qIntType (ti : IntType) : MacroM Lean.Term := do
  let s ← qSignedness ti.signedness
  let r ← qIntRank ti.rank
  let pc ← qBool ti.isPlainChar
  `({ signedness := $s, rank := $r, isPlainChar := $pc : C11.IntType })

def qQualifiers (q : Qualifiers) : MacroM Lean.Term := do
  let c ← qBool q.isConst
  let v ← qBool q.isVolatile
  let r ← qBool q.isRestrict
  `({ isConst := $c, isVolatile := $v, isRestrict := $r : C11.Qualifiers })

mutual
  partial def qCType : CType → MacroM Lean.Term
    | .void => `(C11.CType.void)
    | .int ti => do `(C11.CType.int $(← qIntType ti))
    | .array elem len => do `(C11.CType.array $(← qCType elem) $(← qOption qNat len))
    | .ptr q pt => do `(C11.CType.ptr $(← qQualifiers q) $(← qCType pt))
    | .fn ret ps vari => do `(C11.CType.fn $(← qCType ret) $(← qCParams ps) $(← qBool vari))
    | .struct tag => do `(C11.CType.struct $(← qStr tag))
    | .union tag => do `(C11.CType.union $(← qStr tag))
    | .byte => `(C11.CType.byte)

  partial def qCParams : CParams → MacroM Lean.Term
    | .nil => `(C11.CParams.nil)
    | .cons ty rest => do `(C11.CParams.cons $(← qCType ty) $(← qCParams rest))
end

def qFieldDef (fd : FieldDef) : MacroM Lean.Term := do
  let nm ← qStr fd.name
  let ty ← qCType fd.ty
  let off ← qNat fd.offset
  let ic ← qBool fd.isConst
  `({ name := $nm, ty := $ty, offset := $off, isConst := $ic : C11.FieldDef })

def qTagDef : TagDef → MacroM Lean.Term
  | .structDef flds fam sz al => do
    let qFam ← qOption (fun (n, t, o) => do
      `(($(← qStr n), $(← qCType t), $(← qNat o)))) fam
    `(C11.TagDef.structDef $(← qList qFieldDef flds) $qFam $(← qNat sz) $(← qNat al))
  | .unionDef flds sz al => do
    `(C11.TagDef.unionDef $(← qList (qPair qStr qCType) flds) $(← qNat sz) $(← qNat al))

def qAllocId : AllocId → MacroM Lean.Term
  | .global n => do `(C11.AllocId.global $(← qStr n))
  | .stack n => do `(C11.AllocId.stack $(← qNat n))
  | .heap n => do `(C11.AllocId.heap $(← qNat n))

def qPathStep : PathStep → MacroM Lean.Term
  | .field n => do `(C11.PathStep.field $(← qNat n))
  | .index n => do `(C11.PathStep.index $(← qNat n))

def qSubobjDomain : SubobjDomain → MacroM Lean.Term
  | .single r p => do `(C11.SubobjDomain.single $(← qCType r) $(← qList qPathStep p))
  | .array r p => do `(C11.SubobjDomain.array $(← qCType r) $(← qList qPathStep p))
  | .fam r p e c => do `(C11.SubobjDomain.fam $(← qCType r) $(← qList qPathStep p) $(← qCType e) $(← qNat c))
  | .repr r p => do `(C11.SubobjDomain.repr $(← qCType r) $(← qList qPathStep p))
  | .raw sz => do `(C11.SubobjDomain.raw $(← qNat sz))

def qPtrVal : PtrVal → MacroM Lean.Term
  | .null => `(C11.PtrVal.null)
  | .obj aid dom idx => do `(C11.PtrVal.obj $(← qAllocId aid) $(← qSubobjDomain dom) $(← qNat idx))
  | .funPtr n => do `(C11.PtrVal.funPtr $(← qStr n))
  | .wild addr => do `(C11.PtrVal.wild $(← qNat addr))

def qMemByte : MemByte → MacroM Lean.Term
  | .byte b => do `(C11.MemByte.byte $(← qUInt8 b))
  | .ptrFrag p i => do `(C11.MemByte.ptrFrag $(← qPtrVal p) $(← qNat i))
  | .unspec => `(C11.MemByte.unspec)

mutual
  partial def qObjVal : ObjVal → MacroM Lean.Term
    | .int ti n => do `(C11.ObjVal.int $(← qIntType ti) $(← qInt n))
    | .ptr p => do `(C11.ObjVal.ptr $(← qPtrVal p))
    | .array es => do `(C11.ObjVal.array $(← qList qLoadedVal es))
    | .struct fs => do `(C11.ObjVal.struct $(← qList qLoadedVal fs))
    | .union m v => do `(C11.ObjVal.union $(← qStr m) $(← qLoadedVal v))

  partial def qLoadedVal : LoadedVal → MacroM Lean.Term
    | .specified v => do `(C11.LoadedVal.specified $(← qObjVal v))
    | .unspecified t => do `(C11.LoadedVal.unspecified $(← qCType t))
end

partial def qVal : Val → MacroM Lean.Term
  | .unit => `(C11.Val.unit)
  | .loaded lv => do `(C11.Val.loaded $(← qLoadedVal lv))
  | .tuple vs => do `(C11.Val.tuple $(← qList qVal vs))

def qUnOp : UnOp → MacroM Lean.Term
  | .neg => `(C11.UnOp.neg)
  | .plus => `(C11.UnOp.plus)
  | .bitNot => `(C11.UnOp.bitNot)
  | .logNot => `(C11.UnOp.logNot)

def qBinOp : BinOp → MacroM Lean.Term
  | .add => `(C11.BinOp.add)
  | .sub => `(C11.BinOp.sub)
  | .mul => `(C11.BinOp.mul)
  | .div => `(C11.BinOp.div)
  | .rem => `(C11.BinOp.rem)
  | .shl => `(C11.BinOp.shl)
  | .shr => `(C11.BinOp.shr)
  | .bitAnd => `(C11.BinOp.bitAnd)
  | .bitOr => `(C11.BinOp.bitOr)
  | .bitXor => `(C11.BinOp.bitXor)
  | .eq => `(C11.BinOp.eq)
  | .ne => `(C11.BinOp.ne)
  | .lt => `(C11.BinOp.lt)
  | .le => `(C11.BinOp.le)
  | .gt => `(C11.BinOp.gt)
  | .ge => `(C11.BinOp.ge)

def qSpan (s : Span) : MacroM Lean.Term := do
  `({ file := $(← qStr s.file), line := $(← qNat s.line), col := $(← qNat s.col) : C11.Frontend.Span })

def qRawField (f : RawField) : MacroM Lean.Term := do
  `({ name := $(← qStr f.name), ty := $(← qCType f.ty), isConst := $(← qBool f.isConst) : C11.Frontend.RawField })

def qRawTagDef (t : RawTagDef) : MacroM Lean.Term := do
  `({ id := $(← qNat t.id), name := $(← qStr t.name), isUnion := $(← qBool t.isUnion), fields := $(← qList qRawField t.fields) : C11.Frontend.RawTagDef })

def qRawGlobal (g : RawGlobal) : MacroM Lean.Term := do
  `({ id := $(← qNat g.id), name := $(← qStr g.name), ty := $(← qCType g.ty), readOnly := $(← qBool g.readOnly), initBytes := $(← qList qUInt8 g.initBytes) : C11.Frontend.RawGlobal })

partial def qRawExpr : RawExpr → MacroM Lean.Term
  | .intLit ti n => do `(C11.Frontend.RawExpr.intLit $(← qIntType ti) $(← qInt n))
  | .nullLit pt => do `(C11.Frontend.RawExpr.nullLit $(← qCType pt))
  | .varAddr d => do `(C11.Frontend.RawExpr.varAddr $(← qNat d))
  | .globalAddr n ty => do `(C11.Frontend.RawExpr.globalAddr $(← qStr n) $(← qCType ty))
  | .funRef n => do `(C11.Frontend.RawExpr.funRef $(← qStr n))
  | .castInt dst e => do `(C11.Frontend.RawExpr.castInt $(← qIntType dst) $(← qRawExpr e))
  | .castPtr pt e => do `(C11.Frontend.RawExpr.castPtr $(← qCType pt) $(← qRawExpr e))
  | .unOp op ti e => do `(C11.Frontend.RawExpr.unOp $(← qUnOp op) $(← qIntType ti) $(← qRawExpr e))
  | .binOp op ti e1 e2 => do `(C11.Frontend.RawExpr.binOp $(← qBinOp op) $(← qIntType ti) $(← qRawExpr e1) $(← qRawExpr e2))
  | .ptrDiff e1 e2 => do `(C11.Frontend.RawExpr.ptrDiff $(← qRawExpr e1) $(← qRawExpr e2))
  | .ptrCmp op e1 e2 => do `(C11.Frontend.RawExpr.ptrCmp $(← qBinOp op) $(← qRawExpr e1) $(← qRawExpr e2))
  | .arrayDecay e => do `(C11.Frontend.RawExpr.arrayDecay $(← qRawExpr e))
  | .arrayShift b i => do `(C11.Frontend.RawExpr.arrayShift $(← qRawExpr b) $(← qRawExpr i))
  | .memberShift b tg f => do `(C11.Frontend.RawExpr.memberShift $(← qRawExpr b) $(← qStr tg) $(← qStr f))
  | .load ty a => do `(C11.Frontend.RawExpr.load $(← qCType ty) $(← qRawExpr a))
  | .store ty a v => do `(C11.Frontend.RawExpr.store $(← qCType ty) $(← qRawExpr a) $(← qRawExpr v))
  | .malloc pl sz al => do `(C11.Frontend.RawExpr.malloc $(← qOption qCType pl) $(← qNat sz) $(← qNat al))
  | .free p => do `(C11.Frontend.RawExpr.free $(← qRawExpr p))
  | .memcpy d s n => do `(C11.Frontend.RawExpr.memcpy $(← qRawExpr d) $(← qRawExpr s) $(← qNat n))
  | .memmove d s n => do `(C11.Frontend.RawExpr.memmove $(← qRawExpr d) $(← qRawExpr s) $(← qNat n))
  | .ite c t f => do `(C11.Frontend.RawExpr.ite $(← qRawExpr c) $(← qRawExpr t) $(← qRawExpr f))
  | .seq e1 e2 => do `(C11.Frontend.RawExpr.seq $(← qRawExpr e1) $(← qRawExpr e2))
  | .unseq e1 e2 => do `(C11.Frontend.RawExpr.unseq $(← qRawExpr e1) $(← qRawExpr e2))
  | .call fn args sig => do
    let qSig ← qOption (qPair qCType (qList qCType)) sig
    `(C11.Frontend.RawExpr.call $(← qRawExpr fn) $(← qList qRawExpr args) $qSig)
  | .constStruct fields => do `(C11.Frontend.RawExpr.constStruct $(← qList qRawExpr fields))
  | .constArray elems => do `(C11.Frontend.RawExpr.constArray $(← qList qRawExpr elems))
  | .span s e => do `(C11.Frontend.RawExpr.span $(← qSpan s) $(← qRawExpr e))

partial def qRawStmt : RawStmt → MacroM Lean.Term
  | .skip => `(C11.Frontend.RawStmt.skip)
  | .block sid ss => do `(C11.Frontend.RawStmt.block $(← qNat sid) $(← qList qRawStmt ss))
  | .decl d n ty init ic => do
    `(C11.Frontend.RawStmt.decl $(← qNat d) $(← qStr n) $(← qCType ty) $(← qOption qRawExpr init) $(← qBool ic))
  | .expr e => do `(C11.Frontend.RawStmt.expr $(← qRawExpr e))
  | .ifStmt c t e => do `(C11.Frontend.RawStmt.ifStmt $(← qRawExpr c) $(← qRawStmt t) $(← qOption qRawStmt e))
  | .whileStmt c b => do `(C11.Frontend.RawStmt.whileStmt $(← qRawExpr c) $(← qRawStmt b))
  | .forStmt i c s b => do
    `(C11.Frontend.RawStmt.forStmt $(← qOption qRawStmt i) $(← qOption qRawExpr c) $(← qOption qRawExpr s) $(← qRawStmt b))
  | .returnStmt v => do `(C11.Frontend.RawStmt.returnStmt $(← qOption qRawExpr v))
  | .breakStmt => `(C11.Frontend.RawStmt.breakStmt)
  | .continueStmt => `(C11.Frontend.RawStmt.continueStmt)
  | .labelStmt l b => do `(C11.Frontend.RawStmt.labelStmt $(← qStr l) $(← qRawStmt b))
  | .gotoStmt l => do `(C11.Frontend.RawStmt.gotoStmt $(← qStr l))
  | .span s b => do `(C11.Frontend.RawStmt.span $(← qSpan s) $(← qRawStmt b))

def qRawParam (p : RawParam) : MacroM Lean.Term := do
  `({ declId := $(← qNat p.declId), name := $(← qStr p.name), ty := $(← qCType p.ty), isConst := $(← qBool p.isConst) : C11.Frontend.RawParam })

def qRawFun (f : RawFun) : MacroM Lean.Term := do
  `({ id := $(← qNat f.id), name := $(← qStr f.name), retTy := $(← qCType f.retTy), params := $(← qList qRawParam f.params), body? := $(← qOption qRawStmt f.body?) : C11.Frontend.RawFun })

def qRawTU (tu : RawTU) : MacroM Lean.Term := do
  `({ schema := $(← qNat tu.schema), target := $(← qStr tu.target), tags := $(← qList qRawTagDef tu.tags), globals := $(← qList qRawGlobal tu.globals), funs := $(← qList qRawFun tu.funs) : C11.Frontend.RawTU })

def qScopeDef (s : ScopeDef) : MacroM Lean.Term := do
  `({ id := $(← qNat s.id), decls := $(← qList (qPair qNat qCType) s.decls), constDecls := $(← qList qNat s.constDecls) : C11.ScopeDef })

partial def qTerm : C11.Term → MacroM Lean.Term
  | .val v => do `(C11.Term.val $(← qVal v))
  | .localAddr d => do `(C11.Term.localAddr $(← qNat d))
  | .globalAddr n ty => do `(C11.Term.globalAddr $(← qStr n) $(← qCType ty))
  | .unOp op ti e => do `(C11.Term.unOp $(← qUnOp op) $(← qIntType ti) $(← qTerm e))
  | .binOp op ti e1 e2 => do `(C11.Term.binOp $(← qBinOp op) $(← qIntType ti) $(← qTerm e1) $(← qTerm e2))
  | .convInt dst e => do `(C11.Term.convInt $(← qIntType dst) $(← qTerm e))
  | .convPtr pt e => do `(C11.Term.convPtr $(← qCType pt) $(← qTerm e))
  | .memberShift e tg f => do `(C11.Term.memberShift $(← qTerm e) $(← qStr tg) $(← qStr f))
  | .arrayDecay e => do `(C11.Term.arrayDecay $(← qTerm e))
  | .arrayShift e1 e2 => do `(C11.Term.arrayShift $(← qTerm e1) $(← qTerm e2))
  | .ptrDiff e1 e2 => do `(C11.Term.ptrDiff $(← qTerm e1) $(← qTerm e2))
  | .ptrCmp op e1 e2 => do `(C11.Term.ptrCmp $(← qBinOp op) $(← qTerm e1) $(← qTerm e2))
  | .load ty e => do `(C11.Term.load $(← qCType ty) $(← qTerm e))
  | .store ty ep ev => do `(C11.Term.store $(← qCType ty) $(← qTerm ep) $(← qTerm ev))
  | .malloc pl sz al => do `(C11.Term.malloc $(← qOption qCType pl) $(← qNat sz) $(← qNat al))
  | .free e => do `(C11.Term.free $(← qTerm e))
  | .memcpy d s n => do `(C11.Term.memcpy $(← qTerm d) $(← qTerm s) $(← qNat n))
  | .memmove d s n => do `(C11.Term.memmove $(← qTerm d) $(← qTerm s) $(← qNat n))
  | .ite c t f => do `(C11.Term.ite $(← qTerm c) $(← qTerm t) $(← qTerm f))
  | .seq e1 e2 => do `(C11.Term.seq $(← qTerm e1) $(← qTerm e2))
  | .call fn args sig => do
    let qSig ← qOption (qPair qCType (qList qCType)) sig
    `(C11.Term.call $(← qTerm fn) $(← qList qTerm args) $qSig)
  | .unseq e1 e2 => do `(C11.Term.unseq $(← qTerm e1) $(← qTerm e2))
  | .proj i e => do `(C11.Term.proj $(← qNat i) $(← qTerm e))

def qInstr : Instr → MacroM Lean.Term
  | .eval e next => do `(C11.Instr.eval $(← qTerm e) $(← qNat next))
  | .init d e next => do `(C11.Instr.init $(← qNat d) $(← qTerm e) $(← qNat next))
  | .branch c y n => do `(C11.Instr.branch $(← qTerm c) $(← qNat y) $(← qNat n))
  | .jump dst => do `(C11.Instr.jump $(← qNat dst))
  | .ret e => do `(C11.Instr.ret $(← qOption qTerm e))

def qBlock (b : Block) : MacroM Lean.Term := do
  `({ scopes := $(← qList qNat b.scopes), instr := $(← qInstr b.instr) : C11.Block })

def qFunDef (f : FunDef) : MacroM Lean.Term := do
  `({ name := $(← qStr f.name), retTy := $(← qCType f.retTy), params := $(← qList (qPair qNat qCType) f.params), entry := $(← qNat f.entry), blocks := $(← qList qBlock f.blocks), scopes := $(← qList qScopeDef f.scopes), constParams := $(← qList qNat f.constParams) : C11.FunDef })

def qGlobalDef (g : GlobalDef) : MacroM Lean.Term := do
  `({ name := $(← qStr g.name), ty := $(← qCType g.ty), initBytes := $(← qList qMemByte g.initBytes), readOnly := $(← qBool g.readOnly) : C11.GlobalDef })

def qProgram (p : Program) : MacroM Lean.Term := do
  `({ tagEnv := $(← qList (qPair qStr qTagDef) p.tagEnv), globals := $(← qList qGlobalDef p.globals), funs := $(← qList qFunDef p.funs) : C11.Program })

-- Pretty-print a lowered CFG for quick InfoView inspection.
def formatProgramCFG (prog : Program) : String :=
  let header := s!"Lowered Program: {prog.tagEnv.length} tags, {prog.globals.length} globals, {prog.funs.length} functions"
  let tags := prog.tagEnv.map (fun (n, td) => s!"  tag {n}: {reprStr td}")
  let globs := prog.globals.map (fun g => s!"  global {g.name} : {reprStr g.ty} (ro={g.readOnly})")
  let funs := prog.funs.mapIdx (fun idx f =>
    let scs := f.scopes.map (fun s => s!"    scope {s.id}: {reprStr s.decls}")
    let blks := f.blocks.mapIdx (fun pc b => s!"    bb{pc} {reprStr b.scopes}: {reprStr b.instr}")
    String.intercalate "\n" ([s!"  fn[{idx}] {f.name} (entry=bb{f.entry}, params={reprStr f.params}):"] ++ scs ++ blks))
  String.intercalate "\n" ([header] ++ tags ++ globs ++ funs)

/-!
# Persistent Environment Registry for `#c11_load_c` / `#c11_c` Programs

Stores declaration names (never local `Expr`s) for lowered C11 programs so
tactics can construct `lookupFunById` / `lookupFunByName` proofs directly from
`hp : G.prog = P` without unfolding `Program` or `FunDef`.
-/

/-- Metadata for one lowered C function inside a registered `C11.Program`. -/
structure C11FunInfo where
  funName     : String
  funIdx      : Nat
  fnConst     : Name
  byIdThm     : Name
  lookupThm   : Name
  entryConst  : Name
  deriving Inhabited, Repr

/-- Metadata for a lowered `C11.Program` emitted by `emitLoweredProgram`. -/
structure C11ProgInfo where
  progConst   : Name
  tagEnvConst : Name
  funs        : Array C11FunInfo
  deriving Inhabited, Repr

initialize c11ProgExt : SimplePersistentEnvExtension C11ProgInfo (NameMap C11ProgInfo) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun imported =>
      imported.foldl (init := {}) fun m entries =>
        entries.foldl (init := m) fun m' info => m'.insert info.progConst info
    addEntryFn := fun m info => m.insert info.progConst info
  }

/-- Look up registered metadata for a `C11.Program` constant name. -/
def findC11ProgInfo? (env : Environment) (progConst : Name) : Option C11ProgInfo :=
  (c11ProgExt.getState env).find? progConst

/-- Look up a specific function inside a registered `C11.Program` by `FunId`. -/
def findC11FunById? (env : Environment) (progConst : Name) (fid : Nat) : Option C11FunInfo := do
  let info ← findC11ProgInfo? env progConst
  info.funs.find? (·.funIdx == fid)

/-- Look up a specific function inside a registered `C11.Program` by C function name. -/
def findC11FunByName? (env : Environment) (progConst : Name) (fname : String) : Option C11FunInfo := do
  let info ← findC11ProgInfo? env progConst
  info.funs.find? (·.funName == fname)

def qProgramWithRefs (tagEnvRef : Lean.Term) (globals : List GlobalDef)
    (fnRefs : List Lean.Term) : MacroM Lean.Term := do
  `({ tagEnv := $tagEnvRef, globals := $(← qList qGlobalDef globals), funs := [$fnRefs.toArray,*] : C11.Program })

def mkSubIdent (base : Ident) (suffix : String) : Ident :=
  mkIdent (Name.mkSimple s!"{base.getId.getString!}{suffix}")

/-- Run `C11.Frontend.lower` on `tu` and emit named `<base>_tagEnv`, `<base>_fn_<f>`,
    `<base>` (referencing the named constants without duplicating CFGs),
    `<base>_lookup_<f>`, `<base>_byId_<f>`, `<base>_entry_<f>`, `<base>_lower`,
    and `<base>_wf`. Also registers metadata in `c11ProgExt`. -/
def emitLoweredProgram (base : Ident) (tu : RawTU) (printCfg : Bool) : CommandElabM Unit := do
  match C11.Frontend.lower tu with
  | .error diag => throwError s!"c11 lowering failed: {diag}"
  | .ok prog =>
    let currNs ← getCurrNamespace
    let qualify := fun (id : Ident) =>
      if currNs.isAnonymous then id.getId else currNs ++ id.getId
    let tuTerm ← liftMacroM <| qRawTU tu
    let baseT : Lean.Term := mkIdent base.getId
    let tuD := mkSubIdent base "_tu"
    let tuT : Lean.Term := mkIdent tuD.getId
    let tagEnvD := mkSubIdent base "_tagEnv"
    let tagEnvT : Lean.Term := mkIdent tagEnvD.getId
    let lowerD := mkSubIdent base "_lower"
    let lowerT : Lean.Term := mkIdent lowerD.getId
    let wfD := mkSubIdent base "_wf"
    -- 1. Emit RawTU and TagEnv
    elabCommand (← `(def $tuD : C11.Frontend.RawTU := $tuTerm))
    let tagEnvTerm ← liftMacroM <| qList (qPair qStr qTagDef) prog.tagEnv
    elabCommand (← `(def $tagEnvD : C11.TagEnv := $tagEnvTerm))
    -- 2. Emit each FunDef ONCE before building Program
    let mut fnRefs : List Lean.Term := []
    let mut funMeta : Array (FunDef × Nat × Ident × Ident × Ident × Ident) := #[]
    for (f, idx) in prog.funs.zipIdx do
      let fnD := mkSubIdent base s!"_fn_{f.name}"
      let fnT : Lean.Term := mkIdent fnD.getId
      let lkD := mkSubIdent base s!"_lookup_{f.name}"
      let byIdD := mkSubIdent base s!"_byId_{f.name}"
      let entryD := mkSubIdent base s!"_entry_{f.name}"
      let fTerm ← liftMacroM <| qFunDef f
      elabCommand (← `(def $fnD : C11.FunDef := $fTerm))
      fnRefs := fnRefs ++ [fnT]
      funMeta := funMeta.push (f, idx, fnD, lkD, byIdD, entryD)
    -- 3. Emit Program referencing the named constants (no CFG duplication!)
    let progTerm ← liftMacroM <| qProgramWithRefs tagEnvT prog.globals fnRefs
    elabCommand (← `(def $base : C11.Program := $progTerm))
    -- 4. Emit lookup / byId / compact entry abbrevs and register in c11ProgExt
    let mut funInfos : Array C11FunInfo := #[]
    for (f, idx, fnD, lkD, byIdD, entryD) in funMeta do
      let fnT : Lean.Term := mkIdent fnD.getId
      let fStr ← liftMacroM <| qStr f.name
      let idxLit := Syntax.mkNatLit idx
      elabCommand (← `(theorem $lkD : C11.lookupFunByName $baseT $fStr = some ($idxLit, $fnT) := rfl))
      elabCommand (← `(theorem $byIdD : C11.lookupFunById $baseT $idxLit = some $fnT := rfl))
      -- Build compact entry abbreviation: `abbrev P_entry_f (a0 ... : C11.Val) : C11.ExecExpr := .bindParams ...`
      let entryLit := Syntax.mkNatLit f.entry
      let cpTerm ← liftMacroM <| qList qNat f.constParams
      let mut argIds : Array (TSyntax `term) := #[]
      let mut paramTuples : List Lean.Term := []
      for ((did, ty), pIdx) in f.params.zipIdx do
        let argId := mkIdent (Name.mkSimple s!"arg{pIdx}")
        argIds := argIds.push argId
        let didLit := Syntax.mkNatLit did
        let tyTerm ← liftMacroM <| qCType ty
        let tup ← `(($didLit, $tyTerm, $argId))
        paramTuples := paramTuples ++ [tup]
      let paramsListTerm ← `([$paramTuples.toArray,*])
      let body ← `(C11.ExecExpr.bindParams $idxLit $paramsListTerm [] $entryLit [] $cpTerm)
      if argIds.isEmpty then
        elabCommand (← `(abbrev $entryD : C11.ExecExpr := $body))
      else
        let mut sigTy ← `(C11.ExecExpr)
        for _ in f.params do
          sigTy ← `(C11.Val → $sigTy)
        let lamBody ← `(fun $argIds* => $body)
        elabCommand (← `(abbrev $entryD : $sigTy := $lamBody))
      funInfos := funInfos.push {
        funName := f.name
        funIdx := idx
        fnConst := qualify fnD
        byIdThm := qualify byIdD
        lookupThm := qualify lkD
        entryConst := qualify entryD
      }
    -- 5. Kernel-checked lowering and WF proofs
    elabCommand (← `(set_option maxHeartbeats 1000000 in
      theorem $lowerD : C11.Frontend.lower $tuT = .ok $baseT := rfl))
    elabCommand (← `(theorem $wfD : C11.Frontend.ProgramWF $baseT := C11.Frontend.lower_ok_wf $lowerT))
    modifyEnv fun env => c11ProgExt.addEntry env {
      progConst := qualify base
      tagEnvConst := qualify tagEnvD
      funs := funInfos
    }
    if printCfg then
      logInfo (formatProgramCFG prog)

-- =========================================================================
-- Section 3: `#c11_load_json` / `#c11_load_json!`
-- =========================================================================

def loadJsonFile (name : Ident) (pathLit : StrLit) (printCfg : Bool) : CommandElabM Unit := do
  let rawPath := pathLit.getString
  let contents ←
    try
      IO.FS.readFile rawPath
    catch _ =>
      throwError s!"#c11_load_json: failed to read file '{rawPath}'"
  let json ← match Json.parse contents with
    | .ok j => pure j
    | .error e => throwError s!"#c11_load_json: invalid JSON in '{rawPath}': {e}"
  let tu ← match fromJson? (α := RawTU) json with
    | .ok t => pure t
    | .error e => throwError s!"#c11_load_json: invalid schema-2 RawTU in '{rawPath}': {e}"
  emitLoweredProgram name tu printCfg

syntax (name := c11LoadJson) "#c11_load_json " ident str : command
syntax (name := c11LoadJsonBang) "#c11_load_json! " ident str : command

@[command_elab c11LoadJson]
def elabC11LoadJson : CommandElab
  | `(#c11_load_json $name:ident $path:str) => loadJsonFile name path false
  | _ => throwUnsupportedSyntax

@[command_elab c11LoadJsonBang]
def elabC11LoadJsonBang : CommandElab
  | `(#c11_load_json! $name:ident $path:str) => loadJsonFile name path true
  | _ => throwUnsupportedSyntax

-- =========================================================================
-- Section 4: Real Clang Frontend (`#c11_load_c` / `#c11_c`)
-- =========================================================================

/-- Locate the `clang` executable: `C11_CLANG` env var if set, then the
    Lean toolchain's bundled Clang (`<IO.appDir>/clang`), else `clang` on `PATH`. -/
def findClang : IO System.FilePath := do
  if let some env := (← IO.getEnv "C11_CLANG") then
    if !env.isEmpty then
      return System.FilePath.mk env
  let bundled := (← IO.appDir) / "clang"
  if (← bundled.pathExists) then
    return bundled
  return System.FilePath.mk "clang"

/-- Locate `tools/clang_ast_to_raw.py` relative to the project root (or `compat/`). -/
def findConverterScript : IO System.FilePath := do
  let candidates : List System.FilePath :=
    [System.FilePath.mk "tools/clang_ast_to_raw.py",
     System.FilePath.mk "../tools/clang_ast_to_raw.py"]
  for c in candidates do
    if (← c.pathExists) then
      return c
  throw <| IO.userError "could not locate tools/clang_ast_to_raw.py"

/-- Build deduplicated `clang` flags targeting ISO C11 x86_64-linux-gnu and
    exposing the toolchain's bundled C11 headers plus system headers. -/
def clangBaseArgs (clangPath : System.FilePath) (extraIncludes : Array String) : IO (Array String) := do
  let mut args : Array String :=
    #["-std=c11", "-target", "x86_64-linux-gnu", "-fsyntax-only", "-Xclang", "-ast-dump=json"]
  if let some binDir := clangPath.parent then
    if let some rootDir := binDir.parent then
      let bundledInc := rootDir / "include" / "clang"
      if (← bundledInc.pathExists) then
        args := args.push "-isystem" |>.push bundledInc.toString
  if (← (System.FilePath.mk "/usr/include").pathExists) then
    args := args.push "-isystem" |>.push "/usr/include"
  if (← (System.FilePath.mk "/usr/include/x86_64-linux-gnu").pathExists) then
    args := args.push "-isystem" |>.push "/usr/include/x86_64-linux-gnu"
  let mut seen : Array String := #[]
  let mut incCandidates := extraIncludes
  incCandidates := incCandidates.push "."
  if (← (System.FilePath.mk "examples").pathExists) then
    incCandidates := incCandidates.push "examples"
  if (← (System.FilePath.mk "../examples").pathExists) then
    incCandidates := incCandidates.push "../examples"
  for dir in incCandidates do
    if !dir.isEmpty && !seen.contains dir then
      seen := seen.push dir
      args := args.push "-I" |>.push dir
  return args

/-- Run a subprocess with optional stdin text, reading stdout and stderr
    concurrently so large JSON outputs never block on pipe buffers. -/
def runProcessPipe (cmd : String) (args : Array String) (input? : Option String) :
    IO (UInt32 × String × String) := do
  match input? with
  | some txt =>
    let child ← IO.Process.spawn {
      cmd := cmd
      args := args
      stdin := .piped
      stdout := .piped
      stderr := .piped
    }
    let stdoutTask ← IO.asTask child.stdout.readToEnd
    let stderrTask ← IO.asTask child.stderr.readToEnd
    let (stdin, child) ← child.takeStdin
    stdin.putStr txt
    stdin.flush
    let code ← child.wait
    let out ← IO.ofExcept stdoutTask.get
    let err ← IO.ofExcept stderrTask.get
    return (code, out, err)
  | none =>
    let child ← IO.Process.spawn {
      cmd := cmd
      args := args
      stdin := .null
      stdout := .piped
      stderr := .piped
    }
    let stdoutTask ← IO.asTask child.stdout.readToEnd
    let stderrTask ← IO.asTask child.stderr.readToEnd
    let code ← child.wait
    let out ← IO.ofExcept stdoutTask.get
    let err ← IO.ofExcept stderrTask.get
    return (code, out, err)

/-- Parse a C11 file or inline C11 source string via real `clang` and convert
    the resulting JSON AST with `tools/clang_ast_to_raw.py`. -/
def runClangToRawTU (cmdName : String) (cFile? : Option System.FilePath)
    (cSource? : Option String) (extraIncludes : Array String) : CommandElabM RawTU := do
  let setupRes ← (do
    let cp ← findClang
    let cv ← findConverterScript
    let ba ← clangBaseArgs cp extraIncludes
    pure (cp, cv, ba)).toBaseIO
  let (clangPath, convPath, baseArgs) ← match setupRes with
    | .ok x => pure x
    | .error e => throwError s!"{cmdName}: setup failed: {e}"
  let clangArgs := match cFile? with
    | some fp => baseArgs.push fp.toString
    | none => baseArgs.push "-x" |>.push "c" |>.push "-"
  let cRes ← (runProcessPipe clangPath.toString clangArgs cSource?).toBaseIO
  let (cCode, cOut, cErr) ← match cRes with
    | .ok x => pure x
    | .error e => throwError s!"{cmdName}: failed to execute clang ({clangPath}): {e}"
  if cCode != 0 then
    throwError s!"{cmdName}: clang failed (exit {cCode}):\n{cErr}"
  let pRes ← (runProcessPipe "python3" #[convPath.toString] (some cOut)).toBaseIO
  let (pCode, pOut, pErr) ← match pRes with
    | .ok x => pure x
    | .error e => throwError s!"{cmdName}: failed to execute python3 ({convPath}): {e}"
  if pCode != 0 then
    throwError s!"{cmdName}: clang_ast_to_raw.py failed (exit {pCode}):\n{pErr}"
  let json ← match Json.parse pOut with
    | .ok j => pure j
    | .error e => throwError s!"{cmdName}: invalid JSON from clang_ast_to_raw.py: {e}"
  match fromJson? (α := RawTU) json with
  | .ok tu => pure tu
  | .error e => throwError s!"{cmdName}: invalid schema-2 RawTU from clang_ast_to_raw.py: {e}"

def loadCFile (name : Ident) (pathLit : StrLit) (printCfg : Bool) : CommandElabM Unit := do
  let fp := System.FilePath.mk pathLit.getString
  if !(← liftIO fp.pathExists) then
    throwError s!"#c11_load_c: file not found: '{fp}'"
  let extraInc := match fp.parent with
    | some d => #[d.toString]
    | none => #[]
  let tu ← runClangToRawTU "#c11_load_c" (some fp) none extraInc
  emitLoweredProgram name tu printCfg

def loadInlineC (name : Ident) (srcLit : StrLit) (printCfg : Bool) : CommandElabM Unit := do
  let tu ← runClangToRawTU "#c11_c" none (some srcLit.getString) #[]
  emitLoweredProgram name tu printCfg

syntax (name := c11LoadC) "#c11_load_c " ident str : command
syntax (name := c11LoadCBang) "#c11_load_c! " ident str : command
syntax (name := c11InlineC) "#c11_c " ident str : command
syntax (name := c11InlineCBang) "#c11_c! " ident str : command

@[command_elab c11LoadC]
def elabC11LoadC : CommandElab
  | `(#c11_load_c $name:ident $path:str) => loadCFile name path false
  | _ => throwUnsupportedSyntax

@[command_elab c11LoadCBang]
def elabC11LoadCBang : CommandElab
  | `(#c11_load_c! $name:ident $path:str) => loadCFile name path true
  | _ => throwUnsupportedSyntax

@[command_elab c11InlineC]
def elabC11InlineC : CommandElab
  | `(#c11_c $name:ident $src:str) => loadInlineC name src false
  | _ => throwUnsupportedSyntax

@[command_elab c11InlineCBang]
def elabC11InlineCBang : CommandElab
  | `(#c11_c! $name:ident $src:str) => loadInlineC name src true
  | _ => throwUnsupportedSyntax

end C11.Frontend.Macros.Meta
