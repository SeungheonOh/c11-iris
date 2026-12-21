module

public import C11.Memory
public import Iris.ProgramLogic.Language

@[expose] public section

/-!
# ISO C11 Operational Machine: CFG, Explicit Frames, Faults & Direct Iris `Language`

Defines the small-step operational semantics:
- Single total effect-labelled successor generator `stepsTagged : ExecExpr → State → List (Effect × ExecExpr × State)`.
- Formal Iris `PrimStep` is literally defined as `(e', σ') ∈ stepList e σ`, giving
  `primStep_iff_mem : ... ↔ ... := Iff.rfl`.
- Explicit `.fault reason` irreducible non-value successor (never dropped!), preventing
  `unseq (1/0) spin()` UB masking under stock `Iris.ProgramLogic.adequate NotStuck`.
- Statement CFG with explicit `Activation` / `LiveScope` and single-slot-per-step `transfer`
  cleanup on all control-flow exits (`return`, `break`, `continue`, `goto`), including parameters.
- `Language.Context (plug k)` holds for every sequential continuation frame `k : Frame`.
- `step_preserves_memWF` proves every transition preserves `MemWF`, `prog`, and `cfg`.
-/

namespace C11

open Iris.ProgramLogic

-- =========================================================================
-- Effects, Footprints & Monitor Bounds (WPΔ)
-- =========================================================================

inductive EffectKey where
  | byte (l : ByteLoc)
  | lifetime (a : AllocId)
  | effective (l : ByteLoc)
  | scalar (a : AllocId) (path : ObjPath)
  | allocator
  deriving DecidableEq, Repr, Inhabited

structure Footprint where
  reads  : List EffectKey := []
  writes : List EffectKey := []
  deriving DecidableEq, Repr, Inhabited

def Footprint.empty : Footprint := {}

def Footprint.union (f1 f2 : Footprint) : Footprint :=
  { reads := f1.reads ++ f2.reads, writes := f1.writes ++ f2.writes }

/-- ISO C11 unsequenced conflict: W1 ∩ (R2 ∪ W2) ≠ ∅ ∨ W2 ∩ R1 ≠ ∅. -/
def Footprint.conflicts (f1 f2 : Footprint) : Bool :=
  f1.writes.any (fun k => f2.reads.contains k || f2.writes.contains k) ||
  f2.writes.any (fun k => f1.reads.contains k)

structure Effect where
  physical : Footprint := {}
  exposed  : Footprint := {}
  pending  : Footprint := {}
  seqTop   : Bool := false
  deriving DecidableEq, Repr, Inhabited

def Effect.empty : Effect := {}

def Effect.union (d1 d2 : Effect) : Effect :=
  { physical := d1.physical.union d2.physical
    exposed  := d1.exposed.union d2.exposed
    pending  := d1.pending.union d2.pending
    seqTop   := d1.seqTop || d2.seqTop }

structure Bound where
  readOK  : EffectKey → Bool
  writeOK : EffectKey → Bool

instance : Repr Bound := ⟨fun _ _ => "<bound>"⟩

def Bound.all : Bound := ⟨fun _ => true, fun _ => true⟩
def Bound.none : Bound := ⟨fun _ => false, fun _ => false⟩
def Bound.readOnly : Bound := ⟨fun _ => true, fun _ => false⟩

def Bound.union (b1 b2 : Bound) : Bound :=
  ⟨fun k => b1.readOK k || b2.readOK k, fun k => b1.writeOK k || b2.writeOK k⟩

def Bound.allowed (δ : Bound) (d : Effect) : Bool :=
  d.physical.reads.all δ.readOK &&
  d.physical.writes.all δ.writeOK &&
  d.exposed.reads.all δ.readOK &&
  d.exposed.writes.all δ.writeOK &&
  d.pending.reads.all δ.readOK &&
  d.pending.writes.all δ.writeOK

def byteRangeKeys (aid : AllocId) (off sz : Nat) : List EffectKey :=
  (List.range sz).map (fun i => .byte ⟨aid, off + i⟩)

def effRangeKeys (aid : AllocId) (off sz : Nat) : List EffectKey :=
  (List.range sz).map (fun i => .effective ⟨aid, off + i⟩)

def accessReadEffect (te : TagEnv) (p : PtrVal) (τ : CType) : Effect :=
  match p with
  | .obj aid _ _ =>
    match ptrPhysOffset te p with
    | some (_, off) =>
      let sz := sizeof te τ
      let bks := byteRangeKeys aid off sz
      let eks := effRangeKeys aid off sz
      { physical := { reads := bks ++ eks, writes := [] }
        exposed  := { reads := bks, writes := [] }
        pending  := { reads := bks, writes := [] } }
    | none => .empty
  | _ => .empty

def accessWriteEffect (te : TagEnv) (p : PtrVal) (τ : CType) : Effect :=
  match p with
  | .obj aid _ _ =>
    match ptrPhysOffset te p with
    | some (_, off) =>
      let sz := sizeof te τ
      let bks := byteRangeKeys aid off sz
      let eks := effRangeKeys aid off sz
      { physical := { reads := [], writes := bks ++ eks }
        exposed  := { reads := [], writes := bks }
        pending  := { reads := [], writes := bks } }
    | none => .empty
  | _ => .empty

def allocEffect (aid : AllocId) : Effect :=
  { physical := { reads := [], writes := [.allocator, .lifetime aid] }
    exposed  := {}
    pending  := {} }

def killEffect (aid : AllocId) : Effect :=
  { physical := { reads := [], writes := [.lifetime aid] }
    exposed  := {}
    pending  := {} }

/-- Library copy effect (`memcpy`/`memmove`): body writes are indeterminately sequenced
    rather than unsequenced with sibling expressions, while `.effective` writes are included
    in `physical` so monitors forbidding effective-type changes catch them. -/
def copyEffect (te : TagEnv) (dst src : PtrVal) (n : Nat) : Effect :=
  match ptrPhysOffset te dst, ptrPhysOffset te src with
  | some (da, doff), some (sa, soff) =>
    { physical := { reads := byteRangeKeys sa soff n,
                    writes := byteRangeKeys da doff n ++ effRangeKeys da doff n }
      exposed  := {}
      pending  := {} }
  | _, _ => .empty

-- =========================================================================
-- Core Expressions, CFG, Program & Machine State
-- =========================================================================

abbrev FunId   := Nat
abbrev BlockId := Nat
abbrev ScopeId := Nat
abbrev DeclId  := Nat

structure ScopeDef where
  id         : ScopeId
  decls      : List (DeclId × CType)
  constDecls : List DeclId := []
  deriving DecidableEq, Repr

/-- Finite Core expression syntax (contains no `ExecExpr`). -/
inductive Term where
  | val (v : Val)
  | localAddr (decl : DeclId)
  | globalAddr (name : String) (ty : CType)
  | unOp (op : UnOp) (τi : IntType) (e : Term)
  | binOp (op : BinOp) (τi : IntType) (e1 e2 : Term)
  | convInt (dst : IntType) (e : Term)
  | convPtr (targetElem : CType) (e : Term)
  | memberShift (e : Term) (tag fld : String)
  | arrayDecay (e : Term)
  | arrayShift (e1 e2 : Term)
  | ptrDiff (e1 e2 : Term)
  | ptrCmp (op : BinOp) (e1 e2 : Term)
  | load (τ : CType) (e : Term)
  | store (τ : CType) (ep ev : Term)
  | malloc (plan? : Option CType) (sz al : Nat)
  | free (e : Term)
  | memcpy (dst src : Term) (n : Nat)
  | memmove (dst src : Term) (n : Nat)
  | ite (c t f : Term)
  | seq (e1 e2 : Term)
  | call (fn : Term) (args : List Term) (expectedSig? : Option (CType × List CType) := none)
  | unseq (e1 e2 : Term)
  | proj (idx : Nat) (e : Term)
  deriving Repr

inductive Instr where
  | eval (e : Term) (next : BlockId)
  | init (decl : DeclId) (e : Term) (next : BlockId)
  | branch (cond : Term) (yes no : BlockId)
  | jump (dst : BlockId)
  | ret (e : Option Term)
  deriving Repr

/-- Block with enclosing scope path ordered outermost → innermost. -/
structure Block where
  scopes : List ScopeId
  instr  : Instr
  deriving Repr

structure FunDef where
  name        : String
  retTy       : CType
  params      : List (DeclId × CType)
  entry       : BlockId
  blocks      : List Block
  scopes      : List ScopeDef
  constParams : List DeclId := []
  deriving Repr

structure GlobalDef where
  name      : String
  ty        : CType
  initBytes : List MemByte
  readOnly  : Bool := false
  deriving Repr

structure Program where
  tagEnv  : TagEnv := []
  globals : List GlobalDef := []
  funs    : List FunDef := []
  deriving Repr

structure Config where
  strictAliasing : Bool := true
  nondetMalloc   : Bool := true
  deriving DecidableEq, Repr, Inhabited

structure State where
  prog : Program := {}
  cfg  : Config := {}
  mem  : MemState := MemState.empty

/-- Build initial machine state by allocating all global declarations. -/
def initState (prog : Program) (cfg : Config := {}) : Except FaultReason State := do
  let mem ← prog.globals.foldlM (fun m g =>
    let sz := sizeof prog.tagEnv g.ty
    let bytes := if g.initBytes.isEmpty then List.replicate sz (.byte 0) else g.initBytes
    allocDeclared prog.tagEnv m (.global g.name) .static g.ty bytes g.readOnly) MemState.empty
  pure { prog, cfg, mem }

-- =========================================================================
-- Activation, Scopes, Continuations & ExecExpr
-- =========================================================================

structure LiveScope where
  id    : ScopeId
  slots : List (DeclId × AllocId)
  deriving DecidableEq, Repr, Inhabited

/-- `scopes` is stored innermost-first so push/pop are O(1) head operations.
    `params` holds function parameter slots, killed only on function `.ret`. -/
structure Activation where
  fn     : Option FunId
  scopes : List LiveScope
  params : List (DeclId × AllocId) := []
  deriving DecidableEq, Repr, Inhabited

def Activation.empty : Activation := ⟨none, [], []⟩

def Activation.scopePath (a : Activation) : List ScopeId :=
  a.scopes.reverse.map (·.id)

def lookupSlotInScopes : List LiveScope → DeclId → Option AllocId
  | [], _ => none
  | sc :: rest, did =>
    match sc.slots.find? (fun p => p.1 == did) with
    | some (_, aid) => some aid
    | none => lookupSlotInScopes rest did

def lookupSlot (a : Activation) (did : DeclId) : Option AllocId :=
  match lookupSlotInScopes a.scopes did with
  | some aid => some aid
  | none => (a.params.find? (fun p => p.1 == did)).map Prod.snd

def lookupDeclType (fdef : FunDef) (did : DeclId) : Option CType :=
  match fdef.params.find? (fun p => p.1 == did) with
  | some (_, ty) => some ty
  | none =>
    fdef.scopes.findSome? (fun sd =>
      (sd.decls.find? (fun p => p.1 == did)).map Prod.snd)

def lookupFunById (prog : Program) (fid : FunId) : Option FunDef :=
  prog.funs[fid]?

def lookupFunByName (prog : Program) (name : String) : Option (FunId × FunDef) :=
  let rec go (idx : Nat) : List FunDef → Option (FunId × FunDef)
    | [] => none
    | f :: fs => if f.name == name then some (idx, f) else go (idx + 1) fs
  go 0 prog.funs

def lookupGlobal (prog : Program) (name : String) : Option GlobalDef :=
  prog.globals.find? (fun g => g.name == name)

def lookupScopeDef (fdef : FunDef) (sid : ScopeId) : Option ScopeDef :=
  fdef.scopes.find? (fun s => s.id == sid)

inductive Target where
  | block (pc : BlockId)
  | ret (v : Val)
  deriving Repr

inductive StmtCont where
  | next (pc : BlockId)
  | initDecl (decl : DeclId) (next : BlockId)
  | branch (yes no : BlockId)
  | ret
  deriving Repr

inductive EItem where
  | unOp (op : UnOp) (τi : IntType)
  | binOpJoin (op : BinOp) (τi : IntType)
  | convInt (dst : IntType)
  | convPtr (targetElem : CType)
  | memberShift (tag fld : String)
  | arrayDecay
  | arrayShiftJoin
  | ptrDiffJoin
  | ptrCmpJoin (op : BinOp)
  | load (τ : CType)
  | storeJoin (τ : CType) (hist : Footprint := .empty)
  | free
  | memcpyJoin (n : Nat)
  | memmoveJoin (n : Nat)
  | ite (t f : Term)
  | seq (e2 : Term)
  | callFn (expectedSig? : Option (CType × List CType)) (args : List Term)
  | callArgs (fnVal : Val) (expectedSig? : Option (CType × List CType))
      (evaluatedRev : List Val) (remaining : List Term)
  | callTuple (expectedSig? : Option (CType × List CType)) (argCount : Nat)
  | proj (idx : Nat)
  deriving Repr

inductive Frame where
  | expr (a : Activation) (k : EItem)
  | stmt (a : Activation) (k : StmtCont)
  | call (caller : Activation)
  deriving Repr

inductive ExecExpr where
  | expr (a : Activation) (e : Term) (ks : List Frame)
  | stmt (a : Activation) (pc : BlockId) (ks : List Frame)
  | transfer (a : Activation) (dst : Target) (ks : List Frame)
  | enterScope (a : Activation) (sid : ScopeId) (remaining : List (DeclId × CType))
      (created : List (DeclId × AllocId)) (dst : Target) (ks : List Frame)
      (constDecls : List DeclId := [])
  | bindParams (fid : FunId) (remaining : List (DeclId × CType × Val))
      (created : List (DeclId × AllocId)) (entry : BlockId) (ks : List Frame)
      (constParams : List DeclId := [])
  | resume (k : Frame) (v : Val) (ks : List Frame)
  | unseq (l r : ExecExpr) (hl hr : Footprint) (ks : List Frame)
      (pl pr : Footprint := .empty) (storeTarget? : Option (Activation × CType) := none)
  | monitor (δ : Bound) (e : ExecExpr) (ks : List Frame)
  | fault (reason : FaultReason)
  | val (v : Val)
  deriving Repr

def ExecExpr.unseqInit (l r : ExecExpr) (ks : List Frame := []) : ExecExpr :=
  .unseq l r .empty .empty ks .empty .empty

def finish (v : Val) : List Frame → ExecExpr
  | []      => .val v
  | k :: ks => .resume k v ks

/-- Append a continuation frame underneath the active evaluation stack. -/
def plug (k : Frame) : ExecExpr → ExecExpr
  | .expr a e ks                  => .expr a e (ks ++ [k])
  | .stmt a pc ks                 => .stmt a pc (ks ++ [k])
  | .transfer a dst ks            => .transfer a dst (ks ++ [k])
  | .enterScope a s rem cr d ks c => .enterScope a s rem cr d (ks ++ [k]) c
  | .bindParams fid rem cr en ks c => .bindParams fid rem cr en (ks ++ [k]) c
  | .resume k' v ks               => .resume k' v (ks ++ [k])
  | .unseq l r hl hr ks pl pr st?   => .unseq l r hl hr (ks ++ [k]) pl pr st?
  | .monitor δ e ks               => .monitor δ e (ks ++ [k])
  | .fault r                      => .fault r
  | .val v                        => .resume k v []

theorem finish_append_singleton (v : Val) (ks : List Frame) (k : Frame) :
    finish v (ks ++ [k]) = plug k (finish v ks) := by
  induction ks with
  | nil => rfl
  | cons hd tl _ => rfl

def watchMonitor (δ : Bound) (e : ExecExpr) (ks : List Frame) : ExecExpr :=
  match e with
  | .val v   => finish v ks
  | .fault r => .fault r
  | other    => .monitor δ other ks

/-- Detect whether an unsequenced operand currently has an active function call frame. -/
def hasActiveCall : ExecExpr → Bool
  | .expr _ _ ks | .stmt _ _ ks | .transfer _ _ ks
  | .enterScope _ _ _ _ _ ks _ | .bindParams _ _ _ _ ks _ | .resume _ _ ks =>
    ks.any (fun | .call _ => true | _ => false)
  | .unseq l r _ _ ks _ _ _ =>
    ks.any (fun | .call _ => true | _ => false) || hasActiveCall l || hasActiveCall r
  | .monitor _ e ks =>
    ks.any (fun | .call _ => true | _ => false) || hasActiveCall e
  | .fault _ | .val _ => false

/-- Compute length of the longest common prefix of two scope paths. -/
def commonPrefixLen : List ScopeId → List ScopeId → Nat
  | x :: xs, y :: ys => if x == y then 1 + commonPrefixLen xs ys else 0
  | _, _ => 0

/-- Validate scalar truthiness in memory, catching dangling pointers (ISO C11 §6.2.4p2)
    and indeterminate values (§6.3.2.1p2). -/
def valAsTruthy (te : TagEnv) (m : MemState) : Val → Except FaultReason Bool
  | .loaded (.specified (.int _ n)) => .ok (n != 0)
  | .loaded (.specified (.ptr .null)) => .ok false
  | .loaded (.specified (.ptr (.funPtr _))) => .ok true
  | .loaded (.specified (.ptr (.obj aid dom idx))) => do
    let _ ← requireLive m aid
    match resolveDomain te dom with
    | some di => if idx ≤ di.count then .ok true else .error .outOfBounds
    | none => .error .invalidPointer
  | .loaded (.specified (.ptr (.wild _))) => .error .invalidPointer
  | .loaded (.unspecified _) => .error .indeterminate
  | _ => .error .malformedCore

def mkUnseqArgs : List Term → Term
  | [] => .val (.tuple [])
  | [e] => e
  | e :: es => .unseq e (mkUnseqArgs es)

def flattenTupleN : Nat → Val → Option (List Val)
  | 0, _ => some []
  | 1, v => some [v]
  | n + 1, .tuple [hd, tl] => (flattenTupleN n tl).map (hd :: ·)
  | _, _ => none

-- =========================================================================
-- Primitive Evaluators (return `Except FaultReason _`)
-- =========================================================================

def evalTermUnOp (te : TagEnv) (m : MemState) (op : UnOp) (τi : IntType) (v : Val) :
    Except FaultReason Val :=
  match op with
  | .logNot =>
    match valAsTruthy te m v with
    | .ok b => .ok (.ofInt C11.tInt (if b then 0 else 1))
    | .error f => .error f
  | _ =>
    match valAsInt? v with
    | some (τ0, n) =>
      if !inRange τ0 n then .error .malformedCore
      else
        match evalUnOp op τi n with
        | some r =>
          .ok (.ofInt (C11.promoteInt τi) r)
        | none =>
          match op with
          | .neg => .error .signedOverflow
          | _ => .error .malformedCore
    | none => .error .invalidPointer

def evalTermBinOp (op : BinOp) (τi : IntType) (v1 v2 : Val) : Except FaultReason Val :=
  match valAsInt? v1, valAsInt? v2 with
  | some (t1, n1), some (t2, n2) =>
    let shiftOp := op == .shl || op == .shr
    -- Enforce preconverted operand range invariant (shift RHS need not fit in LHS type).
    if !inRange t1 n1 || !inRange t2 n2 || !inRange τi n1 || (!shiftOp && !inRange τi n2) then
      .error .malformedCore
    else
      match evalBinOp op τi n1 n2 with
      | some r =>
        let resTy := match op with
          | .eq | .ne | .lt | .le | .gt | .ge => C11.tInt
          | _ => C11.promoteInt τi
        .ok (.ofInt resTy r)
      | none =>
        match op with
        | .div | .rem => if n2 == 0 then .error .divZero else .error .signedOverflow
        | .shl | .shr => .error .invalidShift
        | _ => .error .signedOverflow
  | _, _ => .error .invalidPointer

def sigMatches (fdef : FunDef) (sig? : Option (CType × List CType)) : Bool :=
  match sig? with
  | none => true
  | some (rt, pts) => fdef.retTy == rt && fdef.params.map Prod.snd == pts

def launchCall (a : Activation) (fnVal : Val) (sig? : Option (CType × List CType))
    (vals : List Val) (ks : List Frame) (σ : State) : List (Effect × ExecExpr × State) :=
  match valAsPtr? fnVal with
  | some (.funPtr name) =>
    match lookupFunByName σ.prog name with
    | some (fid, fdef) =>
      if !sigMatches fdef sig? || vals.length != fdef.params.length then
        [(.empty, .fault .badCall, σ)]
      else
        let zipped := (fdef.params.zip vals).map (fun ((did, ty), argV) => (did, ty, argV))
        [(.empty, .bindParams fid zipped [] fdef.entry (.call a :: ks) fdef.constParams, σ)]
    | none => [(.empty, .fault .badCall, σ)]
  | _ => [(.empty, .fault .badCall, σ)]

def stepResumeExpr (a : Activation) (k : EItem) (v : Val) (ks : List Frame) (σ : State) :
    List (Effect × ExecExpr × State) :=
  match k with
  | .unOp op τi =>
    match evalTermUnOp σ.prog.tagEnv σ.mem op τi v with
    | .ok r => [(.empty, finish r ks, σ)]
    | .error f => [(.empty, .fault f, σ)]
  | .binOpJoin op τi =>
    match v with
    | .tuple [v1, v2] =>
      match evalTermBinOp op τi v1 v2 with
      | .ok r => [(.empty, finish r ks, σ)]
      | .error f => [(.empty, .fault f, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .convInt dst =>
    if dst.rank == .bool then
      match valAsTruthy σ.prog.tagEnv σ.mem v with
      | .ok b => [(.empty, finish (.ofInt dst (if b then 1 else 0)) ks, σ)]
      | .error f => [(.empty, .fault f, σ)]
    else
      match valAsInt? v with
      | some (_, n) => [(.empty, finish (.ofInt dst (convInt dst n)) ks, σ)]
      | none => [(.empty, .fault .malformedCore, σ)]
  | .convPtr targetElem =>
    match valAsPtr? v with
    | some p =>
      match convPtr σ.prog.tagEnv σ.mem targetElem p with
      | .ok p' => [(.empty, finish (.ofPtr p') ks, σ)]
      | .error f => [(.empty, .fault f, σ)]
    | none => [(.empty, .fault .malformedCore, σ)]
  | .memberShift tag fld =>
    match valAsPtr? v with
    | some p =>
      match memberShift σ.prog.tagEnv σ.mem p tag fld with
      | .ok p' => [(.empty, finish (.ofPtr p') ks, σ)]
      | .error f => [(.empty, .fault f, σ)]
    | none => [(.empty, .fault .malformedCore, σ)]
  | .arrayDecay =>
    match valAsPtr? v with
    | some p =>
      match arrayDecay σ.prog.tagEnv σ.mem p with
      | .ok p' => [(.empty, finish (.ofPtr p') ks, σ)]
      | .error f => [(.empty, .fault f, σ)]
    | none => [(.empty, .fault .malformedCore, σ)]
  | .arrayShiftJoin =>
    match v with
    | .tuple [vp, vi] =>
      match valAsPtr? vp, valAsInt? vi with
      | some p, some (_, delta) =>
        match arrayShift σ.prog.tagEnv σ.mem p delta with
        | .ok p' => [(.empty, finish (.ofPtr p') ks, σ)]
        | .error f => [(.empty, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .ptrDiffJoin =>
    match v with
    | .tuple [v1, v2] =>
      match valAsPtr? v1, valAsPtr? v2 with
      | some p1, some p2 =>
        match ptrDiff σ.prog.tagEnv σ.mem p1 p2 with
        | .ok d => [(.empty, finish (.ofInt tPtrdiff d) ks, σ)]
        | .error f => [(.empty, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .ptrCmpJoin op =>
    match v with
    | .tuple [v1, v2] =>
      match valAsPtr? v1, valAsPtr? v2 with
      | some p1, some p2 =>
        match ptrCmp σ.prog.tagEnv σ.mem op p1 p2 with
        | .ok r => [(.empty, finish (.ofInt tInt r) ks, σ)]
        | .error f => [(.empty, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .load τ =>
    match valAsPtr? v with
    | some p =>
      let eff := accessReadEffect σ.prog.tagEnv p τ
      match loadObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ with
      | .ok lv => [(eff, finish (.loaded lv) ks, σ)]
      | .error f => [(eff, .fault f, σ)]
    | none => [(.empty, .fault .invalidPointer, σ)]
  | .storeJoin τ hist =>
    match v with
    | .tuple [vp, vv] =>
      match valAsPtr? vp, valAsLoaded? vv with
      | some p, some lv =>
        let eff := accessWriteEffect σ.prog.tagEnv p τ
        if Footprint.conflicts hist eff.exposed then
          [(eff, .fault .unsequenced, σ)]
        else
          match storeObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ lv with
          | .ok mem' => [(eff, finish (.loaded lv) ks, { σ with mem := mem' })]
          | .error f => [(eff, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .free =>
    match valAsPtr? v with
    | some p =>
      let eff := match p with | .obj aid _ _ => killEffect aid | _ => .empty
      match freeHeap σ.prog.tagEnv σ.mem p with
      | .ok mem' => [(eff, finish .unit ks, { σ with mem := mem' })]
      | .error f => [(eff, .fault f, σ)]
    | none => [(.empty, .fault .invalidFree, σ)]
  | .memcpyJoin n =>
    match v with
    | .tuple [vd, vs] =>
      match valAsPtr? vd, valAsPtr? vs with
      | some dst, some src =>
        let eff := copyEffect σ.prog.tagEnv dst src n
        match memcpyBytes σ.prog.tagEnv σ.mem dst src n with
        | .ok mem' => [(eff, finish vd ks, { σ with mem := mem' })]
        | .error f => [(eff, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .memmoveJoin n =>
    match v with
    | .tuple [vd, vs] =>
      match valAsPtr? vd, valAsPtr? vs with
      | some dst, some src =>
        let eff := copyEffect σ.prog.tagEnv dst src n
        match memmoveBytes σ.prog.tagEnv σ.mem dst src n with
        | .ok mem' => [(eff, finish vd ks, { σ with mem := mem' })]
        | .error f => [(eff, .fault f, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .ite t f =>
    match valAsTruthy σ.prog.tagEnv σ.mem v with
    | .ok true  => [({ seqTop := true }, .expr a t ks, σ)]
    | .ok false => [({ seqTop := true }, .expr a f ks, σ)]
    | .error f  => [(.empty, .fault f, σ)]
  | .seq e2 =>
    [({ seqTop := true }, .expr a e2 ks, σ)]
  | .callFn sig? args =>
    match args with
    | [] => launchCall a v sig? [] ks σ
    | a0 :: rest =>
      [(.empty, .expr a a0 (.expr a (.callArgs v sig? [] rest) :: ks), σ)]
  | .callArgs fnVal sig? evalRev rem =>
    let vals := (v :: evalRev).reverse
    match rem with
    | nextArg :: rest =>
      [(.empty, .expr a nextArg (.expr a (.callArgs fnVal sig? (v :: evalRev) rest) :: ks), σ)]
    | [] =>
      launchCall a fnVal sig? vals ks σ
  | .callTuple sig? argCount =>
    match v with
    | .tuple [fnVal, argsVal] =>
      match flattenTupleN argCount argsVal with
      | some argVals => launchCall a fnVal sig? argVals ks σ
      | none => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]
  | .proj idx =>
    match v with
    | .tuple vs =>
      match vs[idx]? with
      | some elem => [(.empty, finish elem ks, σ)]
      | none => [(.empty, .fault .malformedCore, σ)]
    | _ => [(.empty, .fault .malformedCore, σ)]

def stepResumeStmt (a : Activation) (k : StmtCont) (v : Val) (ks : List Frame) (σ : State) :
    List (Effect × ExecExpr × State) :=
  match k with
  | .next pc => [(.empty, .transfer a (.block pc) ks, σ)]
  | .initDecl did next =>
    match a.fn.bind (lookupFunById σ.prog), lookupSlot a did, valAsLoaded? v with
    | some fdef, some aid, some lv =>
      match lookupDeclType fdef did with
      | some ty =>
        let p := initialDeclaredPtr aid ty
        let eff := accessWriteEffect σ.prog.tagEnv p ty
        match storeObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p ty lv true with
        | .ok mem' => [(eff, .transfer a (.block next) ks, { σ with mem := mem' })]
        | .error f => [(eff, .fault f, σ)]
      | none => [(.empty, .fault .malformedCore, σ)]
    | _, _, _ => [(.empty, .fault .malformedCore, σ)]
  | .branch yes no =>
    match valAsTruthy σ.prog.tagEnv σ.mem v with
    | .ok true  => [(.empty, .transfer a (.block yes) ks, σ)]
    | .ok false => [(.empty, .transfer a (.block no) ks, σ)]
    | .error f  => [(.empty, .fault f, σ)]
  | .ret =>
    [(.empty, .transfer a (.ret v) ks, σ)]

-- =========================================================================
-- Single Total Effect-Labelled Step Generator (`stepsTagged`)
-- =========================================================================

def stepsTagged : ExecExpr → State → List (Effect × ExecExpr × State)
  | .val _, _ => []
  | .fault _, _ => []
  | .expr a e ks, σ =>
    match e with
    | .val v => [(.empty, finish v ks, σ)]
    | .localAddr did =>
      match a.fn.bind (lookupFunById σ.prog), lookupSlot a did with
      | some fdef, some aid =>
        match lookupDeclType fdef did with
        | some ty => [(.empty, finish (.ofPtr (initialDeclaredPtr aid ty)) ks, σ)]
        | none => [(.empty, .fault .malformedCore, σ)]
      | _, _ => [(.empty, .fault .malformedCore, σ)]
    | .globalAddr name ty =>
      match lookupGlobal σ.prog name with
      | some _ => [(.empty, finish (.ofPtr (initialDeclaredPtr (.global name) ty)) ks, σ)]
      | none => [(.empty, .fault .invalidPointer, σ)]
    | .unOp op τi e1 =>
      [(.empty, .expr a e1 (.expr a (.unOp op τi) :: ks), σ)]
    | .binOp op τi e1 e2 =>
      [(.empty, .unseqInit (.expr a e1 []) (.expr a e2 []) (.expr a (.binOpJoin op τi) :: ks), σ)]
    | .convInt dst e1 =>
      [(.empty, .expr a e1 (.expr a (.convInt dst) :: ks), σ)]
    | .convPtr tgt e1 =>
      [(.empty, .expr a e1 (.expr a (.convPtr tgt) :: ks), σ)]
    | .memberShift e1 tag fld =>
      [(.empty, .expr a e1 (.expr a (.memberShift tag fld) :: ks), σ)]
    | .arrayDecay e1 =>
      [(.empty, .expr a e1 (.expr a .arrayDecay :: ks), σ)]
    | .arrayShift e1 e2 =>
      [(.empty, .unseqInit (.expr a e1 []) (.expr a e2 []) (.expr a .arrayShiftJoin :: ks), σ)]
    | .ptrDiff e1 e2 =>
      [(.empty, .unseqInit (.expr a e1 []) (.expr a e2 []) (.expr a .ptrDiffJoin :: ks), σ)]
    | .ptrCmp op e1 e2 =>
      [(.empty, .unseqInit (.expr a e1 []) (.expr a e2 []) (.expr a (.ptrCmpJoin op) :: ks), σ)]
    | .load τ e1 =>
      [(.empty, .expr a e1 (.expr a (.load τ) :: ks), σ)]
    | .store τ ep ev =>
      [(.empty, .unseq (.expr a ep []) (.expr a ev []) .empty .empty ks .empty .empty (some (a, τ)), σ)]
    | .malloc plan? sz al =>
      if sz == 0 then
        [(.empty, finish (.ofPtr .null) ks, σ)]
      else
        match mallocHeap σ.prog.tagEnv σ.mem plan? sz al with
        | .ok (aid, p, mem') =>
          let succ := (allocEffect aid, finish (.ofPtr p) ks, { σ with mem := mem' })
          if σ.cfg.nondetMalloc then
            [(.empty, finish (.ofPtr .null) ks, σ), succ]
          else
            [succ]
        | .error f => [(.empty, .fault f, σ)]
    | .free e1 =>
      [(.empty, .expr a e1 (.expr a .free :: ks), σ)]
    | .memcpy dst src n =>
      [(.empty, .unseqInit (.expr a dst []) (.expr a src []) (.expr a (.memcpyJoin n) :: ks), σ)]
    | .memmove dst src n =>
      [(.empty, .unseqInit (.expr a dst []) (.expr a src []) (.expr a (.memmoveJoin n) :: ks), σ)]
    | .ite c t f =>
      [(.empty, .expr a c (.expr a (.ite t f) :: ks), σ)]
    | .seq e1 e2 =>
      [(.empty, .expr a e1 (.expr a (.seq e2) :: ks), σ)]
    | .call fn args sig? =>
      match args with
      | [] => [(.empty, .expr a fn (.expr a (.callFn sig? []) :: ks), σ)]
      | _ =>
        [(.empty, .unseqInit (.expr a fn []) (.expr a (mkUnseqArgs args) [])
            (.expr a (.callTuple sig? args.length) :: ks), σ)]
    | .unseq e1 e2 =>
      [(.empty, .unseqInit (.expr a e1 []) (.expr a e2 []) ks, σ)]
    | .proj idx e1 =>
      [(.empty, .expr a e1 (.expr a (.proj idx) :: ks), σ)]
  | .stmt a pc ks, σ =>
    match a.fn.bind (lookupFunById σ.prog) with
    | none => [(.empty, .fault .malformedCore, σ)]
    | some fdef =>
      match fdef.blocks[pc]? with
      | none => [(.empty, .fault .malformedCore, σ)]
      | some blk =>
        match blk.instr with
        | .eval e next => [(.empty, .expr a e (.stmt a (.next next) :: ks), σ)]
        | .init did e next => [(.empty, .expr a e (.stmt a (.initDecl did next) :: ks), σ)]
        | .branch c yes no => [(.empty, .expr a c (.stmt a (.branch yes no) :: ks), σ)]
        | .jump dst => [(.empty, .transfer a (.block dst) ks, σ)]
        | .ret none => [(.empty, .transfer a (.ret .unit) ks, σ)]
        | .ret (some e) => [(.empty, .expr a e (.stmt a .ret :: ks), σ)]
  | .transfer a dst ks, σ =>
    match a.fn.bind (lookupFunById σ.prog) with
    | none =>
      match dst with
      | .ret v => [(.empty, finish v ks, σ)]
      | .block _ => [(.empty, .fault .malformedCore, σ)]
    | some fdef =>
      let targetScopes? : Option (List ScopeId) :=
        match dst with
        | .ret _ => some []
        | .block pc => (fdef.blocks[pc]?).map (·.scopes)
      match targetScopes? with
      | none => [(.empty, .fault .malformedCore, σ)]
      | some targetScopes =>
        let lcp := commonPrefixLen a.scopePath targetScopes
        if a.scopes.length > lcp then
          match a.scopes with
          | [] => [(.empty, .fault .malformedCore, σ)]
          | sc :: restScopes =>
            match sc.slots with
            | (_, aid) :: restSlots =>
              match killStack σ.mem aid with
              | .ok mem' =>
                [(killEffect aid, .transfer { a with scopes := { sc with slots := restSlots } :: restScopes } dst ks,
                  { σ with mem := mem' })]
              | .error f => [(killEffect aid, .fault f, σ)]
            | [] =>
              [(.empty, .transfer { a with scopes := restScopes } dst ks, σ)]
        else if targetScopes.length > lcp then
          match targetScopes[lcp]? with
          | none => [(.empty, .fault .malformedCore, σ)]
          | some sid =>
            match lookupScopeDef fdef sid with
            | none => [(.empty, .fault .malformedCore, σ)]
            | some sd => [(.empty, .enterScope a sid sd.decls [] dst ks sd.constDecls, σ)]
        else
          match dst with
          | .block pc => [(.empty, .stmt a pc ks, σ)]
          | .ret v =>
            match a.params with
            | (_, aid) :: restParams =>
              match killStack σ.mem aid with
              | .ok mem' =>
                [(killEffect aid, .transfer { a with params := restParams } dst ks,
                  { σ with mem := mem' })]
              | .error f => [(killEffect aid, .fault f, σ)]
            | [] => [(.empty, finish v ks, σ)]
  | .enterScope a sid rem created dst ks constDecls, σ =>
    match rem with
    | [] =>
      [(.empty, .transfer { a with scopes := ⟨sid, created⟩ :: a.scopes } dst ks, σ)]
    | (did, ty) :: rest =>
      match createStack σ.prog.tagEnv σ.mem ty (constDecls.contains did) with
      | .ok (aid, _, mem') =>
        [(allocEffect aid, .enterScope a sid rest ((did, aid) :: created) dst ks constDecls, { σ with mem := mem' })]
      | .error f => [(.empty, .fault f, σ)]
  | .bindParams fid rem created entry ks constParams, σ =>
    match rem with
    | [] =>
      [(.empty, .transfer ⟨some fid, [], created⟩ (.block entry) ks, σ)]
    | (did, ty, argV) :: rest =>
      match valAsLoaded? argV with
      | none => [(.empty, .fault .badCall, σ)]
      | some lv =>
        match createStack σ.prog.tagEnv σ.mem ty (constParams.contains did) with
        | .error f => [(.empty, .fault f, σ)]
        | .ok (aid, p, mem1) =>
          match storeObj σ.prog.tagEnv σ.cfg.strictAliasing mem1 p ty lv true with
          | .error f => [(.empty, .fault f, σ)]
          | .ok mem2 =>
            [(allocEffect aid, .bindParams fid rest ((did, aid) :: created) entry ks constParams, { σ with mem := mem2 })]
  | .resume k v ks, σ =>
    match k with
    | .expr a ki => stepResumeExpr a ki v ks σ
    | .stmt a ks' => stepResumeStmt a ks' v ks σ
    | .call _ => [({ seqTop := true }, finish v ks, σ)]
  | .unseq l r hl hr ks pl pr st?, σ =>
    match l, r with
    | .val v1, .val v2 =>
      let pendingAll := pl.union pr
      match st? with
      | some (_, τ) =>
        match valAsPtr? v1, valAsLoaded? v2 with
        | some p, some lv =>
          let eff := accessWriteEffect σ.prog.tagEnv p τ
          let effOut : Effect := { eff with pending := pendingAll.union eff.pending }
          if Footprint.conflicts { reads := [], writes := pendingAll.writes } eff.exposed then
            [(effOut, .fault .unsequenced, σ)]
          else
            match storeObj σ.prog.tagEnv σ.cfg.strictAliasing σ.mem p τ lv with
            | .ok mem' => [(effOut, finish (.loaded lv) ks, { σ with mem := mem' })]
            | .error f => [(effOut, .fault f, σ)]
        | _, _ => [(.empty, .fault .malformedCore, σ)]
      | none =>
        [({ pending := pendingAll }, finish (.tuple [v1, v2]) ks, σ)]
    | _, _ =>
      let leftActive := hasActiveCall l
      let rightActive := hasActiveCall r
      let leftSteps :=
        if rightActive then []
        else
          (stepsTagged l σ).map fun (d, l', σ') =>
            match l' with
            | .fault reason => (d, .fault reason, σ')
            | _ =>
              let exp := if leftActive || hasActiveCall l' then .empty else d.exposed
              let hl' := hl.union exp
              let pl' := if d.seqTop then .empty else pl.union d.pending
              if Footprint.conflicts hl' hr then
                (d, .fault .unsequenced, σ')
              else
                (d, .unseq l' r hl' hr ks pl' pr st?, σ')
      let rightSteps :=
        if leftActive then []
        else
          (stepsTagged r σ).map fun (d, r', σ') =>
            match r' with
            | .fault reason => (d, .fault reason, σ')
            | _ =>
              let exp := if rightActive || hasActiveCall r' then .empty else d.exposed
              let hr' := hr.union exp
              let pr' := if d.seqTop then .empty else pr.union d.pending
              if Footprint.conflicts hl hr' then
                (d, .fault .unsequenced, σ')
              else
                (d, .unseq l r' hl hr' ks pl pr' st?, σ')
      leftSteps ++ rightSteps
  | .monitor δ e ks, σ =>
    match e with
    | .val v => [(.empty, finish v ks, σ)]
    | .fault r => [(.empty, .fault r, σ)]
    | _ =>
      (stepsTagged e σ).map fun (d, e', σ') =>
        if δ.allowed d then
          (d, watchMonitor δ e' ks, σ')
        else
          (d, .fault .effectBound, σ')

/-- Unlabelled successor list (projection of `stepsTagged`). -/
def stepList (e : ExecExpr) (σ : State) : List (ExecExpr × State) :=
  (stepsTagged e σ).map Prod.snd

/-- Formal Iris `PrimStep` relation: literally membership in `stepList`. -/
def cPrimStep : ExecExpr × State → List Unit → ExecExpr × State × List ExecExpr → Prop
  | (e, σ), [], (e', σ', []) => (e', σ') ∈ stepList e σ
  | _, _, _ => False

def execToVal : ExecExpr → Option Val
  | .val v => some v
  | _ => none

-- =========================================================================
-- Direct Iris `Language` Instance & Definitional Step Agreement
-- =========================================================================

instance instPrimStepC11 : PrimStep ExecExpr State (List Unit) := ⟨cPrimStep⟩
instance instToValC11 : ToVal ExecExpr Val where
  toVal := execToVal
  ofVal := ExecExpr.val
  coe_of_toVal_eq_some {e v} h := by
    cases e <;> simp [execToVal] at h
    subst h; rfl
  toVal_coe _ := rfl

instance instLanguageC11 : Language ExecExpr State Unit Val where
  val_stuck {e σ obs e' σ' eₜ} h := by
    cases obs with
    | cons _ _ => exact False.elim h
    | nil =>
      cases eₜ with
      | cons _ _ => exact False.elim h
      | nil =>
        cases e <;> first
          | rfl
          | (simp [PrimStep.primStep, cPrimStep, stepList, stepsTagged] at h)

theorem primStep_iff_mem {e e' : ExecExpr} {σ σ' : State} :
    cPrimStep (e, σ) [] (e', σ', []) ↔ (e', σ') ∈ stepList e σ :=
  Iff.rfl

theorem val_no_steps (v : Val) (σ : State) : stepList (.val v) σ = [] := rfl

theorem fault_no_steps (r : FaultReason) (σ : State) : stepList (.fault r) σ = [] := rfl

theorem fault_stuck (r : FaultReason) (σ : State) : PrimStep.Stuck (ExecExpr.fault r, σ) := by
  refine ⟨rfl, ?_⟩
  intro obs e' σ' eₜ h
  cases obs with
  | cons _ _ => exact h
  | nil =>
    cases eₜ with
    | cons _ _ => exact h
    | nil => simp [PrimStep.primStep, cPrimStep, stepList, stepsTagged] at h

-- =========================================================================
-- Sequential Evaluation Context (`Language.Context (plug k)`)
-- =========================================================================

private theorem launchCall_plug (k : Frame) (a : Activation) (fnVal : Val)
    (sig? : Option (CType × List CType)) (vals : List Val) (ks : List Frame) (σ : State) :
    launchCall a fnVal sig? vals (ks ++ [k]) σ =
      (launchCall a fnVal sig? vals ks σ).map (fun (d, e', σ') => (d, plug k e', σ')) := by
  unfold launchCall
  repeat' first | split | simp [plug]

private theorem stepResumeExpr_plug (k : Frame) (a : Activation) (ki : EItem)
    (v : Val) (ks : List Frame) (σ : State) :
    stepResumeExpr a ki v (ks ++ [k]) σ =
      (stepResumeExpr a ki v ks σ).map (fun (d, e', σ') => (d, plug k e', σ')) := by
  cases ki <;> simp only [stepResumeExpr]
  all_goals
    repeat' first
      | split
      | exact launchCall_plug ..
      | simp [plug, finish_append_singleton]

private theorem stepResumeStmt_plug (k : Frame) (a : Activation) (ki : StmtCont)
    (v : Val) (ks : List Frame) (σ : State) :
    stepResumeStmt a ki v (ks ++ [k]) σ =
      (stepResumeStmt a ki v ks σ).map (fun (d, e', σ') => (d, plug k e', σ')) := by
  cases ki <;> simp only [stepResumeStmt]
  all_goals
    repeat' first
      | split
      | simp [plug]

theorem stepsTagged_plug_expr_resume (k : Frame) (e : ExecExpr) (σ : State)
    (htv : execToVal e = none) :
    stepsTagged (plug k e) σ =
      (stepsTagged e σ).map (fun (d, e', σ') => (d, plug k e', σ')) := by
  cases e with
  | val _ => cases htv
  | fault _ => rfl
  | expr a tm ks =>
    cases tm <;> simp only [plug, stepsTagged]
    all_goals
      repeat' first
        | split
        | simp [plug, finish_append_singleton, ExecExpr.unseqInit]
  | stmt a pc ks =>
    simp only [plug, stepsTagged]
    repeat' first | split | simp
  | transfer a dst ks =>
    simp only [plug, stepsTagged]
    repeat' first | split | simp [plug, finish_append_singleton]
  | enterScope a sid rem cr dst ks c =>
    cases rem <;> simp only [plug, stepsTagged]
    all_goals repeat' first | split | simp
  | bindParams fid rem cr en ks c =>
    cases rem <;> simp only [plug, stepsTagged]
    all_goals repeat' first | split | simp
  | resume k' v ks =>
    cases k' with
    | call _ => simp only [plug, stepsTagged, List.map_cons, List.map_nil, finish_append_singleton]
    | expr a ki => exact stepResumeExpr_plug k a ki v ks σ
    | stmt a ks' => exact stepResumeStmt_plug k a ks' v ks σ
  | unseq l r hl hr ks pl pr st? =>
    by_cases hboth : (∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)
    · rcases hboth with ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩
      cases st? with
      | none => simp [plug, stepsTagged, finish_append_singleton]
      | some p =>
        simp only [plug, stepsTagged]
        repeat' first | split | simp [plug, finish_append_singleton]
    · have hstep : ∀ ks', stepsTagged (.unseq l r hl hr ks' pl pr st?) σ =
          (if hasActiveCall r then [] else
            (stepsTagged l σ).map fun (d, l', σ') =>
              match l' with
              | .fault reason => (d, .fault reason, σ')
              | _ =>
                let exp := if hasActiveCall l || hasActiveCall l' then .empty else d.exposed
                let hl' := hl.union exp
                let pl' := if d.seqTop then .empty else pl.union d.pending
                if Footprint.conflicts hl' hr then (d, .fault .unsequenced, σ')
                else (d, .unseq l' r hl' hr ks' pl' pr st?, σ')) ++
          (if hasActiveCall l then [] else
            (stepsTagged r σ).map fun (d, r', σ') =>
              match r' with
              | .fault reason => (d, .fault reason, σ')
              | _ =>
                let exp := if hasActiveCall r || hasActiveCall r' then .empty else d.exposed
                let hr' := hr.union exp
                let pr' := if d.seqTop then .empty else pr.union d.pending
                if Footprint.conflicts hl hr' then (d, .fault .unsequenced, σ')
                else (d, .unseq l r' hl hr' ks' pl pr' st?, σ')) := by
        intro ks'
        cases l <;> cases r <;> try rfl
        exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hboth
      simp only [plug, hstep, List.map_append]
      congr 1
      · by_cases hR : hasActiveCall r = true
        · simp [hR]
        · simp only [hR, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro ⟨d, l', σ'⟩ _
          cases l' <;> dsimp only <;> first
            | rfl
            | (cases hc : Footprint.conflicts _ hr <;> simp only [↓reduceIte, Bool.false_eq_true])
      · by_cases hL : hasActiveCall l = true
        · simp [hL]
        · simp only [hL, Bool.false_eq_true, ↓reduceIte, List.map_map, Function.comp_def]
          apply List.map_congr_left
          intro ⟨d, r', σ'⟩ _
          cases r' <;> dsimp only <;> first
            | rfl
            | (cases hc : Footprint.conflicts hl _ <;> simp only [↓reduceIte, Bool.false_eq_true])
  | monitor δ inner ks =>
    by_cases hval : ∃ v, inner = .val v
    · obtain ⟨v, rfl⟩ := hval; simp [plug, stepsTagged, finish_append_singleton]
    · by_cases hflt : ∃ r, inner = .fault r
      · obtain ⟨r, rfl⟩ := hflt; simp [plug, stepsTagged]
      · have hstep : ∀ ks', stepsTagged (.monitor δ inner ks') σ =
            (stepsTagged inner σ).map fun (d, e', σ') =>
              if δ.allowed d then (d, watchMonitor δ e' ks', σ')
              else (d, .fault .effectBound, σ') := by
          intro ks'
          cases inner <;> try rfl
          · exact absurd ⟨_, rfl⟩ hflt
          · exact absurd ⟨_, rfl⟩ hval
        simp only [plug, hstep, List.map_map, Function.comp_def]
        apply List.map_congr_left
        intro ⟨d, e', σ'⟩ _
        dsimp only
        split
        · cases e' <;> simp [plug, watchMonitor, finish_append_singleton]
        · rfl

theorem stepList_plug (k : Frame) (e : ExecExpr) (σ : State) (htv : execToVal e = none) :
    stepList (plug k e) σ = (stepList e σ).map (fun (e', σ') => (plug k e', σ')) := by
  unfold stepList
  rw [stepsTagged_plug_expr_resume k e σ htv]
  simp [List.map_map, Function.comp_def]

instance instContextPlug (k : Frame) : Language.Context (plug k) where
  toVal_eq_none_fill {e} h := by
    cases e with
    | val v => simp [ToVal.toVal, execToVal] at h
    | fault _ => rfl
    | expr _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | stmt _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | transfer _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | enterScope _ _ _ _ _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | bindParams _ _ _ _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | resume _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | unseq _ _ _ _ _ _ _ _ => simp [ToVal.toVal, execToVal, plug]
    | monitor _ _ _ => simp [ToVal.toVal, execToVal, plug]
  primStep_fill {e σ obs e' σ' eₜ} h := by
    cases obs with
    | cons _ _ => exact False.elim h
    | nil =>
      cases eₜ with
      | cons _ _ => exact False.elim h
      | nil =>
        have htv : execToVal e = none := by
          have := Language.val_stuck h
          exact this
        change (e', σ') ∈ stepList e σ at h
        change (plug k e', σ') ∈ stepList (plug k e) σ
        rw [stepList_plug k e σ htv]
        exact List.mem_map_of_mem h
  primStep_fill_inv {e σ obs ke' σ' eₜ} htv h := by
    cases obs with
    | cons _ _ => exact False.elim h
    | nil =>
      cases eₜ with
      | cons _ _ => exact False.elim h
      | nil =>
        have htv' : execToVal e = none := htv
        change (ke', σ') ∈ stepList (plug k e) σ at h
        rw [stepList_plug k e σ htv'] at h
        obtain ⟨⟨e', σ''⟩, hmem, heq⟩ := List.mem_map.mp h
        cases heq
        exact ⟨e', rfl, hmem⟩

-- =========================================================================
-- `step_preserves_memWF` (Memory WF, `prog`, and `cfg` Preservation)
-- =========================================================================

theorem launchCall_preserves {a : Activation} {fnVal : Val} {sig? : Option (CType × List CType)}
    {vals : List Val} {ks : List Frame} {σ σ' : State} {d : Effect} {e' : ExecExpr}
    (hwf : MemWF σ.prog.tagEnv σ.mem)
    (hmem : (d, e', σ') ∈ launchCall a fnVal sig? vals ks σ) :
    σ'.prog = σ.prog ∧ σ'.cfg = σ.cfg ∧ MemWF σ.prog.tagEnv σ'.mem := by
  unfold launchCall at hmem
  repeat' first
    | (split at hmem)
    | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩)

theorem stepResumeExpr_preserves {a : Activation} {k : EItem} {v : Val} {ks : List Frame}
    {σ σ' : State} {d : Effect} {e' : ExecExpr}
    (hwf : MemWF σ.prog.tagEnv σ.mem)
    (hmem : (d, e', σ') ∈ stepResumeExpr a k v ks σ) :
    σ'.prog = σ.prog ∧ σ'.cfg = σ.cfg ∧ MemWF σ.prog.tagEnv σ'.mem := by
  cases k <;> simp only [stepResumeExpr] at hmem
  all_goals
    repeat' first
      | (exact launchCall_preserves hwf hmem)
      | (split at hmem)
      | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
         first
         | exact ⟨rfl, rfl, hwf⟩
         | exact ⟨rfl, rfl, MemWF_storeObj hwf ‹_›⟩
         | exact ⟨rfl, rfl, MemWF_freeHeap hwf ‹_›⟩
         | exact ⟨rfl, rfl, MemWF_memcpyBytes hwf ‹_›⟩
         | exact ⟨rfl, rfl, MemWF_memmoveBytes hwf ‹_›⟩)

theorem stepResumeStmt_preserves {a : Activation} {k : StmtCont} {v : Val} {ks : List Frame}
    {σ σ' : State} {d : Effect} {e' : ExecExpr}
    (hwf : MemWF σ.prog.tagEnv σ.mem)
    (hmem : (d, e', σ') ∈ stepResumeStmt a k v ks σ) :
    σ'.prog = σ.prog ∧ σ'.cfg = σ.cfg ∧ MemWF σ.prog.tagEnv σ'.mem := by
  cases k <;> simp only [stepResumeStmt] at hmem
  all_goals
    repeat' first
      | (split at hmem)
      | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
         first
         | exact ⟨rfl, rfl, hwf⟩
         | exact ⟨rfl, rfl, MemWF_storeObj hwf ‹_›⟩)

theorem stepsTagged_preserves_memWF {e e' : ExecExpr} {σ σ' : State} {d : Effect}
    (hwf : MemWF σ.prog.tagEnv σ.mem)
    (hmem : (d, e', σ') ∈ stepsTagged e σ) :
    σ'.prog = σ.prog ∧ σ'.cfg = σ.cfg ∧ MemWF σ.prog.tagEnv σ'.mem := by
  induction e generalizing e' d with
  | val _ => simp [stepsTagged] at hmem
  | fault _ => simp [stepsTagged] at hmem
  | expr a tm ks =>
    cases tm with
    | malloc plan? sz al =>
      simp only [stepsTagged] at hmem
      by_cases hsz0 : (sz == 0) = true
      · simp only [hsz0, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩
      · simp only [hsz0, Bool.false_eq_true, ↓reduceIte] at hmem
        cases hm : mallocHeap σ.prog.tagEnv σ.mem plan? sz al with
        | error f =>
          simp only [hm, List.mem_singleton, Prod.mk.injEq] at hmem
          rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩
        | ok res =>
          rcases res with ⟨aid, p, mem'⟩
          simp only [hm] at hmem
          by_cases hnd : σ.cfg.nondetMalloc = true
          · simp only [hnd, ↓reduceIte, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩
            · exact ⟨rfl, rfl, hwf⟩
            · exact ⟨rfl, rfl, MemWF_mallocHeap hwf hm⟩
          · simp only [hnd, Bool.false_eq_true, ↓reduceIte, List.mem_singleton, Prod.mk.injEq] at hmem
            rcases hmem with ⟨_, _, rfl⟩
            exact ⟨rfl, rfl, MemWF_mallocHeap hwf hm⟩
    | _ =>
      simp only [stepsTagged] at hmem
      repeat' first
        | (split at hmem)
        | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩)
  | stmt a pc ks =>
    simp only [stepsTagged] at hmem
    repeat' first
      | (split at hmem)
      | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩)
  | transfer a dst ks =>
    simp only [stepsTagged] at hmem
    repeat' first
      | (split at hmem)
      | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
         first
         | exact ⟨rfl, rfl, hwf⟩
         | exact ⟨rfl, rfl, MemWF_killStack hwf ‹_›⟩)
  | enterScope a sid rem cr dst ks c =>
    cases rem <;> simp only [stepsTagged] at hmem
    all_goals
      repeat' first
        | (split at hmem)
        | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
           first
           | exact ⟨rfl, rfl, hwf⟩
           | exact ⟨rfl, rfl, MemWF_createStack hwf ‹_›⟩)
  | bindParams fid rem cr en ks c =>
    cases rem <;> simp only [stepsTagged] at hmem
    all_goals
      repeat' first
        | (split at hmem)
        | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
           first
           | exact ⟨rfl, rfl, hwf⟩
           | exact ⟨rfl, rfl, MemWF_storeObj (MemWF_createStack hwf ‹_›) ‹_›⟩)
  | resume k v ks =>
    cases k with
    | call _ =>
      simp only [stepsTagged, List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩
    | expr a ki => exact stepResumeExpr_preserves hwf hmem
    | stmt a ks' => exact stepResumeStmt_preserves hwf hmem
  | unseq l r hl hr ks pl pr st? ihl ihr =>
    by_cases hboth : (∃ v1, l = .val v1) ∧ (∃ v2, r = .val v2)
    · rcases hboth with ⟨⟨v1, rfl⟩, ⟨v2, rfl⟩⟩
      cases st? with
      | none =>
        simp only [stepsTagged, List.mem_singleton, Prod.mk.injEq] at hmem
        rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩
      | some p =>
        simp only [stepsTagged] at hmem
        repeat' first
          | (split at hmem)
          | (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩;
             first
             | exact ⟨rfl, rfl, hwf⟩
             | exact ⟨rfl, rfl, MemWF_storeObj hwf ‹_›⟩)
    · have hstep : stepsTagged (.unseq l r hl hr ks pl pr st?) σ =
          (if hasActiveCall r then [] else
            (stepsTagged l σ).map fun (d, l', σ') =>
              match l' with
              | .fault reason => (d, .fault reason, σ')
              | _ =>
                let exp := if hasActiveCall l || hasActiveCall l' then .empty else d.exposed
                let hl' := hl.union exp
                let pl' := if d.seqTop then .empty else pl.union d.pending
                if Footprint.conflicts hl' hr then (d, .fault .unsequenced, σ')
                else (d, .unseq l' r hl' hr ks pl' pr st?, σ')) ++
          (if hasActiveCall l then [] else
            (stepsTagged r σ).map fun (d, r', σ') =>
              match r' with
              | .fault reason => (d, .fault reason, σ')
              | _ =>
                let exp := if hasActiveCall r || hasActiveCall r' then .empty else d.exposed
                let hr' := hr.union exp
                let pr' := if d.seqTop then .empty else pr.union d.pending
                if Footprint.conflicts hl hr' then (d, .fault .unsequenced, σ')
                else (d, .unseq l r' hl hr' ks pl pr' st?, σ')) := by
        cases l <;> cases r <;> try rfl
        exact absurd ⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩ hboth
      rw [hstep, List.mem_append] at hmem
      rcases hmem with hl' | hr'
      · split at hl'
        · cases hl'
        · obtain ⟨⟨dl, l', σl⟩, hlmem, hmap⟩ := List.mem_map.mp hl'
          cases l' <;> dsimp only at hmap
          all_goals repeat' first | (split at hmap) | (simp only [Prod.mk.injEq] at hmap; rcases hmap with ⟨_, _, rfl⟩; exact ihl hlmem)
      · split at hr'
        · cases hr'
        · obtain ⟨⟨dr, r', σr⟩, hrmem, hmap⟩ := List.mem_map.mp hr'
          cases r' <;> dsimp only at hmap
          all_goals repeat' first | (split at hmap) | (simp only [Prod.mk.injEq] at hmap; rcases hmap with ⟨_, _, rfl⟩; exact ihr hrmem)
  | monitor δ inner ks ih =>
    cases inner <;> simp only [stepsTagged] at hmem
    all_goals
      try (simp only [List.mem_singleton, Prod.mk.injEq] at hmem; rcases hmem with ⟨_, _, rfl⟩; exact ⟨rfl, rfl, hwf⟩)
      try (simp only [List.mem_map] at hmem;
           obtain ⟨⟨di, ei, σi⟩, himem, hmap⟩ := hmem;
           split at hmap <;> simp only [Prod.mk.injEq] at hmap <;> rcases hmap with ⟨_, _, rfl⟩ <;> exact ih himem)

theorem step_preserves_memWF {e e' : ExecExpr} {σ σ' : State}
    (hwf : MemWF σ.prog.tagEnv σ.mem)
    (hmem : (e', σ') ∈ stepList e σ) :
    σ'.prog = σ.prog ∧ σ'.cfg = σ.cfg ∧ MemWF σ.prog.tagEnv σ'.mem := by
  unfold stepList at hmem
  obtain ⟨⟨d, e'', σ''⟩, hdmem, heq⟩ := List.mem_map.mp hmem
  cases heq
  exact stepsTagged_preserves_memWF hwf hdmem

-- =========================================================================
-- Executable Multi-Step Helpers (used by CLI & Tests)
-- =========================================================================

inductive RunOutcome where
  | returned (v : Val) (σ : State)
  | faulted (reason : FaultReason) (σ : State)
  | stuck (e : ExecExpr) (σ : State)
  | outOfFuel (e : ExecExpr) (σ : State)

/-- Run following the first successor, cleanly distinguishing return, fault, stuck, and timeout. -/
def runFirst : Nat → ExecExpr → State → RunOutcome
  | _, .val v, σ => .returned v σ
  | _, .fault r, σ => .faulted r σ
  | 0, e, σ => .outOfFuel e σ
  | n + 1, e, σ =>
    match stepList e σ with
    | [] => .stuck e σ
    | (e', σ') :: _ => runFirst n e' σ'

/-- Helper checking whether any `.automatic` allocation remains live in `m`. -/
def hasLiveAutomatic (m : MemState) : Bool :=
  m.life.toList.any fun (aid, l) =>
    match aid, l with
    | .stack _, .live => true
    | _, _ => false

/-- Convenience constructor to invoke a named function from the top level. -/
def startCall (_prog : Program) (fnName : String) (args : List Val) : ExecExpr :=
  .expr Activation.empty (.call (.val (.ofPtr (.funPtr fnName))) (args.map Term.val)) []

end C11
