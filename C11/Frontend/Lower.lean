module

public import C11.Frontend.RawAST

@[expose] public section

/-!
# ISO C11 Frontend: Total Checked Lowering & `lower_ok_wf`

Defines the total, kernel-reducible lowering pass:
  `lower : RawTU → Except Diagnostic Program`

And the structural well-formedness theorem:
  `theorem lower_ok_wf : lower tu = .ok P → ProgramWF P`

All checking and lowering definitions are total and transparent inside
`@[expose] public section` so closed Lean `RawTU` fixtures reduce cleanly
in the kernel via `rfl`.
-/

namespace C11.Frontend

open C11 (TagEnv CType TagDef FieldDef BinOp UnOp IntType Qualifiers
  sizeof alignof computeStructLayoutQ computeUnionLayout lookupTag lookupField tInt inRange)
open C11 (DeclId FunId ScopeId BlockId Term Instr Block FunDef GlobalDef
  ScopeDef Program Config State MemState MemByte Val initState allocDeclared)

-- =========================================================================
-- List / Name Uniqueness Helpers
-- =========================================================================

def allUniqueStrings : List String → Bool
  | [] => true
  | s :: rest => !rest.contains s && allUniqueStrings rest

def allUniqueNats : List Nat → Bool
  | [] => true
  | n :: rest => !rest.contains n && allUniqueNats rest

theorem allUniqueStrings_eq_true_iff :
    allUniqueStrings ss = true ↔ ss.Nodup := by
  induction ss with
  | nil => simp [allUniqueStrings]
  | cons s rest ih =>
    simp only [allUniqueStrings, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, ih, List.nodup_cons]

theorem allUniqueNats_eq_true_iff :
    allUniqueNats ns = true ↔ ns.Nodup := by
  induction ns with
  | nil => simp [allUniqueNats]
  | cons n rest ih =>
    simp only [allUniqueNats, Bool.and_eq_true, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not, ih, List.nodup_cons]

-- =========================================================================
-- Tag & Type Checking (rejects by-value cycles, allows pointer recursion)
-- =========================================================================

/-- Direct by-value tag dependencies of a `CType` (pointers stop recursion). -/
def directValTagDeps : CType → List String
  | .struct tag => [tag]
  | .union tag => [tag]
  | .array elem _ => directValTagDeps elem
  | _ => []

/-- True iff `τ` is a complete object type (nonzero LP64 size in `te`). -/
def checkObjectType (te : TagEnv) (τ : CType) : Except Diagnostic Unit :=
  if sizeof te τ > 0 then .ok ()
  else .error (.mkErr "E_INCOMPLETE_TYPE" s!"type has zero or incomplete size: {repr τ}")

def checkValTagDeps (te : TagEnv) (fieldName : String) : List String → Except Diagnostic Unit
  | [] => .ok ()
  | dep :: rest =>
    match lookupTag te dep with
    | some _ => checkValTagDeps te fieldName rest
    | none =>
      .error (.mkErr "E_TAG_CYCLE_OR_MISSING"
        s!"by-value field '{fieldName}' references missing or later-defined tag '{dep}'")

def checkFieldList (te : TagEnv) : List RawField → Except Diagnostic Unit
  | [] => .ok ()
  | f :: rest =>
    match checkValTagDeps te f.name (directValTagDeps f.ty) with
    | .error e => .error e
    | .ok () =>
      if sizeof te f.ty == 0 then
        .error (.mkErr "E_INCOMPLETE_FIELD"
          s!"field '{f.name}' has incomplete or zero-sized type")
      else
        checkFieldList te rest

/-- Checks that every by-value tag reference in `fields` points to an already-defined
    tag in `te` (enforcing an explicit topological dependency order that rejects
    by-value cycles while permitting pointer-recursive structs/unions). -/
def checkFieldDeps (te : TagEnv) (fields : List RawField) : Except Diagnostic Unit :=
  if !allUniqueStrings (fields.map (·.name)) then
    .error (.mkErr "E_DUP_FIELD" "duplicate struct/union field name")
  else if fields.isEmpty then
    .error (.mkErr "E_EMPTY_TAG" "empty struct/union is rejected in strict C11 subset")
  else
    checkFieldList te fields

def checkTagsAux (acc : TagEnv) : List RawTagDef → Except Diagnostic TagEnv
  | [] => .ok acc.reverse
  | td :: rest =>
    if (lookupTag acc td.name).isSome then
      .error (.mkErr "E_DUP_TAG" s!"duplicate tag definition '{td.name}'")
    else
      match checkFieldDeps acc td.fields with
      | .error e => .error e
      | .ok () =>
        let tdef : TagDef :=
          if td.isUnion then
            computeUnionLayout acc (td.fields.map (fun f => (f.name, f.ty)))
          else
            computeStructLayoutQ acc (td.fields.map (fun f => (f.name, f.ty, f.isConst)))
        checkTagsAux ((td.name, tdef) :: acc) rest

/-- Validate tag definitions and recompute LP64 layouts in Lean. -/
def checkTags (tds : List RawTagDef) : Except Diagnostic TagEnv :=
  checkTagsAux [] tds

-- =========================================================================
-- Checked Expression Lowering (total structural recursion)
-- =========================================================================

def isKnownDecl (decls : List DeclId) (d : DeclId) : Bool :=
  decls.contains d

def lowerConstVal : RawExpr → Except Diagnostic LoadedVal
  | .span _ e => lowerConstVal e
  | .intLit τi n =>
    if inRange τi n then .ok (.specified (.int τi n))
    else .error (.mkErr "E_INT_RANGE" s!"integer literal {n} out of range for {repr τi}")
  | .nullLit _ => .ok (.specified (.ptr .null))
  | .constStruct fields => do
    let fvs ← lowerConstValList fields
    .ok (.specified (.struct fvs))
  | .constArray elems => do
    let evs ← lowerConstValList elems
    .ok (.specified (.array evs))
  | _ => .error (.mkErr "E_CONST_INIT" "expected constant initializer value")
where
  lowerConstValList : List RawExpr → Except Diagnostic (List LoadedVal)
    | [] => .ok []
    | e :: rest => do
      let v ← lowerConstVal e
      let vs ← lowerConstValList rest
      .ok (v :: vs)

def lowerExpr (te : TagEnv) (globalNames funNames : List String) (visible : List DeclId) :
    RawExpr → Except Diagnostic Term
  | .span _ e => lowerExpr te globalNames funNames visible e
  | .constStruct fields => do
    let lv ← lowerConstVal (.constStruct fields)
    .ok (.val (.loaded lv))
  | .constArray elems => do
    let lv ← lowerConstVal (.constArray elems)
    .ok (.val (.loaded lv))
  | .intLit τi n =>
    if inRange τi n then .ok (.val (.ofInt τi n))
    else .error (.mkErr "E_INT_RANGE" s!"integer literal {n} out of range for {repr τi}")
  | .nullLit _ => .ok (.val (.ofPtr .null))
  | .varAddr d =>
    if isKnownDecl visible d then .ok (.localAddr d)
    else .error (.mkErr "E_UNDECL_VAR" s!"undeclared or out-of-scope local DeclId {d}")
  | .globalAddr nm ty => do
    if !globalNames.contains nm then
      .error (.mkErr "E_UNDECL_GLOBAL" s!"undeclared global '{nm}'")
    checkObjectType te ty
    .ok (.globalAddr nm ty)
  | .funRef nm =>
    if funNames.contains nm then .ok (.val (.ofPtr (.funPtr nm)))
    else .error (.mkErr "E_UNDECL_FUN" s!"undeclared function '{nm}'")
  | .castInt dst e => do
    let e' ← lowerExpr te globalNames funNames visible e
    .ok (.convInt dst e')
  | .castPtr dst e => do
    let e' ← lowerExpr te globalNames funNames visible e
    .ok (.convPtr dst e')
  | .unOp op τi e => do
    let e' ← lowerExpr te globalNames funNames visible e
    .ok (.unOp op τi e')
  | .binOp op τi e1 e2 => do
    let e1' ← lowerExpr te globalNames funNames visible e1
    let e2' ← lowerExpr te globalNames funNames visible e2
    .ok (.binOp op τi e1' e2')
  | .ptrDiff e1 e2 => do
    let e1' ← lowerExpr te globalNames funNames visible e1
    let e2' ← lowerExpr te globalNames funNames visible e2
    .ok (.ptrDiff e1' e2')
  | .ptrCmp op e1 e2 => do
    let e1' ← lowerExpr te globalNames funNames visible e1
    let e2' ← lowerExpr te globalNames funNames visible e2
    .ok (.ptrCmp op e1' e2')
  | .arrayDecay e => do
    let e' ← lowerExpr te globalNames funNames visible e
    .ok (.arrayDecay e')
  | .arrayShift b i => do
    let b' ← lowerExpr te globalNames funNames visible b
    let i' ← lowerExpr te globalNames funNames visible i
    .ok (.arrayShift b' i')
  | .memberShift b tag fld => do
    match lookupField te tag fld with
    | none => .error (.mkErr "E_NO_FIELD" s!"tag '{tag}' has no field '{fld}'")
    | some _ =>
      let b' ← lowerExpr te globalNames funNames visible b
      .ok (.memberShift b' tag fld)
  | .load ty a => do
    checkObjectType te ty
    let a' ← lowerExpr te globalNames funNames visible a
    .ok (.load ty a')
  | .store ty a v => do
    checkObjectType te ty
    let a' ← lowerExpr te globalNames funNames visible a
    let v' ← lowerExpr te globalNames funNames visible v
    .ok (.store ty a' v')
  | .malloc plan? sz al => do
    if sz == 0 || al == 0 then
      .error (.mkErr "E_BAD_MALLOC" "malloc size and alignment must be positive")
    match plan? with
    | some ty =>
      checkObjectType te ty
      if sizeof te ty > sz || max 1 (alignof te ty) > al then
        .error (.mkErr "E_BAD_MALLOC_PLAN" "malloc plan type exceeds requested size/alignment")
    | none => pure ()
    .ok (.malloc plan? sz al)
  | .free p => do
    let p' ← lowerExpr te globalNames funNames visible p
    .ok (.free p')
  | .memcpy d s n => do
    let d' ← lowerExpr te globalNames funNames visible d
    let s' ← lowerExpr te globalNames funNames visible s
    .ok (.memcpy d' s' n)
  | .memmove d s n => do
    let d' ← lowerExpr te globalNames funNames visible d
    let s' ← lowerExpr te globalNames funNames visible s
    .ok (.memmove d' s' n)
  | .ite c t f => do
    let c' ← lowerExpr te globalNames funNames visible c
    let t' ← lowerExpr te globalNames funNames visible t
    let f' ← lowerExpr te globalNames funNames visible f
    .ok (.ite c' t' f')
  | .seq e1 e2 => do
    let e1' ← lowerExpr te globalNames funNames visible e1
    let e2' ← lowerExpr te globalNames funNames visible e2
    .ok (.seq e1' e2')
  | .unseq e1 e2 => do
    let e1' ← lowerExpr te globalNames funNames visible e1
    let e2' ← lowerExpr te globalNames funNames visible e2
    .ok (.unseq e1' e2')
  | .call fn args sig? => do
    let fn' ← lowerExpr te globalNames funNames visible fn
    let args' ← lowerExprList te globalNames funNames visible args
    .ok (.call fn' args' sig?)
where
  lowerExprList (te : TagEnv) (globalNames funNames : List String) (visible : List DeclId) :
      List RawExpr → Except Diagnostic (List Term)
    | [] => .ok []
    | e :: rest => do
      let e' ← lowerExpr te globalNames funNames visible e
      let rest' ← lowerExprList te globalNames funNames visible rest
      .ok (e' :: rest')

-- =========================================================================
-- Flat CFG Lowering (two-pass label collection + single-pass block emit)
-- =========================================================================

structure CfgState where
  blocks  : List Block := []
  scopes  : List ScopeDef := []
  labels  : List (String × BlockId) := []
  decls   : List DeclId := []
  nextSid : ScopeId := 1

def findLabel (ls : List (String × BlockId)) (name : String) : Option BlockId :=
  (ls.find? (fun p => p.1 == name)).map Prod.snd

def asDecl? : RawStmt → Option (DeclId × String × RawType × Option RawExpr × Bool)
  | .span _ s => asDecl? s
  | .decl did nm ty init? isConst => some (did, nm, ty, init?, isConst)
  | _ => none

def maxScopeId : RawStmt → ScopeId
  | .block sid ss => max sid (maxScopeIdList ss)
  | .span _ s => maxScopeId s
  | .ifStmt _ t e? => max (maxScopeId t) (match e? with | some e => maxScopeId e | none => 0)
  | .whileStmt _ b => maxScopeId b
  | .forStmt i? _ _ b => max (match i? with | some s => maxScopeId s | none => 0) (maxScopeId b)
  | .labelStmt _ b => maxScopeId b
  | _ => 0
where
  maxScopeIdList : List RawStmt → ScopeId
    | [] => 0
    | s :: rest => max (maxScopeId s) (maxScopeIdList rest)

def collectLabels : RawStmt → List String
  | .skip => []
  | .span _ s => collectLabels s
  | .block _ ss => collectLabelsList ss
  | .decl _ _ _ _ _ => []
  | .expr _ => []
  | .ifStmt _ t e? =>
    collectLabels t ++ match e? with | some e => collectLabels e | none => []
  | .whileStmt _ b => collectLabels b
  | .forStmt i? _ _ b =>
    (match i? with | some s => collectLabels s | none => []) ++ collectLabels b
  | .returnStmt _ => []
  | .breakStmt => []
  | .continueStmt => []
  | .labelStmt l b => l :: collectLabels b
  | .gotoStmt _ => []
where
  collectLabelsList : List RawStmt → List String
    | [] => []
    | s :: rest => collectLabels s ++ collectLabelsList rest

def allocPlaceholder (st : CfgState) (scopePath : List ScopeId) : BlockId × CfgState :=
  let bid := st.blocks.length
  let placeholder : Block := { scopes := scopePath, instr := .ret none }
  (bid, { st with blocks := st.blocks ++ [placeholder] })

def setBlock (st : CfgState) (bid : BlockId) (b : Block) : CfgState :=
  { st with blocks := st.blocks.set bid b }

def addScopeDecl (scopes : List ScopeDef) (sid : ScopeId) (d : DeclId) (τ : CType)
    (isConst : Bool := false) : List ScopeDef :=
  match scopes with
  | [] => [{ id := sid, decls := [(d, τ)], constDecls := if isConst then [d] else [] }]
  | sd :: rest =>
    if sd.id == sid then
      { sd with
        decls := sd.decls ++ [(d, τ)]
        constDecls := if isConst then sd.constDecls ++ [d] else sd.constDecls } :: rest
    else sd :: addScopeDecl rest sid d τ isConst

def ensureScope (scopes : List ScopeDef) (sid : ScopeId) : List ScopeDef :=
  if scopes.any (fun sd => sd.id == sid) then scopes
  else scopes ++ [{ id := sid, decls := [] }]

def allocLabels (scopePath : List ScopeId) (st : CfgState) :
    List String → Except Diagnostic CfgState
  | [] => .ok st
  | lbl :: rest => do
    if (findLabel st.labels lbl).isSome then
      .error (.mkErr "E_DUP_LABEL" s!"duplicate label '{lbl}'")
    let (bid, st1) := allocPlaceholder st scopePath
    allocLabels scopePath { st1 with labels := (lbl, bid) :: st1.labels } rest

def setBlockScopes (st : CfgState) (bid : BlockId) (scopePath : List ScopeId) : CfgState :=
  match st.blocks[bid]? with
  | none => st
  | some b => setBlock st bid { b with scopes := scopePath }

def rawStmtFuel : RawStmt → Nat
  | .block _ ss => 1 + rawStmtListFuel ss
  | .ifStmt _ t none => 1 + rawStmtFuel t
  | .ifStmt _ t (some e) => 1 + rawStmtFuel t + rawStmtFuel e
  | .whileStmt _ b => 1 + rawStmtFuel b
  | .forStmt none _ _ b => 1 + rawStmtFuel b
  | .forStmt (some i) _ _ b => 1 + rawStmtFuel i + rawStmtFuel b
  | .labelStmt _ b => 1 + rawStmtFuel b
  | .span _ b => 1 + rawStmtFuel b
  | _ => 1
where
  rawStmtListFuel : List RawStmt → Nat
    | [] => 1
    | s :: rest => 1 + rawStmtFuel s + rawStmtListFuel rest

mutual
def lowerStmtToCfgFuel (te : TagEnv) (globalNames funNames : List String)
    (fuel : Nat) (scopePath : List ScopeId) (visible : List DeclId)
    (breakTgt contTgt : Option BlockId) (nextBlock : BlockId)
    (st : CfgState) (s : RawStmt) : Except Diagnostic (BlockId × CfgState) :=
  match fuel with
  | 0 => .error (.mkErr "E_INTERNAL_FUEL" "statement lowering fuel exhausted")
  | fuel + 1 =>
    match s with
    | .skip => .ok (nextBlock, st)
    | .span _ s' => lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st s'
    | .expr e => do
      let e' ← lowerExpr te globalNames funNames visible e
      let bid := st.blocks.length
      let blk : Block := { scopes := scopePath, instr := .eval e' nextBlock }
      .ok (bid, { st with blocks := st.blocks ++ [blk] })
    | .decl did _ ty init? isConst => do
      checkObjectType te ty
      if st.decls.contains did then
        .error (.mkErr "E_DUP_DECL" s!"duplicate local DeclId {did}")
      let sid :=
        match scopePath.getLast? with
        | some s => s
        | none   => 0
      let st1 : CfgState := { st with
        scopes := addScopeDecl (ensureScope st.scopes sid) sid did ty isConst
        decls  := did :: st.decls }
      match init? with
      | none => .ok (nextBlock, st1)
      | some ie => do
        let ie' ← lowerExpr te globalNames funNames (did :: visible) ie
        let bid := st1.blocks.length
        let blk : Block := { scopes := scopePath, instr := .init did ie' nextBlock }
        .ok (bid, { st1 with blocks := st1.blocks ++ [blk] })
    | .returnStmt val? => do
      let v' ← match val? with
        | none => .ok none
        | some e => do .ok (some (← lowerExpr te globalNames funNames visible e))
      let bid := st.blocks.length
      let blk : Block := { scopes := scopePath, instr := .ret v' }
      .ok (bid, { st with blocks := st.blocks ++ [blk] })
    | .breakStmt =>
      match breakTgt with
      | some tgt => .ok (tgt, st)
      | none => .error (.mkErr "E_BAD_BREAK" "`break` outside loop")
    | .continueStmt =>
      match contTgt with
      | some tgt => .ok (tgt, st)
      | none => .error (.mkErr "E_BAD_CONTINUE" "`continue` outside loop")
    | .gotoStmt lbl =>
      match findLabel st.labels lbl with
      | some tgt => .ok (tgt, st)
      | none => .error (.mkErr "E_UNKNOWN_LABEL" s!"unknown goto label '{lbl}'")
    | .labelStmt lbl body => do
      let some lbid := findLabel st.labels lbl
        | .error (.mkErr "E_UNKNOWN_LABEL" s!"internal: unallocated label '{lbl}'")
      let (bodyEntry, st1) ← lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st body
      let st2 := setBlock st1 lbid { scopes := scopePath, instr := .jump bodyEntry }
      .ok (lbid, st2)
    | .block sid ss => do
      if scopePath.contains sid then
        .error (.mkErr "E_DUP_SCOPE" s!"duplicate enclosing ScopeId {sid}")
      let st0 : CfgState := { st with scopes := ensureScope st.scopes sid }
      let innerPath := scopePath ++ [sid]
      lowerStmtSeqFuel te globalNames funNames fuel innerPath visible breakTgt contTgt nextBlock st0 ss
    | .ifStmt cond t e? => do
      let c' ← lowerExpr te globalNames funNames visible cond
      let (tEntry, st1) ← lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st t
      let (fEntry, st2) ← match e? with
        | none => .ok (nextBlock, st1)
        | some e => lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st1 e
      let bid := st2.blocks.length
      let blk : Block := { scopes := scopePath, instr := .branch c' tEntry fEntry }
      .ok (bid, { st2 with blocks := st2.blocks ++ [blk] })
    | .whileStmt cond body => do
      let c' ← lowerExpr te globalNames funNames visible cond
      let (hdrId, st1) := allocPlaceholder st scopePath
      let (bodyEntry, st2) ← lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible (some nextBlock) (some hdrId) hdrId st1 body
      let st3 := setBlock st2 hdrId { scopes := scopePath, instr := .branch c' bodyEntry nextBlock }
      .ok (hdrId, st3)
    | .forStmt init? cond? step? body => do
      -- Allocate a fresh non-colliding loop scope so C11 `for (int i = ...; ...)` is scoped to the loop.
      let loopSid := st.nextSid
      let loopPath := scopePath ++ [loopSid]
      let st0 : CfgState := { st with
        scopes := ensureScope st.scopes loopSid
        nextSid := loopSid + 1 }
      let (hdrId, st1) := allocPlaceholder st0 loopPath
      -- Lower `init?` FIRST inside `loopPath`, recording any declaration into `loopVisible`.
      let (initEntry, loopVisible, st2) ← match init? with
        | none => .ok (hdrId, visible, st1)
        | some is =>
          match asDecl? is with
          | some (did, _nm, ty, initExpr?, isConst) => do
            checkObjectType te ty
            if st1.decls.contains did then
              .error (.mkErr "E_DUP_DECL" s!"duplicate local DeclId {did}")
            let stDecl : CfgState := { st1 with
              scopes := addScopeDecl (ensureScope st1.scopes loopSid) loopSid did ty isConst
              decls  := did :: st1.decls }
            let vis' := did :: visible
            match initExpr? with
            | none => .ok (hdrId, vis', stDecl)
            | some ie => do
              let ie' ← lowerExpr te globalNames funNames vis' ie
              let ibid := stDecl.blocks.length
              let blk : Block := { scopes := loopPath, instr := .init did ie' hdrId }
              .ok (ibid, vis', { stDecl with blocks := stDecl.blocks ++ [blk] })
          | none => do
            let (ie, stInit) ← lowerStmtToCfgFuel te globalNames funNames fuel loopPath visible breakTgt contTgt hdrId st1 is
            .ok (ie, visible, stInit)
      let (stepEntry, st3) ← match step? with
        | none => .ok (hdrId, st2)
        | some se => do
          let se' ← lowerExpr te globalNames funNames loopVisible se
          let sbid := st2.blocks.length
          .ok (sbid, { st2 with blocks := st2.blocks ++ [{ scopes := loopPath, instr := .eval se' hdrId }] })
      let (bodyEntry, st4) ← lowerStmtToCfgFuel te globalNames funNames fuel loopPath loopVisible (some nextBlock) (some stepEntry) stepEntry st3 body
      let st5 ← match cond? with
        | none => .ok (setBlock st4 hdrId { scopes := loopPath, instr := .jump bodyEntry })
        | some ce => do
          let ce' ← lowerExpr te globalNames funNames loopVisible ce
          .ok (setBlock st4 hdrId { scopes := loopPath, instr := .branch ce' bodyEntry nextBlock })
      .ok (initEntry, st5)
termination_by structural fuel

def lowerStmtSeqFuel (te : TagEnv) (globalNames funNames : List String)
    (fuel : Nat) (scopePath : List ScopeId) (visible : List DeclId)
    (breakTgt contTgt : Option BlockId) (nextBlock : BlockId)
    (st : CfgState) (ss : List RawStmt) : Except Diagnostic (BlockId × CfgState) :=
  match fuel with
  | 0 => .error (.mkErr "E_INTERNAL_FUEL" "statement lowering fuel exhausted")
  | fuel + 1 =>
    match ss with
    | [] => .ok (nextBlock, st)
    | [s] => lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st s
    | s :: rest =>
      match asDecl? s with
      | some (did, _nm, ty, init?, isConst) => do
        checkObjectType te ty
        if st.decls.contains did then
          .error (.mkErr "E_DUP_DECL" s!"duplicate local DeclId {did}")
        let sid :=
          match scopePath.getLast? with
          | some s => s
          | none   => 0
        let st1 : CfgState := { st with
          scopes := addScopeDecl (ensureScope st.scopes sid) sid did ty isConst
          decls  := did :: st.decls }
        let vis1 := did :: visible
        let (restEntry, st2) ← lowerStmtSeqFuel te globalNames funNames fuel scopePath vis1 breakTgt contTgt nextBlock st1 rest
        match init? with
        | none => .ok (restEntry, st2)
        | some ie => do
          let ie' ← lowerExpr te globalNames funNames vis1 ie
          let bid := st2.blocks.length
          let blk : Block := { scopes := scopePath, instr := .init did ie' restEntry }
          .ok (bid, { st2 with blocks := st2.blocks ++ [blk] })
      | none => do
        let (restEntry, st1) ← lowerStmtSeqFuel te globalNames funNames fuel scopePath visible breakTgt contTgt nextBlock st rest
        lowerStmtToCfgFuel te globalNames funNames fuel scopePath visible breakTgt contTgt restEntry st1 s
termination_by structural fuel
end

def lowerStmtToCfg (te : TagEnv) (globalNames funNames : List String)
    (scopePath : List ScopeId) (visible : List DeclId)
    (breakTgt contTgt : Option BlockId) (nextBlock : BlockId)
    (st : CfgState) (s : RawStmt) : Except Diagnostic (BlockId × CfgState) :=
  lowerStmtToCfgFuel te globalNames funNames (rawStmtFuel s + 1)
    scopePath visible breakTgt contTgt nextBlock st s

-- =========================================================================
-- Structural Well-Formedness (`ProgramWF`) & Proof-Carrying Check
-- =========================================================================

def instrTargetsOK (numBlocks : Nat) : Instr → Bool
  | .eval _ next => next < numBlocks
  | .init _ _ next => next < numBlocks
  | .branch _ y n => y < numBlocks && n < numBlocks
  | .jump dst => dst < numBlocks
  | .ret _ => true

def blockScopesOK (scopes : List ScopeDef) (b : Block) : Bool :=
  b.scopes.all (fun sid => scopes.any (fun sd => sd.id == sid))

def funDefWFBool (te : TagEnv) (f : FunDef) : Bool :=
  f.entry < f.blocks.length &&
  f.blocks.all (fun b => instrTargetsOK f.blocks.length b.instr && blockScopesOK f.scopes b) &&
  f.params.all (fun p => sizeof te p.2 > 0) &&
  f.scopes.all (fun sd => sd.decls.all (fun d => sizeof te d.2 > 0))

def globalWFBool (te : TagEnv) (g : GlobalDef) : Bool :=
  let sz := sizeof te g.ty
  sz > 0 && (g.initBytes.isEmpty || g.initBytes.length == sz)

def programWFBool (P : Program) : Bool :=
  allUniqueStrings (P.globals.map (·.name)) &&
  allUniqueStrings (P.funs.map (·.name)) &&
  P.globals.all (globalWFBool P.tagEnv) &&
  P.funs.all (funDefWFBool P.tagEnv)

/-- Structural well-formedness invariant guaranteed by `lower_ok_wf`. -/
structure ProgramWF (P : Program) : Prop where
  uniqueGlobals : (P.globals.map (·.name)).Nodup
  uniqueFuns    : (P.funs.map (·.name)).Nodup
  globals_ok    : ∀ g ∈ P.globals,
    sizeof P.tagEnv g.ty > 0 ∧ (g.initBytes.isEmpty = true ∨ g.initBytes.length = sizeof P.tagEnv g.ty)
  entry_ok      : ∀ f ∈ P.funs, f.entry < f.blocks.length
  targets_ok    : ∀ f ∈ P.funs, ∀ b ∈ f.blocks, instrTargetsOK f.blocks.length b.instr = true
  scopes_ok     : ∀ f ∈ P.funs, ∀ b ∈ f.blocks, blockScopesOK f.scopes b = true
  params_ok     : ∀ f ∈ P.funs, ∀ p ∈ f.params, sizeof P.tagEnv p.2 > 0
  locals_ok     : ∀ f ∈ P.funs, ∀ sd ∈ f.scopes, ∀ d ∈ sd.decls, sizeof P.tagEnv d.2 > 0

theorem programWF_of_bool {P : Program} (h : programWFBool P = true) : ProgramWF P := by
  unfold programWFBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨⟨hug, huf⟩, hgl⟩, hfn⟩ := h
  refine {
    uniqueGlobals := allUniqueStrings_eq_true_iff.mp hug
    uniqueFuns := allUniqueStrings_eq_true_iff.mp huf
    globals_ok := ?_
    entry_ok := ?_
    targets_ok := ?_
    scopes_ok := ?_
    params_ok := ?_
    locals_ok := ?_
  }
  · intro g hg
    have h1 := hgl g hg
    unfold globalWFBool at h1
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    exact h1
  · intro f hf
    have h1 := hfn f hf
    unfold funDefWFBool at h1
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    exact h1.1.1.1
  · intro f hf b hb
    have h1 := hfn f hf
    unfold funDefWFBool at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    exact (h1.1.1.2 b hb).1
  · intro f hf b hb
    have h1 := hfn f hf
    unfold funDefWFBool at h1
    simp only [Bool.and_eq_true, List.all_eq_true] at h1
    exact (h1.1.1.2 b hb).2
  · intro f hf p hp
    have h1 := hfn f hf
    unfold funDefWFBool at h1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    exact h1.1.2 p hp
  · intro f hf sd hsd d hd
    have h1 := hfn f hf
    unfold funDefWFBool at h1
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h1
    exact h1.2 sd hsd d hd

-- =========================================================================
-- Top-Level Checked Lowering
-- =========================================================================

def checkParamTypes (te : TagEnv) : List RawParam → Except Diagnostic Unit
  | [] => .ok ()
  | p :: rest =>
    match checkObjectType te p.ty with
    | .error e => .error e
    | .ok () => checkParamTypes te rest

def lowerFun (te : TagEnv) (globalNames funNames : List String) (rf : RawFun) :
    Except Diagnostic FunDef :=
  if !allUniqueNats (rf.params.map (·.declId)) then
    .error (.mkErr "E_DUP_PARAM" s!"duplicate parameter DeclId in function '{rf.name}'")
  else
    match checkParamTypes te rf.params with
    | .error e => .error e
    | .ok () =>
      match rf.body? with
      | none => .error (.mkErr "E_NO_BODY" s!"extern function '{rf.name}' has no body to lower")
      | some body =>
        let retInstr : Instr :=
          if rf.name == "main" && rf.retTy == .int tInt then
            .ret (some (.val (.ofInt tInt 0)))
          else
            .ret none
        let paramDecls := rf.params.map (·.declId)
        let initSt : CfgState := {
          blocks  := [{ scopes := [], instr := retInstr }]
          scopes  := []
          labels  := []
          decls   := paramDecls
          nextSid := maxScopeId body + 1 }
        let retBlock : BlockId := 0
        let labelNames := collectLabels body
        match allocLabels [] initSt labelNames with
        | .error e => .error e
        | .ok stWithLabels =>
          match lowerStmtToCfg te globalNames funNames [] paramDecls none none retBlock stWithLabels body with
          | .error e => .error e
          | .ok (entry, stFinal) =>
            .ok {
              name        := rf.name
              retTy       := rf.retTy
              params      := rf.params.map (fun p => (p.declId, p.ty))
              entry
              blocks      := stFinal.blocks
              scopes      := stFinal.scopes
              constParams := (rf.params.filter (·.isConst)).map (·.declId)
            }

def lowerGlobal (te : TagEnv) (rg : RawGlobal) : Except Diagnostic GlobalDef := do
  checkObjectType te rg.ty
  let sz := sizeof te rg.ty
  if !rg.initBytes.isEmpty && rg.initBytes.length != sz then
    .error (.mkErr "E_BAD_GLOBAL_INIT"
      s!"global '{rg.name}' initializer has {rg.initBytes.length} bytes, expected {sz}")
  .ok {
    name      := rg.name
    ty        := rg.ty
    initBytes := rg.initBytes.map MemByte.byte
    readOnly  := rg.readOnly
  }

/-- Total checked lowering from `RawTU` to CFG `Program`. -/
def lower (tu : RawTU) : Except Diagnostic Program :=
  if tu.schema != 2 then
    .error (.mkErr "E_SCHEMA" s!"unsupported RawTU schema {tu.schema}, expected 2")
  else if tu.target != "x86_64-linux-gnu" then
    .error (.mkErr "E_TARGET" s!"unsupported target '{tu.target}', expected 'x86_64-linux-gnu'")
  else
    match checkTags tu.tags with
    | .error e => .error e
    | .ok te =>
      match tu.globals.mapM (lowerGlobal te) with
      | .error e => .error e
      | .ok globals =>
        let globalNames := tu.globals.map (·.name)
        let funNames := tu.funs.map (·.name)
        match tu.funs.mapM (lowerFun te globalNames funNames) with
        | .error e => .error e
        | .ok funs =>
          let prog : Program := { tagEnv := te, globals, funs }
          if programWFBool prog = true then
            .ok prog
          else
            .error (.mkErr "E_INTERNAL_WF" "lowered program failed structural well-formedness check")

/-- Soundness of checked lowering: any accepted program satisfies `ProgramWF`. -/
theorem lower_ok_wf {tu : RawTU} {P : Program} (h : lower tu = .ok P) : ProgramWF P := by
  unfold lower at h
  split at h
  · cases h
  · split at h
    · cases h
    · cases ht : checkTags tu.tags with
      | error e => rw [ht] at h; cases h
      | ok te =>
        rw [ht] at h; dsimp only at h
        cases hg : tu.globals.mapM (lowerGlobal te) with
        | error e => rw [hg] at h; cases h
        | ok globals =>
          rw [hg] at h; dsimp only at h
          cases hf : tu.funs.mapM (lowerFun te (tu.globals.map (·.name)) (tu.funs.map (·.name))) with
          | error e => rw [hf] at h; cases h
          | ok funs =>
            rw [hf] at h; dsimp only at h
            split at h
            · injection h with hP
              rw [← hP]
              exact programWF_of_bool ‹_›
            · cases h

/-- Every global in a well-formed program can be allocated successfully in `initState`. -/
private theorem foldlM_allocGlobals_ok {te : TagEnv} {gs : List GlobalDef} {m : MemState}
    (hnodup : (gs.map (·.name)).Nodup)
    (hfresh : ∀ g ∈ gs, m.info.get? (.global g.name) = none)
    (hsz : ∀ g ∈ gs, sizeof te g.ty > 0 ∧
      (g.initBytes.isEmpty = true ∨ g.initBytes.length = sizeof te g.ty)) :
    ∃ m', gs.foldlM (fun acc g =>
      let sz := sizeof te g.ty
      let bytes := if g.initBytes.isEmpty then List.replicate sz (.byte 0) else g.initBytes
      allocDeclared te acc (.global g.name) .static g.ty bytes g.readOnly) m = .ok m' := by
  induction gs generalizing m with
  | nil => exact ⟨m, rfl⟩
  | cons g rest ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnodup
    obtain ⟨hnotIn, hrestNd⟩ := hnodup
    have hgFresh : m.info.get? (.global g.name) = none := hfresh g (by simp)
    have ⟨hgSz, hgLen⟩ := hsz g (by simp)
    have hbytesLen : (if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (MemByte.byte 0) else g.initBytes).length = sizeof te g.ty := by
      split
      · simp
      · rename_i hne
        rcases hgLen with hemp | heq
        · simp [hemp] at hne
        · exact heq
    have hszNe : (sizeof te g.ty == 0) = false := by cases hs : sizeof te g.ty <;> simp_all
    have hstep : allocDeclared te m (.global g.name) .static g.ty
        (if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (MemByte.byte 0) else g.initBytes) g.readOnly =
        .ok { m with
          heap      := C11.writeBytesToHeap m.heap (.global g.name) 0
            (if g.initBytes.isEmpty then List.replicate (sizeof te g.ty) (MemByte.byte 0) else g.initBytes)
          info      := m.info.insert (.global g.name)
            { duration := .static, origin := .declared g.ty, size := sizeof te g.ty,
              align := max 1 (alignof te g.ty), readOnly := g.readOnly }
          life      := m.life.insert (.global g.name) .live
          effective := m.effective.insert (.global g.name) (.declared g.ty) } := by
      unfold allocDeclared
      have hdur : allocMatchesDuration (.global g.name) .static := trivial
      rw [ite_eq_right (by simp [hdur])]
      rw [ite_eq_right (by rw [hgFresh]; simp)]
      simp only [hszNe, hbytesLen, bne_self_eq_false, Bool.or_false, Bool.false_eq_true, ↓reduceIte]
    simp only [List.foldlM_cons, bind, Except.bind]
    rw [hstep]
    apply ih hrestNd
    · intro g' hg'
      have hne : g.name ≠ g'.name := fun heq => hnotIn ⟨g', hg', heq.symm⟩
      rw [C11.ext_get?_insert_ne _ _ (by intro h; injection h with hname; exact hne hname)]
      exact hfresh g' (by simp [hg'])
    · intro g' hg'
      exact hsz g' (by simp [hg'])

theorem initState_ok_of_programWF {P : Program} {cfg : Config} (hwf : ProgramWF P) :
    ∃ σ₀, initState P cfg = .ok σ₀ := by
  have ⟨m', hm'⟩ := foldlM_allocGlobals_ok (m := MemState.empty) hwf.uniqueGlobals
    (fun _ _ => rfl) hwf.globals_ok
  refine ⟨{ prog := P, cfg, mem := m' }, ?_⟩
  unfold initState
  rw [hm']
  rfl

end C11.Frontend
