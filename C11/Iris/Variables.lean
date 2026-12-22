module

public import C11.Iris.Resources

@[expose] public section

/-!
# Bundled Stack Variables (Parameters & Locals) for C11 + Iris

Unifies parameters and local variables into one `Slot` descriptor and pairs
lifetime ownership (`SlotLife`) with value ownership (`VarPts`). Supports both
mutable and `const`-qualified stack allocations.
-/

namespace C11.IrisLogic

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType TagEnv DeclId AllocId AllocMeta EffTypeState FunId FunDef ScopeId
  Activation LiveScope Target Frame ExecExpr Val LoadedVal MemByte
  sizeof alignof encodeObj valAsLoaded? initialDeclaredPtr lookupFunById lookupDeclType lookupSlot
  commonPrefixLen)

/-- Pure descriptor of a live automatic (stack) variable slot. -/
structure Slot where
  did : DeclId
  aid : AllocId
  ty  : CType
  ro  : Bool
  deriving Repr

/-- Allocation metadata associated with a stack `Slot`. -/
def Slot.meta (s : Slot) (te : TagEnv) : AllocMeta :=
  { duration := .automatic
    origin   := .declared s.ty
    size     := sizeof te s.ty
    align    := max 1 (alignof te s.ty)
    readOnly := s.ro }

/-- Memory `Place` associated with a stack `Slot`. -/
def Slot.place (s : Slot) (te : TagEnv) : Place :=
  ⟨initialDeclaredPtr s.aid s.ty, s.meta te, .declared s.ty⟩

section VariablePreds

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {s : Stuckness} {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

/-- Exclusive lifetime token + metadata for a stack `Slot` (never fractional). -/
def SlotLife (sl : Slot) : IProp GF := iprop(
  ⌜0 < sizeof G.prog.tagEnv sl.ty⌝ ∗
  allocInfo sl.aid (sl.meta G.prog.tagEnv) ∗
  lifePts sl.aid (.own 1) .live)

/-- Value ownership for a stack `Slot`: `Writable` if mutable, `PointsTo` (share 1) if `const`. -/
def VarPts (sl : Slot) (v : LoadedVal) : IProp GF :=
  let x := sl.place G.prog.tagEnv
  if sl.ro then
    PointsTo x.am x.eff x.ptr sl.ty 1 v
  else
    Writable x sl.ty v

/-- Full bundled ownership of an initialized stack variable (`SlotLife ∗ VarPts`). -/
def Var (sl : Slot) (v : LoadedVal) : IProp GF :=
  iprop(SlotLife sl ∗ VarPts sl v)

/-- Bundled ownership of an uninitialized stack variable (`SlotLife ∗ Slice`). -/
def VarRaw (sl : Slot) : IProp GF :=
  iprop(SlotLife sl ∗
    Slice sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty)
      (List.replicate (sizeof G.prog.tagEnv sl.ty) .unspec))

/-- Split/merge `Var` into its exclusive lifetime token and its value ownership. -/
theorem Var_split_merge (sl : Slot) (v : LoadedVal) :
    Var (GF := GF) sl v ⊣⊢ SlotLife sl ∗ VarPts sl v := .rfl

/-- Fractional remainder of a `Var` (keeps `SlotLife` and `StoreOK`/writability if mutable
    while loaning out read-only `PointsTo` shares during compositional evaluation). -/
def VarFrac (sl : Slot) (q : Qp) (v : LoadedVal) : IProp GF :=
  let x := sl.place G.prog.tagEnv
  iprop(SlotLife sl ∗
    if sl.ro then
      PointsTo x.am x.eff x.ptr sl.ty q v
    else
      WritableFrac x sl.ty q v)

theorem varFrac_split_half (sl : Slot) (q : Qp) (v : LoadedVal) :
    VarFrac (GF := GF) sl q v ⊣⊢
      VarFrac sl (Qp.half q) v ∗
      PointsTo (sl.place G.prog.tagEnv).am (sl.place G.prog.tagEnv).eff
        (sl.place G.prog.tagEnv).ptr sl.ty (Qp.half q) v := by
  unfold VarFrac
  cases hro : sl.ro
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := writableFrac_split_half (GF := GF) (sl.place G.prog.tagEnv) sl.ty q v
    constructor
    · iintro ⟨Hl, Hw⟩
      icases h.mp $$ Hw with ⟨Hw1, Hp2⟩
      isplitl [Hl Hw1]; · iframe Hl Hw1
      · iexact Hp2
    · iintro ⟨⟨Hl, Hw1⟩, Hp2⟩
      iframe Hl
      iapply h.mpr; iframe Hw1 Hp2
  · simp only [↓reduceIte]
    have h := pt_split_half (GF := GF) (sl.place G.prog.tagEnv).am (sl.place G.prog.tagEnv).eff
      (sl.place G.prog.tagEnv).ptr sl.ty q v
    constructor
    · iintro ⟨Hl, Hp⟩
      icases h.mp $$ Hp with ⟨Hp1, Hp2⟩
      isplitl [Hl Hp1]; · iframe Hl Hp1
      · iexact Hp2
    · iintro ⟨⟨Hl, Hp1⟩, Hp2⟩
      iframe Hl
      iapply h.mpr; iframe Hp1 Hp2

theorem var_split_half (sl : Slot) (v : LoadedVal) :
    Var (GF := GF) sl v ⊣⊢
      VarFrac sl (Qp.half 1) v ∗
      PointsTo (sl.place G.prog.tagEnv).am (sl.place G.prog.tagEnv).eff
        (sl.place G.prog.tagEnv).ptr sl.ty (Qp.half 1) v := by
  have heq : Var (GF := GF) sl v ⊣⊢ VarFrac sl 1 v := by
    unfold Var VarPts VarFrac
    cases sl.ro <;> simp [WritableFrac, Writable]
  exact heq.trans (varFrac_split_half sl 1 v)

/-- Extract `PointsTo` (fraction 1) from `VarPts` regardless of `const`ness. -/
theorem varPts_to_pt {sl : Slot} {v : LoadedVal} :
    VarPts (GF := GF) sl v ⊢
      PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
        (initialDeclaredPtr sl.aid sl.ty) sl.ty 1 v := by
  unfold VarPts
  split
  · dsimp only [Slot.place]; exact .rfl
  · dsimp only [Slot.place]; exact writable_to_pt

/-- Extract `FullBlock` from `VarPts` regardless of `const`ness. -/
theorem varPts_to_fullBlock {sl : Slot} {v : LoadedVal}
    (hsz_pos : 0 < sizeof G.prog.tagEnv sl.ty) :
    VarPts (GF := GF) sl v ⊢
      FullBlock sl.aid (sl.meta G.prog.tagEnv) (.declared sl.ty) := by
  iintro Hv
  have h1 := varPts_to_pt (GF := GF) (sl := sl) (v := v)
  dsimp only [Slot.place] at h1
  iapply pt_to_fullBlock
    (validTypedAccess_declared (am := sl.meta G.prog.tagEnv) hsz_pos (Nat.le_refl _)) rfl
  iapply h1 $$ Hv

/-- Convert `SlotLife` into primitive `stackAlloc`. -/
theorem slotLife_to_stackAlloc {sl : Slot} :
    SlotLife (GF := GF) sl ⊢ stackAlloc (initialDeclaredPtr sl.aid sl.ty) sl.ty := by
  unfold SlotLife stackAlloc
  iintro ⟨_, #Hi, Hl⟩
  iexists sl.aid, sl.meta G.prog.tagEnv
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl⟩
  · iframe Hi Hl

/-- Bind a function parameter directly into a bundled `Var` (supports mutable & `const`). -/
theorem wp_bindParams_cons_var (fid : FunId) (did : DeclId) (τ : CType) (v : Val) (lv : LoadedVal)
    (rest : List (DeclId × CType × Val)) (created : List (DeclId × AllocId))
    (entry : BlockId) (ks : List Frame) (constParams : List DeclId)
    (newBs : List MemByte)
    (hlv : valAsLoaded? v = some lv)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (henc : encodeObj G.prog.tagEnv τ lv = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep : C11.Represents G.prog.tagEnv τ newBs lv) :
    ▷ (∀ (sl : Slot),
        ⌜sl.did = did ∧ sl.ty = τ ∧ sl.ro = constParams.contains did⌝ -∗
        Var (GF := GF) sl lv -∗
        WP (ExecExpr.bindParams fid rest ((did, sl.aid) :: created) entry ks constParams) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.bindParams fid ((did, τ, v) :: rest) created entry ks constParams) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_bindParams_cons fid did τ v lv rest created entry ks constParams newBs hlv hsz henc hlen_new
  iintro !> %aid %am %⟨hdur, horig, hszeq, hal, hro⟩ #Hi Hl Hsl
  let sl : Slot := ⟨did, aid, τ, constParams.contains did⟩
  have ham_eq : am = sl.meta G.prog.tagEnv := by
    cases am
    simp only [Slot.meta, sl] at hszeq hal hdur horig hro ⊢
    subst hdur horig hszeq hal hro
    rfl
  subst ham_eq
  iapply Hcont $$ %sl %⟨rfl, rfl, rfl⟩ [Hl Hsl]
  unfold Var SlotLife VarPts
  isplitl [Hl]
  · isplitr; · ipureintro; exact hsz
    iframe Hi Hl
  · have hvta : validTypedAccess G.prog.tagEnv (sl.meta G.prog.tagEnv) (.declared τ)
        (initialDeclaredPtr aid τ) τ aid 0 :=
      validTypedAccess_declared hsz (Nat.le_refl _)
    cases hroB : sl.ro
    · simp only [sl, Bool.false_eq_true, ↓reduceIte] at hroB ⊢
      have hroEq : (sl.meta G.prog.tagEnv).readOnly = false := hroB
      have hsw : Slice (GF := GF) sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) newBs ⊢
          Writable (sl.place G.prog.tagEnv) sl.ty lv :=
        slice_to_writable (GF := GF) (x := sl.place G.prog.tagEnv) hvta hrep hroEq
          (storeOK_declared (am := sl.meta G.prog.tagEnv) rfl)
      iapply hsw $$ Hsl
    · simp only [sl, ↓reduceIte]
      have hsp : Slice (GF := GF) sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) newBs ⊢
          PointsTo (sl.place G.prog.tagEnv).am (sl.place G.prog.tagEnv).eff (sl.place G.prog.tagEnv).ptr sl.ty 1 lv :=
        slice_to_pt (GF := GF) (x := sl.place G.prog.tagEnv) hvta hrep
      iapply hsp $$ Hsl

/-- Bind a function parameter directly into a bundled `Var` with a concrete `Slot`
    (`⟨did, aid, τ, ro⟩`), eliminating `hd*`/`ht*`/`hro*` equality hypotheses. -/
theorem wp_bindParams_cons_slot (fid : FunId) (did : DeclId) (τ : CType) (v : Val) (lv : LoadedVal)
    (rest : List (DeclId × CType × Val)) (created : List (DeclId × AllocId))
    (entry : BlockId) (ks : List Frame) (constParams : List DeclId)
    (newBs : List MemByte) (ro : Bool)
    (hlv : valAsLoaded? v = some lv)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (henc : encodeObj G.prog.tagEnv τ lv = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv τ)
    (hrep : C11.Represents G.prog.tagEnv τ newBs lv)
    (hro : constParams.contains did = ro := by decide) :
    ▷ (∀ (aid : AllocId),
        Var (GF := GF) ⟨did, aid, τ, ro⟩ lv -∗
        WP (ExecExpr.bindParams fid rest ((did, aid) :: created) entry ks constParams) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.bindParams fid ((did, τ, v) :: rest) created entry ks constParams) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_bindParams_cons_var fid did τ v lv rest created entry ks constParams newBs hlv hsz henc hlen_new hrep
  iintro !> %sl %hsl Hv
  obtain ⟨d', a', t', r'⟩ := sl
  dsimp only at hsl ⊢
  rcases hsl with ⟨rfl, rfl, hrr⟩
  have hre : r' = ro := hrr.trans hro
  clear hrr hro
  subst r'
  iapply Hcont $$ %a' Hv

/-- Allocate a local declaration in `enterScope` directly into a bundled `VarRaw`
    (supports both mutable and `const` locals). -/
theorem wp_enterScope_cons_raw (a : Activation) (sid : ScopeId) (did : DeclId) (τ : CType)
    (rest : List (DeclId × CType)) (created : List (DeclId × AllocId))
    (dst : Target) (ks : List Frame)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (constDecls : List DeclId := []) :
    ▷ (∀ (sl : Slot),
        ⌜sl.did = did ∧ sl.ty = τ ∧ sl.ro = constDecls.contains did⌝ -∗
        VarRaw (GF := GF) sl -∗
        WP (ExecExpr.enterScope a sid rest ((did, sl.aid) :: created) dst ks constDecls) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.enterScope a sid ((did, τ) :: rest) created dst ks constDecls) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_enterScope_cons a sid did τ rest created dst ks hsz constDecls
  iintro !> %aid %am %⟨hdur, horig, hszeq, hal, hro⟩ Hsa Hsl
  let sl : Slot := ⟨did, aid, τ, constDecls.contains did⟩
  have ham_eq : am = sl.meta G.prog.tagEnv := by
    cases am
    simp only [Slot.meta, sl] at hszeq hal hdur horig hro ⊢
    subst hdur horig hszeq hal hro
    rfl
  subst ham_eq
  unfold stackAlloc
  icases Hsa with ⟨%aid', %am', %⟨hp', _, _⟩, #Hi', Hl⟩
  have haid_eq : aid' = aid := by
    simp only [C11.initialDeclaredPtr, C11.PtrVal.obj.injEq] at hp'
    exact hp'.1.symm
  subst aid'
  unfold Slice
  icases Hsl with ⟨#Hi, Hbs, Hacc, Heff⟩
  icases allocInfo_agree $$ Hi' Hi with %ham_eq'
  subst am'
  iapply Hcont $$ %sl %⟨rfl, rfl, rfl⟩ [Hl Hbs Hacc Heff]
  unfold VarRaw SlotLife Slice
  isplitl [Hl]
  · isplitr; · ipureintro; exact hsz
    iframe Hi Hl
  · iframe Hi Hbs Hacc Heff

/-- Allocate a local declaration in `enterScope` directly into a bundled `VarRaw`
    with a concrete `Slot` (`⟨did, aid, τ, ro⟩`), eliminating `hd*`/`ht*`/`hro*` equalities. -/
theorem wp_enterScope_cons_slot (a : Activation) (sid : ScopeId) (did : DeclId) (τ : CType)
    (rest : List (DeclId × CType)) (created : List (DeclId × AllocId))
    (dst : Target) (ks : List Frame) (ro : Bool)
    (hsz : sizeof G.prog.tagEnv τ > 0)
    (constDecls : List DeclId := [])
    (hro : constDecls.contains did = ro := by decide) :
    ▷ (∀ (aid : AllocId),
        VarRaw (GF := GF) ⟨did, aid, τ, ro⟩ -∗
        WP (ExecExpr.enterScope a sid rest ((did, aid) :: created) dst ks constDecls) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.enterScope a sid ((did, τ) :: rest) created dst ks constDecls) @ s; E {{ Φ }} := by
  iintro Hcont
  iapply wp_enterScope_cons_raw a sid did τ rest created dst ks hsz constDecls
  iintro !> %sl %hsl Hr
  obtain ⟨d', a', t', r'⟩ := sl
  dsimp only at hsl ⊢
  rcases hsl with ⟨rfl, rfl, hrr⟩
  have hre : r' = ro := hrr.trans hro
  clear hrr hro
  subst r'
  iapply Hcont $$ %a' Hr

/-- Initialize a `VarRaw` slot via `wp_resume_initDecl` (works for both mutable and
    `const` locals!), returning the initialized `Var`. -/
theorem wp_resume_initDecl_var (a : Activation) (sl : Slot) (next : BlockId)
    (fdef : FunDef) (lv : LoadedVal) (newBs : List MemByte) (ks : List Frame)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hslot : lookupSlot a sl.did = some sl.aid)
    (hty : lookupDeclType fdef sl.did = some sl.ty)
    (henc : encodeObj G.prog.tagEnv sl.ty lv = some newBs)
    (hlen_new : newBs.length = sizeof G.prog.tagEnv sl.ty)
    (hrep : C11.Represents G.prog.tagEnv sl.ty newBs lv) :
    VarRaw (GF := GF) sl -∗
    ▷ (Var sl lv -∗ WP (ExecExpr.transfer a (.block next) ks) @ s; E {{ Φ }}) -∗
    WP (ExecExpr.resume (.stmt a (.initDecl sl.did next)) (.loaded lv) ks) @ s; E {{ Φ }} := by
  unfold VarRaw SlotLife
  iintro ⟨⟨%hsz, #Hi, Hl⟩, Hsl⟩ Hcont
  iapply wp_resume_initDecl a sl.did next fdef sl.aid (sl.meta G.prog.tagEnv) sl.ty
    (List.replicate (sizeof G.prog.tagEnv sl.ty) .unspec) newBs lv ks
    hfn hslot hty rfl hsz (Nat.le_refl _) (by simp [Slot.meta]) henc hlen_new $$ Hsl
  iintro !> Hsl'
  iapply Hcont
  unfold Var SlotLife VarPts
  isplitl [Hl]
  · isplitr; · ipureintro; exact hsz
    iframe Hi Hl
  · have hvta : validTypedAccess G.prog.tagEnv (sl.meta G.prog.tagEnv) (.declared sl.ty)
        (initialDeclaredPtr sl.aid sl.ty) sl.ty sl.aid 0 :=
      validTypedAccess_declared hsz (Nat.le_refl _)
    cases hroB : sl.ro
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hroEq : (sl.meta G.prog.tagEnv).readOnly = false := hroB
      have hsw : Slice (GF := GF) sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) newBs ⊢
          Writable (sl.place G.prog.tagEnv) sl.ty lv :=
        slice_to_writable (GF := GF) (x := sl.place G.prog.tagEnv) hvta hrep hroEq
          (storeOK_declared (am := sl.meta G.prog.tagEnv) rfl)
      iapply hsw $$ Hsl'
    · simp only [↓reduceIte]
      have hsp : Slice (GF := GF) sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) newBs ⊢
          PointsTo (sl.place G.prog.tagEnv).am (sl.place G.prog.tagEnv).eff (sl.place G.prog.tagEnv).ptr sl.ty 1 lv :=
        slice_to_pt (GF := GF) (x := sl.place G.prog.tagEnv) hvta hrep
      iapply hsp $$ Hsl'

/-- Pop a single initialized `Var` slot when exiting a scope. -/
theorem wp_transfer_pop_var (a : Activation) (sid : ScopeId) (sl : Slot)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (v : LoadedVal)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (sl.did, sl.aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes) :
    Var (GF := GF) sl v -∗
    ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  unfold Var SlotLife
  iintro ⟨⟨%hsz, #Hi, Hl⟩, Hv⟩ Hcont
  iapply wp_transfer_pop_slot a sid sl.did sl.aid restSlots restScopes dst ks fdef targetScopes
    sl.ty (sl.meta G.prog.tagEnv) (.declared sl.ty) hsz hfn hscopes htgt hgt
    $$ [Hl] [Hv] Hcont
  · unfold stackAlloc; iexists sl.aid, sl.meta G.prog.tagEnv
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iframe Hi Hl
  · iapply varPts_to_fullBlock hsz $$ Hv

/-- Pop a single uninitialized `VarRaw` slot when exiting a scope. -/
theorem wp_transfer_pop_raw (a : Activation) (sid : ScopeId) (sl : Slot)
    (restSlots : List (DeclId × AllocId)) (restScopes : List LiveScope)
    (dst : Target) (ks : List Frame) (fdef : FunDef) (targetScopes : List ScopeId)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = ⟨sid, (sl.did, sl.aid) :: restSlots⟩ :: restScopes)
    (htgt : (match dst with | .ret _ => some [] | .block pc => (fdef.blocks[pc]?).map (·.scopes)) = some targetScopes)
    (hgt : a.scopes.length > commonPrefixLen a.scopePath targetScopes) :
    VarRaw (GF := GF) sl -∗
    ▷ WP (ExecExpr.transfer { a with scopes := ⟨sid, restSlots⟩ :: restScopes } dst ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.transfer a dst ks) @ s; E {{ Φ }} := by
  unfold VarRaw SlotLife
  iintro ⟨⟨%hsz, #Hi, Hl⟩, Hsl⟩ Hcont
  iapply wp_transfer_pop_slot a sid sl.did sl.aid restSlots restScopes dst ks fdef targetScopes
    sl.ty (sl.meta G.prog.tagEnv) (.declared sl.ty) hsz hfn hscopes htgt hgt
    $$ [Hl] [Hsl] Hcont
  · unfold stackAlloc; iexists sl.aid, sl.meta G.prog.tagEnv
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iframe Hi Hl
  · unfold FullBlock; iexists (List.replicate (sizeof G.prog.tagEnv sl.ty) .unspec)
    isplitr; · ipureintro; simp [Slot.meta]
    iexact Hsl

/-- Release a single `Var` parameter on function return. -/
theorem wp_transfer_ret_var (a : Activation) (sl : Slot)
    (restParams : List (DeclId × AllocId)) (v : Val) (ks : List Frame)
    (fdef : FunDef) (lv : LoadedVal)
    (hfn : a.fn.bind (lookupFunById G.prog) = some fdef)
    (hscopes : a.scopes = [])
    (hparams : a.params = (sl.did, sl.aid) :: restParams) :
    Var (GF := GF) sl lv -∗
    ▷ WP (ExecExpr.transfer { a with params := restParams } (.ret v) ks) @ s; E {{ Φ }} -∗
    WP (ExecExpr.transfer a (.ret v) ks) @ s; E {{ Φ }} := by
  unfold Var SlotLife
  iintro ⟨⟨%hsz, #Hi, Hl⟩, Hv⟩ Hcont
  iapply wp_transfer_ret_param a sl.did sl.aid restParams v ks fdef
    sl.ty (sl.meta G.prog.tagEnv) (.declared sl.ty) hsz hfn hscopes hparams
    $$ [Hl] [Hv] Hcont
  · unfold stackAlloc; iexists sl.aid, sl.meta G.prog.tagEnv
    isplitr; · ipureintro; exact ⟨rfl, rfl, rfl⟩
    iframe Hi Hl
  · iapply varPts_to_fullBlock hsz $$ Hv

/-- Open or close a mutable `Var` as `SlotLife ∗ Writable` without unfolding other `Var`s. -/
theorem var_open_writable {sl : Slot} {v : LoadedVal} (hro : sl.ro = false) :
    Var (GF := GF) sl v ⊣⊢ SlotLife sl ∗ Writable (sl.place G.prog.tagEnv) sl.ty v := by
  unfold Var VarPts
  simp only [hro, Bool.false_eq_true, ↓reduceIte]
  exact .rfl

/-- Temporarily split a `Var`'s value ownership into two half-share `PointsTo`s
    (ideal for self-referential stores like `rb->count = rb->count + 1` or
    `n->references = n->references + 1`), returning a closing wand back to `Var`. -/
theorem var_share_half (sl : Slot) (v : LoadedVal) :
    Var (GF := GF) sl v ⊢
      PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
        (initialDeclaredPtr sl.aid sl.ty) sl.ty (Qp.half 1) v ∗
      PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
        (initialDeclaredPtr sl.aid sl.ty) sl.ty (Qp.half 1) v ∗
      (PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
          (initialDeclaredPtr sl.aid sl.ty) sl.ty (Qp.half 1) v -∗
       PointsTo (sl.place G.prog.tagEnv).am (.declared sl.ty)
          (initialDeclaredPtr sl.aid sl.ty) sl.ty (Qp.half 1) v -∗
       Var sl v) := by
  unfold Var
  cases hro : sl.ro
  · simp only [VarPts, hro, Bool.false_eq_true, ↓reduceIte]
    iintro ⟨Hl, Hv⟩
    icases writable_share_half $$ Hv with ⟨H1, H2, Hclose⟩
    dsimp only [Slot.place]
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iintro H1' H2'
    iframe Hl
    iapply Hclose $$ H1' H2'
  · simp only [VarPts, hro, ↓reduceIte]
    iintro ⟨Hl, Hv⟩
    have hsm := PointsTo_split_merge (GF := GF) (sl.place G.prog.tagEnv).am (.declared sl.ty)
      (initialDeclaredPtr sl.aid sl.ty) sl.ty v (Qp.half 1) (Qp.half 1)
    rw [Qp.half_add_half 1] at hsm
    dsimp only [Slot.place] at hsm ⊢
    icases hsm.mp $$ Hv with ⟨H1, H2⟩
    isplitl [H1]; · iexact H1
    isplitl [H2]; · iexact H2
    iintro H1' H2'
    iframe Hl
    iapply hsm.mpr; iframe H1' H2'

end VariablePreds

end C11.IrisLogic
