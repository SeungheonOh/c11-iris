module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step
public import C11.Iris.Tactics.Eval
public import C11.Iris.Tactics.Layout

@[expose] public section

/-!
# Memory, Heap, and Layout Tactics for C11 + Iris

Provides:
- `c11_load [h]` — locates `PointsTo`, `WritablePointsTo`, `Writable`, or `Var`
  in the Iris context (preserving hypothesis name) and steps `load` for both `WP`
  and read-only `WPΔ` (validating constructors and effect bounds).
- `c11_store [h]` — handles both whole-statement `ExecExpr.expr a (.store τ ep ev) ks`
  (evaluating `ep` and `ev` via `synthROEval` + `wp_store_ro_eval`) and already-evaluated
  `unseq` / `storeJoin` redexes, updating `WritablePointsTo`, `Writable`, or mutable `Var`.
- `c11_malloc` — wraps `wp_malloc_obj`, cleanly splitting into `null` and `success` branches.
- `c11_free` — handles `wp_free_null` and bundled `Freeable` via `wp_free_obj`.
-/

namespace C11.IrisLogic

section StoreTacHelpers

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType PtrVal LoadedVal Val Activation Frame ExecExpr Term finish)

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]
variable {E : CoPset} {Φ : Val → IProp GF}
local bi (IProp GF)

theorem tac_c11_store_ro {s : Iris.Stuckness} {Δ Δ' R1 R2 : IProp GF}
    (a : Activation) (τ : CType) (p : PtrVal) (newV : LoadedVal)
    (ep ev : Term) (ks : List Frame)
    (hbi : Δ ⊣⊢ Δ' ∗ (R1 ∗ R2))
    (h1 : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R1)
    (h2 : ⊢ ROEval (GF := GF) E a ev (.loaded newV) R2)
    (hcont : Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin τ .empty))
          (.tuple [.ofPtr p, .loaded newV]) []) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.store τ ep ev) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a (.store τ ep ev) [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  icases hbi.mp $$ HΔ with ⟨HΔ', HR1, HR2⟩
  iapply wp_store_ro_eval a τ p newV ep ev [] R1 R2 $$ [] [] HR1 HR2 [HΔ']
  · iapply h1
  · iapply h2
  · iintro HR1' HR2'
    iapply wp_wand $$ [HΔ' HR1' HR2'] []
    · iapply hcont
      iapply hbi.mpr
      iframe HΔ' HR1' HR2'
    · iintro %v Hv
      dsimp only [finish]
      iapply wp_val
      iexact Hv

theorem tac_c11_store_ro_emp {s : Iris.Stuckness} {Δ : IProp GF}
    (a : Activation) (τ : CType) (p : PtrVal) (newV : LoadedVal)
    (ep ev : Term) (ks : List Frame)
    (h1 : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp)
    (h2 : ⊢ ROEval (GF := GF) E a ev (.loaded newV) emp)
    (hcont : Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin τ .empty))
          (.tuple [.ofPtr p, .loaded newV]) []) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.store τ ep ev) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a (.store τ ep ev) [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  iapply wp_store_ro_eval a τ p newV ep ev [] emp emp $$ [] [] [] [] [HΔ]
  · iapply h1
  · iapply h2
  · itrivial
  · itrivial
  · iintro _ _
    iapply wp_wand $$ [HΔ] []
    · iapply hcont $$ HΔ
    · iintro %v Hv
      dsimp only [finish]
      iapply wp_val
      iexact Hv

theorem tac_c11_store_ro_l {s : Iris.Stuckness} {Δ Δ' R1 : IProp GF}
    (a : Activation) (τ : CType) (p : PtrVal) (newV : LoadedVal)
    (ep ev : Term) (ks : List Frame)
    (hbi : Δ ⊣⊢ Δ' ∗ R1)
    (h1 : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) R1)
    (h2 : ⊢ ROEval (GF := GF) E a ev (.loaded newV) emp)
    (hcont : Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin τ .empty))
          (.tuple [.ofPtr p, .loaded newV]) []) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.store τ ep ev) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a (.store τ ep ev) [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  icases hbi.mp $$ HΔ with ⟨HΔ', HR1⟩
  iapply wp_store_ro_eval a τ p newV ep ev [] R1 emp $$ [] [] HR1 [] [HΔ']
  · iapply h1
  · iapply h2
  · itrivial
  · iintro HR1' _
    iapply wp_wand $$ [HΔ' HR1'] []
    · iapply hcont
      iapply hbi.mpr
      iframe HΔ' HR1'
    · iintro %v Hv
      dsimp only [finish]
      iapply wp_val
      iexact Hv

theorem tac_c11_store_ro_r {s : Iris.Stuckness} {Δ Δ' R2 : IProp GF}
    (a : Activation) (τ : CType) (p : PtrVal) (newV : LoadedVal)
    (ep ev : Term) (ks : List Frame)
    (hbi : Δ ⊣⊢ Δ' ∗ R2)
    (h1 : ⊢ ROEval (GF := GF) E a ep (.ofPtr p) emp)
    (h2 : ⊢ ROEval (GF := GF) E a ev (.loaded newV) R2)
    (hcont : Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin τ .empty))
          (.tuple [.ofPtr p, .loaded newV]) []) @ Stuckness.NotStuck; E
        {{ v, WP (finish v ks) @ s; E {{ Φ }} }}) :
    Δ ⊢ WP (ExecExpr.expr a (.store τ ep ev) ks) @ s; E {{ Φ }} := by
  iintro HΔ
  have hb := wp_bind_list (s := s) (E := E) (Φ := Φ) ks (.expr a (.store τ ep ev) [])
  rw [plugList_expr] at hb
  iapply hb
  iapply wp_stuck_mono (notStuck_le s)
  icases hbi.mp $$ HΔ with ⟨HΔ', HR2⟩
  iapply wp_store_ro_eval a τ p newV ep ev [] emp R2 $$ [] [] [] HR2 [HΔ']
  · iapply h1
  · iapply h2
  · itrivial
  · iintro _ HR2'
    iapply wp_wand $$ [HΔ' HR2'] []
    · iapply hcont
      iapply hbi.mpr
      iframe HΔ' HR2'
    · iintro %v Hv
      dsimp only [finish]
      iapply wp_val
      iexact Hv

theorem tac_c11_store_compat_varRaw_int {s : Iris.Stuckness} {Δ Δ' Δ'' : IProp GF}
    (a : Activation) (sl : Slot) (τi : C11.IntType) (n : Int) (ks : List Frame)
    (hro : sl.ro = false)
    (hty : sl.ty = .int τi)
    (hsz : C11.sizeof G.prog.tagEnv sl.ty > 0)
    (hin : C11.inRange τi n = true)
    (hsplit : Δ ⊣⊢ Δ' ∗ VarRaw (GF := GF) sl)
    (hlater : Δ' ⊢ ▷ Δ'')
    (hcont : Δ'' ∗ Var (GF := GF) sl (.specified (.int τi n)) ⊢
      WP (finish (.loaded (.specified (.int τi n))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.int τi) .empty))
          (.tuple [.ofPtr (C11.initialDeclaredPtr sl.aid sl.ty), .loaded (.specified (.int τi n))]) ks)
        @ s; E {{ Φ }} := by
  have henc : C11.encodeObj G.prog.tagEnv (.int τi) (.specified (.int τi n)) = some (C11.encodeInt τi n) :=
    C11.encodeObj_int G.prog.tagEnv τi n hin
  have hlen : (C11.encodeInt τi n).length = C11.sizeof G.prog.tagEnv (.int τi) := by
    rw [C11.encodeInt_length]; rfl
  have hrep : C11.Represents G.prog.tagEnv (.int τi) (C11.encodeInt τi n) (.specified (.int τi n)) :=
    represents_int_ok G.prog.tagEnv τi n hin
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hraw⟩
  icases (show VarRaw (GF := GF) sl ⊢ iprop((⌜0 < C11.sizeof G.prog.tagEnv sl.ty⌝ ∗ allocInfo sl.aid (sl.meta G.prog.tagEnv) ∗ lifePts sl.aid (.own 1) .live) ∗ Slice sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) .unspec)) from .rfl) $$ Hraw with ⟨⟨%_, #Hi, Hl⟩, Hsl⟩
  icases hlater $$ HΔ' with HΔ''
  have hlenOld : (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) C11.MemByte.unspec).length =
      C11.sizeof G.prog.tagEnv (.int τi) := by
    rw [List.length_replicate, hty]
  have hroM : (sl.meta G.prog.tagEnv).readOnly = false := hro
  have hvta : validTypedAccess G.prog.tagEnv (sl.meta G.prog.tagEnv) (.declared sl.ty)
      (C11.initialDeclaredPtr sl.aid sl.ty) (.int τi) sl.aid 0 := by
    rw [hty] at hsz ⊢
    exact validTypedAccess_declared hsz (by simp [Slot.meta, hty])
  iapply wp_store_compat_slice_exact a sl.aid 0 (sl.meta G.prog.tagEnv) (.declared sl.ty)
    (C11.initialDeclaredPtr sl.aid sl.ty) (.int τi)
    (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) .unspec) (C11.encodeInt τi n) (.specified (.int τi n)) ks
    hvta hlenOld hroM henc hlen
    (by
      intro a' dom idx hp; rw [hty] at hp; cases hp
      simp [C11.accessPathOf, C11.pathIsConst, C11.pathIsConst.go, Slot.meta])
    (by
      intro σ₁ a' dom idx off' hp hdi heff; rw [hty] at hp; cases hp
      obtain ⟨di, hdom, hoff⟩ := hdi
      simp only [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go] at hdom
      split at hdom <;> simp at hdom
      subst hdom; subst hoff
      unfold C11.checkEffectiveWrite; rw [heff]
      simp [C11.accessPathOf, hty, C11.resolveEffSubobj, C11.resolvePath, C11.resolvePath.go, C11.effCompatible])
    $$ Hsl
  iintro !> Hsl'
  iapply hcont
  iframe HΔ''
  unfold Var SlotLife VarPts
  simp only [hro, Bool.false_eq_true, ↓reduceIte]
  isplitl [Hl]
  · isplitr; · ipureintro; exact hsz
    iframe Hi Hl
  · cases sl with | mk did aid ty ro =>
      dsimp only [Slot.place, Slot.meta] at hty hro hsz hvta hroM ⊢
      subst hty
      have hsw := slice_to_writable (GF := GF)
        (x := ⟨C11.initialDeclaredPtr aid (.int τi),
          { size := C11.sizeof G.prog.tagEnv (.int τi), align := max 1 (C11.alignof G.prog.tagEnv (.int τi)),
            origin := .declared (.int τi), readOnly := ro, duration := .automatic },
          .declared (.int τi)⟩) hvta hrep hroM (storeOK_declared rfl)
      iapply hsw $$ Hsl'

theorem tac_c11_store_compat_varRaw_ptr {s : Iris.Stuckness} {Δ Δ' Δ'' : IProp GF}
    (a : Activation) (sl : Slot) (qual : C11.Qualifiers) (pt : CType) (tgt : PtrVal) (ks : List Frame)
    (hro : sl.ro = false)
    (hty : sl.ty = .ptr qual pt)
    (hsz : C11.sizeof G.prog.tagEnv sl.ty > 0)
    (hsplit : Δ ⊣⊢ Δ' ∗ VarRaw (GF := GF) sl)
    (hlater : Δ' ⊢ ▷ Δ'')
    (hcont : Δ'' ∗ Var (GF := GF) sl (.specified (.ptr tgt)) ⊢
      WP (finish (.loaded (.specified (.ptr tgt))) ks) @ s; E {{ Φ }}) :
    Δ ⊢ WP (ExecExpr.resume (.expr a (.storeJoin (.ptr qual pt) .empty))
          (.tuple [.ofPtr (C11.initialDeclaredPtr sl.aid sl.ty), .loaded (.specified (.ptr tgt))]) ks)
        @ s; E {{ Φ }} := by
  have henc : C11.encodeObj G.prog.tagEnv (.ptr qual pt) (.specified (.ptr tgt)) = some (C11.encodePtr tgt) :=
    C11.encodeObj_ptr G.prog.tagEnv qual pt tgt
  have hlen : (C11.encodePtr tgt).length = C11.sizeof G.prog.tagEnv (.ptr qual pt) := by
    rw [C11.encodePtr_length]; rfl
  have hrep : C11.Represents G.prog.tagEnv (.ptr qual pt) (C11.encodePtr tgt) (.specified (.ptr tgt)) :=
    represents_ptr_ok G.prog.tagEnv qual pt tgt rfl
  iintro HΔ
  icases hsplit.mp $$ HΔ with ⟨HΔ', Hraw⟩
  icases (show VarRaw (GF := GF) sl ⊢ iprop((⌜0 < C11.sizeof G.prog.tagEnv sl.ty⌝ ∗ allocInfo sl.aid (sl.meta G.prog.tagEnv) ∗ lifePts sl.aid (.own 1) .live) ∗ Slice sl.aid 0 1 (sl.meta G.prog.tagEnv) (.declared sl.ty) (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) .unspec)) from .rfl) $$ Hraw with ⟨⟨%_, #Hi, Hl⟩, Hsl⟩
  icases hlater $$ HΔ' with HΔ''
  have hlenOld : (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) C11.MemByte.unspec).length =
      C11.sizeof G.prog.tagEnv (.ptr qual pt) := by
    rw [List.length_replicate, hty]
  have hroM : (sl.meta G.prog.tagEnv).readOnly = false := hro
  have hvta : validTypedAccess G.prog.tagEnv (sl.meta G.prog.tagEnv) (.declared sl.ty)
      (C11.initialDeclaredPtr sl.aid sl.ty) (.ptr qual pt) sl.aid 0 := by
    rw [hty] at hsz ⊢
    exact validTypedAccess_declared hsz (by simp [Slot.meta, hty])
  iapply wp_store_compat_slice_exact a sl.aid 0 (sl.meta G.prog.tagEnv) (.declared sl.ty)
    (C11.initialDeclaredPtr sl.aid sl.ty) (.ptr qual pt)
    (List.replicate (C11.sizeof G.prog.tagEnv sl.ty) .unspec) (C11.encodePtr tgt) (.specified (.ptr tgt)) ks
    hvta hlenOld hroM henc hlen
    (by
      intro a' dom idx hp; rw [hty] at hp; cases hp
      simp [C11.accessPathOf, C11.pathIsConst, C11.pathIsConst.go, Slot.meta])
    (by
      intro σ₁ a' dom idx off' hp hdi heff; rw [hty] at hp; cases hp
      obtain ⟨di, hdom, hoff⟩ := hdi
      simp only [C11.resolveDomain, C11.resolvePath, C11.resolvePath.go] at hdom
      split at hdom <;> simp at hdom
      subst hdom; subst hoff
      unfold C11.checkEffectiveWrite; rw [heff]
      simp [C11.accessPathOf, hty, C11.resolveEffSubobj, C11.resolvePath, C11.resolvePath.go, C11.effCompatible])
    $$ Hsl
  iintro !> Hsl'
  iapply hcont
  iframe HΔ''
  unfold Var SlotLife VarPts
  simp only [hro, Bool.false_eq_true, ↓reduceIte]
  isplitl [Hl]
  · isplitr; · ipureintro; exact hsz
    iframe Hi Hl
  · cases sl with | mk did aid ty ro =>
      dsimp only [Slot.place, Slot.meta] at hty hro hsz hvta hroM ⊢
      subst hty
      have hsw := slice_to_writable (GF := GF)
        (x := ⟨C11.initialDeclaredPtr aid (.ptr qual pt),
          { size := C11.sizeof G.prog.tagEnv (.ptr qual pt), align := max 1 (C11.alignof G.prog.tagEnv (.ptr qual pt)),
            origin := .declared (.ptr qual pt), readOnly := ro, duration := .automatic },
          .declared (.ptr qual pt)⟩) hvta hrep hroM (storeOK_declared rfl)
      iapply hsw $$ Hsl'

end StoreTacHelpers

public meta section

open Lean Elab Tactic Meta Qq Iris Iris.ProofMode

/-- Core implementation of `c11_load` supporting `PointsTo`, `WritablePointsTo`,
    `Writable`, and `Var`. -/
def elabC11Load (hName? : Option Name) : TacticM Unit := do
  runC11Wp `c11_load fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let (isWPΔ, δ?, E, eRaw, Φ, wpFnInstS?) := match kind with
      | .wp wpFn instWp s E e Φ => (false, none, E, e, Φ, some (wpFn, instWp, s))
      | .wpΔ δ E e Φ => (true, some δ, E, e, Φ, none)
    if isWPΔ then
      let δW ← whnf δ?.get!
      unless ← isDefEq δW (mkConst ``C11.Bound.readOnly) do
        throwIPMError "expected `Bound.readOnly` in `WPΔ` load, got {δW}"
    let e ← whnfHead eRaw
    unless e.isAppOfArity ``C11.ExecExpr.resume 3 do
      throwIPMError "expected `ExecExpr.resume (Frame.expr _ (EItem.load _)) v ks`, got {e}"
    let k ← whnf (e.getArg! 0)
    unless k.isAppOfArity ``C11.Frame.expr 2 do
      throwIPMError "expected `Frame.expr` frame, got {k}"
    let a := k.getArg! 0
    let ei ← whnf (k.getArg! 1)
    unless ei.isAppOfArity ``C11.EItem.load 1 do
      throwIPMError "expected `EItem.load` redex, got {ei}"
    let τ := ei.getArg! 0
    let vPtr := e.getArg! 1
    let ks := e.getArg! 2
    let some p ← extractPtrVal? vPtr
      | throwIPMError "load address is not a concrete pointer value: {vPtr}"
    let τW ← whnf τ
    let isInt := τW.isAppOfArity ``C11.CType.int 1
    let isPtr := τW.isAppOfArity ``C11.CType.ptr 2
    unless isInt || isPtr do
      throwIPMError "unsupported load type {τW} (expected `int` or `ptr`)"
    -- Validate usability INSIDE `removeG` so an opaque share preceding a concrete share
    -- does not shadow the usable hypothesis!
    let found ← hyps.removeG false fun name vid pBool ty => do
      if let some target := hName? then
        if name != target then return none
      match ← matchSpatialRes? G p τ false ty with
      | some view =>
        let lv := match view with
          | .pointsTo _ _ _ lv | .writablePointsTo _ _ _ lv | .writable _ lv | .var _ lv => lv
        let lvW ← whnf lv
        unless lvW.isAppOfArity ``C11.LoadedVal.specified 1 do return none
        let ovW ← whnf (lvW.getArg! 0)
        if isInt && !ovW.isAppOfArity ``C11.ObjVal.int 2 then return none
        if isPtr && !ovW.isAppOfArity ``C11.ObjVal.ptr 1 then return none
        return some (name, vid, pBool, view, lv, ovW)
      | none => return none
    let some ⟨(name, vid, pBool, view, lv, ovW), eΔ'', hyps'', _, out', _, _, pfSplit⟩ := found
      | throwIPMError m!"cannot find usable `PointsTo`/`WritablePointsTo`/`Writable`/`Var` for pointer {p} and type {τ}"
    let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
    let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi name vid pBool out'
    let ruleExpr ← (do
      match view with
      | .pointsTo am Eeff q _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_int) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_ptr) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_int) #[GF, hlc, G, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_ptr) #[GF, hlc, G, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
      | .writablePointsTo am Eeff q _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_wpt_int) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_wpt_ptr) #[GF, hlc, G, s, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_wpt_int) #[GF, hlc, G, E, Φ, a, am, Eeff, p, τW.getArg! 0, q, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_wpt_ptr) #[GF, hlc, G, E, Φ, a, am, Eeff, p, ovW.getArg! 0, τW.getArg! 0, τW.getArg! 1, q, ks]
      | .writable place _ =>
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_writable_int) #[GF, hlc, G, s, E, Φ, a, place, τW.getArg! 0, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_writable_ptr) #[GF, hlc, G, s, E, Φ, a, place, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_writable_int) #[GF, hlc, G, E, Φ, a, place, τW.getArg! 0, ovW.getArg! 1, ks]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_writable_ptr) #[GF, hlc, G, E, Φ, a, place, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks]
      | .var slot _ =>
        let htyPf ← mkEqRefl τ
        if !isWPΔ then
          let (_, _, s) := wpFnInstS?.get!
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_var_int) #[GF, hlc, G, s, E, Φ, a, slot, τW.getArg! 0, ovW.getArg! 1, ks, htyPf]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wp_load_var_ptr) #[GF, hlc, G, s, E, Φ, a, slot, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks, htyPf]
        else
          if isInt then
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_var_int) #[GF, hlc, G, E, Φ, a, slot, τW.getArg! 0, ovW.getArg! 1, ks, htyPf]
          else
            return mkAppN (mkConst ``C11.IrisLogic.wpΔ_load_var_ptr) #[GF, hlc, G, E, Φ, a, slot, τW.getArg! 0, τW.getArg! 1, ovW.getArg! 0, ks, htyPf])
    let loadedVal ← mkAppM ``C11.Val.loaded #[lv]
    let eNext ← mkAppM ``C11.finish #[loadedVal, ks]
    let nextGoal : Q(IProp $GF) ←
      if isWPΔ then
        let δ := δ?.get!
        pure (mkAppN (mkConst ``C11.IrisLogic.WPΔ) #[GF, hlc, G, δ, E, eNext, Φ])
      else
        let (wpFn, instWp, s) := wpFnInstS?.get!
        pure (mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ])
    let pfCont ← addBIGoal hypsCont nextGoal
    let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
    let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
    let fullPf :=
      if isWPΔ then
        let δ := δ?.get!
        mkAppN (mkConst ``C11.IrisLogic.tac_c11_wpΔ_load_gen)
          #[GF, hlc, G, E, Φ, δ, ehyps, eΔ'', eΔ''', out', eRaw, eNext, ruleExpr, pfSplit, pfLater, pfCont']
      else
        let (_, _, s) := wpFnInstS?.get!
        mkAppN (mkConst ``C11.IrisLogic.tac_c11_load_gen)
          #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', out', eRaw, eNext, ruleExpr, pfSplit, pfLater, pfCont']
    mvar.assign fullPf
  runC11Norm

/-- Automatically locate `PointsTo`/`WritablePointsTo`/`Writable`/`Var` for the current `load` redex and step it. -/
syntax "c11_load" (colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| c11_load) => elabC11Load none
  | `(tactic| c11_load $h:ident) => elabC11Load (some h.getId)

/-- Solve a pure store side-condition metavariable or push it as a subgoal. -/
def solveStoreOrGoal (m : Expr) : ProofModeM Unit := do
  let ty ← instantiateMVars (← inferType m)
  let hasSymInRange := ty.hasFVar && (ty.find? (·.isConstOf ``C11.inRange)).isSome
  if let some pf ← findMatchingHyp? ty then
    m.mvarId!.assign pf
    return ()
  if let some pf ← trySolveSide? ty then
    m.mvarId!.assign pf
    return ()
  if !ty.hasFVar then
    if let some pf ← proveDecide? ty then
      m.mvarId!.assign pf
      return ()
  if hasSymInRange then
    addMVarGoal m.mvarId!
    return ()
  let isSimpleProp := ty.isEq || ty.isAppOf ``Ne || ty.isAppOf ``LT.lt ||
    ty.isAppOf ``LE.le || ty.isAppOf ``GT.gt || ty.isAppOf ``GE.ge
  let s ← saveState
  try
    let saved ← getGoals
    setGoals [m.mvarId!]
    if isSimpleProp then
      evalTactic (← `(tactic| first
        | rfl
        | exact C11.IrisLogic.conflicts_empty_l _
        | exact C11.IrisLogic.declared_storeEff
        | (exact C11.IrisLogic.declared_notConst (by with_reducible assumption))
        | (apply C11.IrisLogic.declared_notConst; rfl)
        | (simp only [c11_simp, C11.Footprint.conflicts, C11.Footprint.union, C11.Footprint.empty, List.nil_append, List.append_nil, List.any_nil, List.contains_nil, Bool.false_or, Bool.or_false]; first | decide | done)
        | (simp [C11.Footprint.conflicts, C11.Footprint.union, C11.Footprint.empty]; done)
        | (c11_arith; done)))
    else
      evalTactic (← `(tactic| first
        | exact C11.IrisLogic.conflicts_empty_l _
        | exact C11.IrisLogic.declared_storeEff
        | (exact C11.IrisLogic.declared_notConst (by with_reducible assumption))
        | (apply C11.IrisLogic.declared_notConst; rfl)))
    let rem ← getGoals
    setGoals saved
    if rem.isEmpty then return ()
    restoreState s
  catch _ =>
    restoreState s
  addMVarGoal m.mvarId!

/-- Finish a store lemma application by creating the continuation goal, assigning
    `pfSplit`, `pfLater`, `pfCont'`, and discharging remaining pure side obligations. -/
def finishStoreWithCont {u : Level} {prop : Q(Type u)}
    {GF : Q(BundledGFunctors.{0, 0, 0})} {bi : Q(BI $prop)} {eΔ''' : Q($prop)}
    (mvar : MVarId) (hyps''' : Hyps bi eΔ''') (name : Name) (vid : IVarId)
    (newHyp : Q(IProp $GF)) (newVal : Expr) (ks : Expr)
    (wpFn instWp s E Φ : Expr) (lemName : Name) (prefixArgs : Array Expr)
    (pfSplit pfLater : Expr) (subobjOK? : Option Expr := none) : ProofModeM Unit := do
  let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi name vid q(false) newHyp
  let loadedVal ← mkAppM ``C11.Val.loaded #[newVal]
  let eNext ← mkAppM ``C11.finish #[loadedVal, ks]
  let nextGoal : Q(IProp $GF) :=
    mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ]
  let pfCont ← addBIGoal hypsCont nextGoal
  let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
  let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
  let applied := mkAppN (mkConst lemName) prefixArgs
  let remTy ← inferType applied
  let (sideMvars, _, _) ← forallMetaTelescope remTy (kind := .syntheticOpaque)
  let nSide := sideMvars.size
  sideMvars[nSide - 3]!.mvarId!.assign pfSplit
  sideMvars[nSide - 2]!.mvarId!.assign pfLater
  sideMvars[nSide - 1]!.mvarId!.assign pfCont'
  for i in [0:nSide - 3] do
    let m := sideMvars[i]!
    if let some okPf := subobjOK? then
      let mTy ← instantiateMVars (← inferType m)
      let s' ← saveState
      try
        let cand ← (do
          let isPath := mTy.getAppFn.constName? == some ``Eq || mTy.isForall
          if isPath then
            let p1 ← mkAppM ``C11.IrisLogic.StoreOK.path #[okPf]
            if ← isDefEq (← inferType p1) mTy then return some p1
            let p2 ← mkAppM ``C11.IrisLogic.StoreOK.stable #[okPf]
            if ← isDefEq (← inferType p2) mTy then return some p2
          return none)
        if let some pf := cand then
          m.mvarId!.assign pf
          continue
        restoreState s'
      catch _ => restoreState s'
    solveStoreOrGoal m
  mvar.assign (mkAppN applied sideMvars)

/-- Core implementation of `c11_store` for already-evaluated `unseq` or `storeJoin` redexes.
    Supports `WritablePointsTo` (`q = 1`), `Writable`, and mutable `Var` (`ro = false`). -/
def elabC11StoreCore (hName? : Option Name) : TacticM Unit := do
  runC11Wp `c11_store fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let .wp wpFn instWp s E eRaw Φ := kind
      | throwIPMError "`c11_store` requires a `WP` goal (stores are not allowed under read-only `WPΔ`)"
    let e ← whnfHead eRaw
    let (isUnseq, a, τ, vPtr, vVal, ks, hl?, hr?, pl?, pr?) ← (do
      if e.isAppOfArity ``C11.ExecExpr.unseq 8 then
        let l ← whnfHead (e.getArg! 0)
        let r ← whnfHead (e.getArg! 1)
        unless l.isAppOfArity ``C11.ExecExpr.val 1 && r.isAppOfArity ``C11.ExecExpr.val 1 do
          throwIPMError "expected value operands in `unseq` store, got {l}, {r}"
        let stTgt ← whnf (e.getArg! 7)
        unless stTgt.isAppOfArity ``Option.some 2 do
          throwIPMError "`unseq` has no store target"
        let pair ← whnf (stTgt.getArg! 1)
        unless pair.isAppOfArity ``Prod.mk 4 do
          throwIPMError "malformed store target {pair}"
        return (true, pair.getArg! 2, pair.getArg! 3, l.getArg! 0, r.getArg! 0, e.getArg! 4,
          some (e.getArg! 2), some (e.getArg! 3), some (e.getArg! 5), some (e.getArg! 6))
      else if e.isAppOfArity ``C11.ExecExpr.resume 3 then
        let k ← whnf (e.getArg! 0)
        unless k.isAppOfArity ``C11.Frame.expr 2 do
          throwIPMError "expected `Frame.expr` frame in store"
        let ei ← whnf (k.getArg! 1)
        unless ei.isAppOfArity ``C11.EItem.storeJoin 2 do
          throwIPMError "expected `EItem.storeJoin` redex, got {ei}"
        let histW ← whnf (ei.getArg! 1)
        unless ← isDefEq histW (mkConst ``C11.Footprint.empty) do
          throwIPMError "expected empty history footprint in `storeJoin`, got {histW}"
        let vTup ← whnf (e.getArg! 1)
        unless vTup.isAppOfArity ``C11.Val.tuple 1 do
          throwIPMError "expected `Val.tuple [p, v]` in `storeJoin`, got {vTup}"
        let vs ← whnf (vTup.getArg! 0)
        unless vs.isAppOfArity ``List.cons 3 do
          throwIPMError "expected 2-element tuple in `storeJoin`"
        let vPtr := vs.getArg! 1
        let vs2 ← whnf (vs.getArg! 2)
        unless vs2.isAppOfArity ``List.cons 3 do
          throwIPMError "expected 2-element tuple in `storeJoin`"
        let vs3 ← whnf (vs2.getArg! 2)
        unless vs3.isAppOf ``List.nil do
          throwIPMError "expected exactly 2 elements in `storeJoin` tuple"
        let vVal := vs2.getArg! 1
        return (false, k.getArg! 0, ei.getArg! 0, vPtr, vVal, e.getArg! 2, none, none, none, none)
      else
        throwIPMError "expected `unseq` store or `resume (storeJoin ...)` redex, got {e}")
    let some p ← extractPtrVal? vPtr
      | throwIPMError "store address is not a concrete pointer value: {vPtr}"
    let solveOrGoal := solveStoreOrGoal
    -- Helper: synthesize `StoreOK` for a subobject/array pointer non-committingly
    let tryProveSubobjStoreOK? (am eff : Expr) : ProofModeM (Option Expr) := do
      let gTy ← whnf (← inferType G)
      let gTyArgs := gTy.getAppArgs
      let gProg := mkAppN (mkConst ``C11.IrisLogic.C11GS.prog) #[gTyArgs[0]!, gTyArgs[1]!, G]
      let gCfg := mkAppN (mkConst ``C11.IrisLogic.C11GS.cfg) #[gTyArgs[0]!, gTyArgs[1]!, G]
      let te ← mkAppM ``C11.Program.tagEnv #[gProg]
      let strict ← mkAppM ``C11.Config.strictAliasing #[gCfg]
      let place ← mkAppM ``C11.IrisLogic.Place.mk #[p, am, eff]
      let storeOKTy ← mkAppM ``C11.IrisLogic.StoreOK #[te, strict, place, τ]
      if let some pf ← trySolveSide? storeOKTy then
        return some pf
      let some (teC, htag) ← resolveTagEnvEq? G | return none
      let some (aid, dom, idx) ← extractObjPtr? p | return none
      let domW ← whnf dom
      let effW ← whnf eff
      let heff? : Option (Expr × Expr) ← (do
        let mkOr (r : Expr) (which : Nat) : MetaM Expr := do
          let d ← mkEq eff (← mkAppM ``C11.EffTypeState.declared #[r])
          let p ← mkEq eff (← mkAppM ``C11.EffTypeState.planned #[r])
          let s ← mkEq eff (← mkAppM ``C11.EffTypeState.established #[r])
          let ps ← mkAppM ``Or #[p, s]
          let refl ← mkEqRefl eff
          match which with
          | 0 => mkAppOptM ``Or.inl #[some d, some ps, some refl]
          | 1 => mkAppOptM ``Or.inr #[some d, some ps, some (← mkAppOptM ``Or.inl #[some p, some s, some refl])]
          | _ => mkAppOptM ``Or.inr #[some d, some ps, some (← mkAppOptM ``Or.inr #[some p, some s, some refl])]
        if effW.isAppOfArity ``C11.EffTypeState.declared 1 then
          let r := effW.getArg! 0
          return some (r, ← mkOr r 0)
        else if effW.isAppOfArity ``C11.EffTypeState.planned 1 then
          let r := effW.getArg! 0
          return some (r, ← mkOr r 1)
        else if effW.isAppOfArity ``C11.EffTypeState.established 1 then
          let r := effW.getArg! 0
          return some (r, ← mkOr r 2)
        else return none)
      let some (root, heffPf) := heff? | return none
      let amOrig ← mkAppM ``C11.AllocMeta.origin #[am]
      let wrapStoreOK (corePf : Expr) : MetaM Expr := do
        let fam ← withLocalDeclD `_t (mkConst ``C11.TagEnv) fun t => do
          mkLambdaFVars #[t] (← mkAppM ``C11.IrisLogic.StoreOK #[t, strict, place, τ])
        mkAppM ``Eq.mpr #[← mkAppM ``congrArg #[fam, htag], corePf]
      if domW.isAppOfArity ``C11.SubobjDomain.single 2 && (← isDefEq idx (mkNatLit 0)) then
        let path := domW.getArg! 1
        let rp ← mkAppM ``C11.resolvePath #[teC, root, path]
        let rpW ← whnf rp
        unless rpW.isAppOfArity ``Option.some 2 do return none
        let pair ← whnf (rpW.getArg! 1)
        let offC := pair.getArg! 2
        unless ← isDefEq (pair.getArg! 3) τ do return none
        let some hne ← trySolveSide? (← mkAppM ``Ne #[path, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)]) | return none
        let some hnc ← trySolveSide? (← mkEq (← mkAppM ``C11.pathIsConst #[teC, amOrig, path]) (mkConst ``Bool.false)) | return none
        let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[← mkAppM ``C11.sizeof #[teC, τ], mkNatLit 0]) | return none
        let some hnonchar ← trySolveSide? (← mkEq (← mkAppM ``C11.isCharacterType #[τ]) (mkConst ``Bool.false)) | return none
        let corePf ← mkAppOptM ``C11.IrisLogic.storeOK_subobj
          #[some teC, some strict, some aid, some am, some eff, some root, some τ, some path, some offC,
            some heffPf, some hne, some hnc, some (← mkEqRefl rp), some hszPos, some hnonchar]
        return some (← wrapStoreOK corePf)
      else if domW.isAppOfArity ``C11.SubobjDomain.array 2 then
        let basePath := domW.getArg! 1
        let rp ← mkAppM ``C11.resolvePath #[teC, root, basePath]
        let rpW ← whnf rp
        unless rpW.isAppOfArity ``Option.some 2 do return none
        let pair ← whnf (rpW.getArg! 1)
        let baseOff := pair.getArg! 2
        let arrTy ← whnf (pair.getArg! 3)
        unless arrTy.isAppOfArity ``C11.CType.array 2 do return none
        let lenOpt ← whnf (arrTy.getArg! 1)
        unless lenOpt.isAppOfArity ``Option.some 2 do return none
        let len := lenOpt.getArg! 1
        unless ← isDefEq (arrTy.getArg! 0) τ do return none
        let esz ← whnf (← mkAppM ``C11.sizeof #[teC, τ])
        let idxStep ← mkAppM ``C11.PathStep.index #[idx]
        let stepPath ← mkAppM ``List.append #[basePath, ← mkAppM ``List.cons #[idxStep, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)]]
        let some hnc ← trySolveSide? (← mkEq (← mkAppM ``C11.pathIsConst #[teC, amOrig, stepPath]) (mkConst ``Bool.false)) | return none
        let some hnf ← trySolveSide? (← mkEq (← mkAppM ``C11.IrisLogic.pathHitsFam #[teC, root, basePath]) (mkConst ``Bool.false)) | return none
        let some hlt ← trySolveSide? (← mkAppM ``LT.lt #[idx, len]) | return none
        let hstep ← mkAppOptM ``C11.IrisLogic.resolvePath_append_index
          #[some teC, some root, some basePath, some baseOff, some τ, some len, some idx, some hnf, some (← mkEqRefl rp), some hlt]
        let some hszPos ← trySolveSide? (← mkAppM ``GT.gt #[esz, mkNatLit 0]) | return none
        let some hnonchar ← trySolveSide? (← mkEq (← mkAppM ``C11.isCharacterType #[τ]) (mkConst ``Bool.false)) | return none
        let corePf ← mkAppOptM ``C11.IrisLogic.storeOK_array_elem
          #[some teC, some strict, some aid, some am, some eff, some root, some τ, some basePath,
            some baseOff, some len, some idx, some heffPf, some hnc, some (← mkEqRefl rp),
            some hstep, some hszPos, some hnonchar]
        return some (← wrapStoreOK corePf)
      else return none
    -- Try `Slice` fallback when no `WritablePointsTo`/`Writable`/`Var` matched
    let foundPt ← hyps.removeG false fun name vid pBool ty => do
      if let some target := hName? then
        if name != target then return none
      if isTrue pBool then return none
      match ← matchSpatialRes? G p τ true ty with
      | some view@(.writablePointsTo ..) => return some (name, vid, view)
      | some view@(.writable ..) => return some (name, vid, view)
      | some view@(.var ..) => return some (name, vid, view)
      | _ => return none
    if foundPt.isNone && !isUnseq then
      if let some (aid, _, _) ← extractObjPtr? p then
        let oneQp ← mkAppOptM ``OfNat.ofNat #[mkConst ``Qp, mkRawNatLit 1, none]
        -- Try mutable uninitialized `VarRaw` first-store (transitions `VarRaw sl` → `Var sl newLv`)
        let foundRaw ← hyps.removeG false fun name vid pBool ty => do
          if let some target := hName? then
            if name != target then return none
          if isTrue pBool then return none
          let tyW := ty.consumeMData
          unless tyW.isAppOfArity ``C11.IrisLogic.VarRaw 4 do return none
          let sl := tyW.getArg! 3
          let slAid ← whnf (← mkProjection sl `aid)
          let slTy ← whnf (← mkProjection sl `ty)
          unless (← isDefEq slAid aid) && (← isDefEq slTy τ) do return none
          let slPtr ← mkAppM ``C11.initialDeclaredPtr #[slAid, slTy]
          unless ← isDefEq slPtr p do return none
          let slRo ← whnf (← mkProjection sl `ro)
          let hro? ← (do
            if ← isDefEq slRo (mkConst ``Bool.false) then
              return some (← mkEqRefl (mkConst ``Bool.false))
            trySolveSide? (← mkEq slRo (mkConst ``Bool.false)))
          let some hro := hro? | return none
          return some (name, vid, sl, hro)
        if let some ⟨(name, vid, sl, hro), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := foundRaw then
          let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
          let τW ← whnf τ
          let (newLv, lemName, prefixArgs) ← (do
            if τW.isAppOfArity ``C11.CType.int 1 then
              let τi := τW.getArg! 0
              let some (τi', n) ← extractIntVal? vVal
                | throwIPMError "store value is not a concrete int value: {vVal}"
              unless ← isDefEq τi τi' do
                throwIPMError "store integer type mismatch: target has {τi}, value has {τi'}"
              let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              return (lv, ``C11.IrisLogic.tac_c11_store_compat_varRaw_int,
                #[GF, hlc, G, E, Φ, s, ehyps, eΔ'', eΔ''', a, sl, τi, n, ks, hro])
            else if τW.isAppOfArity ``C11.CType.ptr 2 then
              let qual := τW.getArg! 0
              let pt := τW.getArg! 1
              let some tgt ← extractPtrVal? vVal
                | throwIPMError "store value is not a concrete pointer value: {vVal}"
              let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              return (lv, ``C11.IrisLogic.tac_c11_store_compat_varRaw_ptr,
                #[GF, hlc, G, E, Φ, s, ehyps, eΔ'', eΔ''', a, sl, qual, pt, tgt, ks, hro])
            else
              throwIPMError "unsupported VarRaw store type {τW}")
          let newHyp : Q(IProp $GF) := mkAppN (mkConst ``C11.IrisLogic.Var) #[GF, hlc, G, sl, newLv]
          finishStoreWithCont mvar hyps''' name vid newHyp newLv ks wpFn instWp s E Φ lemName prefixArgs pfSplit pfLater
          return
        let (_, te) ← mkGProgTagEnv G
        let szExpr ← mkAppM ``C11.sizeof #[te, τ]
        let szNat? : Option Nat ← do
          let szW ← whnf szExpr
          pure (szW.rawNatLit?.orElse (fun _ => szW.nat?))
        let isKnownEmptyOrMismatch (oldBs : Expr) (targetSzNat? : Option Nat) : MetaM Bool := do
          let lenW ← whnf (← mkAppM ``List.length #[oldBs])
          let some k := lenW.rawNatLit?.orElse (fun _ => lenW.nat?) | return false
          if k == 0 then return true
          let some sz := targetSzNat? | return false
          return k != sz
        -- Try `.planned` / `.untyped` → `.established` whole-object establishment on full `Slice` at offset `0`
        let tryMatchEst (requireSolvedLen skipMismatch : Bool) := hyps.removeG false fun name vid pBool ty => do
          if let some target := hName? then
            if name != target then return none
          if isTrue pBool then return none
          let tyW := ty.consumeMData
          unless tyW.isAppOf ``C11.IrisLogic.Slice do return none
          let args := tyW.getAppArgs
          if args.size < 9 then return none
          unless (← isDefEq args[3]! aid) && (← isDefEq args[4]! (mkNatLit 0)) && (← isDefEq args[5]! oneQp) do return none
          let am := args[6]!; let eff := args[7]!; let oldBs := args[8]!
          let effW ← whnf eff
          let isPlannedOrUntyped ← (do
            if effW.isConstOf ``C11.EffTypeState.untyped then
              pure true
            else if effW.isAppOfArity ``C11.EffTypeState.planned 1 then
              isDefEq (effW.getArg! 0) τ
            else
              pure false)
          unless isPlannedOrUntyped do return none
          let amSz ← mkAppM ``C11.AllocMeta.size #[am]
          let amSzNat? : Option Nat ← do
            let amSzW ← whnf amSz
            pure ((amSzW.rawNatLit?.orElse (fun _ => amSzW.nat?)).orElse (fun _ => szNat?))
          if skipMismatch then
            if ← isKnownEmptyOrMismatch oldBs amSzNat? then return none
          let holdLenOpt? ← if requireSolvedLen then
              let holdLenTy ← mkEq (← mkAppM ``List.length #[oldBs]) amSz
              let some holdLen ← trySolveSide? holdLenTy | return none
              pure (some holdLen)
            else
              pure none
          let hEold ← (do
            let pEqTy ← mkEq eff (← mkAppM ``C11.EffTypeState.planned #[τ])
            let uEqTy ← mkEq eff (mkConst ``C11.EffTypeState.untyped)
            if effW.isConstOf ``C11.EffTypeState.untyped then
              mkAppOptM ``Or.inr #[some pEqTy, some uEqTy, some (← mkEqRefl eff)]
            else
              mkAppOptM ``Or.inl #[some pEqTy, some uEqTy, some (← mkEqRefl eff)])
          return some (name, vid, am, eff, oldBs, hEold, holdLenOpt?)
        let foundEst ← do
          if hName?.isSome then
            tryMatchEst false false
          else
            match ← tryMatchEst true true with
            | some r => pure (some r)
            | none => tryMatchEst false true
        if let some ⟨(name, vid, am, _eff, oldBs, hEold, holdLenOpt?), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := foundEst then
          let amSz ← mkAppM ``C11.AllocMeta.size #[am]
          let mkSide (ty : Expr) : ProofModeM Expr := do
            let m ← mkFreshExprMVar ty
            solveStoreOrGoal m
            pure m
          let hro ← mkSide (← mkEq (← mkAppM ``C11.AllocMeta.readOnly #[am]) (mkConst ``Bool.false))
          let holdLen ← match holdLenOpt? with
            | some pf => pure pf
            | none => mkSide (← mkEq (← mkAppM ``List.length #[oldBs]) amSz)
          let hszEq ← mkSide (← mkEq szExpr amSz)
          let hszPos ← mkSide (← mkAppM ``GT.gt #[amSz, mkNatLit 0])
          let halign ← mkSide (← mkAppM ``LE.le #[← mkAppM ``Max.max #[mkNatLit 1, ← mkAppM ``C11.alignof #[te, τ]], ← mkAppM ``C11.AllocMeta.align #[am]])
          let hnotChar ← mkSide (← mkEq (← mkAppM ``C11.isCharacterType #[τ]) (mkConst ``Bool.false))
          let nilP := mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.PathStep)
          let pSingle ← mkAppM ``C11.PtrVal.obj #[aid, ← mkAppM ``C11.SubobjDomain.single #[τ, nilP], mkNatLit 0]
          let pRaw ← mkAppM ``C11.PtrVal.obj #[aid, ← mkAppM ``C11.SubobjDomain.raw #[amSz], mkNatLit 0]
          let hpEq ← mkSide (← mkAppM ``Or #[← mkEq p pSingle, ← mkEq p pRaw])
          let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
          let τW ← whnf τ
          let (newHyp, newVal, lemName, prefixArgs) ← (do
            let effEst ← mkAppM ``C11.EffTypeState.established #[τ]
            if τW.isAppOfArity ``C11.CType.int 1 then
              let τi := τW.getArg! 0
              let some (τi', n) ← extractIntVal? vVal
                | throwIPMError "store value is not a concrete int value: {vVal}"
              unless ← isDefEq τi τi' do
                throwIPMError "store integer type mismatch: target has {τi}, value has {τi'}"
              let newBs ← mkAppM ``C11.encodeInt #[τi, n]
              let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              let h : Q(IProp $GF) := mkAppN (mkConst ``C11.IrisLogic.Slice) #[GF, hlc, G, aid, mkNatLit 0, oneQp, am, effEst, newBs]
              return (h, lv, ``C11.IrisLogic.tac_c11_store_establish_slice_int,
                #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, aid, am, _eff, p, τi, oldBs, n, ks,
                  hro, holdLen, hszEq, hszPos, halign, hnotChar, hpEq, hEold])
            else if τW.isAppOfArity ``C11.CType.ptr 2 then
              let qual := τW.getArg! 0
              let pt := τW.getArg! 1
              let some tgt ← extractPtrVal? vVal
                | throwIPMError "store value is not a concrete pointer value: {vVal}"
              let newBs ← mkAppM ``C11.encodePtr #[tgt]
              let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              let h : Q(IProp $GF) := mkAppN (mkConst ``C11.IrisLogic.Slice) #[GF, hlc, G, aid, mkNatLit 0, oneQp, am, effEst, newBs]
              return (h, lv, ``C11.IrisLogic.tac_c11_store_establish_slice_ptr,
                #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, aid, am, _eff, p, tgt, qual, pt, oldBs, ks,
                  hro, holdLen, hszEq, hszPos, halign, hnotChar, hpEq, hEold])
            else
              throwIPMError "unsupported slice establish store type {τW}")
          finishStoreWithCont mvar hyps''' name vid newHyp newVal ks wpFn instWp s E Φ lemName prefixArgs pfSplit pfLater
          return
        let tryMatchSlice (requireSolvedLen skipMismatch : Bool) := hyps.removeG false fun name vid pBool ty => do
          if let some target := hName? then
            if name != target then return none
          if isTrue pBool then return none
          let tyW := ty.consumeMData
          unless tyW.isAppOf ``C11.IrisLogic.Slice do return none
          let args := tyW.getAppArgs
          if args.size < 9 then return none
          unless (← isDefEq args[3]! aid) && (← isDefEq args[5]! oneQp) do return none
          let off := args[4]!; let am := args[6]!; let eff := args[7]!; let oldBs := args[8]!
          if skipMismatch then
            if ← isKnownEmptyOrMismatch oldBs szNat? then return none
          let some hvta ← proveVTADirect? G am eff p τ aid off | return none
          let hlenOpt? ← if requireSolvedLen then
              let hlenTy ← mkEq (← mkAppM ``List.length #[oldBs]) szExpr
              let some hlen ← trySolveSide? hlenTy | return none
              pure (some hlen)
            else
              pure none
          return some (name, vid, aid, off, am, eff, oldBs, hvta, hlenOpt?)
        let foundSl ← do
          if hName?.isSome then
            tryMatchSlice false false
          else
            match ← tryMatchSlice true true with
            | some r => pure (some r)
            | none => tryMatchSlice false true
        if let some ⟨(name, vid, aid, off, am, eff, oldBs, hvta, hlenOpt?), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := foundSl then
          let hlen ← match hlenOpt? with
            | some pf => pure pf
            | none =>
              let m ← mkFreshExprMVar (← mkEq (← mkAppM ``List.length #[oldBs]) szExpr)
              solveStoreOrGoal m
              pure m
          let hro ← mkFreshExprMVar (← mkEq (← mkAppM ``C11.AllocMeta.readOnly #[am]) (mkConst ``Bool.false))
          solveStoreOrGoal hro
          let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
          let τW ← whnf τ
          let (newHyp, newVal, lemName, prefixArgs) ← (do
            if τW.isAppOfArity ``C11.CType.int 1 then
              let τi := τW.getArg! 0
              let some (τi', n) ← extractIntVal? vVal
                | throwIPMError "store value is not a concrete int value: {vVal}"
              unless ← isDefEq τi τi' do
                throwIPMError "store integer type mismatch: target has {τi}, value has {τi'}"
              let newBs ← mkAppM ``C11.encodeInt #[τi, n]
              let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              let h : Q(IProp $GF) := mkAppN (mkConst ``C11.IrisLogic.Slice) #[GF, hlc, G, aid, off, oneQp, am, eff, newBs]
              return (h, lv, ``C11.IrisLogic.tac_c11_store_compat_slice_int,
                #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, aid, off, am, eff, p, τi, oldBs, n, ks, hvta, hlen, hro])
            else if τW.isAppOfArity ``C11.CType.ptr 2 then
              let qual := τW.getArg! 0
              let pt := τW.getArg! 1
              let some tgt ← extractPtrVal? vVal
                | throwIPMError "store value is not a concrete pointer value: {vVal}"
              let newBs ← mkAppM ``C11.encodePtr #[tgt]
              let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
              let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
              let h : Q(IProp $GF) := mkAppN (mkConst ``C11.IrisLogic.Slice) #[GF, hlc, G, aid, off, oneQp, am, eff, newBs]
              return (h, lv, ``C11.IrisLogic.tac_c11_store_compat_slice_ptr,
                #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, aid, off, am, eff, p, tgt, qual, pt, oldBs, ks, hvta, hlen, hro])
            else
              throwIPMError "unsupported slice store type {τW}")
          let subobjOK? ← tryProveSubobjStoreOK? am eff
          finishStoreWithCont mvar hyps''' name vid newHyp newVal ks wpFn instWp s E Φ lemName prefixArgs pfSplit pfLater subobjOK?
          return
    let some ⟨(name, vid, view), eΔ'', hyps'', _, _, _, _, pfSplit⟩ := foundPt
      | throwIPMError m!"cannot find full (`q = 1`) `Writable`, `WritablePointsTo`, mutable `Var`, or `Slice` for pointer {p} and type {τ}"
    let ⟨eΔ''', hyps''', pfLater⟩ ← iModAction hyps'' q(modality_laterN 1)
    let τW ← whnf τ
    let (isInt, newLv, intArgs?, ptrArgs?) ← (do
      if τW.isAppOfArity ``C11.CType.int 1 then
        let τi := τW.getArg! 0
        let some (τi', n) ← extractIntVal? vVal
          | throwIPMError "store value is not a concrete int value: {vVal}"
        unless ← isDefEq τi τi' do
          throwIPMError "store integer type mismatch: target has {τi}, value has {τi'}"
        let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        return (true, lv, some (τi, n), none)
      else if τW.isAppOfArity ``C11.CType.ptr 2 then
        let qual := τW.getArg! 0
        let pt := τW.getArg! 1
        let some tgt ← extractPtrVal? vVal
          | throwIPMError "store value is not a concrete pointer value: {vVal}"
        let ov ← mkAppM ``C11.ObjVal.ptr #[tgt]
        let lv ← mkAppM ``C11.LoadedVal.specified #[ov]
        return (false, lv, none, some (qual, pt, tgt))
      else
        throwIPMError "unsupported store type {τW} (expected `int` or `ptr`)")
    let newHyp : Q(IProp $GF) ← match view with
      | .writablePointsTo am Eeff _ _ =>
        pure (mkAppN (mkConst ``C11.IrisLogic.WritablePointsTo) #[GF, hlc, G, am, Eeff, p, τ, q(1 : Qp), newLv])
      | .writable place _ =>
        pure (mkAppN (mkConst ``C11.IrisLogic.Writable) #[GF, hlc, G, place, τ, newLv])
      | .var slot _ =>
        pure (mkAppN (mkConst ``C11.IrisLogic.Var) #[GF, hlc, G, slot, newLv])
      | _ => throwIPMError "internal error: unexpected view in store"
    let ⟨_, hypsCont, pfAdd⟩ := hyps'''.add bi name vid q(false) newHyp
    let loadedVal ← mkAppM ``C11.Val.loaded #[newLv]
    let eNext ← mkAppM ``C11.finish #[loadedVal, ks]
    let nextGoal : Q(IProp $GF) := mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, eNext, Φ]
    let pfCont ← addBIGoal hypsCont nextGoal
    let pfAddMp ← mkAppM ``Iris.BI.BIBase.BiEntails.mp #[pfAdd]
    let pfCont' ← mkAppM ``Iris.BI.Entails.trans #[pfAddMp, pfCont]
    let (lemName, prefixArgs) :=
      match view with
      | .var slot oldV =>
        if isUnseq then
          let hl := hl?.get!; let hr := hr?.get!; let pl := pl?.get!; let pr := pr?.get!
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_var_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, slot, τi, oldV, nVal, hl, hr, pl, pr, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_var_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, slot, qual, pt, tgt, oldV, hl, hr, pl, pr, ks])
        else
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_var_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, slot, τi, oldV, nVal, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_var_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, slot, qual, pt, tgt, oldV, ks])
      | .writable place oldV =>
        if isUnseq then
          let hl := hl?.get!; let hr := hr?.get!; let pl := pl?.get!; let pr := pr?.get!
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_writable_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, τi, oldV, nVal, hl, hr, pl, pr, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_writable_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, qual, pt, tgt, oldV, hl, hr, pl, pr, ks])
        else
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_writable_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, τi, oldV, nVal, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_writable_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, place, qual, pt, tgt, oldV, ks])
      | .writablePointsTo am Eeff _ oldV =>
        if isUnseq then
          let hl := hl?.get!; let hr := hr?.get!; let pl := pl?.get!; let pr := pr?.get!
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, τi, oldV, nVal, hl, hr, pl, pr, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_unseq_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, tgt, qual, pt, oldV, hl, hr, pl, pr, ks])
        else
          if isInt then
            let (τi, nVal) := intArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_int,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, τi, oldV, nVal, ks])
          else
            let (qual, pt, tgt) := ptrArgs?.get!
            (``C11.IrisLogic.tac_c11_store_compat_ptr,
              #[GF, hlc, G, s, E, Φ, ehyps, eΔ'', eΔ''', a, am, Eeff, p, tgt, qual, pt, oldV, ks])
      | _ => (``C11.IrisLogic.tac_c11_store_compat_int, #[])
    let applied := mkAppN (mkConst lemName) prefixArgs
    let remTy ← inferType applied
    let (sideMvars, _, _) ← forallMetaTelescope remTy
    let nSide := sideMvars.size
    sideMvars[nSide - 3]!.mvarId!.assign pfSplit
    sideMvars[nSide - 2]!.mvarId!.assign pfLater
    sideMvars[nSide - 1]!.mvarId!.assign pfCont'
    let subobjOK? ← match view with
      | .writablePointsTo am Eeff _ _ => tryProveSubobjStoreOK? am Eeff
      | _ => pure none
    for i in [0:nSide - 3] do
      let m := sideMvars[i]!
      let mTy ← instantiateMVars (← inferType m)
      if let some okPf := subobjOK? then
        let s' ← saveState
        try
          let cand ← (do
            if mTy.isForall then
              let p1 ← mkAppM ``C11.IrisLogic.StoreOK.path #[okPf]
              if ← isDefEq (← inferType p1) mTy then return some p1
              let p2 ← mkAppM ``C11.IrisLogic.StoreOK.stable #[okPf]
              if ← isDefEq (← inferType p2) mTy then return some p2
            return none)
          if let some pf := cand then
            m.mvarId!.assign pf
            continue
          restoreState s'
        catch _ => restoreState s'
      solveOrGoal m
    mvar.assign (mkAppN applied sideMvars)
  runC11Norm

/-- Extract a `LoadedVal` from `Val.loaded lv`, `Val.ofInt`, or `Val.ofPtr`. -/
def extractLoadedVal? (v : Expr) : MetaM (Option Expr) := do
  let v ← instantiateMVars v
  if let some (τi, n) ← extractIntVal? v then
    let ov ← mkAppM ``C11.ObjVal.int #[τi, n]
    return some (← mkAppM ``C11.LoadedVal.specified #[ov])
  if let some p ← extractPtrVal? v then
    let ov ← mkAppM ``C11.ObjVal.ptr #[p]
    return some (← mkAppM ``C11.LoadedVal.specified #[ov])
  let vW ← whnf v
  if vW.isAppOfArity ``C11.Val.loaded 1 then
    return some (vW.getArg! 0)
  return none

/-- Whole-statement and redex `c11_store`:
    When the goal is `WP (ExecExpr.expr a (.store τ ep ev) ks)`, evaluates `ep` and `ev`
    via `synthROEval` + `wp_store_ro_eval`, performs the store via `elabC11StoreCore`,
    and strips the inner `wp_val` wrapper cleanly while preserving any unsolved side goals. -/
def elabC11Store (hName? : Option Name) : TacticM Unit := do
  let g0 ← getMainGoal
  let isExprStore ← g0.withContext do
    let t0 ← instantiateMVars (← g0.getType)
    let some irisG := parseIrisGoal? t0 | return false
    let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return false
    let e ← whnfHead eRaw
    if e.isAppOfArity ``C11.ExecExpr.expr 3 then
      let term ← whnf (e.getArg! 1)
      return term.isAppOfArity ``C11.Term.store 3
    return false
  unless isExprStore do
    elabC11StoreCore hName?
    return
  let contRef ← IO.mkRef (none : Option MVarId)
  let origTail := (← getGoals).tail!
  runC11Wp `c11_store fun mvar {bi, GF, hlc, G, kind, ehyps, hyps, ..} => do
    let .wp wpFn instWp s E eRaw Φ := kind
      | throwIPMError "`c11_store` requires a `WP` goal"
    let e ← whnfHead eRaw
    let a := e.getArg! 0
    let term ← whnf (e.getArg! 1)
    let ks := e.getArg! 2
    let τ := term.getArg! 0
    let ep := term.getArg! 1
    let ev := term.getArg! 2
    let hfn? ← resolveFnPair? G a
    let r1 ← synthROEval GF hlc G E a hfn? bi ehyps hyps ep
    let r2 ← synthROEval GF hlc G E a hfn? bi r1.eΔ' r1.hyps' ev
    let some p ← extractPtrVal? r1.val
      | throwIPMError m!"c11_store: store target address did not evaluate to a concrete pointer: {r1.val}"
    let some newV ← extractLoadedVal? r2.val
      | throwIPMError m!"c11_store: store value did not evaluate to a loaded value: {r2.val}"
    let loadedVal ← mkAppM ``C11.Val.loaded #[newV]
    let pVal ← mkAppM ``C11.Val.ofPtr #[p]
    let empFoot := mkConst ``C11.Footprint.empty
    let sj ← mkAppM ``C11.EItem.storeJoin #[τ, empFoot]
    let fr ← mkAppM ``C11.Frame.expr #[a, sj]
    let tup ← mkAppM ``C11.Val.tuple #[← mkAppM ``List.cons #[pVal, ← mkAppM ``List.cons #[loadedVal, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.Val)]]]
    let eMid ← mkAppM ``C11.ExecExpr.resume #[fr, tup, mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``C11.Frame)]
    let outerPost ← withLocalDeclD `v (mkConst ``C11.Val) fun v => do
      let f ← mkAppM ``C11.finish #[v, ks]
      let wpF : Q(IProp $GF) := mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, s, E, f, Φ]
      mkLambdaFVars #[v] wpF
    let midGoal : Q(IProp $GF) := mkAppN wpFn #[q(IProp $GF), mkConst ``C11.ExecExpr, mkConst ``C11.Val, mkConst ``Iris.Stuckness, instWp, mkConst ``Iris.Stuckness.NotStuck, E, eMid, outerPost]
    let pfCont ← addBIGoal hyps midGoal
    contRef.set (some pfCont.mvarId!)
    let pf ← (do
      if r1.isEmp && r2.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_c11_store_ro_emp
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps,
            some a, some τ, some p, some newV, some ep, some ev, some ks,
            some r1.pfRO, some r2.pfRO, some pfCont]
      else if r1.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_c11_store_ro_r
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps, some r2.eΔ', some r2.res,
            some a, some τ, some p, some newV, some ep, some ev, some ks,
            some r2.pfBi, some r1.pfRO, some r2.pfRO, some pfCont]
      else if r2.isEmp then
        mkAppOptM ``C11.IrisLogic.tac_c11_store_ro_l
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps, some r1.eΔ', some r1.res,
            some a, some τ, some p, some newV, some ep, some ev, some ks,
            some r1.pfBi, some r1.pfRO, some r2.pfRO, some pfCont]
      else
        let pfBi ← mkAppOptM ``C11.IrisLogic.bi_split_append
          #[some GF, some ehyps, some r1.eΔ', some r2.eΔ', some r1.res, some r2.res,
            some r1.pfBi, some r2.pfBi]
        mkAppOptM ``C11.IrisLogic.tac_c11_store_ro
          #[some GF, some hlc, some G, some E, some Φ, some s, some ehyps, some r2.eΔ', some r1.res, some r2.res,
            some a, some τ, some p, some newV, some ep, some ev, some ks,
            some pfBi, some r1.pfRO, some r2.pfRO, some pfCont])
    mvar.assign pf
  -- Step the saved continuation `MVarId` directly, preserving ALL pure side obligations and sibling goals!
  if let some contMv ← contRef.get then
    let allGoals ← getGoals
    let sideGoals := allGoals.filter (fun g => g != contMv && !origTail.contains g)
    setGoals [contMv]
    elabC11StoreCore hName?
    let _ ← tryTac (← `(tactic| c11_val))
    runC11Norm
    let contOut ← getGoals
    setGoals (contOut ++ sideGoals ++ origTail)
  else
    let _ ← withMainGoalOnly do
      elabC11StoreCore hName?
      let _ ← tryTac (← `(tactic| c11_val))
      runC11Norm
      return true

/-- Automatically evaluate operands (when given a whole `Term.store`) and locate full
    `Writable`, `WritablePointsTo`, or mutable `Var` to perform the store. -/
syntax "c11_store" (colGt ident)? : tactic

elab_rules : tactic
  | `(tactic| c11_store) => elabC11Store none
  | `(tactic| c11_store $h:ident) => elabC11Store (some h.getId)

/-- Invoke `wp_convPtr_malloc_obj` (for Clang's `(T*)malloc(sizeof(T))`) or
    `wp_malloc_obj` (for raw `.malloc (some τ) sz al`), discharging size/alignment
    and `isCharacterType` side goals automatically and splitting into `null` and
    `success` branches. -/
syntax "c11_malloc" : tactic

elab_rules : tactic
  | `(tactic| c11_malloc) => do
    stripLaters
    let g0 ← getMainGoal
    let isConvPtr ← g0.withContext do
      let t0 ← instantiateMVars (← g0.getType)
      let some irisG := parseIrisGoal? t0 | return false
      let some (_, _, _, _, eRaw, _) := parseWpApp? irisG.goal | return false
      let e ← whnfHead eRaw
      unless e.isAppOfArity ``C11.ExecExpr.expr 3 do return false
      let term ← whnf (e.getArg! 1)
      unless term.isAppOfArity ``C11.Term.convPtr 2 do return false
      let inner ← whnf (term.getArg! 1)
      return inner.isAppOfArity ``C11.Term.malloc 3
    if isConvPtr then
      evalTactic (← `(tactic| (
        iapply C11.IrisLogic.wp_convPtr_malloc_obj _ _ _ _ _
          (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith) (by decide)
        iintro !>
        isplit)))
    else
      evalTactic (← `(tactic| (
        iapply C11.IrisLogic.wp_malloc_obj _ _ _ _ _
          (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith) (by c11_arith)
        iintro !>
        isplit)))

/-- Free a heap pointer:
    - `c11_free` — steps `Term.free` (if present), evaluates the pointer via `c11_eval`,
      and closes `wp_free_null` on `NULL`.
    - `c11_free H` — steps `Term.free` (if present), evaluates the pointer via `c11_eval`,
      and applies `wp_free_null` or `wp_free_obj $$ H`.
    - `c11_free Hm with [Hs1, Hs2, ...]` — merges contiguous `Slice`s covering the object
      into `FullBlock` and applies `wp_free`. -/
syntax "c11_free" : tactic
syntax "c11_free " colGt specPat : tactic
syntax "c11_free " colGt ident " with " "[" ident,+ "]" : tactic

macro_rules
  | `(tactic| c11_free) =>
    `(tactic| (
      try (iapply C11.IrisLogic.wp_term_free; iintro !>; c11_norm)
      try c11_eval
      iapply C11.IrisLogic.wp_free_null
      iintro !>; c11_norm))
  | `(tactic| c11_free $h:specPat) =>
    `(tactic| (
      try (iapply C11.IrisLogic.wp_term_free; iintro !>; c11_norm)
      try c11_eval
      first
      | (iapply C11.IrisLogic.wp_free_null; iintro !>; c11_norm)
      | (iapply C11.IrisLogic.wp_free_obj $$ $h; iintro !>; c11_norm)))
  | `(tactic| c11_free $hm:ident with [$hs:ident,*]) => do
    let spm : Lean.TSyntax `specPat ← `(specPat| $hm:ident)
    let tmp := Lean.mkIdent `__c11_hfb_tmp
    let spTmp : Lean.TSyntax `specPat ← `(specPat| $tmp:ident)
    `(tactic| (
      try (iapply C11.IrisLogic.wp_term_free; iintro !>; c11_norm)
      try c11_eval
      c11_merge_fullblock [$hs,*] as $tmp
      iapply C11.IrisLogic.wp_free _ _ _ _ _ _ _
        (by c11_arith) (by c11_arith) (by first | rfl | (simp only [C11.initialHeapPtr, *]; rfl))
        $$ $spm $spTmp
      iintro !>; c11_norm))

end

end C11.IrisLogic
