module

public import Examples.Common

@[expose] public section

/-!
# Example: `heap_pair.c` — Nondeterministic `malloc`, Struct Fields & `free`

Loads `examples/heap_pair.c` via `#c11_load_c` and proves `heap_pair_adequate`,
showing `main()` safely returns `-1` (allocation failure) or `42` (allocated & freed).
Uses `HeapObj`/`Freeable`, `Var`/`VarRaw`, `validTypedAccess_subobj`/`storeOK_subobj`,
`PointsTo_split_merge`, `wp_store_ro_eval` + `c11_store`, and `c11_return`.
-/

namespace Examples.HeapPair

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (qNone callMain evalTermBinOp_add_int)

#c11_load_c heapPairProg "examples/heap_pair.c"

abbrev pPair : CType := .ptr qNone (.struct "Pair")
abbrev pairTagEnv : C11.TagEnv := heapPairProg.tagEnv
abbrev heapPairMainFun : FunDef := heapPairProg_fn_main

theorem heap_pair_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState heapPairProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain heapPairProg) σ0
        (fun v _ => v = .ofInt tInt (-1) ∨ v = .ofInt tInt 42) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S heapPairProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have htag : G.prog.tagEnv = pairTagEnv := by rw [hprog]
  have hsz4 : C11.sizeof G.prog.tagEnv (.int tInt) = 4 := by rw [htag]; decide
  have hsz8 : C11.sizeof G.prog.tagEnv (.struct "Pair") = 8 := by rw [htag]; decide
  have hszP8 : C11.sizeof G.prog.tagEnv pPair = 8 := by rw [htag]; decide
  have halP8 : C11.alignof G.prog.tagEnv pPair = 8 := by rw [htag]; decide
  have hal4 : C11.alignof G.prog.tagEnv (.struct "Pair") = 4 := by rw [htag]; decide
  have hqEq : C11.qNone = qNone := rfl
  have hlkM : C11.lookupFunByName G.prog "main" = some (0, heapPairMainFun) := by rw [hprog]; rfl
  let post : Val → IProp C11S := fun v => iprop(⌜v = Val.ofInt tInt (-1) ∨ v = Val.ofInt tInt 42⌝)
  unfold callMain
  c11_cfg
  have hentryM : heapPairMainFun.entry = 8 := rfl
  rw [hentryM]
  simp only [hqEq]
  let am0 : Activation := ⟨some 0, [], []⟩
  let kOut := Frame.call Activation.empty
  iapply wp_enterScope_cons_raw am0 1 1 pPair [(2, .int tInt)] [] (.block 8) [kOut] (by omega)
  iintro !> %slP %⟨hdP, htP, hroP⟩ HrawP
  iapply wp_enterScope_cons_raw am0 1 2 (.int tInt) [] [(1, slP.aid)] (.block 8) [kOut] (by omega)
  iintro !> %slS %⟨hdS, htS, hroS⟩ HrawS
  c11_cfg
  let am1 : Activation := ⟨some 0, [⟨1, [(2, slS.aid), (1, slP.aid)]⟩], []⟩
  have hfn1 : am1.fn.bind (C11.lookupFunById G.prog) = some heapPairMainFun := by rw [hprog]; rfl
  have haddrP : ∀ Q : IProp C11S, ⊢ ROEval (GF := C11S) ⊤ am1 (.localAddr 1)
      (.ofPtr (C11.initialDeclaredPtr slP.aid pPair)) Q := fun Q =>
    roEval_localAddr am1 1 heapPairMainFun slP.aid pPair Q hfn1 rfl rfl
  have haddrS : ∀ Q : IProp C11S, ⊢ ROEval (GF := C11S) ⊤ am1 (.localAddr 2)
      (.ofPtr (C11.initialDeclaredPtr slS.aid (.int tInt))) Q := fun Q =>
    roEval_localAddr am1 2 heapPairMainFun slS.aid (.int tInt) Q hfn1 rfl rfl
  have hinitP (tgt : PtrVal) (next : BlockId) :
      ⊢ VarRaw (GF := C11S) slP -∗
        ▷ (Var slP (.specified (.ptr tgt)) -∗
            WP (ExecExpr.transfer am1 (.block next) [kOut]) @ Iris.Stuckness.NotStuck; ⊤ {{ post }}) -∗
        WP (ExecExpr.resume (.stmt am1 (.initDecl 1 next)) (.loaded (.specified (.ptr tgt))) [kOut])
          @ Iris.Stuckness.NotStuck; ⊤ {{ post }} := by
    have h := wp_resume_initDecl_var (GF := C11S) (s := Iris.Stuckness.NotStuck) (E := ⊤) (Φ := post)
      am1 slP next heapPairMainFun (.specified (.ptr tgt)) (C11.encodePtr tgt) [kOut]
      hfn1 (by rw [hdP]; rfl) (by rw [hdP, htP]; rfl)
      (by rw [htP]; exact encodeObj_ptr_ok G.prog.tagEnv qNone (.struct "Pair") tgt)
      (by rw [htP, C11.encodePtr_length, hszP8])
      (by rw [htP]; exact represents_ptr_ok G.prog.tagEnv qNone (.struct "Pair") tgt hszP8)
    rw [hdP] at h
    exact h
  have hinitS (n : Int) (next : BlockId) (hr : C11.inRange tInt n = true) :
      ⊢ VarRaw (GF := C11S) slS -∗
        ▷ (Var slS (.specified (.int tInt n)) -∗
            WP (ExecExpr.transfer am1 (.block next) [kOut]) @ Iris.Stuckness.NotStuck; ⊤ {{ post }}) -∗
        WP (ExecExpr.resume (.stmt am1 (.initDecl 2 next)) (.loaded (.specified (.int tInt n))) [kOut])
          @ Iris.Stuckness.NotStuck; ⊤ {{ post }} := by
    have h := wp_resume_initDecl_var (GF := C11S) (s := Iris.Stuckness.NotStuck) (E := ⊤) (Φ := post)
      am1 slS next heapPairMainFun (.specified (.int tInt n)) (encodeInt tInt n) [kOut]
      hfn1 (by rw [hdS]; rfl) (by rw [hdS, htS]; rfl)
      (by rw [htS]; exact encodeObj_int_ok G.prog.tagEnv tInt n hr)
      (by rw [htS, encodeInt_length, hsz4]; rfl)
      (by rw [htS]; exact represents_int_ok G.prog.tagEnv tInt n hr)
    rw [hdS] at h
    exact h
  -- Block 8: struct Pair *p = malloc(sizeof(struct Pair));
  iapply (wp_step_det_pure rfl (fun _ _ _ => rfl))
  iintro !>
  iapply wp_malloc_obj am1 (.struct "Pair") 8 8 _ (by omega) (by omega) (by omega) (by omega) (by omega)
  iintro !>
  isplit
  · -- Branch A: malloc returned NULL -> return -1
    dsimp only [finish]
    iapply wp_step_det_pure rfl (fun _ _ _ => by
      simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, C11.convPtr, finish]; rfl)
    iintro !>
    iapply hinitP .null 7 $$ HrawP
    iintro !> HvarP
    c11_cfg
    iapply wp_expr_ro am1 _ [Frame.stmt am1 (.branch 6 5), kOut]
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb := wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤ {{ post }}))
      (.expr am1 (.unOp .logNot tInt)) (.expr am1 (.load pPair (.localAddr 1)) [])
    dsimp only [plug, List.nil_append] at hb ⊢
    simp only [hqEq]
    iapply hb
    have hlp : ⊢ ROEval (GF := C11S) ⊤ am1 (.load pPair (.localAddr 1)) (.ofPtr .null)
        (Var slP (.specified (.ptr .null))) := by
      simpa only [hdP] using roEval_load_var_ptr am1 slP qNone (.struct "Pair") .null heapPairMainFun
        htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
    iapply wpΔ_wand $$ [HvarP] [HrawS]
    · iapply hlp $$ HvarP
    · iintro %v1 ⟨%hv1, HvarP⟩
      subst hv1
      iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => by
        simp [stepsTagged, C11.stepResumeExpr, C11.evalTermUnOp, C11.valAsTruthy, Val.ofPtr, finish]; rfl)
      iintro !>
      c11_val
      c11_cfg
      let am1t : Activation := { am1 with scopes := ⟨2, []⟩ :: am1.scopes }
      iapply wp_term_unOp am1t .neg tInt (.val (.ofInt tInt 1)) _
      iintro !>
      iapply wp_term_val am1t (.ofInt tInt 1) _
      iintro !>
      dsimp only [finish]
      iapply (wp_step_det_pure (e' := ExecExpr.resume (.stmt am1t .ret) (.ofInt tInt (-1)) [kOut])
        rfl (fun _ _ _ => by
          simp [stepList, stepsTagged, C11.stepResumeExpr, C11.evalTermUnOp, C11.evalUnOp,
            C11.valAsInt?, Val.ofInt, finish, show C11.inRange tInt 1 = true by decide,
            show C11.inRange tInt (-1) = true by decide,
            show C11.promoteInt tInt = tInt from rfl,
            show tInt.signedness = .signed from rfl]; rfl))
      iintro !>
      dsimp only [am1t, am1, kOut]
      c11_return
      c11_pures
      c11_val
      ipureintro; exact .inl rfl
  · -- Branch B: malloc succeeded -> write p->x = 17, p->y = 25, sum = p->x + p->y, free(p), return 42
    iintro %aidH %pH %amH Hheap %⟨hszH, halH⟩
    unfold HeapObj
    icases Hheap with ⟨%aidH', %amH', %⟨hpH_eq, hszPair_pos, hszPair_le, halPair_le, hdurH, horigH, hroH⟩, HmH, #HinfoH, %⟨hszH', halH'⟩, HsH⟩
    dsimp only [finish]
    have hcvH : ∀ m, C11.requireLive m aidH' = .ok amH' →
        C11.convPtr G.prog.tagEnv m (.struct "Pair") pH = .ok pH := by
      intro m hreq; rw [htag, hpH_eq]
      simp [C11.convPtr, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
        show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide,
        show C11.alignof pairTagEnv (.struct "Pair") = 4 by decide,
        show C11.isCharacterType (.struct "Pair") = false by decide,
        show C11.typesCompatible (.struct "Pair") (.struct "Pair") = true by decide]
      rfl
    iapply wp_step_det_slice (by decide : (List.replicate 8 MemByte.unspec).length > 0) rfl
      (fun σ hp _ hreq => by
        simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcvH σ.mem hreq, finish]; rfl)
      $$ HsH
    iintro !> HsH
    iapply hinitP pH 7 $$ HrawP
    iintro !> HvarP
    -- Split 8-byte struct Slice into field x (bytes 0..3) and field y (bytes 4..7)
    have hsp := Slice_split_at (GF := C11S) aidH' 0 1 amH' (.planned (.struct "Pair")) (List.replicate 8 .unspec) 4
    have htk : (List.replicate 8 MemByte.unspec).take 4 = List.replicate 4 .unspec := rfl
    have hdp : (List.replicate 8 MemByte.unspec).drop 4 = List.replicate 4 .unspec := rfl
    rw [htk, hdp, show 0 + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp
    icases hsp.mp $$ HsH with ⟨HsX, HsY⟩
    let plX : Place := ⟨.obj aidH' (.single (.struct "Pair") [.field 0]) 0, amH', .planned (.struct "Pair")⟩
    let plY : Place := ⟨.obj aidH' (.single (.struct "Pair") [.field 1]) 0, amH', .planned (.struct "Pair")⟩
    have hvtaX : validTypedAccess G.prog.tagEnv amH' (.planned (.struct "Pair")) plX.ptr (.int tInt) aidH' 0 :=
      validTypedAccess_subobj (.inr (.inl rfl)) (by rw [htag]; decide) (by rw [htag]; decide)
        (by rw [htag] at hszPair_le ⊢; exact Nat.le_trans (by decide) hszPair_le) (by rw [htag]; decide)
    have hvtaY : validTypedAccess G.prog.tagEnv amH' (.planned (.struct "Pair")) plY.ptr (.int tInt) aidH' 4 :=
      validTypedAccess_subobj (.inr (.inl rfl)) (by rw [htag]; decide) (by rw [htag]; decide)
        (by rw [htag] at hszPair_le ⊢; exact Nat.le_trans (by decide) hszPair_le) (by rw [htag]; decide)
    have hokX : StoreOK G.prog.tagEnv G.cfg.strictAliasing plX (.int tInt) :=
      storeOK_subobj (off := 0) (.inr (.inl rfl)) (by decide) (by rw [htag, horigH]; decide)
        (by rw [htag]; decide) (by rw [htag]; decide) (by decide)
    have hokY : StoreOK G.prog.tagEnv G.cfg.strictAliasing plY (.int tInt) :=
      storeOK_subobj (off := 4) (.inr (.inl rfl)) (by decide) (by rw [htag, horigH]; decide)
        (by rw [htag]; decide) (by rw [htag]; decide) (by decide)
    have hmsX : ∀ m, C11.requireLive m aidH' = .ok amH' →
        C11.memberShift G.prog.tagEnv m pH "Pair" "x" = .ok plX.ptr := by
      intro m hreq; rw [htag, hpH_eq]
      have hdom : C11.resolveDomain pairTagEnv (.single (.struct "Pair") []) = some ⟨0, .struct "Pair", 8, 1⟩ := by decide
      have hlk : C11.lookupTag pairTagEnv "Pair" =
          some (.structDef [{ name := "x", ty := .int tInt, offset := 0, isConst := false },
                            { name := "y", ty := .int tInt, offset := 4, isConst := false }] none 8 4) := by decide
      simp [C11.memberShift, C11.initialHeapPtr, hreq, hdom, hlk, C11.SubobjDomain.elemPath, plX, C11.findFieldOrd, bind, Except.bind]
    have hmsY : ∀ m, C11.requireLive m aidH' = .ok amH' →
        C11.memberShift G.prog.tagEnv m pH "Pair" "y" = .ok plY.ptr := by
      intro m hreq; rw [htag, hpH_eq]
      have hdom : C11.resolveDomain pairTagEnv (.single (.struct "Pair") []) = some ⟨0, .struct "Pair", 8, 1⟩ := by decide
      have hlk : C11.lookupTag pairTagEnv "Pair" =
          some (.structDef [{ name := "x", ty := .int tInt, offset := 0, isConst := false },
                            { name := "y", ty := .int tInt, offset := 4, isConst := false }] none 8 4) := by decide
      simp [C11.memberShift, C11.initialHeapPtr, hreq, hdom, hlk, C11.SubobjDomain.elemPath, plY, C11.findFieldOrd, bind, Except.bind]
    have hloadVarP : ⊢ ROEval (GF := C11S) ⊤ am1 (.load pPair (.localAddr 1)) (.ofPtr pH)
        (Var slP (.specified (.ptr pH))) := by
      simpa only [hdP] using roEval_load_var_ptr am1 slP qNone (.struct "Pair") pH heapPairMainFun
        htP hfn1 (by rw [hdP]; rfl) (by rw [hdP]; rfl)
    -- Block 7: if (p == NULL) ... -> false
    c11_cfg
    iapply wp_expr_ro am1 _ [Frame.stmt am1 (.branch 6 5), kOut]
    iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
    iintro !>
    have hb7 := wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
      (Φ := fun v => iprop(WP (finish v [Frame.stmt am1 (.branch 6 5), kOut]) @ Iris.Stuckness.NotStuck; ⊤ {{ post }}))
      (.expr am1 (.unOp .logNot tInt)) (.expr am1 (.load pPair (.localAddr 1)) [])
    dsimp only [plug, List.nil_append] at hb7 ⊢
    simp only [hqEq]
    iapply hb7
    iapply wpΔ_wand $$ [HvarP] [HrawS HmH HsX HsY]
    · iapply hloadVarP $$ HvarP
    · iintro %v1 ⟨%hv1, HvarP⟩
      subst hv1
      have htruth : ∀ m, C11.requireLive m aidH' = .ok amH' → C11.valAsTruthy G.prog.tagEnv m (.ofPtr pH) = .ok true := by
        intro m hreq; rw [htag, hpH_eq]
        have hdom : C11.resolveDomain pairTagEnv (.single (.struct "Pair") []) = some ⟨0, .struct "Pair", 8, 1⟩ := by decide
        simp [C11.valAsTruthy, C11.initialHeapPtr, Val.ofPtr, hreq, hdom, bind, Except.bind]
      iapply wpΔ_step_det_slice (by decide : (List.replicate 4 MemByte.unspec).length > 0)
        rfl (by intro r h; cases h) (fun σ hp _ hreq => by
          simp [stepsTagged, C11.stepResumeExpr, C11.evalTermUnOp, hp, htruth σ.mem hreq, finish]; rfl) $$ HsX
      iintro !> HsX
      c11_val
      iapply wp_resume_branch_false am1 6 5 (.ofInt tInt 0) [kOut] (fun _ => rfl)
      iintro !>
      -- Block 5: p->x = 17;
      c11_cfg
      simp only [hqEq]
      ihave HwX : plX ↦? (.int tInt) $$ [HsX]
      · iapply slice_to_writable hvtaX (by simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux, hsz4]) hroH hokX $$ HsX
      iapply wp_store_ro_eval am1 (.int tInt) plX.ptr (.specified (.int tInt 17))
        (.memberShift (.load pPair (.localAddr 1)) "Pair" "x") (.val (.ofInt tInt 17)) _
        iprop(Var slP (.specified (.ptr pH)) ∗ Slice aidH' 4 1 amH' (.planned (.struct "Pair")) (List.replicate 4 .unspec))
        iprop(True) $$ [] [] [HvarP HsY] [] [HrawS HmH HwX]
      · iintro ⟨Hp, Hy⟩
        iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "x" pH plX.ptr aidH' 4 1 amH' (.planned (.struct "Pair"))
          (List.replicate 4 .unspec) _ (by decide) hmsX $$ Hp Hy [] []
        · iapply hloadVarP
        · iintro Hp' Hy'
          isplitr
          · ipureintro; rfl
          · iframe Hp' Hy'
      · rw [show Val.loaded (.specified (.int tInt 17)) = Val.ofInt tInt 17 from rfl]
        iapply roEval_val
      · iframe HvarP HsY
      · itrivial
      · iintro ⟨HvarP, HsY⟩ _
        c11_store HwX
        c11_val
        -- Block 4: p->y = 25;
        c11_cfg
        simp only [hqEq]
        ihave HwY : plY ↦? (.int tInt) $$ [HsY]
        · iapply slice_to_writable hvtaY (by simp [C11.Represents, C11.typeDepth, C11.typeDepthAux, C11.RepresentsAux, hsz4]) hroH hokY $$ HsY
        -- Share a 1/2 read-only slice of `plX` as liveness witness for `memberShift`!
        ihave HptX : PointsTo plX.am plX.eff plX.ptr (.int tInt) 1 (.specified (.int tInt 17)) $$ [HwX]
        · iapply writable_to_pt $$ HwX
        have hsmX := PointsTo_split_merge (GF := C11S) plX.am plX.eff plX.ptr (.int tInt)
          (.specified (.int tInt 17)) (Qp.half 1) (Qp.half 1)
        rw [Qp.half_add_half 1] at hsmX
        icases hsmX.mp $$ HptX with ⟨HptX1, HptX2⟩
        have hup1 : PointsTo (GF := C11S) plX.am plX.eff plX.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt 17)) ⊢
            Slice aidH' 0 (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt 17) := by
          unfold PointsTo
          iintro ⟨%a1', %o1', %bs1', %⟨hv1', _, hr1'⟩, Hs⟩
          have ha1' : a1' = aidH' := hv1'.1.symm; subst a1'
          have ho1' : o1' = 0 := by
            rcases hv1' with ⟨_, di, hdom, _, _, hoff, _, _, _⟩; rw [htag] at hdom
            have hd : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
            rw [hd] at hdom; have := (Option.some.inj hdom).symm; subst this; simpa using hoff
          subst o1'; have := rep_int_bytes hr1'; subst bs1'; iexact Hs
        ihave HsX1 : Slice aidH' 0 (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt 17) $$ [HptX1]
        · iapply hup1 $$ HptX1
        iapply wp_store_ro_eval am1 (.int tInt) plY.ptr (.specified (.int tInt 25))
          (.memberShift (.load pPair (.localAddr 1)) "Pair" "y") (.val (.ofInt tInt 25)) _
          iprop(Var slP (.specified (.ptr pH)) ∗ Slice aidH' 0 (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt 17))
          iprop(True) $$ [] [] [HvarP HsX1] [] [HrawS HmH HwY HptX2]
        · iintro ⟨Hp, Hx⟩
          iapply wpΔ_memberShift_ro_sep am1 _ "Pair" "y" pH plY.ptr aidH' 0 (Qp.half 1) amH' (.planned (.struct "Pair"))
            (encodeInt tInt 17) _ (by rw [encodeInt_length]; decide) hmsY $$ Hp Hx [] []
          · iapply hloadVarP
          · iintro Hp' Hx'
            isplitr
            · ipureintro; rfl
            · iframe Hp' Hx'
        · rw [show Val.loaded (.specified (.int tInt 25)) = Val.ofInt tInt 25 from rfl]
          iapply roEval_val
        · iframe HvarP HsX1
        · itrivial
        · iintro ⟨HvarP, HsX1⟩ _
          c11_store HwY
          c11_val
          -- Recombine `plX` (1/2 + 1/2 = 1)
          ihave HptX1 : PointsTo plX.am plX.eff plX.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt 17)) $$ [HsX1]
          · unfold PointsTo; iexists aidH', 0, encodeInt tInt 17
            isplitr; · ipureintro; exact ⟨hvtaX, by rw [encodeInt_length, hsz4]; rfl, represents_int_ok G.prog.tagEnv tInt 17 (by decide)⟩
            iexact HsX1
          ihave HptXFull : PointsTo plX.am plX.eff plX.ptr (.int tInt) 1 (.specified (.int tInt 17)) $$ [HptX1 HptX2]
          · iapply hsmX.mpr; iframe HptX1 HptX2
          ihave HptYFull : PointsTo plY.am plY.eff plY.ptr (.int tInt) 1 (.specified (.int tInt 25)) $$ [HwY]
          · iapply writable_to_pt $$ HwY
          -- Split `Var slP` into `(SlotLife, PointsTo)` so we can halve `p` for `p->x + p->y`
          have hroPf : slP.ro = false := hroP
          unfold Var VarPts Writable WritablePointsTo
          simp only [htP, hroPf, Bool.false_eq_true, ↓reduceIte]
          icases HvarP with ⟨HlP, %hroP', %hokP', HptP⟩
          have hsmP := PointsTo_split_merge (GF := C11S) (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff
            (slP.place G.prog.tagEnv).ptr pPair (.specified (.ptr pH)) (Qp.half 1) (Qp.half 1)
          rw [Qp.half_add_half 1] at hsmP
          icases hsmP.mp $$ HptP with ⟨Hp1, Hp2⟩
          -- Block 3: int sum = p->x + p->y;
          -- Halve `p`, `p->x`, and `p->y` so each operand reads its field + has a disjoint witness for `memberShift`!
          c11_cfg
          simp only [hqEq]
          have hsmX2 := PointsTo_split_merge (GF := C11S) plX.am plX.eff plX.ptr (.int tInt)
            (.specified (.int tInt 17)) (Qp.half 1) (Qp.half 1)
          rw [Qp.half_add_half 1] at hsmX2
          have hsmY2 := PointsTo_split_merge (GF := C11S) plY.am plY.eff plY.ptr (.int tInt)
            (.specified (.int tInt 25)) (Qp.half 1) (Qp.half 1)
          rw [Qp.half_add_half 1] at hsmY2
          icases hsmX2.mp $$ HptXFull with ⟨HxA, HxB⟩
          icases hsmY2.mp $$ HptYFull with ⟨HyA, HyB⟩
          have hunpackX1 : ∀ (q : Qp) {Q : IProp C11S},
              PointsTo (GF := C11S) plX.am plX.eff plX.ptr (.int tInt) q (.specified (.int tInt 17)) -∗
              (Slice aidH' 0 q amH' (.planned (.struct "Pair")) (encodeInt tInt 17) -∗ Q) -∗ Q := by
            intro q Q; unfold PointsTo
            iintro ⟨%ax, %ox, %bsx, %⟨hvx, _, hrx⟩, Hsx⟩ Hk
            have : ax = aidH' := hvx.1.symm; subst ax
            have : ox = 0 := by
              rcases hvx with ⟨_, di, hd, _, _, ho, _, _, _⟩; rw [htag] at hd
              have hd0 : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 0]) = some ⟨0, .int tInt, 4, 1⟩ := by decide
              rw [hd0] at hd; have := (Option.some.inj hd).symm; subst this; simpa using ho
            subst ox; have := rep_int_bytes hrx; subst bsx; iapply Hk $$ Hsx
          have hunpackY1 : ∀ (q : Qp) {Q : IProp C11S},
              PointsTo (GF := C11S) plY.am plY.eff plY.ptr (.int tInt) q (.specified (.int tInt 25)) -∗
              (Slice aidH' 4 q amH' (.planned (.struct "Pair")) (encodeInt tInt 25) -∗ Q) -∗ Q := by
            intro q Q; unfold PointsTo
            iintro ⟨%ay, %oy, %bsy, %⟨hvy, _, hry⟩, Hsy⟩ Hk
            have : ay = aidH' := hvy.1.symm; subst ay
            have : oy = 4 := by
              rcases hvy with ⟨_, di, hd, _, _, ho, _, _, _⟩; rw [htag] at hd
              have hd1 : C11.resolveDomain pairTagEnv (.single (.struct "Pair") [.field 1]) = some ⟨4, .int tInt, 4, 1⟩ := by decide
              rw [hd1] at hd; have := (Option.some.inj hd).symm; subst this; simpa using ho
            subst oy; have := rep_int_bytes hry; subst bsy; iapply Hk $$ Hsy
          iapply hunpackX1 (Qp.half 1) $$ HxB; iintro HxBs
          iapply hunpackY1 (Qp.half 1) $$ HyB; iintro HyBs
          have hloadField (fld : String) (off wOff : Nat) (pl : Place) (val : Int)
              (hvta : validTypedAccess G.prog.tagEnv amH' (.planned (.struct "Pair")) pl.ptr (.int tInt) aidH' off)
              (hms : ∀ m, C11.requireLive m aidH' = .ok amH' → C11.memberShift G.prog.tagEnv m pH "Pair" fld = .ok pl.ptr)
              (wVal : Int) (hir : C11.inRange tInt val = true) :
              ⊢ ROEval (GF := C11S) ⊤ am1 (.load (.int tInt) (.memberShift (.load pPair (.localAddr 1)) "Pair" fld))
                  (.ofInt tInt val)
                  iprop(PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                        PointsTo pl.am pl.eff pl.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt val)) ∗
                        Slice aidH' wOff (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt wVal)) := by
            iintro ⟨Hp, Hfl, Hwit⟩
            iapply wpΔ_step_det_pure rfl (by intro r h; cases h) (fun _ _ _ => rfl)
            iintro !>
            have hb := wpΔ_bind_frame (GF := C11S) (E := ⊤) (δ := C11.Bound.readOnly)
              (.expr am1 (.load (.int tInt))) (.expr am1 (.memberShift (.load pPair (.localAddr 1)) "Pair" fld) [])
              (Φ := fun v => iprop(⌜v = .ofInt tInt val⌝ ∗
                PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                PointsTo pl.am pl.eff pl.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt val)) ∗
                Slice aidH' wOff (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt wVal)))
            dsimp only [plug, List.nil_append] at hb
            iapply hb
            iapply wpΔ_wand (Φ := fun v => iprop(⌜v = .ofPtr pl.ptr⌝ ∗
                PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                Slice aidH' wOff (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt wVal)))
              $$ [Hp Hwit] [Hfl]
            · iapply wpΔ_memberShift_ro_sep am1 _ "Pair" fld pH pl.ptr aidH' wOff (Qp.half 1) amH'
                (.planned (.struct "Pair")) (encodeInt tInt wVal) _ (by rw [encodeInt_length]; decide) hms
                $$ Hp Hwit [] []
              · iapply roEval_load_ptr am1 _ _ _ pH qNone (.struct "Pair") (Qp.half 1) _
                  (fun Q => by simpa only [Slot.place, htP] using haddrP Q)
              · iintro Hp' Hwit'
                isplitr
                · ipureintro; rfl
                · iframe Hp' Hwit'
            · iintro %vp ⟨%hvp, Hp', Hwit'⟩
              subst hvp
              iapply wpΔ_load_int am1 pl.am pl.eff pl.ptr tInt (Qp.half 1) val [] $$ Hfl
              iintro !> Hfl'
              c11_val
              isplitr; · ipureintro; rfl
              iframe Hp' Hfl' Hwit'
          iapply wp_expr_ro am1 _ [Frame.stmt am1 (.initDecl 2 2), kOut]
          iapply wpΔ_binOp_ro am1 .add tInt _ _ (.ofInt tInt 17) (.ofInt tInt 25) (.ofInt tInt 42)
            iprop(PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                  PointsTo plX.am plX.eff plX.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt 17)) ∗
                  Slice aidH' 4 (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt 25))
            iprop(PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair (Qp.half 1) (.specified (.ptr pH)) ∗
                  PointsTo plY.am plY.eff plY.ptr (.int tInt) (Qp.half 1) (.specified (.int tInt 25)) ∗
                  Slice aidH' 0 (Qp.half 1) amH' (.planned (.struct "Pair")) (encodeInt tInt 17))
            (evalTermBinOp_add_int 17 25 (by decide) (by decide) (by decide))
            $$ [Hp1 HxA HyBs] [Hp2 HyA HxBs] [] [] [HlP HrawS HmH]
          · iframe Hp1 HxA HyBs
          · iframe Hp2 HyA HxBs
          · iapply hloadField "x" 0 4 plX 17 hvtaX hmsX 25 (by decide)
          · iapply hloadField "y" 4 0 plY 25 hvtaY hmsY 17 (by decide)
          · iintro ⟨Hp1, HxA, HyBs⟩ ⟨Hp2, HyA, HxBs⟩
            dsimp only [finish]
            rw [show Val.ofInt tInt 42 = .loaded (.specified (.int tInt 42)) from rfl]
            iapply hinitS 42 2 (by decide) $$ HrawS
            iintro !> HvarS
            -- Recombine `p`, `p->x`, `p->y`
            ihave HptP' : PointsTo (slP.place G.prog.tagEnv).am (slP.place G.prog.tagEnv).eff (slP.place G.prog.tagEnv).ptr pPair 1 (.specified (.ptr pH)) $$ [Hp1 Hp2]
            · iapply hsmP.mpr; iframe Hp1 Hp2
            ihave HvarP' : Var slP (.specified (.ptr pH)) $$ [HlP HptP']
            · unfold Var VarPts Writable WritablePointsTo
              simp only [htP, hroPf, Bool.false_eq_true, ↓reduceIte]
              iframe HlP HptP'
              ipureintro; exact ⟨hroP', hokP'⟩
            iapply hunpackX1 (Qp.half 1) $$ HxA; iintro HxAs
            iapply hunpackY1 (Qp.half 1) $$ HyA; iintro HyAs
            have hsmSx := Slice_split_merge (GF := C11S) aidH' 0 amH' (.planned (.struct "Pair")) (encodeInt tInt 17) (Qp.half 1) (Qp.half 1)
            rw [Qp.half_add_half 1] at hsmSx
            have hsmSy := Slice_split_merge (GF := C11S) aidH' 4 amH' (.planned (.struct "Pair")) (encodeInt tInt 25) (Qp.half 1) (Qp.half 1)
            rw [Qp.half_add_half 1] at hsmSy
            ihave Hsx : Slice aidH' 0 1 amH' (.planned (.struct "Pair")) (encodeInt tInt 17) $$ [HxAs HxBs]
            · iapply hsmSx.mpr; iframe HxAs HxBs
            ihave Hsy : Slice aidH' 4 1 amH' (.planned (.struct "Pair")) (encodeInt tInt 25) $$ [HyAs HyBs]
            · iapply hsmSy.mpr; iframe HyAs HyBs
            -- Block 2: free(p);
            c11_cfg
            iapply wp_term_free am1 _ _
            iintro !>
            iapply wp_step_det_pure rfl (fun _ _ _ => rfl)
            iintro !>
            have hbf := wp_bind_list (s := Iris.Stuckness.NotStuck) (E := ⊤) (Φ := post)
              [Frame.expr am1 (.convPtr .void), Frame.expr am1 .free, Frame.stmt am1 (.next 1), kOut]
              (.expr am1 (.load pPair (.localAddr 1)) [])
            rw [plugList_expr] at hbf
            simp only [hqEq]
            iapply hbf
            iapply wpΔ_erase
            iapply wpΔ_wand $$ [HvarP'] [HmH Hsx Hsy HvarS]
            · iapply hloadVarP $$ HvarP'
            · iintro %vp ⟨%hvp, HvarP'⟩
              subst hvp
              dsimp only [finish]
              have hcvVoid : ∀ m, C11.requireLive m aidH' = .ok amH' →
                  C11.convPtr G.prog.tagEnv m .void pH = .ok pH := by
                intro m hreq; rw [htag, hpH_eq]
                simp [C11.convPtr, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
                  show C11.sizeof pairTagEnv (.struct "Pair") = 8 by decide,
                  show C11.alignof pairTagEnv .void = 1 by decide,
                  show C11.isCharacterType .void = false by decide,
                  show C11.typesCompatible (.struct "Pair") .void = false by decide]
                rfl
              iapply wp_step_det_slice (by rw [encodeInt_length]; decide) rfl
                (fun σ hp _ hreq => by
                  simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcvVoid σ.mem hreq, finish]; rfl)
                $$ Hsx
              iintro !> Hsx
              rw [show Val.loaded (.specified (.ptr pH)) = Val.ofPtr pH from rfl]
              iapply wp_free_obj am1 pH (.struct "Pair") [Frame.stmt am1 (.next 1), kOut] $$ [HmH Hsx Hsy] [HvarP' HvarS]
              · unfold Freeable HeapObj FullBlock
                iexists aidH', amH'
                isplitr; · ipureintro; exact ⟨hpH_eq, hszPair_pos, hszPair_le, halPair_le, hdurH, horigH, hroH⟩
                iframe HmH HinfoH
                iexists (.planned (.struct "Pair")), (encodeInt tInt 17 ++ encodeInt tInt 25)
                isplitr; · ipureintro; simp [encodeInt_length]; rw [hszH']; rfl
                iapply (Slice_append aidH' 0 1 amH' (.planned (.struct "Pair")) (encodeInt tInt 17) (encodeInt tInt 25)).mpr
                rw [show (0 : Nat) + (encodeInt tInt 17).length = 4 by rw [encodeInt_length]; decide]
                iframe Hsx Hsy
              · iintro !>
                -- Block 1: return sum;
                dsimp only [finish]
                c11_cfg
                iapply wp_expr_ro am1 _ [Frame.stmt am1 .ret, kOut]
                have hls : ⊢ ROEval (GF := C11S) ⊤ am1 (.load (.int tInt) (.localAddr 2)) (.ofInt tInt 42)
                    (Var slS (.specified (.int tInt 42))) := by
                  simpa only [hdS] using roEval_load_var_int am1 slS tInt 42 heapPairMainFun
                    htS hfn1 (by rw [hdS]; rfl) (by rw [hdS]; rfl)
                iapply wpΔ_wand $$ [HvarS] [HvarP']
                · iapply hls $$ HvarS
                · iintro %vr ⟨%hvr, HvarS⟩
                  subst hvr
                  dsimp only [am1, kOut, finish]
                  c11_return
                  c11_pures
                  c11_val
                  ipureintro; exact .inr rfl

end Examples.HeapPair

#print axioms Examples.HeapPair.heapPairProg_lower
#print axioms Examples.HeapPair.heapPairProg_wf
#print axioms Examples.HeapPair.heap_pair_adequate
