module

public import Examples.Common

@[expose] public section

/-!
# Example: `heap_pair.c` — Nondeterministic `malloc`, Struct Fields & `free`

Loads `examples/heap_pair.c` via `#c11_load_c` and proves `heap_pair_adequate`,
showing `main()` safely returns `-1` (allocation failure) or `42` (allocated & freed).
Uses `c11_malloc`, `c11_eval` (automatic struct member addressing, liveness-witness
borrowing for `!p` and `(void*)p`, and fractional half-share splitting for
`p->x + p->y`), `c11_store` (direct `Slice` field stores), `c11_init`, and `c11_return`.
-/

namespace Examples.HeapPair

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (qNone callMain)

#c11_load_c heapPairProg "examples/heap_pair.c"

abbrev pPair : CType := .ptr qNone (.struct "Pair")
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
  have htag : G.prog.tagEnv = heapPairProg.tagEnv := by rw [hprog]
  have hsz8 : C11.sizeof G.prog.tagEnv (.struct "Pair") = 8 := by rw [htag]; decide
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
  c11_alloc_locals [HrawP, HrawS]
  rename_i aid_1 aid_2
  c11_cfg
  let am1 : Activation := ⟨some 0, [⟨1, [(2, aid_2), (1, aid_1)]⟩], []⟩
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
    c11_init as HvarP
    c11_cfg
    c11_eval
    c11_step
    c11_cfg
    c11_eval
    c11_return
    c11_pures
    c11_val
    ipureintro; exact .inl rfl
  · -- Branch B: malloc succeeded -> write p->x = 17, p->y = 25, sum = p->x + p->y, free(p), return 42
    iintro %aidH %pH %amH Hheap %⟨_hszH, _halH⟩
    unfold HeapObj
    icases Hheap with ⟨%aidH', %amH', %⟨hpH_eq, hszPair_pos, hszPair_le, halPair_le, hdurH, horigH, hroH⟩, HmH, #HinfoH, %⟨hszH', halH'⟩, HsH⟩
    dsimp only [finish]
    have hcvH : ∀ m, C11.requireLive m aidH' = .ok amH' →
        C11.convPtr G.prog.tagEnv m (.struct "Pair") pH = .ok pH := by
      intro m hreq; rw [htag, hpH_eq]
      simp [C11.convPtr, C11.initialHeapPtr, hreq, C11.resolveDomain, C11.resolvePath, C11.resolvePath.go,
        show C11.sizeof heapPairProg.tagEnv (.struct "Pair") = 8 by decide,
        show C11.alignof heapPairProg.tagEnv (.struct "Pair") = 4 by decide,
        show C11.isCharacterType (.struct "Pair") = false by decide,
        show C11.typesCompatible (.struct "Pair") (.struct "Pair") = true by decide]
      rfl
    iapply wp_step_det_slice (by decide : (List.replicate 8 MemByte.unspec).length > 0) rfl
      (fun σ hp _ hreq => by
        simp [stepList, stepsTagged, C11.stepResumeExpr, C11.valAsPtr?, Val.ofPtr, hp, hcvH σ.mem hreq, finish]; rfl)
      $$ HsH
    iintro !> HsH
    rw [hpH_eq]
    c11_init as HvarP
    -- Split 8-byte struct Slice into field x (bytes 0..3) and field y (bytes 4..7)
    have hsp := Slice_split_at (GF := C11S) aidH' 0 1 amH' (.planned (.struct "Pair")) (List.replicate 8 .unspec) 4
    have htk : (List.replicate 8 MemByte.unspec).take 4 = List.replicate 4 .unspec := rfl
    have hdp : (List.replicate 8 MemByte.unspec).drop 4 = List.replicate 4 .unspec := rfl
    rw [htk, hdp, show 0 + (List.replicate 4 MemByte.unspec).length = 4 by decide] at hsp
    icases hsp.mp $$ HsH with ⟨HsX, HsY⟩
    -- Block 7: if (!p) ... -> false
    c11_cfg; simp only [hqEq]
    c11_eval
    iapply wp_resume_branch_false am1 6 5 (.ofInt tInt 0) [kOut] (fun _ => rfl)
    iintro !>
    -- Block 5: p->x = 17;
    c11_cfg; simp only [hqEq]
    c11_store HsX
    -- Block 4: p->y = 25;
    c11_cfg; simp only [hqEq]
    c11_store HsY
    -- Block 3: int sum = p->x + p->y;
    c11_cfg; simp only [hqEq]
    c11_eval
    c11_init as HvarS
    -- Block 2: free((void*)p);
    c11_cfg
    iapply wp_term_free am1 _ _
    iintro !>
    c11_eval
    iapply (wp_free_obj am1 (C11.initialHeapPtr aidH' (some (.struct "Pair")) amH'.size) (.struct "Pair")
      [Frame.stmt am1 (.next 1), kOut]) $$ [HmH HsX HsY] [HvarP HvarS]
    · unfold Freeable HeapObj FullBlock
      iexists aidH', amH'
      isplitr; · ipureintro; exact ⟨rfl, hszPair_pos, hszPair_le, halPair_le, hdurH, horigH, hroH⟩
      iframe HmH HinfoH
      iexists (.planned (.struct "Pair")), (encodeInt tInt 17 ++ encodeInt tInt 25)
      isplitr; · ipureintro; simp [encodeInt_length]; rw [hszH']; rfl
      iapply (Slice_append aidH' 0 1 amH' (.planned (.struct "Pair")) (encodeInt tInt 17) (encodeInt tInt 25)).mpr
      rw [show (0 : Nat) + (encodeInt tInt 17).length = 4 by rw [encodeInt_length]; decide]
      iframe HsX HsY
    · iintro !>
      -- Block 1: return sum;
      dsimp only [finish]
      c11_cfg
      c11_eval
      dsimp only [am1, kOut]
      c11_return
      c11_pures
      c11_val
      ipureintro; exact .inr rfl

end Examples.HeapPair

#print axioms Examples.HeapPair.heapPairProg_lower
#print axioms Examples.HeapPair.heapPairProg_wf
#print axioms Examples.HeapPair.heap_pair_adequate
