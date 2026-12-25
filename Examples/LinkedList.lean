module

public import Examples.Common

@[expose] public section

/-!
# Example: `linked_list.c` — Heap Singly-Linked List with Padding & In-Place Reversal

Loads `examples/linked_list.c` via `#c11_load_c` and verifies:
- LP64 padded `struct Node { int val; struct Node *next; };` (16 bytes: 4-byte `val` at 0,
  4-byte padding at 4..7, 8-byte `next` at 8..15).
- Recursive `IsList` and list-segment `LSeg` separation-logic predicates.
- Modular Texan-triple specs:
  - `list_push_spec` (nondeterministic `malloc`, returning `NULL` or prepending a node)
  - `list_sum_spec` (iterative `while` summing `val`s with overflow-freedom assumptions)
  - `list_reverse_spec` (classic 3-pointer in-place reversal: `IsList p xs ⊢ ... {{ r, IsList r xs.reverse }}`)
  - `list_free_spec` (iterative leak-free deallocation preserving padding bytes for `free`)
- Closed adequacy theorem `linked_list_adequate`: `main()` returns `-1` (on OOM) or `60`
  with zero UB and zero leaks under strict aliasing and nondeterministic `malloc`.
-/

namespace Examples.LinkedList

open Iris Iris.BI Iris.ProgramLogic
open C11 hiding qNone
open C11.IrisLogic
open scoped C11.IrisLogic.Notation
open Examples.Common (qNone callMain)

#c11_load_c linkedListProg "examples/linked_list.c"

abbrev tNode : CType := .struct "Node"
abbrev pNode : CType := .ptr qNone tNode

theorem node_sizeof : C11.sizeof linkedListProg.tagEnv tNode = 16 := by decide
theorem node_alignof : C11.alignof linkedListProg.tagEnv tNode = 8 := by decide
theorem node_val_field : C11.resolvePath linkedListProg.tagEnv tNode [.field 0] = some (0, .int tInt) := by decide
theorem node_next_field : C11.resolvePath linkedListProg.tagEnv tNode [.field 1] = some (8, pNode) := by decide

section Preds

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- Exclusive ownership of one heap-allocated 16-byte padded `struct Node` cell
    (4-byte `val` + 4-byte padding + 8-byte `next`). -/
def NodeCell (p : PtrVal) (v : Int) (nxt : PtrVal) : IProp GF := iprop(
  ∃ (aid : AllocId) (am : AllocMeta) (pad : List MemByte),
    ⌜p = C11.initialHeapPtr aid (some tNode) am.size ∧
     am.size = 16 ∧ am.align = 8 ∧
     am.duration = .allocated ∧ am.origin = .heap (some tNode) ∧ am.readOnly = false ∧
     pad.length = 4 ∧ C11.inRange tInt v = true⌝ ∗
    malloced p tNode ∗
    allocInfo aid am ∗
    Slice aid 0 1 am (.planned tNode) (encodeInt tInt v) ∗
    Slice aid 4 1 am (.planned tNode) pad ∗
    Slice aid 8 1 am (.planned tNode) (encodePtr nxt))

/-- Pure heap-allocated singly-linked list terminating at `NULL`. -/
def IsList : PtrVal → List Int → IProp GF
  | p, [] => iprop(⌜p = .null⌝)
  | p, v :: xs => iprop(∃ nxt : PtrVal, NodeCell p v nxt ∗ IsList nxt xs)

/-- Doubly-composable singly-linked list segment from `p` to `q`. -/
def LSeg : PtrVal → PtrVal → List Int → IProp GF
  | p, q, [] => iprop(⌜p = q⌝)
  | p, q, v :: xs => iprop(∃ nxt : PtrVal, NodeCell p v nxt ∗ LSeg nxt q xs)

/-- A `NodeCell` pointer is never `NULL`. -/
theorem NodeCell_ne_null (p : PtrVal) (v : Int) (nxt : PtrVal) :
    NodeCell (GF := GF) p v nxt ⊢ ⌜p ≠ .null⌝ := by
  unfold NodeCell
  iintro ⟨%aid, %am, %pad, %⟨hp, _, _, _, _, _, _, _⟩, _, _, _, _, _⟩
  ipureintro
  rw [hp]; simp [C11.initialHeapPtr]

/-- Appending a single node to the tail of an `LSeg`. -/
theorem LSeg_snoc (p q r : PtrVal) (xs : List Int) (v : Int) :
    LSeg (GF := GF) p q xs ∗ NodeCell q v r ⊢ LSeg p r (xs ++ [v]) := by
  induction xs generalizing p with
  | nil =>
    dsimp only [LSeg, List.nil_append]
    iintro ⟨%hpq, Hn⟩
    subst hpq
    iexists r
    iframe Hn
    ipureintro; rfl
  | cons x rest ih =>
    dsimp only [LSeg, List.cons_append]
    iintro ⟨⟨%nxt, Hx, Hrest⟩, Hq⟩
    iexists nxt
    iframe Hx
    iapply ih
    iframe Hrest Hq

/-- Converting a `NULL`-terminated `LSeg` to `IsList`. -/
theorem LSeg_to_IsList (p : PtrVal) (xs : List Int) :
    LSeg (GF := GF) p .null xs ⊣⊢ IsList p xs := by
  induction xs generalizing p with
  | nil => exact .rfl
  | cons x rest ih =>
    dsimp only [LSeg, IsList]
    refine ⟨?_, ?_⟩
    · iintro ⟨%nxt, Hx, Hr⟩; iexists nxt; iframe Hx; iapply (ih nxt).mp $$ Hr
    · iintro ⟨%nxt, Hx, Hr⟩; iexists nxt; iframe Hx; iapply (ih nxt).mpr $$ Hr

/-- `sumList xs` equals the exact mathematical sum of integers in `xs`. -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem sumList_append_singleton (xs : List Int) (v : Int) :
    sumList (xs ++ [v]) = sumList xs + v := by
  induction xs with
  | nil => simp [sumList]
  | cons x rest ih => simp [sumList, ih, Int.add_assoc]

/-- Partial-sum `inRange` invariant along all list prefixes. -/
def PrefixSumsInRange (xs : List Int) : Prop :=
  ∀ k ≤ xs.length, C11.inRange tInt (sumList (xs.take k)) = true

end Preds

section Specs

variable {GF : BundledGFunctors} {hlc : HasLC} [G : C11GS hlc GF]

/-- Spec for `struct Node *list_push(struct Node *head, int v)`. -/
theorem list_push_spec (hprog : G.prog = linkedListProg)
    (head : PtrVal) (v : Int) (hv : C11.inRange tInt v = true) (Φ : Val → IProp GF) :
    (Φ (.ofPtr .null) ∧
     (∀ p : PtrVal, NodeCell (GF := GF) p v head -∗ Φ (.ofPtr p))) ⊢
      WP (linkedListProg_entry_list_push (.ofPtr head) (.ofInt tInt v))
        @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro HΦ
  dsimp only [linkedListProg_entry_list_push]
  c11_enter_fn [HvarH, HvarV] [HrawN]
  -- struct Node *n = malloc(sizeof(struct Node));
  c11_malloc
  · -- Allocation failed: return NULL
    c11_init as HvarN
    c11_cfg; c11_eval; c11_step
    c11_cfg; c11_eval; c11_return; c11_val
    iapply and_elim_l $$ HΦ
  · -- Allocation succeeded: n->val = v; n->next = head; return n;
    iintro %aidN %pN %amN Hheap %⟨_hszN, _halN⟩
    unfold HeapObj
    icases Hheap with ⟨%aid', %am', %⟨hp_eq, _, _, _, hdur, horig, hro⟩, Hm, #Hinfo, %⟨hsz16, hal8⟩, Hs⟩
    rw [hp_eq]
    c11_init as HvarN
    c11_split_slice Hs at [4, 4] as [Hval, Hpad, Hnext]
    -- if (!n) ... -> false
    c11_cfg; c11_eval; c11_step
    -- n->val = v;
    c11_cfg; c11_store Hval
    -- n->next = head;
    c11_cfg; c11_store Hnext
    -- return n;
    c11_cfg; c11_eval; c11_return; c11_val
    ihave Hcell : NodeCell (GF := GF) (C11.initialHeapPtr aid' (some tNode) am'.size) v head
        $$ [Hm Hinfo Hval Hpad Hnext]
    · unfold NodeCell
      iexists aid', am', (List.replicate 4 .unspec)
      isplitr
      · ipureintro; exact ⟨rfl, hsz16, hal8, hdur, horig, hro, rfl, hv⟩
      iframe Hm Hinfo Hval Hpad Hnext
    iapply and_elim_r $$ HΦ %_ Hcell

/-- Spec for `int list_sum(const struct Node *head)`. -/
theorem list_sum_spec (hprog : G.prog = linkedListProg)
    (head : PtrVal) (xs : List Int)
    (hsums : PrefixSumsInRange xs)
    (Φ : Val → IProp GF) :
    IsList (GF := GF) head xs -∗
    (IsList (GF := GF) head xs -∗ Φ (.ofInt tInt (sumList xs))) -∗
    WP (linkedListProg_entry_list_sum (.ofPtr head))
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Hlist HΦ
  dsimp only [linkedListProg_entry_list_sum]
  c11_enter_fn [HvarH] [HrawTot, HrawCur]
  -- int total = 0; const struct Node *cur = head;
  c11_eval; c11_init as HvarTot
  c11_cfg; c11_eval; c11_init as HvarCur
  rename_i aid_h aid_t aid_c
  let slH : Slot := ⟨4, aid_h, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  let slTot : Slot := ⟨5, aid_t, .int tInt, false⟩
  let slCur : Slot := ⟨6, aid_c, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  c11_cfg_step
  let Inv : IProp GF := iprop(
    ∃ (pref rem : List Int) (cur : PtrVal),
      ⌜pref ++ rem = xs⌝ ∗
      LSeg (GF := GF) head cur pref ∗
      IsList (GF := GF) cur rem ∗
      Var slH (.specified (.ptr head)) ∗
      Var slTot (.specified (.int tInt (sumList pref))) ∗
      Var slCur (.specified (.ptr cur)) ∗
      (IsList (GF := GF) head xs -∗ Φ (.ofInt tInt (sumList xs))))
  c11_loop Inv
  · iintro IH ⟨%pref, %rem, %cur, %happ, Hseg, Hrem, HvarH, HvarTot, HvarCur, HΦ⟩
    cases rem with
    | nil =>
      dsimp only [IsList]
      icases Hrem with %hcur
      subst hcur
      simp only [List.append_nil] at happ
      subst happ
      c11_cfg; c11_eval; c11_step
      c11_cfg; c11_eval; c11_return; c11_val
      iapply HΦ
      iapply (LSeg_to_IsList head pref).mp $$ Hseg
    | cons v rest =>
      dsimp only [IsList]
      icases Hrem with ⟨%nxt, Hcell, Hrest⟩
      unfold NodeCell
      icases Hcell with ⟨%aidN, %amN, %pad, %⟨hcur_eq, hsz16, hal8, hdur, horig, hro, hpadLen, hv_ir⟩, Hm, #Hinfo, Hval, Hpad, Hnext⟩
      subst hcur_eq
      have hlen_lt : pref.length < xs.length := by
        rw [← happ, List.length_append, List.length_cons]; omega
      have hpref_eq : xs.take pref.length = pref := by
        rw [← happ, List.take_left]
      have hpref1_eq : xs.take (pref.length + 1) = pref ++ [v] := by
        rw [← happ]
        clear hlen_lt hpref_eq happ hsums
        induction pref with
        | nil => simp
        | cons a tl ih => simp [ih]
      have htot_ir : C11.inRange tInt (sumList pref) = true := by
        have h := hsums pref.length (by omega); rwa [hpref_eq] at h
      have hadd_ir : C11.inRange tInt (sumList pref + v) = true := by
        have h := hsums (pref.length + 1) (by omega)
        rwa [hpref1_eq, sumList_append_singleton] at h
      -- while (cur != NULL) -> true
      c11_cfg; c11_eval; c11_step
      -- Enter loop body; total = total + cur->val;
      c11_cfg
      c11_store HvarTot
      c11_cfg_step
      -- cur = cur->next;
      c11_cfg
      c11_store HvarCur
      c11_cfg_step
      -- Exit loop body scope back to header
      c11_pop_scope
      c11_cfg_step
      iapply IH
      iexists (pref ++ [v]), rest, nxt
      isplitr
      · ipureintro; rw [List.append_assoc, List.singleton_append, happ]
      rw [sumList_append_singleton]
      ihave Hcell' : NodeCell (GF := GF) (C11.initialHeapPtr aidN (some tNode) amN.size) v nxt
          $$ [Hm Hinfo Hval Hpad Hnext]
      · unfold NodeCell
        iexists aidN, amN, pad
        isplitr
        · ipureintro; exact ⟨rfl, hsz16, hal8, hdur, horig, hro, hpadLen, hv_ir⟩
        iframe Hm Hinfo Hval Hpad Hnext
      ihave Hseg' : LSeg (GF := GF) head nxt (pref ++ [v]) $$ [Hseg Hcell']
      · iapply LSeg_snoc $$ [Hseg Hcell']
        iframe Hseg Hcell'
      iframe Hseg' Hrest HvarH HvarTot HvarCur HΦ
  · iexists [], xs, head
    isplitr; · ipureintro; rfl
    dsimp only [LSeg, sumList]
    isplitr; · ipureintro; rfl
    iframe Hlist HvarH HvarTot HvarCur HΦ

/-- Spec for `struct Node *list_reverse(struct Node *head)`. -/
theorem list_reverse_spec (hprog : G.prog = linkedListProg)
    (head : PtrVal) (xs : List Int) (Φ : Val → IProp GF) :
    IsList (GF := GF) head xs -∗
    (∀ r : PtrVal, IsList (GF := GF) r xs.reverse -∗ Φ (.ofPtr r)) -∗
    WP (linkedListProg_entry_list_reverse (.ofPtr head))
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Hlist HΦ
  dsimp only [linkedListProg_entry_list_reverse]
  c11_enter_fn [HvarH] [HrawPrev, HrawCur]
  -- struct Node *prev = NULL; struct Node *cur = head;
  c11_eval; c11_init as HvarPrev
  c11_cfg; c11_eval; c11_init as HvarCur
  rename_i aid_h aid_p aid_c
  let slH : Slot := ⟨7, aid_h, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  let slPrev : Slot := ⟨8, aid_p, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  let slCur : Slot := ⟨9, aid_c, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  c11_cfg_step
  let Inv : IProp GF := iprop(
    ∃ (rev rem : List Int) (prev cur : PtrVal),
      ⌜rev.reverse ++ rem = xs⌝ ∗
      IsList (GF := GF) prev rev ∗
      IsList (GF := GF) cur rem ∗
      Var slH (.specified (.ptr head)) ∗
      Var slPrev (.specified (.ptr prev)) ∗
      Var slCur (.specified (.ptr cur)) ∗
      (∀ r : PtrVal, IsList (GF := GF) r xs.reverse -∗ Φ (.ofPtr r)))
  c11_loop Inv
  · iintro IH ⟨%rev, %rem, %prev, %cur, %happ, Hrev, Hrem, HvarH, HvarPrev, HvarCur, HΦ⟩
    cases rem with
    | nil =>
      dsimp only [IsList]
      icases Hrem with %hcur
      subst hcur
      simp only [List.append_nil] at happ
      have hrev_eq : rev = xs.reverse := by rw [← happ, List.reverse_reverse]
      subst hrev_eq
      c11_cfg; c11_eval; c11_step
      c11_cfg; c11_eval; c11_return; c11_val
      iapply HΦ $$ %prev Hrev
    | cons v rest =>
      dsimp only [IsList]
      icases Hrem with ⟨%nxt, Hcell, Hrest⟩
      unfold NodeCell
      icases Hcell with ⟨%aidN, %amN, %pad, %⟨hcur_eq, hsz16, hal8, hdur, horig, hro, hpadLen, hv_ir⟩, Hm, #Hinfo, Hval, Hpad, Hnext⟩
      subst hcur_eq
      -- while (cur != NULL) -> true
      c11_cfg; c11_eval; c11_step
      -- Enter body scope: struct Node *nxt = cur->next;
      c11_cfg
      c11_alloc_locals [HrawNxt]
      c11_cfg; c11_eval; c11_init as HvarNxt
      -- cur->next = prev;
      c11_cfg; c11_store Hnext
      -- prev = cur;
      c11_cfg; c11_store HvarPrev
      -- cur = nxt;
      c11_cfg; c11_store HvarCur
      -- Exit body scope back to header
      c11_cfg_step; c11_pop_scope; c11_cfg_step
      iapply IH
      iexists (v :: rev), rest, (C11.initialHeapPtr aidN (some tNode) amN.size), nxt
      isplitr
      · ipureintro
        rw [List.reverse_cons, List.append_assoc, List.singleton_append, happ]
      ihave Hcell' : NodeCell (GF := GF) (C11.initialHeapPtr aidN (some tNode) amN.size) v prev
          $$ [Hm Hinfo Hval Hpad Hnext]
      · unfold NodeCell
        iexists aidN, amN, pad
        isplitr
        · ipureintro; exact ⟨rfl, hsz16, hal8, hdur, horig, hro, hpadLen, hv_ir⟩
        iframe Hm Hinfo Hval Hpad Hnext
      isplitl [Hcell' Hrev]
      · dsimp only [IsList]; iexists prev; iframe Hcell' Hrev
      iframe Hrest HvarH HvarPrev HvarCur HΦ
  · iexists [], xs, .null, head
    isplitr; · ipureintro; rfl
    dsimp only [IsList]
    isplitr; · ipureintro; rfl
    iframe Hlist HvarH HvarPrev HvarCur HΦ

/-- Spec for `void list_free(struct Node *head)`. -/
theorem list_free_spec (hprog : G.prog = linkedListProg)
    (head : PtrVal) (xs : List Int) (Φ : Val → IProp GF) :
    IsList (GF := GF) head xs -∗
    Φ .unit -∗
    WP (linkedListProg_entry_list_free (.ofPtr head))
      @ Stuckness.NotStuck; ⊤ {{ Φ }} := by
  iintro Hlist HΦ
  dsimp only [linkedListProg_entry_list_free]
  c11_enter_fn [HvarH] [HrawCur]
  -- struct Node *cur = head;
  c11_eval; c11_init as HvarCur
  rename_i aid_h aid_c
  let slH : Slot := ⟨11, aid_h, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  let slCur : Slot := ⟨12, aid_c, .ptr { isConst := false, isVolatile := false, isRestrict := false } (.struct "Node"), false⟩
  c11_cfg_step
  let Inv : IProp GF := iprop(
    ∃ (rem : List Int) (cur : PtrVal),
      IsList (GF := GF) cur rem ∗
      Var slH (.specified (.ptr head)) ∗
      Var slCur (.specified (.ptr cur)) ∗
      Φ .unit)
  c11_loop Inv
  · iintro IH ⟨%rem, %cur, Hrem, HvarH, HvarCur, HΦ⟩
    cases rem with
    | nil =>
      dsimp only [IsList]
      icases Hrem with %hcur
      subst hcur
      c11_cfg; c11_eval; c11_step
      c11_pop_scope; c11_cfg; c11_return; c11_val
      iexact HΦ
    | cons v rest =>
      dsimp only [IsList]
      icases Hrem with ⟨%nxt, Hcell, Hrest⟩
      unfold NodeCell
      icases Hcell with ⟨%aidN, %amN, %pad, %⟨hcur_eq, hsz16, hal8, hdur, horig, hro, hpadLen, _hv_ir⟩, Hm, #Hinfo, Hval, Hpad, Hnext⟩
      subst hcur_eq
      -- while (cur != NULL) -> true
      c11_cfg; c11_eval; c11_step
      -- Enter body scope: struct Node *nxt = cur->next;
      c11_cfg
      c11_alloc_locals [HrawNxt]
      c11_cfg; c11_eval; c11_init as HvarNxt
      -- free(cur);
      c11_cfg
      c11_free Hm with [Hval, Hpad, Hnext]
      -- cur = nxt;
      c11_cfg; c11_store HvarCur
      -- Exit body scope back to header
      c11_cfg_step; c11_pop_scope; c11_cfg_step
      iapply IH
      iexists rest, nxt
      iframe Hrest HvarH HvarCur HΦ
  · iexists xs, head
    iframe Hlist HvarH HvarCur HΦ

end Specs

/-- Closed, Iris-free adequacy theorem for `linked_list.c`: `main()` never faults or leaks
    and returns `-1` (allocation failure) or `60` (`10 + 20 + 30` after in-place reversal). -/
theorem linked_list_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState linkedListProg cfg = .ok σ0 →
      adequate Iris.Stuckness.NotStuck (callMain linkedListProg) σ0
        (fun v _ => v = .ofInt tInt (-1) ∨ v = .ofInt tInt 60) := by
  intro cfg σ0 hinit
  apply c11_adequacy_C11S linkedListProg cfg σ0 hinit
  intro G hprog _hcfg
  iintro _Hglobals
  have hlkM : C11.lookupFunByName G.prog "main" = some (4, linkedListProg_fn_main) := by rw [hprog]; rfl
  unfold callMain
  iapply wp_call_direct_apply _ "main" 4 linkedListProg_fn_main none []
    (fun v => iprop(⌜v = .ofInt tInt (-1) ∨ v = .ofInt tInt 60⌝)) hlkM rfl rfl
  · dsimp only [linkedListProg_fn_main]
    c11_enter_fn [] [HrawN1, HrawN2, HrawN3, HrawRev, HrawS]
    -- struct Node *n1 = list_push(NULL, 10);
    c11_call (list_push_spec hprog .null 10 (by decide) _)
    isplit
    · -- Push 10 returned NULL -> return -1
      c11_init as HvarN1
      c11_cfg; c11_eval; c11_step
      c11_cfg; c11_eval; c11_return; c11_val
      ipureintro; exact .inl rfl
    · iintro %p1 Hc1
      c11_init as HvarN1
      unfold NodeCell
      icases Hc1 with ⟨%aid1, %am1, %pad1, %⟨hp1_eq, hsz1, hal1, hdur1, horig1, hro1, hpad1, hv1⟩, Hm1, #Hi1, Hv1, Hp1, Hn1⟩
      subst hp1_eq
      c11_cfg; c11_eval; c11_step
      -- struct Node *n2 = list_push(n1, 20);
      c11_cfg
      c11_call (list_push_spec hprog _ 20 (by decide) _) with []
      isplit
      · -- Push 20 returned NULL -> list_free(n1); return -1;
        c11_init as HvarN2
        c11_cfg; c11_eval; c11_step
        c11_cfg
        ihave Hxs1 : IsList (GF := C11S) (C11.initialHeapPtr aid1 (some tNode) am1.size) [10]
            $$ [Hm1 Hv1 Hp1 Hn1]
        · dsimp only [IsList]; iexists .null
          isplitl
          · unfold NodeCell; iexists aid1, am1, pad1
            isplitr; · ipureintro; exact ⟨rfl, hsz1, hal1, hdur1, horig1, hro1, hpad1, hv1⟩
            iframe Hm1 Hi1 Hv1 Hp1 Hn1
          · ipureintro; rfl
        c11_call (list_free_spec hprog _ [10] _) with [Hxs1]
        c11_cfg; c11_eval; c11_return; c11_val
        ipureintro; exact .inl rfl
      · iintro %p2 Hc2
        c11_init as HvarN2
        unfold NodeCell
        icases Hc2 with ⟨%aid2, %am2, %pad2, %⟨hp2_eq, hsz2, hal2, hdur2, horig2, hro2, hpad2, hv2⟩, Hm2, #Hi2, Hv2, Hp2, Hn2⟩
        subst hp2_eq
        c11_cfg; c11_eval; c11_step
        -- struct Node *n3 = list_push(n2, 30);
        c11_cfg
        c11_call (list_push_spec hprog _ 30 (by decide) _) with []
        isplit
        · -- Push 30 returned NULL -> list_free(n2); return -1;
          c11_init as HvarN3
          c11_cfg; c11_eval; c11_step
          c11_cfg
          ihave Hxs2 : IsList (GF := C11S) (C11.initialHeapPtr aid2 (some tNode) am2.size) [20, 10]
              $$ [Hm1 Hv1 Hp1 Hn1 Hm2 Hv2 Hp2 Hn2]
          · dsimp only [IsList]
            iexists (C11.initialHeapPtr aid1 (some tNode) am1.size)
            isplitl [Hm2 Hv2 Hp2 Hn2]
            · unfold NodeCell; iexists aid2, am2, pad2
              isplitr; · ipureintro; exact ⟨rfl, hsz2, hal2, hdur2, horig2, hro2, hpad2, hv2⟩
              iframe Hm2 Hi2 Hv2 Hp2 Hn2
            iexists .null
            isplitl
            · unfold NodeCell; iexists aid1, am1, pad1
              isplitr; · ipureintro; exact ⟨rfl, hsz1, hal1, hdur1, horig1, hro1, hpad1, hv1⟩
              iframe Hm1 Hi1 Hv1 Hp1 Hn1
            · ipureintro; rfl
          c11_call (list_free_spec hprog _ [20, 10] _) with [Hxs2]
          c11_cfg; c11_eval; c11_return; c11_val
          ipureintro; exact .inl rfl
        · iintro %p3 Hc3
          c11_init as HvarN3
          unfold NodeCell
          icases Hc3 with ⟨%aid3, %am3, %pad3, %⟨hp3_eq, hsz3, hal3, hdur3, horig3, hro3, hpad3, hv3⟩, Hm3, #Hi3, Hv3, Hp3, Hn3⟩
          subst hp3_eq
          c11_cfg; c11_eval; c11_step
          -- Assemble IsList p3 [30, 20, 10]
          ihave Hxs : IsList (GF := C11S) (C11.initialHeapPtr aid3 (some tNode) am3.size) [30, 20, 10]
              $$ [Hm1 Hv1 Hp1 Hn1 Hm2 Hv2 Hp2 Hn2 Hm3 Hv3 Hp3 Hn3]
          · dsimp only [IsList]
            iexists (C11.initialHeapPtr aid2 (some tNode) am2.size)
            isplitl [Hm3 Hv3 Hp3 Hn3]
            · unfold NodeCell; iexists aid3, am3, pad3
              isplitr; · ipureintro; exact ⟨rfl, hsz3, hal3, hdur3, horig3, hro3, hpad3, hv3⟩
              iframe Hm3 Hi3 Hv3 Hp3 Hn3
            iexists (C11.initialHeapPtr aid1 (some tNode) am1.size)
            isplitl [Hm2 Hv2 Hp2 Hn2]
            · unfold NodeCell; iexists aid2, am2, pad2
              isplitr; · ipureintro; exact ⟨rfl, hsz2, hal2, hdur2, horig2, hro2, hpad2, hv2⟩
              iframe Hm2 Hi2 Hv2 Hp2 Hn2
            iexists .null
            isplitl
            · unfold NodeCell; iexists aid1, am1, pad1
              isplitr; · ipureintro; exact ⟨rfl, hsz1, hal1, hdur1, horig1, hro1, hpad1, hv1⟩
              iframe Hm1 Hi1 Hv1 Hp1 Hn1
            · ipureintro; rfl
          -- struct Node *rev = list_reverse(n3);
          c11_cfg
          c11_call (list_reverse_spec hprog _ [30, 20, 10] _) with [Hxs]
          iintro %pr Hrev
          c11_init as HvarRev
          -- int s = list_sum(rev);
          c11_cfg
          ihave Hrev' : IsList pr [10, 20, 30] $$ [Hrev]
          · dsimp only [List.reverse, List.reverseAux] at *; iexact Hrev
          c11_call (list_sum_spec hprog pr [10, 20, 30] (by
            intro k hk
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 by simp at hk; omega) with rfl | rfl | rfl | rfl <;> decide) _) with [Hrev']
          iintro Hrev''
          c11_init as HvarS
          -- list_free(rev);
          c11_cfg
          c11_call (list_free_spec hprog pr [10, 20, 30] _) with [Hrev'']
          -- return s;
          c11_cfg; c11_eval; c11_return; c11_val
          ipureintro; exact .inr rfl
  · iintro %v %hv
    c11_val; ipureintro; exact hv

end Examples.LinkedList

#print axioms Examples.LinkedList.linkedListProg_lower
#print axioms Examples.LinkedList.linkedListProg_wf
#print axioms Examples.LinkedList.list_push_spec
#print axioms Examples.LinkedList.list_sum_spec
#print axioms Examples.LinkedList.list_reverse_spec
#print axioms Examples.LinkedList.list_free_spec
#print axioms Examples.LinkedList.linked_list_adequate
