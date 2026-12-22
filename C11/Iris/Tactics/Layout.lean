module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step

@[expose] public section

/-!
# Array & Loop Slice Tactics for C11 + Iris

Provides ergonomic tactics eliminating manual `ArraySliceFrom_acc`,
`funext j; split <;> simp_all`, and `ArrayInitLoop` unfolding boilerplate:
- `c11_array_acc H at k as [Hs Hclose]` — extract element `k` from `ArraySlice` /
  `ArraySliceFrom` as `Hs` and closing wand `Hclose`.
- `c11_array_close Hclose with Hs` — restore the `ArraySliceFrom` (handling both
  unchanged values and `fun j => if j = k then v' else arr j` cleanly).
- `c11_array_init_step H as [Hslot Hclose]` — decompose `ArrayInitLoop ... k`
  into writable slot `k` (`∃ lv, WritablePointsTo ...`) and closing wand
  advancing the loop prefix to `k + 1`.
-/

namespace C11.IrisLogic

/-- Extract element `k` from `ArraySlice` or `ArraySliceFrom` hypothesis `H`. -/
syntax "c11_array_acc" specPat "at" term "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_acc $h:specPat at $k:term as [$hs:ident $hc:ident]) =>
    `(tactic| (
      try unfold C11.IrisLogic.ArraySlice at *
      icases (C11.IrisLogic.ArraySliceFrom_acc _ _ _ _ _ _ _ _ _ _ $k (by c11_arith) (by c11_arith)) $$ $h
        with ⟨$hs:ident, $hc:ident⟩
      try dsimp only [Nat.zero_add] at $hs:ident $hc:ident))

/-- Extract element `k` from `ArraySlice` or `ArraySliceFrom` hypothesis `H`,
    with a closing wand specialized to restore the exact original array unchanged. -/
syntax "c11_array_acc_same" specPat "at" term "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_acc_same $h:specPat at $k:term as [$hs:ident $hc:ident]) =>
    `(tactic| (
      try unfold C11.IrisLogic.ArraySlice at *
      icases (C11.IrisLogic.ArraySliceFrom_acc_same _ _ _ _ _ _ _ _ _ _ $k (by c11_arith) (by c11_arith)) $$ $h
        with ⟨$hs:ident, $hc:ident⟩
      try dsimp only [Nat.zero_add] at $hs:ident $hc:ident))

/-- Step an `ArrayInitLoop` hypothesis `H` at index `k < len`, exposing slot `k`
    as a writable cell and returning a closing wand advancing the prefix to `k + 1`. -/
syntax "c11_array_init_step" specPat "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_init_step $h:specPat as [$hslot:ident $hc:ident]) =>
    `(tactic| (
      icases (C11.IrisLogic.ArrayInitLoop_step _ _ _ _ _ _ _ _ _ _ _ _ (by c11_arith)) $$ $h
        with ⟨$hslot:ident, $hc:ident⟩))

/-- Step an `ArrayInitLoop` hypothesis `H` using `ArrayInitLoop_step_wpt` so the
    closing wand accepts an updated `WritablePointsTo` cell directly. -/
syntax "c11_array_init_step_wpt" specPat "as" "[" ident ident "]" : tactic
macro_rules
  | `(tactic| c11_array_init_step_wpt $h:specPat as [$hslot:ident $hc:ident]) =>
    `(tactic| (
      icases (C11.IrisLogic.ArrayInitLoop_step_wpt _ _ _ _ _ _ _ _ _ _ _ (by c11_arith) (by assumption)) $$ $h
        with ⟨$hslot:ident, $hc:ident⟩))

/-- Close an array element accessor wand `Hclose` with slice `Hs` (for either
    same-value or updated-value wands). -/
syntax "c11_array_close" ident "with" specPat : tactic
macro_rules
  | `(tactic| c11_array_close $hc:ident with $hs:specPat) =>
    `(tactic| (
      first
      | (iapply $hc:ident $$ $hs)
      | (iapply $hc:ident $$ %_ $hs)))

end C11.IrisLogic
