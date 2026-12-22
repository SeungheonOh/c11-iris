module

public import C11Iris
public import Examples.RingBuffer
public import Examples.StrictAliasBug
public import Examples.UnseqRaceBug

@[expose] public section

/-!
# Comprehensive Tests for `c11_fault_trace`

Covers:
1. Diverse ISO C11 UB categories:
   - `divZero` (`1 / 0`, `1 % 0`)
   - `signedOverflow` (`INT_MIN / -1`, signed add overflow, signed negation overflow)
   - `invalidShift` (`1 << 32`)
   - `invalidPointer` (`NULL` deref)
   - `outOfBounds` (1D array, 2D array, struct-embedded array, and exact
     `traceToFault ... = some .outOfBounds` on `Examples.RingBuffer.ringBufBuggyProg`)
   - `misaligned` (misaligned cast/load)
   - `effectiveType` (strict aliasing with both `cfg.strictAliasing = true` and `true = cfg.strictAliasing`)
   - `unsequenced` (unsequenced race)
   - `indeterminate` (uninitialized scalar read)
   - `readOnly` (`const` local write and read-only global write in a multi-global program)
   - `invalidFree` / `deadAllocation` (invalid free, double free, use-after-free)
   - `memcpy` overlap fault vs `memmove` overlap success
   - `badCall` (missing / undefined function)
2. Bulk allocations (48B and 256B) + `run_meta` structural check verifying
   `simpStepListCached` keeps `writeBytesToHeap` and `List.replicate 256 .unspec` folded.
3. Non-first branch discovery (`nondetMalloc = true` where branch 0 returns cleanly
   and branch 1 faults; divergent sibling `spin() + 1 / 0`).
4. Opaque `obtain ⟨m0, hm0⟩` custom heap.
5. Negative `fail_if_success` tests (clean return, low fuel, bad branch index,
   trailing explicit choices, incomplete explicit path, `MaybeStuck` goal).
6. Automated `run_meta` `Lean.collectAxioms` gate covering every theorem here plus
   `Examples.RingBuffer.rb_push_buggy_not_adequate`,
   `Examples.StrictAliasBug.strict_alias_bug_not_adequate`, and
   `Examples.UnseqRaceBug.unseq_race_bug_not_adequate`.
-/

namespace Tests.FaultTrace

open C11 (Config State Program MemState AllocMeta AllocId SubobjDomain PtrVal Val CType
  tInt tUInt tLong tULong tUChar initState stepList ExecExpr Frame Activation Term FaultReason
  encodeInt encodePtr writeBytesToHeap)
open C11.IrisLogic (traceToFault traceToFault_step_eq)
open C11.Frontend.Macros (callFn callFn0)
open Iris (Stuckness)
open Iris.ProgramLogic (adequate)

-- =========================================================================
-- 1. Arithmetic & Shift UB
-- =========================================================================

#c11_c divZeroProg r#"
int main(void) {
  int a = 1;
  int b = 0;
  return a / b;
}
"#

#c11_c remZeroProg r#"
int main(void) {
  int a = 5;
  int b = 0;
  return a % b;
}
"#

#c11_c intMinDivNegOneProg r#"
#include <limits.h>
int main(void) {
  int a = INT_MIN;
  int b = -1;
  return a / b;
}
"#

#c11_c signedAddOverflowProg r#"
#include <limits.h>
int main(void) {
  int a = INT_MAX;
  int b = 1;
  return a + b;
}
"#

#c11_c signedNegOverflowProg r#"
#include <limits.h>
int main(void) {
  int a = INT_MIN;
  return -a;
}
"#

#c11_c invalidShiftProg r#"
int main(void) {
  int a = 1;
  int b = 32;
  return a << b;
}
"#

theorem div_zero_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem rem_zero_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState remZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem int_min_div_neg_one_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState intMinDivNegOneProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem signed_add_overflow_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState signedAddOverflowProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem signed_neg_overflow_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState signedNegOverflowProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem invalid_shift_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState invalidShiftProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- =========================================================================
-- 2. Pointer, Bounds, Alignment, Aliasing, Unsequenced, Indeterminate
-- =========================================================================

#c11_c nullDerefProg r#"
#include <stddef.h>
int main(void) {
  int *p = NULL;
  return *p;
}
"#

#c11_c oobArrayProg r#"
int main(void) {
  int a[4] = {1, 2, 3, 4};
  int i = 4;
  return a[i];
}
"#

#c11_c oobArray2DProg r#"
int main(void) {
  int a[2][3];
  int i = 2;
  return a[i][0];
}
"#

#c11_c oobStructArrayProg r#"
struct S {
  int tag;
  int buf[3];
};
int main(void) {
  struct S s;
  s.tag = 0;
  int i = 3;
  s.buf[i] = 42;
  return s.tag;
}
"#

#c11_c misalignedProg r#"
#include <stdint.h>
int main(void) {
  unsigned char raw[8];
  int *p = (int *)(raw + 1);
  return *p;
}
"#

#c11_c uninitReadProg r#"
int main(void) {
  int x;
  return x;
}
"#

#c11_c constLocalWriteProg r#"
int main(void) {
  const int x = 5;
  int *p = (int *)&x;
  *p = 6;
  return x;
}
"#

#c11_c readOnlyMultiGlobalProg r#"
int g1 = 10;
const int g2 = 20;
int g3 = 30;
int main(void) {
  int *p = (int *)&g2;
  *p = g1 + g3;
  return g2;
}
"#

#c11_c invalidFreeProg r#"
#include <stdlib.h>
int main(void) {
  int x = 1;
  free(&x);
  return 0;
}
"#

#c11_c doubleFreeProg r#"
#include <stdlib.h>
int main(void) {
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  free(p);
  free(p);
  return 0;
}
"#

#c11_c uafProg r#"
#include <stdlib.h>
int main(void) {
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  *p = 7;
  free(p);
  return *p;
}
"#

theorem null_deref_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState nullDerefProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem oob_array_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState oobArrayProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem oob_array_2d_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState oobArray2DProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem oob_struct_array_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState oobStructArrayProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem misaligned_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState misalignedProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem uninit_read_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState uninitReadProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem const_local_write_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState constLocalWriteProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem read_only_multi_global_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState readOnlyMultiGlobalProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem invalid_free_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState invalidFreeProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem double_free_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState doubleFreeProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem uaf_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState uafProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- Strict aliasing with BOTH `cfg.strictAliasing = true` and reversed `true = cfg.strictAliasing`
theorem strict_alias_fwd_cfg_fault :
    ∀ (cfg : Config) (σ0 : State),
      cfg.strictAliasing = true →
      initState Examples.StrictAliasBug.strictAliasBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem strict_alias_rev_cfg_fault :
    ∀ (cfg : Config) (σ0 : State),
      true = cfg.strictAliasing →
      initState Examples.StrictAliasBug.strictAliasBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- Unsequenced race
theorem unseq_race_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState Examples.UnseqRaceBug.unseqRaceBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- =========================================================================
-- 3. `memcpy` overlap vs `memmove` overlap, and `badCall`
-- =========================================================================

#c11_c memcpyOverlapProg r#"
#include <string.h>
int main(void) {
  unsigned char buf[8];
  memcpy(buf + 1, buf, 4);
  return 0;
}
"#

#c11_c memmoveOverlapProg r#"
#include <string.h>
int main(void) {
  unsigned char buf[4];
  buf[0] = 1;
  buf[1] = 2;
  memmove(buf + 1, buf, 2);
  return buf[1];
}
"#

def badCallProg : Program :=
  { tagEnv := []
    globals := []
    funs := [{
      name := "main"
      retTy := .int tInt
      params := []
      entry := 0
      blocks := [⟨[], .ret (some (.call (.val (.ofPtr (.funPtr "missing_fn"))) [] none))⟩]
      scopes := [⟨0, [], []⟩]
    }] }

theorem memcpy_overlap_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState memcpyOverlapProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem bad_call_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState badCallProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- `memmove` overlap MUST succeed (not fault)
set_option maxHeartbeats 2000000 in
theorem memmove_overlap_not_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState memmoveOverlapProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- =========================================================================
-- 4. Exact `traceToFault` check on `Examples.RingBuffer.ringBufBuggyProg`
-- =========================================================================

theorem ringbuf_buggy_exact_oob :
    ∃ (σ0 : State) (p : PtrVal),
      σ0.prog = Examples.RingBuffer.ringBufBuggyProg ∧
      C11.MemWF Examples.RingBuffer.ringBufBuggyProg.tagEnv σ0.mem ∧
      ∃ path : List Nat,
        traceToFault (callFn "rb_push_buggy" [.ofPtr p, .ofInt tUInt 9]) σ0 path =
          some .outOfBounds := by
  let P0 := Examples.RingBuffer.ringBufBuggyProg
  let te := P0.tagEnv
  let tRB := CType.struct "ring_buffer"
  let amRB : AllocMeta := ⟨.automatic, .declared tRB, 48, 8, false⟩
  let pRB0 : PtrVal := .obj (.stack 1) (.single tRB []) 0
  let bs1L := encodeInt tULong 1
  let bs7L := encodeInt tULong 7
  let m0 : C11.MemState := {
    heap := C11.writeBytesToHeap {} (.stack 1) 0 (List.replicate 48 (.byte 0))
    info := ({} : C11.AllocMapF C11.AllocMeta).insert (.stack 1) amRB
    life := ({} : C11.AllocMapF C11.Life).insert (.stack 1) .live
    effective := ({} : C11.AllocMapF C11.EffTypeState).insert (.stack 1) (.declared tRB)
    nextStack := 2, nextHeap := 1 }
  let m2 : C11.MemState := { m0 with
    heap := C11.writeBytesToHeap m0.heap (.stack 1) 32 bs1L
    effective := m0.effective.insert (.stack 1) (.declared tRB) }
  let m3 : C11.MemState := { m2 with
    heap := C11.writeBytesToHeap m2.heap (.stack 1) 40 bs7L
    effective := m2.effective.insert (.stack 1) (.declared tRB) }
  let σ3 : State := { prog := P0, cfg := {}, mem := m3 }
  have hwf : C11.MemWF te m3 := by
    have hte : te = Examples.RingBuffer.rbTagEnv := rfl
    have hSzL : C11.sizeof te Examples.RingBuffer.tSize = 8 := by rw [hte]; decide
    have hAlL : C11.alignof te Examples.RingBuffer.tSize = 8 := by rw [hte]; decide
    have hwf0 : C11.MemWF te m0 := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro aid; simp [m0]
      · intro aid am h; dsimp only [m0] at h
        by_cases ha : aid = .stack 1
        · subst ha; rw [C11.ext_get?_insert_self] at h; cases h; simp [C11.allocMatchesDuration, amRB]
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
      · intro aid am h hdur; dsimp only [m0] at h
        by_cases ha : aid = .stack 1
        · subst ha; rw [C11.ext_get?_insert_self] at h; cases h; simp [amRB] at hdur
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
      · intro aid am off h _ hoff; dsimp only [m0] at h
        by_cases ha : aid = .stack 1
        · subst ha; rw [C11.ext_get?_insert_self] at h; cases h
          simp only [amRB] at hoff
          refine ⟨.byte 0, ?_⟩
          dsimp only [m0]
          rw [C11.get?_writeBytesToHeap]
          have hcond : (⟨.stack 1, off⟩ : C11.ByteLoc).aid = .stack 1 ∧
              0 ≤ (⟨.stack 1, off⟩ : C11.ByteLoc).off ∧
              (⟨.stack 1, off⟩ : C11.ByteLoc).off < 0 + (List.replicate 48 (C11.MemByte.byte 0)).length := by
            simp [hoff]
          rw [ite_eq_left hcond]
          have hrep : (List.replicate 48 (C11.MemByte.byte 0))[off]! = C11.MemByte.byte 0 := by
            rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate]; simp [hoff]
          simpa using congrArg (some ∘ some) hrep
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
      · intro aid am off h hl _; dsimp only [m0] at h hl
        by_cases ha : aid = .stack 1
        · subst ha; rw [C11.ext_get?_insert_self] at hl; cases hl
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
      · intro loc v h; dsimp only [m0] at h
        rw [C11.get?_writeBytesToHeap] at h
        simp only [List.length_replicate, Nat.zero_le, true_and, Nat.zero_add] at h
        by_cases hloc : loc.aid = .stack 1 ∧ loc.off < 48
        · exact ⟨amRB, by simp [m0, hloc.1], hloc.2⟩
        · rw [ite_eq_right hloc] at h; simp at h
      · intro aid
        by_cases ha : aid = .stack 1
        · subst ha; simp [m0]
        · simp [m0, Ne.symm ha]
      · intro aid am e hi he; dsimp only [m0] at hi he
        by_cases ha : aid = .stack 1
        · subst ha; rw [C11.ext_get?_insert_self] at hi he; cases hi; cases he
          simp [C11.effMatchesOrigin, amRB, hte]; decide
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at hi; simp at hi
      · intro aid h; dsimp only [m0] at h
        by_cases ha : aid = .stack 1
        · subst ha; simp [C11.allocLtCounters, m0]
        · rw [C11.ext_get?_insert_ne _ _ (Ne.symm ha)] at h; simp at h
    have hwf2 : C11.MemWF te m2 := by
      have hst : C11.storeObj te ({} : Config).strictAliasing m0
          (Examples.RingBuffer.rbHeadPtr (.stack 1) tRB []) Examples.RingBuffer.tSize
          (.specified (.int tULong 1)) = .ok m2 := by
        have hreq : C11.requireLive m0 (.stack 1) = .ok amRB := by
          simp [C11.requireLive, m0]
        have hEff : m0.effective.get? (.stack 1) = some (C11.EffTypeState.declared tRB) := by simp [m0]
        have hEnc := Examples.RingBuffer.encodeObj_ulong_ok te 1 (by decide)
        have hRes : C11.resolveDomain te (.single tRB [.field 1]) = some ⟨32, Examples.RingBuffer.tSize, 8, 1⟩ := by
          rw [hte]; decide
        have hCW : C11.checkEffectiveWrite te ({} : Config).strictAliasing m0 (.stack 1) amRB
            (C11.accessPathOf (.single tRB [.field 1]) 0) 32 Examples.RingBuffer.tSize = .ok (C11.EffTypeState.declared tRB) := by
          unfold C11.checkEffectiveWrite
          rw [hEff]
          simp [hte, show C11.isCharacterType Examples.RingBuffer.tSize = false by decide,
            show C11.resolveEffSubobj Examples.RingBuffer.rbTagEnv tRB
              (C11.accessPathOf (.single tRB [.field 1]) 0) 32 Examples.RingBuffer.tSize = true by decide]
        simp only [C11.storeObj, hreq, hSzL, hAlL, hEnc, Examples.RingBuffer.rbHeadPtr, bind, Except.bind]
        rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 1])) = some ⟨32, Examples.RingBuffer.tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
        dsimp only
        rw [show C11.accessPathOf (.single tRB ([] ++ [.field 1])) 0 = C11.accessPathOf (.single tRB [.field 1]) 0 by rfl,
            show (0 : Nat) * 8 = 0 by omega, show 32 + 0 = 32 by omega, C11.encodeInt_length tULong 1]
        have hnc : C11.pathIsConst te amRB.origin (C11.accessPathOf (.single tRB [.field 1]) 0) = false := by
          rw [hte]; decide
        rw [hCW]
        simp [amRB, hnc, m2, m0, bs1L]
        simp [show C11.sizeofInt tULong = 8 by decide]
      exact C11.MemWF_storeObj hwf0 hst
    have hstC : C11.storeObj te ({} : Config).strictAliasing m2
        (Examples.RingBuffer.rbCountPtr (C11.AllocId.stack 1) tRB []) Examples.RingBuffer.tSize
        (.specified (.int tULong 7)) = .ok m3 := by
      have hreq : C11.requireLive m2 (C11.AllocId.stack 1) = .ok amRB := by
        simp [C11.requireLive, m2, m0]
      have hEff : m2.effective.get? (C11.AllocId.stack 1) = some (C11.EffTypeState.declared tRB) := by simp [m2, m0]
      have hEnc := Examples.RingBuffer.encodeObj_ulong_ok te 7 (by decide)
      have hRes : C11.resolveDomain te (.single tRB [.field 2]) = some ⟨40, Examples.RingBuffer.tSize, 8, 1⟩ := by
        rw [hte]; decide
      have hCW : C11.checkEffectiveWrite te ({} : Config).strictAliasing m2 (C11.AllocId.stack 1) amRB
          (C11.accessPathOf (.single tRB [.field 2]) 0) 40 Examples.RingBuffer.tSize = .ok (C11.EffTypeState.declared tRB) := by
        unfold C11.checkEffectiveWrite
        rw [hEff]
        simp [hte, show C11.isCharacterType Examples.RingBuffer.tSize = false by decide,
          show C11.resolveEffSubobj Examples.RingBuffer.rbTagEnv tRB
            (C11.accessPathOf (.single tRB [.field 2]) 0) 40 Examples.RingBuffer.tSize = true by decide]
      simp only [C11.storeObj, hreq, hSzL, hAlL, hEnc, Examples.RingBuffer.rbCountPtr, bind, Except.bind]
      rw [show C11.resolveDomain te (.single tRB ([] ++ [.field 2])) = some ⟨40, Examples.RingBuffer.tSize, 8, 1⟩ from by rw [List.nil_append]; exact hRes]
      dsimp only
      rw [show C11.accessPathOf (.single tRB ([] ++ [.field 2])) 0 = C11.accessPathOf (.single tRB [.field 2]) 0 by rfl,
          show (0 : Nat) * 8 = 0 by omega, show 40 + 0 = 40 by omega, C11.encodeInt_length tULong 7]
      have hnc : C11.pathIsConst te amRB.origin (C11.accessPathOf (.single tRB [.field 2]) 0) = false := by
        rw [hte]; decide
      rw [hCW]
      simp [amRB, hnc, m3, m2, bs7L]
      simp [show C11.sizeofInt tULong = 8 by decide]
    exact C11.MemWF_storeObj hwf2 hstC
  refine ⟨σ3, pRB0, rfl, hwf, ?_⟩
  -- Prove exact `traceToFault ... = some .outOfBounds` via kernel-checked step replay
  have htrace : ∃ path : List Nat,
      traceToFault (callFn "rb_push_buggy" [.ofPtr pRB0, .ofInt tUInt 9]) σ3 path = some .outOfBounds := by
    run_tac do
      let g ← Lean.Elab.Tactic.getMainGoal
      g.withContext do
        let progLemmas ← C11.IrisLogic.buildProgTraceLemmas (Lean.mkConst ``Examples.RingBuffer.ringBufBuggyProg)
        let ctx ← C11.IrisLogic.buildTraceSimpCtx progLemmas
        let simprocs ← C11.IrisLogic.buildTraceSimprocs
        let tgt ← Lean.instantiateMVars (← g.getType)
        let tgtW := tgt.consumeMData
        unless tgtW.isAppOfArity ``Exists 2 do
          throwError "expected Exists, got {tgtW}"
        let pred := tgtW.getArg! 1
        let (callE, σ0) ← Lean.Meta.lambdaTelescope pred fun _ body => do
          let some (_, lhs, _) := body.eq? | throwError "expected Eq"
          return (lhs.getArg! 0, lhs.getArg! 1)
        let mut curE := callE
        let mut curσ := σ0
        let mut edges : Array (Lean.Expr × Lean.Expr × Nat × C11.IrisLogic.NormalizedSuccessors) := #[]
        let mut faultR : Option Lean.Expr := none
        for _ in [0:128] do
          let curEW ← Lean.Meta.whnf curE
          if curEW.isAppOfArity ``C11.ExecExpr.fault 1 then
            faultR := some (curEW.getArg! 0)
            break
          let ns ← C11.IrisLogic.simpStepListCached ctx simprocs curE curσ
          if ns.entries.isEmpty then throwError "ringbuf_buggy_exact_oob: stuck at {curE}"
          edges := edges.push (curE, curσ, 0, ns)
          curE := ns.entries[0]!.1
          curσ := ns.entries[0]!.2
        let some rExpr := faultR | throwError "ringbuf_buggy_exact_oob: did not reach fault"
        unless ← Lean.Meta.isDefEq rExpr (Lean.mkConst ``C11.FaultReason.outOfBounds) do
          throwError "ringbuf_buggy_exact_oob: expected .outOfBounds, got {rExpr}"
        let nilNat := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``Nat)
        let mut pathE := nilNat
        let mut pf ← Lean.Meta.mkEqRefl (← Lean.Meta.mkAppM ``Option.some #[rExpr])
        for i in [0:edges.size] do
          let idx := edges.size - 1 - i
          let (eS, σS, ch, ns) := edges[idx]!
          let (eNext, σNext) := ns.entries[ch]!
          let stepListE ← Lean.Meta.mkAppM ``C11.stepList #[eS, σS]
          let stepEq := ns.equality
          let some (_, _, stepRhs) := (← Lean.Meta.inferType stepEq).eq? | throwError "bad stepEq"
          let getElemFn ← Lean.Meta.withLocalDeclD `l (← Lean.Meta.inferType stepListE) fun l => do
            Lean.Meta.mkLambdaFVars #[l] (← Lean.Meta.mkAppM ``GetElem?.getElem? #[l, Lean.mkNatLit ch])
          let c1 ← Lean.Meta.mkAppM ``congrArg #[getElemFn, stepEq]
          let rhsGet ← Lean.Meta.mkAppM ``GetElem?.getElem? #[stepRhs, Lean.mkNatLit ch]
          let someVal ← Lean.Meta.mkAppM ``Option.some #[← Lean.Meta.mkAppM ``Prod.mk #[eNext, σNext]]
          let c2 ← C11.IrisLogic.mkCheckedDefEq rhsGet someVal
          let hGetPf ← Lean.Meta.mkEqTrans c1 c2
          pf ← Lean.Meta.mkAppOptM ``C11.IrisLogic.traceToFault_step_eq
            #[some eS, some eNext, some σS, some σNext, some (Lean.mkNatLit ch), some pathE, some rExpr, some hGetPf, some pf]
          pathE ← Lean.Meta.mkAppM ``List.cons #[Lean.mkNatLit ch, pathE]
        let exPf ← Lean.Meta.mkAppOptM ``Exists.intro #[none, some pred, some pathE, some pf]
        g.assign exPf
  exact htrace

-- =========================================================================
-- 5. Large Allocations (48B and 256B) + Folded `List.replicate` Check
-- =========================================================================

#c11_c alloc48Prog r#"
int main(void) {
  unsigned char buf[48];
  buf[48] = 1;
  return 0;
}
"#

#c11_c alloc256Prog r#"
int main(void) {
  unsigned char buf[256];
  buf[256] = 1;
  return 0;
}
"#

theorem alloc_48_oob_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState alloc48Prog cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem alloc_256_oob_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState alloc256Prog cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- Structural check verifying `simpStepListCached` keeps `writeBytesToHeap` and
-- `List.replicate 256 MemByte.unspec` folded rather than expanding 256 inserts.
#eval show Lean.MetaM Unit from do
  let progLemmas ← C11.IrisLogic.buildProgTraceLemmas (Lean.mkConst ``alloc256Prog)
  let ctx ← C11.IrisLogic.buildTraceSimpCtx progLemmas
  let simprocs ← C11.IrisLogic.buildTraceSimprocs
  let tByte := Lean.mkApp (Lean.mkConst ``C11.CType.int) (Lean.mkConst ``C11.tUChar)
  let tArr ← Lean.Meta.mkAppM ``C11.CType.array #[tByte,
    ← Lean.Meta.mkAppOptM ``Option.some #[some (Lean.mkConst ``Nat), some (Lean.mkNatLit 256)]]
  let declTy ← Lean.Meta.mkAppM ``Prod #[Lean.mkConst ``C11.DeclId, Lean.mkConst ``C11.CType]
  let declPair ← Lean.Meta.mkAppM ``Prod.mk #[Lean.mkNatLit 1, tArr]
  let decls ← Lean.Meta.mkAppM ``List.cons #[declPair, Lean.mkApp (Lean.mkConst ``List.nil [.zero]) declTy]
  let createdTy ← Lean.Meta.mkAppM ``Prod #[Lean.mkConst ``C11.DeclId, Lean.mkConst ``C11.AllocId]
  let nilCreated := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) createdTy
  let nilFrames := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``C11.Frame)
  let nilConst := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``C11.DeclId)
  let e := Lean.mkAppN (Lean.mkConst ``C11.ExecExpr.enterScope)
    #[Lean.mkConst ``C11.Activation.empty, Lean.mkNatLit 0, decls, nilCreated,
      Lean.mkApp (Lean.mkConst ``C11.Target.block) (Lean.mkNatLit 0), nilFrames, nilConst]
  let cfg ← Lean.Meta.mkAppOptM ``C11.Config.mk #[some (Lean.mkConst ``Bool.true), some (Lean.mkConst ``Bool.false)]
  let σ0 := Lean.mkAppN (Lean.mkConst ``C11.State.mk)
    #[Lean.mkConst ``alloc256Prog, cfg, Lean.mkConst ``C11.MemState.empty]
  let ns ← C11.IrisLogic.simpStepListCached ctx simprocs e σ0
  unless ns.entries.size == 1 do
    throwError "expected 1 successor from enterScope(256B), got {ns.entries.size}"
  let σ1 := ns.entries[0]!.2
  let hasWrite := (σ1.find? (·.isConstOf ``C11.writeBytesToHeap)).isSome
  let hasReplicate := (σ1.find? (·.isConstOf ``List.replicate)).isSome
  unless hasWrite && hasReplicate do
    throwError "enterScope(256B) did not stay folded (hasWrite={hasWrite}, hasReplicate={hasReplicate}):\n{σ1}"
  let countInserts (expr : Lean.Expr) : Nat := Id.run do
    let mut n := 0
    let mut stack := #[expr]
    while !stack.isEmpty do
      let cur := stack.back!
      stack := stack.pop
      if cur.isConstOf ``Std.ExtTreeMap.insert then n := n + 1
      match cur with
      | .app f a => stack := stack.push f |>.push a
      | .lam _ t b _ => stack := stack.push t |>.push b
      | .forallE _ t b _ => stack := stack.push t |>.push b
      | .letE _ t v b _ => stack := stack.push t |>.push v |>.push b
      | _ => pure ()
    return n
  let nIns := countInserts σ1
  if nIns > 10 then
    throwError "enterScope(256B) expanded {nIns} ExtTreeMap.insert nodes (expected <= 10)"

-- =========================================================================
-- 6. Non-First Branch Discovery (nondetMalloc + divergent sibling)
-- =========================================================================

#c11_c nondetMallocFaultProg r#"
#include <stdlib.h>
int main(void) {
  int *p = malloc(sizeof(int));
  if (!p) return 0;
  free(p);
  return *p;
}
"#

#c11_c divergentSiblingProg r#"
int spin(void) {
  while (1) {}
  return 0;
}
int main(void) {
  int a = 0;
  return spin() + (1 / a);
}
"#

theorem nondet_malloc_fault :
    ∀ (cfg : Config) (σ0 : State),
      cfg.nondetMalloc = true →
      initState nondetMallocFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem divergent_sibling_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState divergentSiblingProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- =========================================================================
-- 7. Opaque `obtain ⟨m0, hm0⟩` Custom Heap
-- =========================================================================

theorem opaque_custom_heap_fault (cfg : Config) :
    ∃ (σ0 : State),
      σ0.prog = divZeroProg ∧
      σ0.cfg = cfg ∧
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  have hm_ex : ∃ m : MemState, m.nextHeap = 1 ∧ m.nextStack = 1 :=
    ⟨{ heap := {}, info := {}, life := {}, effective := {}, nextHeap := 1, nextStack := 1 }, rfl, rfl⟩
  obtain ⟨m0, hm0h, hm0s⟩ := hm_ex
  refine ⟨⟨divZeroProg, cfg, m0⟩, rfl, rfl, ?_⟩
  c11_fault_trace

-- =========================================================================
-- 8. Negative `fail_if_success` Tests & Edge Cases
-- =========================================================================

#c11_c cleanReturnProg r#"
int main(void) {
  return 42;
}
"#

#c11_c memmoveThenDivProg r#"
#include <string.h>
int main(void) {
  char buf[4] = {1, 2, 3, 4};
  memmove(buf + 1, buf, 2);
  int z = 0;
  return 1 / z;
}
"#

#c11_c constPtrToArrayProg r#"
int a[3] = {1, 2, 3};
int (*const p)[3] = 0;
int main(void) {
  int (*const q)[3] = &a;
  return (*q)[0];
}
"#

#c11_c structCopyFaultProg r#"
struct S { int x; int y; };
int main(void) {
  struct S x = {0, 1};
  struct S y = x;
  return 1 / y.x;
}
"#

#c11_c twoMallocBranchProg r#"
#include <stdlib.h>
int main(void) {
  int *p = malloc(sizeof *p);
  int *q = malloc(sizeof *q);
  if (p && q) {
    int z = 0;
    return 1 / z;
  }
  return 0;
}
"#

-- `compareAllocId? (.stack 1) (.stack 2)` must return `false`, never ill-typed `true`
#eval show Lean.MetaM Unit from do
  let a1 ← Lean.Meta.mkAppM ``C11.AllocId.stack #[Lean.mkNatLit 1]
  let a2 ← Lean.Meta.mkAppM ``C11.AllocId.stack #[Lean.mkNatLit 2]
  match ← C11.IrisLogic.compareAllocId? a1 a2 with
  | some (false, pf) =>
    let ty ← Lean.Meta.inferType pf
    let exp ← Lean.Meta.mkAppM ``Ne #[a1, a2]
    unless ← Lean.Meta.isDefEq ty exp do
      throwError "compareAllocId? returned wrong proof type: {ty}"
  | other =>
    throwError "compareAllocId? (.stack 1) (.stack 2) expected some (false, _), got {other.isSome}"

-- `int (*const p)[3]` must preserve `const` qualifier (`readOnly = true`)
#eval show Lean.MetaM Unit from do
  match C11.lookupGlobal constPtrToArrayProg "p" with
  | some g =>
    unless g.readOnly == true do
      throwError "expected global `int (*const p)[3]` to have readOnly = true, got {g.readOnly}"
  | none =>
    throwError "global `p` not found in constPtrToArrayProg"

-- 2-byte overlapping `memmove` spanning separate byte stores reaches `.divZero`
theorem memmove_then_div_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState memmoveThenDivProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- 2-malloc branching program finds fault with explicit fuel bound
theorem two_malloc_branch_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState twoMallocBranchProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace with_fuel 60

#c11_c constFieldStructProg r#"
struct S { int (*const p)[3]; };
int main(void) {
  struct S s = {0};
  return s.p == 0;
}
"#

#c11_c boolGlobalInitProg r#"
_Bool gb = 256;
int main(void) {
  return 1 / gb;
}
"#

#c11_c unionCopyFaultProg r#"
union U { int a; unsigned b; };
int main(void) {
  union U x;
  x.a = 0;
  union U y = x;
  return 1 / y.a;
}
"#

#c11_c threeArrayStoresNondetProg r#"
#include <stdlib.h>
int main(void) {
  int arr[3];
  arr[0] = 1;
  arr[1] = 2;
  arr[2] = 3;
  int *p = malloc(sizeof *p);
  if (p) {
    int z = 0;
    return arr[0] / z;
  }
  return 0;
}
"#

-- const-qualified struct field initialized with `{0}` MUST NOT fault `.readOnly`
theorem const_field_struct_not_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState constFieldStructProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- `_Bool gb = 256` stores `1`, so `1 / gb` MUST NOT fault `.divZero`
theorem bool_global_init_not_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState boolGlobalInitProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- `⟨b, b⟩`, `{cfg with strictAliasing := true}`, and 3 array stores before `nondetMalloc`
theorem cfg_shared_flag_fault :
    ∀ (b : Bool) (σ0 : State),
      initState nondetMallocFaultProg ⟨b, b⟩ = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem cfg_with_strict_alias_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState Examples.StrictAliasBug.strictAliasBugProg { cfg with strictAliasing := true } = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

theorem three_array_stores_nondet_fault :
    ∀ (nm : Bool) (σ0 : State),
      initState threeArrayStoresNondetProg ⟨true, nm⟩ = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- whole-union copy followed by `1 / y.a`
theorem union_copy_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState unionCopyFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- `cfg` already constructor-valued with symbolic `nm`
theorem symbolic_nondet_malloc_flag_fault :
    ∀ (nm : Bool) (σ0 : State),
      initState nondetMallocFaultProg ⟨true, nm⟩ = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- unrelated init hyp + reversed init hyp orientation
theorem reversed_init_hyp_fault :
    ∀ (cfg : Config) (σOther σ0 : State),
      initState cleanReturnProg cfg = .ok σOther →
      .ok σ0 = initState divZeroProg cfg →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- whole-struct copy followed by `1 / y.x`
theorem struct_copy_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState structCopyFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- Positive check confirming the 25-zero path works on `divZeroProg`
theorem pos_div_zero_25_zeros :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

theorem neg_clean_return :
    ∀ (cfg : Config) (σ0 : State),
      initState cleanReturnProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

theorem neg_low_fuel :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace with_fuel 2
  exact h

theorem neg_bad_branch_index :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace [99]
  exact h

theorem neg_trailing_choices :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 17]
  exact h

theorem neg_incomplete_path :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace [0]
  exact h

theorem neg_maybe_stuck :
    ∀ (cfg : Config) (σ0 : State),
      initState divZeroProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.MaybeStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.MaybeStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- =========================================================================
-- 8b. Converter Partial Init, Bool/Arith Wrap & DFS Tests
-- =========================================================================

#c11_c partialConstArrayOkProg r#"
const int a[2] = {1};
int main(void) {
  return 1 / a[0];
}
"#

#c11_c partialConstArrayZeroFaultProg r#"
const int a[3] = {1, 2};
int main(void) {
  return 1 / a[2];
}
"#

#c11_c boolConstWrapOkProg r#"
_Bool gb1 = (unsigned char)256;
_Bool gb2 = 0xffffffffu + 1u;
int main(void) {
  if (gb1 != 0) return 1 / 0;
  if (gb2 != 0) return 1 / 0;
  return 0;
}
"#

#c11_c boolConstWrapFaultProg r#"
_Bool gb1 = (unsigned char)256;
int main(void) {
  return 1 / gb1;
}
"#

#c11_c truncRemAnd64DivOkProg r#"
const int a[1] = {-3 % 2};
const long long b[1] = {((1LL << 60) + 7LL) / 2LL};
int main(void) {
  if (a[0] != -1) return 1 / 0;
  if (b[0] != 576460752303423491LL) return 1 / 0;
  return 0;
}
"#

#c11_c truncRemFaultProg r#"
const int a[1] = {-3 % 2};
int main(void) {
  return 1 / (a[0] + 1);
}
"#

#c11_c structPrefixConstPtrProg r#"
struct S { int x; int (*const p)[3]; };
int main(void) {
  struct S s = {0};
  if (s.x != 0) return 1 / 0;
  if (s.p != 0) return 1 / 0;
  return 0;
}
"#

#c11_c constCharCmpBracedScalarProg r#"
const char c[1] = {'A'};
const int d[1] = {1 == 1};
const int e[1] = {{1}};
int main(void) {
  if (c[0] != 65) return 1 / 0;
  if (d[0] != 1) return 1 / 0;
  if (e[0] != 1) return 1 / 0;
  return 0;
}
"#

#c11_c strictAliasNmProjProg r#"
int main(void) {
  long x;
  *(int *)&x = 0;
  return 1 / 0;
}
"#

#c11_c dfsMinDepthProg r#"
#include <stdlib.h>
int main(void) {
  if (malloc(4)) {
    if (malloc(4)) return 1;
  } else {
    if (!malloc(4)) return 2;
  }
  return 1 / 0;
}
"#

#c11_c mutPtrArrayZeroProg r#"
int main(void) {
  int *a[2] = {0};
  if (a[0] != 0) return 1 / 0;
  if (a[1] != 0) return 1 / 0;
  return 0;
}
"#

#c11_c mutStructPtrZeroProg r#"
struct S { int x; int (*p)[3]; };
int main(void) {
  struct S s = {0};
  if (s.x != 0) return 1 / 0;
  if (s.p != 0) return 1 / 0;
  return 0;
}
"#

#c11_c bracedScalarLocalProg r#"
int main(void) {
  int x = {1};
  return x;
}
"#

#c11_c charLitNegArrayProg r#"
int main(void) {
  int a[2] = {'\xff'};
  return a[0];
}
"#

#c11_c fnPtrArrayZeroProg r#"
int main(void) {
  int (*a[2])(int) = {0};
  if (sizeof(a) != 16) return 1 / 0;
  if (a[0] != 0) return 1 / 0;
  if (a[1] != 0) return 1 / 0;
  return 0;
}
"#

#c11_c forLoopPtrArrayInitProg r#"
int main(void) {
  for (int *a[2] = {0}; a[1] == 0; ) {
    return a[0] == 0;
  }
  return 0;
}
"#

#c11_c mutNullPtrShiftUbProg r#"
int main(void) {
  int *a[2] = {(int *)((1 << 31) * 0)};
  return a[0] == 0;
}
"#

#c11_c constFnPtrArrayDecayProg r#"
int main(void) {
  int (*const b[2])(int) = {0};
  if (sizeof(b) != 16) return 1 / 0;
  if (b[0] != 0) return 1 / 0;
  return b[1] == 0;
}
"#

#c11_c constNullMacroProg r#"
#define NULL ((void *)0)
int *const gnull[1] = {NULL};
int main(void) {
  int *const a[1] = {NULL};
  return (gnull[0] == 0) + (a[0] == 0);
}
"#

#c11_c enumNullShadowProg r#"
enum { Z = 0, W };
int ZERO = 1;
int *gp = Z;
int main(void) {
  enum { ZERO = 0 };
  int *p1 = ZERO + 0;
  int *p2 = (int *)(ZERO + 0);
  if (gp != 0 || p1 != 0 || p2 != 0) return 1 / 0;
  return W;
}
"#

#c11_c enumSizeofAlignofNestedProg r#"
struct S { int x; };
enum { N = sizeof(struct S), Z = _Alignof(int) - 4, A = (int)(enum { NZ = 0 })0 };
int main(void) {
  int *p1 = Z;
  int *p2 = NZ;
  if (p1 != 0 || p2 != 0 || A != 0) return 1 / 0;
  return N;
}
"#

#c11_c enumShadowRecordAndSizeofEnumProg r#"
struct S { char x; };
enum E { EA };
enum { NE = sizeof(enum E) };
int main(void) {
  struct S { int x; };
  enum { Z = sizeof(struct S) - 1 };
  if (NE != 4) return 1 / 0;
  return 3 / Z;
}
"#

#c11_c enumDocCommentProg r#"
enum EDoc { /** first */ ED_A, ED_B };
enum { ED_N = sizeof(enum EDoc) };
int main(void) {
  return ED_A + ED_B + ED_N;
}
"#

#c11_c blockScopedShadowRecordProg r#"
struct S { char c; };
int main(void) {
  { struct S { int x; }; }
  return sizeof(struct S);
}
"#

-- partial `const int a[2] = {1};` initializes `a[0] = 1`, `a[1] = 0`
theorem partial_const_array_ok :
    ∀ (cfg : Config) (σ0 : State),
      initState partialConstArrayOkProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

theorem partial_const_array_zero_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState partialConstArrayZeroFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- `_Bool` constant conversion wraps operands to AST node type before `!= 0`
theorem bool_const_wrap_ok :
    ∀ (cfg : Config) (σ0 : State),
      initState boolConstWrapOkProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

theorem bool_const_wrap_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState boolConstWrapFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- exact C truncating remainder (`-3 % 2 = -1`) and 64-bit integer division
set_option maxHeartbeats 2000000 in
theorem trunc_rem_and_64div_ok :
    ∀ (cfg : Config) (σ0 : State),
      initState truncRemAnd64DivOkProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

theorem trunc_rem_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState truncRemFaultProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- `struct S { int x; int (*const p)[3]; }; struct S s = {0};` (`ImplicitValueInitExpr`)
theorem struct_prefix_const_ptr_ok :
    ∀ (cfg : Config) (σ0 : State),
      initState structPrefixConstPtrProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- `CharacterLiteral`, comparison op, and braced scalar init in const aggregates
set_option maxHeartbeats 2000000 in
theorem const_char_cmp_braced_scalar_ok :
    ∀ (cfg : Config) (σ0 : State),
      initState constCharCmpBracedScalarProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro cfg σ0 hinit φ h
  fail_if_success c11_fault_trace
  exact h

-- Verify every non-faulting program in section 8b terminates with the exact C11 return value
private def runMainFirst (prog : Program) (fuel : Nat := 200) : Except String Val := do
  let σ0 ← match initState prog {} with
    | .ok s => pure s
    | .error e => throw s!"initState failed: {repr e}"
  let mut e : ExecExpr := callFn0 "main"
  let mut σ : State := σ0
  for _ in [:fuel] do
    match e with
    | .val v => return v
    | .expr _ (.val v) [] => return v
    | .fault r => throw s!"unexpected fault: {repr r}"
    | _ =>
      match stepList e σ with
      | [] => throw s!"stuck at {repr e}"
      | (e', σ') :: _ =>
        e := e'
        σ := σ'
  throw "fuel exhausted"

#eval show Lean.MetaM Unit from do
  let checks : List (String × Program × Int) := [
    ("partialConstArrayOkProg", partialConstArrayOkProg, 1),
    ("boolConstWrapOkProg", boolConstWrapOkProg, 0),
    ("truncRemAnd64DivOkProg", truncRemAnd64DivOkProg, 0),
    ("structPrefixConstPtrProg", structPrefixConstPtrProg, 0),
    ("constCharCmpBracedScalarProg", constCharCmpBracedScalarProg, 0),
    ("mutPtrArrayZeroProg", mutPtrArrayZeroProg, 0),
    ("mutStructPtrZeroProg", mutStructPtrZeroProg, 0),
    ("bracedScalarLocalProg", bracedScalarLocalProg, 1),
    ("charLitNegArrayProg", charLitNegArrayProg, -1),
    ("fnPtrArrayZeroProg", fnPtrArrayZeroProg, 0),
    ("forLoopPtrArrayInitProg", forLoopPtrArrayInitProg, 1),
    ("constFnPtrArrayDecayProg", constFnPtrArrayDecayProg, 1),
    ("constNullMacroProg", constNullMacroProg, 2),
    ("enumNullShadowProg", enumNullShadowProg, 1),
    ("enumSizeofAlignofNestedProg", enumSizeofAlignofNestedProg, 4),
    ("enumShadowRecordAndSizeofEnumProg", enumShadowRecordAndSizeofEnumProg, 1),
    ("enumDocCommentProg", enumDocCommentProg, 5),
    ("blockScopedShadowRecordProg", blockScopedShadowRecordProg, 1)
  ]
  for (label, prog, expected) in checks do
    match runMainFirst prog with
    | .ok v =>
      let expV := Val.ofInt tInt expected
      unless reprStr v == reprStr expV do
        throwError "{label} returned {repr v}, expected {repr expV}"
    | .error msg =>
      throwError "{label} failed: {msg}"

-- `⟨cfg.nondetMalloc, false⟩` config projection splits `cfg.nondetMalloc`
theorem strict_alias_nm_proj_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState strictAliasNmProjProg ⟨cfg.nondetMalloc, false⟩ = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- tight-fuel DFS min-depth check (greedy hits `return 2` / `return 1`; shortest fault is 22 steps)
theorem dfs_min_depth_fuel_22 :
    ∀ (σ0 : State),
      initState dfsMinDepthProg {} = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace with_fuel 22

theorem dfs_min_depth_fuel_21_fails :
    ∀ (σ0 : State),
      initState dfsMinDepthProg {} = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ →
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  intro σ0 hinit φ h
  fail_if_success c11_fault_trace with_fuel 21
  exact h

-- mutable local pointer initializer preserves `NullToPointer` operand UB (`1 << 31`)
theorem mut_null_ptr_shift_ub_fault :
    ∀ (cfg : Config) (σ0 : State),
      initState mutNullPtrShiftUbProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Stuckness.NotStuck (callFn0 "main") σ0 φ := by
  c11_fault_trace

-- =========================================================================
-- 9. Automated Axiom Gate (`⊆ {propext, Classical.choice, Quot.sound}`)
-- =========================================================================

#eval show Lean.MetaM Unit from do
  let allowed : List Lean.Name := [``propext, ``Classical.choice, ``Quot.sound]
  let targets : List Lean.Name := [
    ``div_zero_fault,
    ``rem_zero_fault,
    ``int_min_div_neg_one_fault,
    ``signed_add_overflow_fault,
    ``signed_neg_overflow_fault,
    ``invalid_shift_fault,
    ``null_deref_fault,
    ``oob_array_fault,
    ``oob_array_2d_fault,
    ``oob_struct_array_fault,
    ``misaligned_fault,
    ``uninit_read_fault,
    ``const_local_write_fault,
    ``read_only_multi_global_fault,
    ``invalid_free_fault,
    ``double_free_fault,
    ``uaf_fault,
    ``strict_alias_fwd_cfg_fault,
    ``strict_alias_rev_cfg_fault,
    ``unseq_race_fault,
    ``memcpy_overlap_fault,
    ``bad_call_fault,
    ``ringbuf_buggy_exact_oob,
    ``alloc_48_oob_fault,
    ``alloc_256_oob_fault,
    ``nondet_malloc_fault,
    ``divergent_sibling_fault,
    ``opaque_custom_heap_fault,
    ``memmove_then_div_fault,
    ``two_malloc_branch_fault,
    ``const_field_struct_not_fault,
    ``bool_global_init_not_fault,
    ``cfg_shared_flag_fault,
    ``cfg_with_strict_alias_fault,
    ``three_array_stores_nondet_fault,
    ``union_copy_fault,
    ``symbolic_nondet_malloc_flag_fault,
    ``reversed_init_hyp_fault,
    ``struct_copy_fault,
    ``pos_div_zero_25_zeros,
    ``partial_const_array_ok,
    ``partial_const_array_zero_fault,
    ``bool_const_wrap_ok,
    ``bool_const_wrap_fault,
    ``trunc_rem_and_64div_ok,
    ``trunc_rem_fault,
    ``struct_prefix_const_ptr_ok,
    ``const_char_cmp_braced_scalar_ok,
    ``strict_alias_nm_proj_fault,
    ``dfs_min_depth_fuel_22,
    ``dfs_min_depth_fuel_21_fails,
    ``mut_null_ptr_shift_ub_fault,
    ``Examples.RingBuffer.rb_push_buggy_not_adequate,
    ``Examples.StrictAliasBug.strict_alias_bug_not_adequate,
    ``Examples.UnseqRaceBug.unseq_race_bug_not_adequate
  ]
  for nm in targets do
    let axs ← Lean.collectAxioms nm
    for ax in axs do
      unless allowed.contains ax do
        throwError "DISALLOWED AXIOM in {nm}: {ax}"

end Tests.FaultTrace
