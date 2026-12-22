module

public import C11.Frontend.Macros

@[expose] public section

/-!
# Macro & Real-Clang Frontend Tests

Demonstrates:
- `#c11_load_json` loading existing schema-2 `.raw.json` files directly into
  kernel-checked `Program`, `lower = .ok`, and `ProgramWF` theorems.
- `#c11_load_c` invoking real `clang` on `.c` files on disk (`examples/sum_array.c`,
  `examples/ring_buffer.c`).
- `#c11_c` compiling inline real ISO C11 source (structs, globals, loops,
  `malloc`/`free`, `<stdlib.h>`) through real `clang` and
  `tools/clang_ast_to_raw.py` without any custom DSL or manual CFG boilerplate.
- Single-step Iris entry/return/adequacy proof helpers.
-/

namespace Tests.Macros

open Iris Iris.BI Iris.ProgramLogic
open C11 (CType tInt Config State initState)
open C11.Frontend.Macros (callFn0 wp_enter_fn0 wp_ret_const_val_scope adequate_of_main_wp)

-- -------------------------------------------------------------------------
-- 1. Load real schema-2 JSON files straight into Lean with zero boilerplate
-- -------------------------------------------------------------------------

#c11_load_json loadedSum "examples/sum_array.raw.json"
#c11_load_json loadedAbs "examples/abs_diff.raw.json"
#c11_load_json loadedStrictBug "examples/strict_alias_bug.raw.json"

-- -------------------------------------------------------------------------
-- 2. Load real C11 files directly through Clang + clang_ast_to_raw.py
-- -------------------------------------------------------------------------

#c11_load_c loadedSumC "examples/sum_array.c"
#c11_load_c loadedRingBufC "examples/ring_buffer.c"

-- -------------------------------------------------------------------------
-- 3. Inline real ISO C11 + one-screen end-to-end Iris adequacy proof
-- -------------------------------------------------------------------------

#c11_c sevenMini r#"
int main(void) {
  return 7;
}
"#

theorem sevenMini_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState sevenMini cfg = .ok σ0 →
      adequate Stuckness.NotStuck (callFn0 "main") σ0 (fun v _ => v = .ofInt tInt 7) := by
  apply adequate_of_main_wp
  intro hlc G hp
  iintro _
  iapply wp_enter_fn0 "main" 0 sevenMini_fn_main (by rw [hp]; exact sevenMini_lookup_main) rfl
  iintro !> !>
  iapply wp_ret_const_val_scope 0 sevenMini_fn_main 1 (.ofInt tInt 7) (by rw [hp]; rfl) rfl rfl
  iintro !> !> !> !> !> !> !> !> !>
  ipureintro; rfl

-- -------------------------------------------------------------------------
-- 4. Globals + malloc/free + structs + loops in real ISO C11
-- -------------------------------------------------------------------------

#c11_c globalAllocMini r#"
#include <stdlib.h>

void *foo;

void a(void) {
  foo = malloc(10);
}

void b(void) {
  free(foo);
}

int main(void) {
  a();
  b();
  return 0;
}
"#

#c11_c structLoopMini r#"
#include <stdlib.h>

struct Pair {
  int a;
  int b;
};

int main(void) {
  struct Pair *p = malloc(sizeof(struct Pair));
  if (p != NULL) {
    p->a = 1;
    p->b = 2;
    int i = 0;
    while (i < 3) {
      p->a = p->a + p->b;
      i = i + 1;
    }
    int out = p->a;
    free(p);
    return out;
  } else {
    return 0;
  }
}
"#

#print axioms loadedSum_wf
#print axioms loadedAbs_wf
#print axioms loadedStrictBug_wf
#print axioms loadedSumC_wf
#print axioms loadedRingBufC_wf
#print axioms sevenMini_adequate
#print axioms globalAllocMini_wf
#print axioms structLoopMini_wf

end Tests.Macros
