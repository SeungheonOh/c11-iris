module

public import Examples.Common

@[expose] public section

/-!
# Example: `strict_alias_bug.c` — Strict Aliasing UB Refutation

Demonstrates a formal `¬ adequate` refutation for `examples/strict_alias_bug.c`
under `strictAliasing = true`, where reading a `long` through an `int *`
reaches `.fault .effectiveType`.
-/

namespace Examples.StrictAliasBug

open Iris.ProgramLogic
open C11 hiding qNone
open Examples.Common (callMain)

#c11_load_c strictAliasBugProg "examples/strict_alias_bug.c"

theorem strict_alias_bug_not_adequate :
    ∀ (cfg : Config) (σ0 : State),
      cfg.strictAliasing = true →
      initState strictAliasBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Iris.Stuckness.NotStuck (callMain strictAliasBugProg) σ0 φ := by
  intro cfg σ0 hstrict hinit φ
  unfold callMain
  c11_fault_trace

end Examples.StrictAliasBug

#print axioms Examples.StrictAliasBug.strictAliasBugProg_lower
#print axioms Examples.StrictAliasBug.strictAliasBugProg_wf
#print axioms Examples.StrictAliasBug.strict_alias_bug_not_adequate
