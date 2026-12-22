module

public import Examples.Common

@[expose] public section

/-!
# Example: `unseq_race_bug.c` — Unsequenced Modification UB Refutation

Demonstrates a formal `¬ adequate` refutation for `examples/unseq_race_bug.c`,
where an unsequenced write and read/write conflict reaches `.fault .unsequenced`.
-/

namespace Examples.UnseqRaceBug

open Iris.ProgramLogic
open C11 hiding qNone
open Examples.Common (callMain)

#c11_load_c unseqRaceBugProg "examples/unseq_race_bug.c"

theorem unseq_race_bug_not_adequate :
    ∀ (cfg : Config) (σ0 : State),
      initState unseqRaceBugProg cfg = .ok σ0 →
      ∀ (φ : Val → State → Prop),
        ¬ adequate Iris.Stuckness.NotStuck (callMain unseqRaceBugProg) σ0 φ := by
  intro cfg σ0 hinit φ
  unfold callMain
  c11_fault_trace

end Examples.UnseqRaceBug

#print axioms Examples.UnseqRaceBug.unseqRaceBugProg_lower
#print axioms Examples.UnseqRaceBug.unseqRaceBugProg_wf
#print axioms Examples.UnseqRaceBug.unseq_race_bug_not_adequate
