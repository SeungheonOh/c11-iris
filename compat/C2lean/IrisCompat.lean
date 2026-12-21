module

/-
The affine pure notation `⌊φ⌋`, which a public specification uses.
-/

public import Iris.ProofMode

public meta import Lean

@[expose] public section

namespace C2lean

/-- `⌊φ⌋` is `<affine> ⌜φ⌝`: the pure fact `φ`, owning no resources.  Unlike `⌜φ⌝`, it is not
absorbing, so it is the form to use where a pure fact is an operand of `∗` or the premise of a
`-∗`: a proof can neither hide resources in it nor be stuck with it without `BIAffine`.  Under
`∧`, under `→` and as the whole conclusion of `⊢`, keep `⌜φ⌝`. `⌊h⌋` is not an `icases`
pattern; destructure with `%h` as usual.

The notation is scoped, so that C2lean can be imported together with libraries that declare
the same notation.  Outside `namespace C2lean`, write
`open scoped C2lean` to use it. -/
scoped syntax "⌊" term "⌋" : term

macro_rules
  | `(iprop(⌊$φ⌋)) => ``(iprop(<affine> ⌜$φ⌝))

-- Also outside `iprop(…)`: where Mathlib's floor notation `⌊x⌋` is in scope, `⌊φ⌋` parses both
-- ways and reaches the elaborator as a choice, which keeps the reading that type-checks.  Without
-- an expected type (a bare `#check ⌊x⌋`) the two readings are ambiguous; add a type ascription.
macro_rules
  | `(⌊$φ⌋) => ``(iprop(<affine> ⌜$φ⌝))

/-- Print `<affine> ⌜φ⌝` as `⌊φ⌋`. -/
@[scoped app_unexpander Iris.BI.BIBase.affinely]
meta def unexpandAffinePure : Lean.PrettyPrinter.Unexpander
  | `($_ iprop(⌜$φ⌝)) => `(iprop(⌊$φ⌋))
  | _ => throw ()

end C2lean
