module

public import C11.Iris.Resources

@[expose] public section

/-!
# Scoped Notation for Human-Friendly C11 + Iris Proofs

Open with `open scoped C11.IrisLogic.Notation`.

- `x ↦[τ] v`     — full, stable writable object at place `x` (`Writable x τ (.specified v)`)
- `x ↦ᵢ n`       — full, stable writable C `int`
- `x ↦ₚ[τ] p`    — full, stable writable pointer to `τ`
- `x ↦? τ`       — full, stable writable unspecified object of type `τ`
- `x ↦ᵣ[τ, q] v` — fractional typed ownership usable for reading (`PointsTo`)
-/

namespace C11.IrisLogic.Notation

open Iris Iris.BI
open C11 (CType tInt qNone PtrVal ObjVal LoadedVal)
open C11.IrisLogic (Place PointsTo Writable)

scoped notation:50 x:50 " ↦[" τ "] " v:51 =>
  Writable x τ (LoadedVal.specified v)

scoped notation:50 x:50 " ↦ᵢ " n:51 =>
  Writable x (CType.int tInt) (LoadedVal.specified (ObjVal.int tInt n))

scoped notation:50 x:50 " ↦ₚ[" τ "] " p:51 =>
  Writable x (CType.ptr qNone τ) (LoadedVal.specified (ObjVal.ptr p))

scoped notation:50 x:50 " ↦? " τ:51 =>
  Writable x τ (LoadedVal.unspecified τ)

scoped notation:50 x:50 " ↦ᵣ[" τ "," q "] " v:51 =>
  PointsTo (Place.am x) (Place.eff x) (Place.ptr x) τ q (LoadedVal.specified v)

end C11.IrisLogic.Notation
