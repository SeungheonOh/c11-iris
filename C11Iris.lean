module

public import C11.Types
public import C11.Layout
public import C11.IntArith
public import C11.Memory
public import C11.Machine
public import C11.Iris.State
public import C11.Iris.Adequacy
public import C11.Iris.Rules
public import C11.Iris.Resources
public import C11.Iris.Notation
public import C11.Iris.Pretty
public import C11.Iris.Variables
public import C11.Iris.Layout
public import C11.Iris.ReadOnly
public import C11.Iris.Calls
public import C11.Iris.Control
public import C11.Iris.Trace
public import C11.Iris.Tactics
public import C11.Frontend.RawAST
public import C11.Frontend.Lower
public import C11.Frontend.Macros

@[expose] public section

/-!
# `c11-iris`: ISO C11 Operational Semantics and `iris-lean` Program Logic

Aggregate root module exporting the pure core semantics, program-logic,
human-friendly resource/layout/variable layer, modular tactics, and checked
frontend subsystems, along with axiom audits for headline soundness theorems.

Non-core modules live outside `C11/`:
- `Tests/` — unit/regression tests and lowering fixtures
- `Examples/` — verified C examples and UB refutations
- `CLI.lean` — `c11-check` bounded model-checking CLI
- `Learn/` — interactive exercises and worked solutions
-/

#print axioms C11.IrisLogic.c11_adequacy_C11S
#print axioms C11.IrisLogic.c11_strong_adequacy_state_C11S
#print axioms C11.IrisLogic.malloced_and_slice_satisfiable
#print axioms C11.IrisLogic.wp_load_strict
#print axioms C11.IrisLogic.wp_store_compat
#print axioms C11.IrisLogic.wp_store_establish
#print axioms C11.IrisLogic.wp_store_establish_prefix
#print axioms C11.IrisLogic.wp_store_unseq_val
#print axioms C11.IrisLogic.wp_ro_store_join
#print axioms C11.IrisLogic.wp_malloc_nondet
#print axioms C11.IrisLogic.wp_malloc_obj
#print axioms C11.IrisLogic.wp_free
#print axioms C11.IrisLogic.wp_free_raw
#print axioms C11.IrisLogic.wp_free_obj
#print axioms C11.IrisLogic.wp_memcpy
#print axioms C11.IrisLogic.wp_memcpy_establish
#print axioms C11.IrisLogic.wp_bindParams_cons
#print axioms C11.IrisLogic.wp_resume_initDecl
#print axioms C11.IrisLogic.Slice_split_merge
#print axioms C11.IrisLogic.pointsTo_split_merge
#print axioms C11.IrisLogic.PointsTo_split_merge
#print axioms C11.IrisLogic.slice_to_wpt
#print axioms C11.IrisLogic.pt_to_fullBlock
#print axioms C11.IrisLogic.wp_cfg_invariants
#print axioms C11.IrisLogic.wp_cfg_invariants_ks
#print axioms C11.IrisLogic.wp_header_ks
#print axioms C11.IrisLogic.wpΔ_erase
#print axioms C11.IrisLogic.wp_unseq
#print axioms C11.Frontend.lower_ok_wf
#print axioms C11.Frontend.initState_ok_of_programWF
