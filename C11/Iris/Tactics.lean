module

public import C11.Iris.Tactics.Core
public import C11.Iris.Tactics.Step
public import C11.Iris.Tactics.Eval
public import C11.Iris.Tactics.Memory
public import C11.Iris.Tactics.Layout
public import C11.Iris.Tactics.Unseq
public import C11.Iris.Tactics.Control
public import C11.Iris.Tactics.Call
public import C11.Iris.Tactics.Trace
public import C11.Iris.Pretty

@[expose] public section

/-!
# Modular Iris Tactic Layer for ISO C11 Verification

Re-exports all tactic submodules:
- `C11.Iris.Tactics.Core`    — normalization, `WP`/`WPΔ` parsing, `c11ProgExt` lookup, resource views
- `C11.Iris.Tactics.Step`    — `c11_val`, `c11_step`, `c11_pures`, `c11_cfg`, `c11_bind`, `c11_arith`, `c11_branch`
- `C11.Iris.Tactics.Memory`  — `c11_load`, `c11_store`, `c11_malloc`, `c11_free`
- `C11.Iris.Tactics.Unseq`   — `c11_unseq`
- `C11.Iris.Tactics.Control` — `c11_enter_fn`, `c11_bind_params`, `c11_alloc_locals`, `c11_init`, `c11_loop`, `c11_forward`
- `C11.Iris.Tactics.Call`    — `c11_call`
- `C11.Iris.Tactics.Trace`   — `c11_fault_trace`
-/
