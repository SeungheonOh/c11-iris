module

public meta import Lean

@[expose] public section

/-!
# Simp Attributes for the C11 Iris Tactic Layer

Registered in a standalone module so `C11/Iris/Tactics.lean` can tag lemmas
with `@[c11_simp]` and `@[c11_trace_simp]` and invoke them in the same file
(mirroring `Iris.HeapLang.Tactic` -> `Iris.HeapLang.ProofMode`).
-/

/-- Simp set for C11 layout, continuation, quoting, and pure side-condition normalization. -/
register_simp_attr c11_simp

/-- Simp set for kernel-checked C11 concrete operational trace steps. -/
register_simp_attr c11_trace_simp
