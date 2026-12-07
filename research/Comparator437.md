# Comparator 4.37 migration

Lean 4.37's Lake.Check.Compare.compareAt treats definition_names as synthesis holes; their challenge bodies must be sorryAx. The old configurations instead listed fully specified definitions, leading to the exact error "Challenge definition is not sorried: 'Erdos514.IsPathToInfinity'".

Source: https://github.com/leanprover/lean4/blob/v4.37.0-rc1/src/lake/Lake/Check/Compare.lean

Keep the definitions fully specified. Do NOT turn them into synthesis holes. The new comparison loop recursively compares complete ConstantInfo for all non-target dependencies reachable from theorem statements. Each formerly listed definition is reachable from a configured theorem statement (including the five named CardinalPublication propositions and their cardinal/analytic dependencies). Leave theorem targets, axiom allowlist, challenge source, and independent kernels unchanged. This restores the intended stronger body comparison, subject to successful replay on the exact commit. No verification result is asserted here.

Follow-up at a1e0483: cardinal replay succeeded, but the other two replays failed at `IsPathToInfinity` and `minimumUniversalComparisonCardinal` respectively. Move the duplicated fully specified bodies to shared proof-free modules (as already used by the successful cardinal replay), retaining the actual bodies, all theorem names and all kernel/axiom gates. This changes elaboration provenance, not the mathematical specifications. Exact-head replay is still required.
