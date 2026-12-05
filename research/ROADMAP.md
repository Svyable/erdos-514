# Formalization roadmap

The manuscript contains classical proofs, not a certified unconditional Lean result. The direct series is separate from the prior solution. No new theorem is admitted. Do not change the Comparator target until an actual proof exists.

| Stage | Proof obligation |
| --- | --- |
| 1 | Coefficient positivity, monotonicity and recurrence inequality; parity of signs |
| 2 | Geometric summable majorant on bounded disks; locally uniform convergence; entire limit |
| 3 | Positivity on the real axis, compact-circle maximum and divergence of maximum modulus |
| 4 | Finite prefix, current term and geometric tail bounds; opposite semicircle estimate |
| 5 | Intermediate value argument: every tail either meets the imaginary axis or lies in a fixed open half-plane; arbitrarily large radii of each parity |
| 6 | Algebraic transcendence for Polynomial.algebraPi: rule out every nonzero polynomial relation via leading coefficient and real exponential growth |
| 7 | Prove DirectConstructionGoal, then assemble the unconditional negative theorem |
| 8 | Generalize the coefficient recurrence to least integers satisfying the prescribed comparison thresholds; prove PrescribedComparisonGoal |

Acceptance: pinned Mathlib; no custom axioms, unsafe proof shortcuts, or admitted lemmas in proof modules; build and axiom inspection; independent Comparator replay of the exact unconditional theorem against a matching challenge; document all dependencies and proof scope. Challenge is a specification only and intentionally admits its statements. The existing Comparator configuration certifies neither the direct series nor the new existence claim.

Use the existing reduction as a regression test. A proof of the explicit witness's property, not merely the existence of an abstract function with that property, is the principal target. The broader comparison result must preserve its quantifier order. Do not claim Hayman's exact existential theorem follows from the direct construction.
