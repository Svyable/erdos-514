module

public import Mathlib
public import Erdos514.Defs

/-! Fully specified, proof-free upstream cardinal definitions. Shared by
challenge and solution to preserve identical elaboration of the statement
under Lean 4.37 recursive comparison. -/

@[expose] public section

open Filter Polynomial Set
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514

/-- The dominating number: the least cardinality of an eventually dominating family of
sequences of natural numbers. -/
noncomputable def minimumDominatingCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ H : c.out → ℕ → ℕ,
    ∀ g : ℕ → ℕ, ∃ i : c.out, ∀ᶠ n in atTop, g n ≤ H i n}

/-- The least cardinality of a fixed family of divergent comparisons such that for every
transcendental entire function one member admits a path with divergent quotient. -/
noncomputable def minimumUniversalComparisonCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : c.out → ℝ → ℝ,
    (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ i : c.out, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop}

end Erdos514
