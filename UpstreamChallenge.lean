module

public import Mathlib
public import Erdos514.UpstreamStatement

/-! Exact proposed Formal Conjectures statements. The challenge imports only Mathlib and proof-free statement definitions; the definitions and statements are recursively compared. -/

@[expose] public section

open Filter Polynomial Set
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514

/-- Boas's superpolynomial path theorem. -/
theorem erdos_514.parts.i :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ, IsPathToInfinity γ ∧
        ∀ n : ℕ, Tendsto (fun t ↦ ‖f (γ t) / γ t ^ n‖) atTop atTop := by
  sorry

/-- Hayman's finite-order asymptotic-path property with infinite global order. -/
theorem erdos_514.variants.hayman :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f := by
  sorry

/-- Negative answer to the power version of part (iii). -/
theorem erdos_514.parts.iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  sorry

/-- Negative answer when a divergent comparison is fixed for all entire functions. -/
theorem erdos_514.variants.fixed_comparison :
    ¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ γ, IsPathToInfinity γ ∧
          Tendsto (fun t ↦ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  sorry

/-- The least universal menu cardinal is the dominating number; an extension of part (iii). -/
theorem erdos_514.variants.cardinal_threshold :
    minimumUniversalComparisonCardinal = minimumDominatingCardinal := by
  sorry

end Erdos514
