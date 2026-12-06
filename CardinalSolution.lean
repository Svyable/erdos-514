module

public import Erdos514.CardinalStatement
public import Erdos514.SectorSpikes

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.CardinalPublication

/-- The unconditional discrete radial envelope, in expanded form. -/
theorem radial_envelope :
    ∀ g : ℕ → ℕ, ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      Transcendental ℂ[X] f ∧ Tendsto (maxModulus f) atTop atTop ∧
      HasFiniteOrderOnAsymptoticPaths f ∧
      ∀ᶠ n : ℕ in atTop, (g n : ℝ) ≤ maxModulus f (n : ℝ) :=
  SectorSpikes.haymanEnvelope

/-- The least universal comparison cardinal equals the dominating number. -/
theorem exact_cardinal_threshold :
    minimumUniversalComparisonCardinal = minimumDominatingCardinal :=
  SectorSpikes.exact_threshold_unconditional

end Erdos514.CardinalPublication
