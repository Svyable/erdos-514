import Erdos514.ShortAscentAssembly
import Erdos514.ShortAscentTopology

/-! Integration target for the exact repository length variant of Erdős 514(ii),
using the pinned Tau Ceti proof of the planar sublevel criterion. -/

open Filter Polynomial
open scoped ENNReal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.ShortAscent

theorem sublevelSimplyConnected : SublevelSimplyConnected := by
  intro f hf B a ha
  exact isSimplyConnected_sublevel_component hf ha

theorem uniformShortAscent : ArcTime.UniformShortAscent :=
  uniformShortAscent_of_sublevel sublevelSimplyConnected

/-- Exact length-variant conclusion, with no L14b or L15 premise. -/
theorem erdos514_ii :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          PathLength.lengthInDisc γ r ≤
            ENNReal.ofReal (δ * maxModulus f r ^ ε) :=
  erdos514_ii_of_sublevel sublevelSimplyConnected

end Erdos514.ShortAscent
