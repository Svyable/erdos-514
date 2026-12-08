import Mathlib

/-! Independently transcribed definitions and exact 514(ii) length target.
No import from the solution's proof chain. -/
open Filter Set MeasureTheory Polynomial
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi
namespace Erdos514.LengthPublication

def Escape (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop

def UnitSpeed (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a)

noncomputable def CircleMaximum (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

noncomputable def TotalDiskLength (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

def LengthStatement : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, UnitSpeed γ ∧ Escape γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        TotalDiskLength γ r ≤ ENNReal.ofReal (δ * CircleMaximum f r ^ ε)

end Erdos514.LengthPublication
