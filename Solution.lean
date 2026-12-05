module

public import Erdos514
public import DirectProof
public import Erdos514.PrescribedComparison

@[expose] public section

open Filter Polynomial

attribute [local instance] Polynomial.algebraPi

namespace Erdos514

theorem not_exists_fast_path {f : ℂ → ℂ} (hM : Tendsto (maxModulus f) atTop atTop)
    (hinf : IsOfInfiniteOrder f) (hfin : HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
      Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  FastPath.not_exists_fast_path hM hinf hfin

theorem parts_iii_of_hayman
    (hayman : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  FastPath.parts_iii_of_hayman hayman

/-- The unconditional negative answer to the power-comparison question. -/
theorem not_parts_iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop :=
  DirectConstruction.not_parts_iii

/-- A prescribed divergent comparison cannot work universally;
the witness also defeats every positive power. -/
theorem prescribed_comparison :
    ∀ Φ : ℝ → ℝ, Tendsto Φ atTop atTop →
      ∃ f : ℂ → ℂ,
        (Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
          Tendsto (maxModulus f) atTop atTop ∧
          ∀ ε : ℝ, 0 < ε →
            ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
              ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
                ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε < η) ∧
        ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
          ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧
            ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖) < η :=
  PrescribedComparison.prescribedComparison

end Erdos514
