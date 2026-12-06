module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.RingTheory.Algebraic.Pi

/-!
# Comparator challenge (statements only)

Definitions copied from Formal Conjectures PR #8514 (Apache-2.0).
These are intentionally unproved challenge declarations, not the solution.
See Solution.lean and Erdos514/FastPath.lean for the actual proofs.
-/

@[expose] public section

open Filter Polynomial

attribute [local instance] Polynomial.algebraPi

namespace Erdos514

def IsPathToInfinity (γ : ℝ → ℂ) : Prop :=
  Continuous γ ∧ Tendsto (fun t ↦ ‖γ t‖) atTop atTop

noncomputable def maxModulus (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖

def IsOfInfiniteOrder (f : ℂ → ℂ) : Prop :=
  ∀ C : ℝ, ∃ᶠ r in atTop, Real.exp (r ^ C) < maxModulus f r

def HasFiniteOrderOnAsymptoticPaths (f : ℂ → ℂ) : Prop :=
  ∀ γ, IsPathToInfinity γ → Tendsto (fun t ↦ ‖f (γ t)‖) atTop atTop →
    ∃ C : ℝ, ∀ᶠ t in atTop, ‖f (γ t)‖ ≤ Real.exp (‖γ t‖ ^ C)

theorem not_exists_fast_path {f : ℂ → ℂ} (hM : Tendsto (maxModulus f) atTop atTop)
    (hinf : IsOfInfiniteOrder f) (hfin : HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
      Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  sorry

theorem parts_iii_of_hayman
    (hayman : ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ IsOfInfiniteOrder f ∧
      HasFiniteOrderOnAsymptoticPaths f) :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  sorry

/-- The unconditional negative answer to the power-comparison question. -/
theorem not_parts_iii :
    ¬ ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ ε > (0 : ℝ), ∃ γ, IsPathToInfinity γ ∧
        Tendsto (fun t ↦ ‖f (γ t)‖ / maxModulus f ‖γ t‖ ^ ε) atTop atTop := by
  sorry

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
            ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖) < η := by
  sorry

/-- No divergent comparison fixed independently of the entire function
can force a fast path for every transcendental entire function. -/
theorem not_exists_universal_comparison :
    ¬ ∃ Φ : ℝ → ℝ, Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
        ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
          Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  sorry

/-- The adaptive reading, with a nondecreasing divergent comparison
chosen after the entire function. The same path has superpolynomial growth. -/
theorem adaptive_comparison :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t ↦ ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∃ Φ : ℝ → ℝ, Monotone Φ ∧ (∀ u : ℝ, 1 ≤ Φ u) ∧ Tendsto Φ atTop atTop ∧
          Tendsto (fun t ↦ ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  sorry

end Erdos514
