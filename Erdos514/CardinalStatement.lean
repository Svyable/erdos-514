module

public import Erdos514.Defs
public import Mathlib.RingTheory.Algebraic.Pi
public import Mathlib.RingTheory.Algebraic.Defs
public import Mathlib.SetTheory.Cardinal.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Standalone statement definitions for independent replay. No proof
modules, solution imports, or theorem assumptions are needed here. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.CardinalPublication

/-- The minimum size of a family of integer sequences eventually
dominating all integer sequences. -/
noncomputable def minimumDominatingCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ H : c.out → ℕ → ℕ,
    ∀ g : ℕ → ℕ, ∃ i : c.out, ∀ᶠ n in atTop, g n ≤ H i n}

/-- The minimum size of a fixed family of divergent comparisons from
which a comparison and an escaping path may be selected after f. -/
noncomputable def minimumUniversalComparisonCardinal : Cardinal.{0} :=
  sInf {c : Cardinal.{0} | ∃ F : c.out → ℝ → ℝ,
    (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ i : c.out, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
        Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop}

end Erdos514.CardinalPublication
