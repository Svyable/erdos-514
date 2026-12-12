module

public import TauL15End
public import Erdos514.LengthBridges

@[expose] public section

open Filter Set Polynomial
open scoped ENNReal Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.TauL15

/-- Unconditional elapsed-time certificate on the already verified
Tau Ceti toolchain. This exposes the stronger source theorem instead
of only its full-disk measure projection. -/
theorem time_power_escape : PathLength.TimePowerEscapeExistence :=
  ArcTime.time_power_escape_of_short_ascent
    (ShortAscent.uniformShortAscent_of_sublevel sublevelSimplyConnected_root)

/-- The earlier weighted-length target is now unconditional. -/
theorem weighted_escape : PathLength.WeightedEscapeExistence :=
  LengthBridges.weighted_escape_of_time_power time_power_escape

/-- One curve works for every epsilon and delta, and bounds the time
of every visit to each sufficiently large disk. -/
theorem escape_all_visits :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ⊆ Icc 0 (δ * maxModulus f r ^ ε) := by
  intro f hf ht
  obtain ⟨γ,hc,hp,hg⟩ := time_power_escape f hf ht
  refine ⟨γ,hp,⟨hc,PathLength.spatial_escape_of_value_escape hf.continuous
    (PathLength.value_escape_of_time_power hg)⟩,
    PathLength.spatial_power_of_time_power hf.continuous hp hg,?_⟩
  intro ε hε δ hδ
  exact LengthBridges.all_visits_subpower hf hg hε hδ

#print axioms time_power_escape
#print axioms weighted_escape
#print axioms escape_all_visits

end Erdos514.TauL15
