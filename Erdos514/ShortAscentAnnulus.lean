module

public import Erdos514.ShortAscentOuterSpeed
import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Logarithmic annulus metric, with exact plane energy. The metric
vanishes outside the annulus (including its endpoints and the origin).
This avoids any undefined reciprocal at the origin in the energy
calculation. -/

@[expose] public section

open Set Metric Complex MeasureTheory
open scoped ENNReal Real

namespace Erdos514.ShortAscent

/-- The truncated inverse-radius metric. -/
noncomputable def annularMetric (a b : ℝ) : ℂ → ℝ≥0∞ :=
  {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b}.indicator
    (fun z => (ENNReal.ofReal ‖z‖)⁻¹)

theorem measurable_annularMetric (a b : ℝ) : Measurable (annularMetric a b) := by
  have hnorm : Measurable (fun z : ℂ => ‖z‖) := continuous_norm.measurable
  have hs : MeasurableSet {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} :=
    (measurableSet_lt measurable_const hnorm).inter (measurableSet_lt hnorm measurable_const)
  exact ((ENNReal.measurable_ofReal.comp hnorm).inv).indicator hs

/-- Logarithmic measure of a positive real interval. This is the
private elementary identity in Tau Ceti's Circle/LIntegral.lean,
restated here because its declaration is private. -/
theorem lintegral_inv_radius {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    ∫⁻ r in Ioo a b, (ENNReal.ofReal r)⁻¹ =
      ENNReal.ofReal (Real.log (b/a)) := by
  have hb : 0 < b := ha.trans hab
  have hcont : ContinuousOn (fun x : ℝ => x⁻¹) (Set.uIcc a b) := by
    refine ContinuousOn.inv₀ continuousOn_id fun x hx => ?_
    rw [Set.uIcc_of_le hab.le] at hx
    exact ne_of_gt (lt_of_lt_of_le ha hx.1)
  have hint : IntegrableOn (fun x : ℝ => x⁻¹) (Ioo a b) :=
    (hcont.intervalIntegrable).1.mono_set Set.Ioo_subset_Ioc_self
  have hnn : (0 : ℝ → ℝ) ≤ᵐ[volume.restrict (Ioo a b)] fun x : ℝ => x⁻¹ := by
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    exact le_of_lt (inv_pos.mpr (ha.trans hx.1))
  have hval : ∫ x in Ioo a b, x⁻¹ = Real.log (b / a) := by
    rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le]
    exact integral_inv_of_pos ha hb
  rw [← hval, MeasureTheory.ofReal_integral_eq_lintegral_ofReal hint hnn]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  rw [ENNReal.ofReal_inv_of_pos (ha.trans hx.1)]

/-- The exact energy is proportional to the logarithmic radius ratio,
rather than the squared outer radius. This is the quantitative gain
that makes the escaping-angle exceptional set arbitrarily small. -/
theorem annularMetric_sq_integral {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    (∫⁻ z : ℂ, annularMetric a b z ^ 2) =
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (b/a)) := by
  classical
  rw [← TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral
    ((measurable_annularMetric a b).pow_const 2) 0 0]
  have hradial (θ : ℝ) :
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        annularMetric a b (circleMap 0 r θ) ^ 2) =
        ENNReal.ofReal (Real.log (b/a)) := by
    calc
      (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        annularMetric a b (circleMap 0 r θ) ^ 2)
          = ∫⁻ r in Ioi (0 : ℝ), (Ioo a b).indicator
              (fun r => (ENNReal.ofReal r)⁻¹) r := by
        apply setLIntegral_congr_fun measurableSet_Ioi
        intro r hr
        have hr0 : 0 < r := hr
        have hn : ‖circleMap (0 : ℂ) r θ‖ = r := by
          rw [norm_circleMap_zero, abs_of_pos hr0]
        change ENNReal.ofReal r * annularMetric a b (circleMap 0 r θ) ^ 2 =
          (Ioo a b).indicator (fun r => (ENNReal.ofReal r)⁻¹) r
        by_cases h : r ∈ Ioo a b
        · have hmem : circleMap (0 : ℂ) r θ ∈ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
            change a < ‖circleMap 0 r θ‖ ∧ ‖circleMap 0 r θ‖ < b
            rw [hn]
            exact h
          rw [annularMetric, indicator_of_mem hmem, indicator_of_mem h, hn, pow_two,
            ← mul_assoc, ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hr0).ne'
              ENNReal.ofReal_ne_top, one_mul]
        · have hnot : circleMap (0 : ℂ) r θ ∉ {z : ℂ | a < ‖z‖ ∧ ‖z‖ < b} := by
            change ¬ (a < ‖circleMap 0 r θ‖ ∧ ‖circleMap 0 r θ‖ < b)
            rw [hn]
            exact h
          rw [annularMetric, indicator_of_notMem hnot, indicator_of_notMem h]
          simp
      _ = ∫⁻ r in Ioo a b, (ENNReal.ofReal r)⁻¹ := by
        rw [lintegral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
          inter_eq_left.mpr (show Ioo a b ⊆ Ioi (0 : ℝ) from fun r hr => ha.trans hr.1)]
      _ = ENNReal.ofReal (Real.log (b/a)) := lintegral_inv_radius ha hab
  simp only [zero_add]
  calc
    (∫⁻ θ in Ioc 0 (2 * π), ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * annularMetric a b (circleMap 0 r θ) ^ 2)
      = ∫⁻ θ in Ioc 0 (2 * π), ENNReal.ofReal (Real.log (b/a)) := by
        apply lintegral_congr
        intro θ
        exact hradial θ
    _ = ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (b/a)) := by
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]

/-- The logarithmic metric gives a quantitative angular squared-speed
budget for an arbitrary injective holomorphic disk map. -/
theorem cutoff_annular_speed_sq_integral_le {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1)) (hi : InjOn F (ball 0 1))
    {c a b : ℝ} (hc : 0 < c) (hc1 : c < 1) (ha : 0 < a) (hab : a < b) :
    ENNReal.ofReal c * (∫⁻ θ in Ioc 0 (2 * π),
      (∫⁻ r in Ioo c 1, ‖deriv F (circleMap 0 r θ)‖ₑ *
        annularMetric a b (F (circleMap 0 r θ))) ^ 2) ≤
      ENNReal.ofReal (2 * π) * ENNReal.ofReal (Real.log (b/a)) := by
  have h := cutoff_weighted_speed_sq_integral_le hd hi hc hc1
    (annularMetric a b) (measurable_annularMetric a b) 0
  rw [annularMetric_sq_integral ha hab] at h
  simpa only [zero_add] using h

end Erdos514.ShortAscent
