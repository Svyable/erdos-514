module

public import Erdos514.ShortAscentEnergy
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow

/-! Quantitative outer-half-ray length-area estimate. We use the coarser
constant 1 instead of log 2: the radius is at least 1/2 and the
parameter interval has length 1/2. This avoids reciprocal-weight
integrability entirely. The nonnegative target weight is arbitrary,
so one theorem covers the annular crossing metric and the disk cutoff. -/

public section

open Set Metric Complex MeasureTheory
open scoped ENNReal Real

namespace Erdos514.ShortAscent

/-- On the outer half of the unit radius, the squared integral of any
nonnegative speed is bounded by its squared energy with radial
Jacobian. Lower integrals allow infinite values without a preliminary
integrability assumption. -/
theorem outer_speed_sq_le_energy (v : ℝ → ℝ≥0∞) :
    (∫⁻ r in Ioo (1/2 : ℝ) 1, v r) ^ 2 ≤
      ∫⁻ r in Ioo (1/2 : ℝ) 1, ENNReal.ofReal r * v r ^ 2 := by
  have hvol : (volume.restrict (Ioo (1/2 : ℝ) 1)) univ =
      ENNReal.ofReal (1/2 : ℝ) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
    norm_num
  have hpow : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast x 2]
    norm_num
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  have h := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioo (1/2 : ℝ) 1)) (u := v) (r := 2) one_le_two
  rw [hvol, hexp, ENNReal.rpow_one] at h
  calc
    (∫⁻ r in Ioo (1/2 : ℝ) 1, v r) ^ 2 ≤
        ENNReal.ofReal (1/2 : ℝ) * ∫⁻ r in Ioo (1/2 : ℝ) 1, v r ^ 2 := by
          simpa only [hpow] using h
    _ = ∫⁻ r in Ioo (1/2 : ℝ) 1, ENNReal.ofReal (1/2 : ℝ) * v r ^ 2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ r in Ioo (1/2 : ℝ) 1, ENNReal.ofReal r * v r ^ 2 := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      gcongr <;> exact hr.1.le

/-- Weighted radial speeds satisfy a global squared-length budget,
even for unbounded conformal images. The right side involves only
the square of the target metric, not the area of the entire domain. -/
theorem outer_weighted_speed_sq_integral_le {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) (v : ℂ → ℝ≥0∞) (hv : Measurable v) (t : ℝ) :
    (∫⁻ θ in Ioc t (t + 2 * π),
      (∫⁻ r in Ioo (1/2 : ℝ) 1,
        ‖deriv F (circleMap 0 r θ)‖ₑ * v (F (circleMap 0 r θ))) ^ 2) ≤
      ∫⁻ z, v z ^ 2 := by
  calc
    (∫⁻ θ in Ioc t (t + 2 * π),
      (∫⁻ r in Ioo (1/2 : ℝ) 1,
        ‖deriv F (circleMap 0 r θ)‖ₑ * v (F (circleMap 0 r θ))) ^ 2)
      ≤ ∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioo (1/2 : ℝ) 1,
        ENNReal.ofReal r *
          (‖deriv F (circleMap 0 r θ)‖ₑ ^ 2 * v (F (circleMap 0 r θ)) ^ 2) := by
            apply lintegral_mono
            intro θ
            simpa only [mul_pow] using outer_speed_sq_le_energy
              (fun r => ‖deriv F (circleMap 0 r θ)‖ₑ * v (F (circleMap 0 r θ)))
    _ ≤ ∫⁻ z, v z ^ 2 :=
      radial_weighted_energy_le (a := 1/2) (t := t) (by norm_num) hd hi
        (fun z => v z ^ 2) (hv.pow_const 2)

/-- For the metric equal to one inside a closed disk and zero outside,
the squared-length budget is at most the disk area. No assumption
that the conformal image itself is bounded is needed. -/
theorem outer_disk_speed_sq_integral_le {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) (R t : ℝ) :
    (∫⁻ θ in Ioc t (t + 2 * π),
      (∫⁻ r in Ioo (1/2 : ℝ) 1,
        ‖deriv F (circleMap 0 r θ)‖ₑ *
          (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ≥0∞))
            (F (circleMap 0 r θ))) ^ 2) ≤
      volume (closedBall (0 : ℂ) R) := by
  let v : ℂ → ℝ≥0∞ := (closedBall (0 : ℂ) R).indicator (fun _ => 1)
  have hv : Measurable v := measurable_const.indicator measurableSet_closedBall
  have h := outer_weighted_speed_sq_integral_le hd hi v hv t
  have hs : (fun z => v z ^ 2) = v := by
    funext z
    by_cases hz : z ∈ closedBall (0 : ℂ) R <;> simp [v, hz]
  rw [hs] at h
  have hint : (∫⁻ z, v z) = volume (closedBall (0 : ℂ) R) := by
    rw [show v = (closedBall (0 : ℂ) R).indicator (fun _ => (1 : ℝ≥0∞)) from rfl,
      lintegral_indicator measurableSet_closedBall, setLIntegral_const, one_mul]
  rw [hint] at h
  exact h

/-- A coarser bound valid for every positive cutoff below 1.
Keeping the cutoff on the left avoids division and works even for
infinite speeds. This is the version needed by the omitted-point
alternative to Koebe quarter, whose central disk may be tiny. -/
theorem cutoff_speed_sq_le_energy {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (v : ℝ → ℝ≥0∞) :
    ENNReal.ofReal a * (∫⁻ r in Ioo a 1, v r) ^ 2 ≤
      ∫⁻ r in Ioo a 1, ENNReal.ofReal r * v r ^ 2 := by
  have hvol : (volume.restrict (Ioo a 1)) univ = ENNReal.ofReal (1-a) := by
    rw [Measure.restrict_apply_univ, Real.volume_Ioo]
  have hpow : ∀ x : ℝ≥0∞, x ^ (2 : ℝ) = x ^ 2 := fun x => by
    rw [← ENNReal.rpow_natCast x 2]
    norm_num
  have hexp : (2 : ℝ) - 1 = 1 := by norm_num
  have h := TauCeti.rpow_lintegral_le_measure_univ_rpow_mul
    (μ := volume.restrict (Ioo a 1)) (u := v) (r := 2) one_le_two
  rw [hvol, hexp, ENNReal.rpow_one] at h
  have hsq : (∫⁻ r in Ioo a 1, v r) ^ 2 ≤
      ENNReal.ofReal (1-a) * ∫⁻ r in Ioo a 1, v r ^ 2 := by
    simpa only [hpow] using h
  have hvolLe : ENNReal.ofReal (1-a) ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc
    ENNReal.ofReal a * (∫⁻ r in Ioo a 1, v r) ^ 2 ≤
        ENNReal.ofReal a * (ENNReal.ofReal (1-a) * ∫⁻ r in Ioo a 1, v r ^ 2) :=
      by gcongr
    _ ≤ ENNReal.ofReal a * ∫⁻ r in Ioo a 1, v r ^ 2 := by
      have hinner : ENNReal.ofReal (1-a) * (∫⁻ r in Ioo a 1, v r ^ 2) ≤
          ∫⁻ r in Ioo a 1, v r ^ 2 := by
        calc
          ENNReal.ofReal (1-a) * (∫⁻ r in Ioo a 1, v r ^ 2) ≤
              1 * (∫⁻ r in Ioo a 1, v r ^ 2) := by gcongr
          _ = _ := one_mul _
      gcongr
    _ = ∫⁻ r in Ioo a 1, ENNReal.ofReal a * v r ^ 2 := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ ∫⁻ r in Ioo a 1, ENNReal.ofReal r * v r ^ 2 := by
      apply setLIntegral_mono' measurableSet_Ioo
      intro r hr
      gcongr <;> exact hr.1.le

/-- The weighted angular budget with an arbitrary fixed inner cutoff. -/
theorem cutoff_weighted_speed_sq_integral_le {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) {a : ℝ} (ha : 0 < a) (ha1 : a < 1)
    (v : ℂ → ℝ≥0∞) (hv : Measurable v) (t : ℝ) :
    ENNReal.ofReal a * (∫⁻ θ in Ioc t (t + 2 * π),
      (∫⁻ r in Ioo a 1,
        ‖deriv F (circleMap 0 r θ)‖ₑ * v (F (circleMap 0 r θ))) ^ 2) ≤
      ∫⁻ z, v z ^ 2 := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    (∫⁻ θ in Ioc t (t + 2 * π), ENNReal.ofReal a *
      (∫⁻ r in Ioo a 1, ‖deriv F (circleMap 0 r θ)‖ₑ *
        v (F (circleMap 0 r θ))) ^ 2)
      ≤ ∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioo a 1,
        ENNReal.ofReal r *
          (‖deriv F (circleMap 0 r θ)‖ₑ ^ 2 * v (F (circleMap 0 r θ)) ^ 2) := by
            apply lintegral_mono
            intro θ
            simpa only [mul_pow] using cutoff_speed_sq_le_energy ha ha1
              (fun r => ‖deriv F (circleMap 0 r θ)‖ₑ * v (F (circleMap 0 r θ)))
    _ ≤ ∫⁻ z, v z ^ 2 :=
      radial_weighted_energy_le (a := a) (t := t) ha.le hd hi
        (fun z => v z ^ 2) (hv.pow_const 2)

end Erdos514.ShortAscent
