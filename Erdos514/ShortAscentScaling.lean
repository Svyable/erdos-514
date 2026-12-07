module

public import Erdos514.ShortAscentArc

/-! Affine normalization and its exact radial speed scaling. This is
the geometric interface between normalized ray selection and the
finite ascent consumed by the global assembly. -/

public section

open Set Metric Complex MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- Normalize at an omitted point, retaining the radius exactly.
The outside point need not be a nearest boundary point. -/
theorem exists_normalized_disk_map {F : ℂ → ℂ} {a z : ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) (ha : F 0 = a)
    (hz : z ∉ F '' ball 0 1) :
    ∃ H : ℂ → ℂ, ∃ w : ℂ,
      0 < dist z a ∧ DifferentiableOn ℂ H (ball 0 1) ∧
      InjOn H (ball 0 1) ∧ H 0 = 0 ∧ ‖w‖ = 1 ∧
      w ∉ H '' ball 0 1 ∧
      F = fun u => (dist z a : ℂ) * H u + a := by
  have hza : z ≠ a := by
    intro he
    apply hz
    exact ⟨0, by simp, ha.trans he.symm⟩
  have hp : 0 < dist z a := dist_pos.mpr hza
  let d : ℂ := (dist z a : ℂ)
  have hd0 : d ≠ 0 := by
    dsimp [d]
    exact_mod_cast hp.ne'
  let H : ℂ → ℂ := fun u => d⁻¹ * (F u - a)
  let w : ℂ := d⁻¹ * (z-a)
  have hscale (u : ℂ) : d * H u + a = F u := by
    dsimp [H]
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, sub_add_cancel]
  have hn : ‖d‖ = dist z a := by
    simp [d, Complex.norm_real, Real.norm_of_nonneg dist_nonneg]
  have hw : ‖w‖ = 1 := by
    dsimp [w]
    rw [norm_mul, norm_inv, hn, ← dist_eq_norm, inv_mul_cancel₀ hp.ne']
  refine ⟨H, w, hp, (hd.sub_const a).const_mul d⁻¹, ?_, ?_, hw, ?_, ?_⟩
  · intro u hu v hv he
    apply hi hu hv
    rw [← hscale u, ← hscale v, he]
  · simp [H, ha]
  · rintro ⟨u, hu, he⟩
    apply hz
    refine ⟨u, hu, ?_⟩
    rw [← hscale u, he]
    dsimp [w]
    rw [← mul_assoc, mul_inv_cancel₀ hd0, one_mul, sub_add_cancel]
  · funext u
    exact (hscale u).symm

/-- Exact scaling of the extended radial speed integral. There is
no preliminary integrability or endpoint regularity assumption. -/
theorem radial_speed_affine {H : ℂ → ℂ}
    (hd : DifferentiableOn ℂ H (ball 0 1)) (a : ℂ)
    {d : ℝ} (hd0 : 0 ≤ d) (θ : ℝ) :
    (∫⁻ r in Ico (0 : ℝ) 1,
      ‖deriv (fun u => (d : ℂ) * H u + a) (circleMap 0 r θ)‖ₑ) =
      ENNReal.ofReal d *
        ∫⁻ r in Ico (0 : ℝ) 1, ‖deriv H (circleMap 0 r θ)‖ₑ := by
  calc
    _ = ∫⁻ r in Ico (0 : ℝ) 1,
        ENNReal.ofReal d * ‖deriv H (circleMap 0 r θ)‖ₑ := by
      apply setLIntegral_congr_fun measurableSet_Ico
      intro r hr
      have hm : circleMap 0 r θ ∈ ball (0 : ℂ) 1 :=
        sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1 θ)
      have hder := (((hd.differentiableAt (isOpen_ball.mem_nhds hm)).hasDerivAt.const_mul
        (d : ℂ)).add_const a).deriv
      rw [hder, ← ofReal_norm, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd0,
        ENNReal.ofReal_mul hd0, ofReal_norm]
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- A good normalized ray with finite speed at most K delivers
the exact original arc with variation at most K times the distance
to the chosen outside witness. The modulus condition is imposed on
the original disk map, not on its normalized range. -/
theorem finite_ascent_of_normalized_speed {f F H : ℂ → ℂ} {a z : ℂ}
    {s t K : ℝ} (hf : Differentiable ℂ f) (hs : 0 < s) (hst : s < t)
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hb : BijOn F (ball 0 1)
      (connectedComponentIn {u : ℂ | ‖f u‖ < Real.exp t} a))
    (hbase : F 0 = a)
    (hH : DifferentiableOn ℂ H (ball 0 1))
    (hscale : F = fun u => (dist z a : ℂ) * H u + a)
    (θ : ℝ)
    (hgood : ∀ r ∈ Ico (0 : ℝ) 1, Real.exp (s/2) ≤ ‖f (F (circleMap 0 r θ))‖)
    (hK : 0 ≤ K)
    (hbudget : (∫⁻ r in Ico (0 : ℝ) 1, ‖deriv H (circleMap 0 r θ)‖ₑ)
      ≤ ENNReal.ofReal K) :
    ∃ p : Erdos514.ArcTime.FiniteAscent f a s t,
      Erdos514.ArcTime.variationClock p.path 1 ≤ K * (‖a‖ + ‖z‖) := by
  have hspeed : (∫⁻ r in Ico (0 : ℝ) 1, ‖deriv F (circleMap 0 r θ)‖ₑ)
      ≤ ENNReal.ofReal (dist z a * K) := by
    rw [hscale, radial_speed_affine hH a dist_nonneg θ, ENNReal.ofReal_mul dist_nonneg]
    gcongr
  have hfin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hspeed
  obtain ⟨p, hp⟩ := finite_ascent_of_good_radial_speed hf hs hst hd hb hbase θ hgood hfin
  refine ⟨p, hp.trans ?_⟩
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hspeed
  rw [ENNReal.toReal_ofReal (mul_nonneg dist_nonneg hK)] at hreal
  calc
    _ ≤ dist z a * K := hreal
    _ = K * dist z a := mul_comm _ _
    _ ≤ K * (‖a‖ + ‖z‖) := by
      apply mul_le_mul_of_nonneg_left _ hK
      rw [dist_eq_norm, add_comm]
      exact norm_sub_le _ _

end Erdos514.ShortAscent
