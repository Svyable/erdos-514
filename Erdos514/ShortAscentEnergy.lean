module

public import Erdos514.ShortAscentTopology
public import Erdos514.ShortAscentArea
public import TauCeti.Analysis.Complex.Conformal.Area
public import TauCeti.MeasureTheory.Integral.Circle.LIntegral
import TauCeti.Topology.ConnectedComponents

/-! The polar, weighted conformal energy budget for the truncated annular
method. No boundedness of the entire conformal image is imposed: only the
target weight needs to have finite integral for a finite budget. -/

public section

open Set Metric Complex MeasureTheory
open scoped ENNReal Real

namespace Erdos514.ShortAscent

/-- Tonelli in polar coordinates followed by the injective holomorphic
change of variables. The same inequality handles the inverse-square
annular metric and the disk indicator used for ordinary length.
The radial Jacobian is explicit, and the center/angle window are arbitrary. -/
theorem radial_weighted_energy_le {F : ℂ → ℂ} {c : ℂ} {R a t : ℝ}
    (ha : 0 ≤ a) (hd : DifferentiableOn ℂ F (ball c R))
    (hi : InjOn F (ball c R)) (w : ℂ → ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioo a R,
      ENNReal.ofReal r *
        (‖deriv F (circleMap c r θ)‖ₑ ^ 2 * w (F (circleMap c r θ)))) ≤
      ∫⁻ z, w z := by
  classical
  let D : Set ℂ := ball c R
  let q : ℂ → ℝ≥0∞ := fun z => ‖deriv F z‖ₑ ^ 2 * w (F z)
  -- F need not be measurable outside its open domain, so use its
  -- measurable zero extension there rather than assuming global measurability.
  have hF : Measurable (D.piecewise F (fun _ => 0)) :=
    hd.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  let p : ℂ → ℝ≥0∞ := fun z =>
    ‖deriv F z‖ₑ ^ 2 * w (D.piecewise F (fun _ => 0) z)
  have hp : Measurable (D.indicator p) :=
    (((measurable_deriv F).eNorm.pow_const 2).mul (hw.comp hF)).indicator measurableSet_ball
  have hpeq : ∀ z ∈ D, D.indicator p z = q z := by
    intro z hz
    simp [p, q, indicator_of_mem hz, piecewise_eq_of_mem _ _ _ hz]
  calc
    (∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioo a R,
      ENNReal.ofReal r * q (circleMap c r θ))
        ≤ ∫⁻ θ in Ioc t (t + 2 * π), ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal r * D.indicator p (circleMap c r θ) := by
            apply lintegral_mono
            intro θ
            calc
              (∫⁻ r in Ioo a R, ENNReal.ofReal r * q (circleMap c r θ))
                  = ∫⁻ r in Ioo a R,
                    ENNReal.ofReal r * D.indicator p (circleMap c r θ) := by
                      apply setLIntegral_congr_fun measurableSet_Ioo
                      intro r hr
                      have hr0 : 0 ≤ r := ha.trans hr.1.le
                      change ENNReal.ofReal r * q (circleMap c r θ) =
                        ENNReal.ofReal r * D.indicator p (circleMap c r θ)
                      rw [hpeq _ (sphere_subset_ball hr.2 (circleMap_mem_sphere c hr0 θ))]
              _ ≤ ∫⁻ r in Ioi (0 : ℝ),
                  ENNReal.ofReal r * D.indicator p (circleMap c r θ) :=
                    lintegral_mono_set fun r hr => ha.trans_lt hr.1
    _ = ∫⁻ z, D.indicator p z :=
      TauCeti.lintegral_Ioc_lintegral_Ioi_circleMap_eq_lintegral hp c t
    _ = ∫⁻ z in D, p z := lintegral_indicator measurableSet_ball p
    _ = ∫⁻ z in D, q z := by
      apply setLIntegral_congr_fun measurableSet_ball
      intro z hz
      have hzD : z ∈ D := hz
      change ‖deriv F z‖ₑ ^ 2 * w (D.piecewise F (fun _ => 0) z) =
        ‖deriv F z‖ₑ ^ 2 * w (F z)
      rw [piecewise_eq_of_mem _ _ _ hzD]
    _ = ∫⁻ z in F '' D, w z := by
      symm
      exact TauCeti.lintegral_image_eq_lintegral_enorm_deriv_sq_mul
        (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds hz))
        measurableSet_ball hi w
    _ ≤ ∫⁻ z in (univ : Set ℂ), w z := lintegral_mono_set (subset_univ _)
    _ = ∫⁻ z, w z := by rw [Measure.restrict_univ]

/-- The exact finite boundary value of an entire-function sublevel
component. No smoothness or accessibility assumption on the boundary
is required. -/
theorem norm_eq_of_mem_frontier_sublevel_component {f : ℂ → ℂ}
    (hf : Continuous f) {r : ℝ} {a z : ℂ}
    (hz : z ∈ frontier (connectedComponentIn {w : ℂ | ‖f w‖ < r} a)) :
    ‖f z‖ = r := by
  let S : Set ℂ := {w : ℂ | ‖f w‖ < r}
  have ho : IsOpen S := isOpen_lt hf.norm continuous_const
  have hsub : connectedComponentIn S a ⊆ {w : ℂ | ‖f w‖ ≤ r} :=
    fun w hw => (show ‖f w‖ < r from connectedComponentIn_subset S a hw).le
  have hle : ‖f z‖ ≤ r :=
    closure_minimal hsub (isClosed_le hf.norm continuous_const) (frontier_subset_closure hz)
  have hge : r ≤ ‖f z‖ := by
    apply le_of_not_gt
    intro h
    exact (TauCeti.frontier_connectedComponentIn_subset_compl ho a hz) h
  exact le_antisymm hle hge

end Erdos514.ShortAscent
