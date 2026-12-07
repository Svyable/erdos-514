module

public import Erdos514.ShortAscentEnergy
public import TauCeti.Analysis.Complex.Conformal.RadialLimit
public import TauCeti.MeasureTheory.Function.MetricDerivative.Variation
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-! Radial chord-to-variation and boundary-limit bridges for the short
ascent argument. The estimate works before taking a boundary limit,
so it does not assume a continuous extension of the Riemann map. -/

public section

open Set Metric Complex MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos514.ShortAscent

/-- The integrated radial speed controls the actual total variation of
every compact initial portion of a conformal ray, not just its chord. -/
theorem radial_variation_le {F : ℂ → ℂ} {c : ℂ} {R a b θ : ℝ}
    (hd : DifferentiableOn ℂ F (ball c R))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < R) :
    eVariationOn (fun r : ℝ => F (circleMap c r θ)) (Icc a b) ≤
      ∫⁻ r in Ioc a b, ‖deriv F (circleMap c r θ)‖ₑ := by
  have hmem : ∀ r ∈ Icc a b, circleMap c r θ ∈ ball c R := fun r hr =>
    sphere_subset_ball (hr.2.trans_lt hb) (circleMap_mem_sphere c (ha.trans hr.1) θ)
  apply eVariationOn.le_lintegral_of_edist_le_lintegral
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · rw [uIoc_of_le hxy]
    exact TauCeti.edist_comp_circleMap_le_lintegral_Ioc isOpen_ball hd c θ hxy
      (fun r hr => hmem r ⟨hx.1.trans hr.1, hr.2.trans hy.2⟩)
  · rw [edist_comm, uIoc_comm, uIoc_of_le hyx]
    exact TauCeti.edist_comp_circleMap_le_lintegral_Ioc isOpen_ball hd c θ hyx
      (fun r hr => hmem r ⟨hy.1.trans hr.1, hr.2.trans hx.2⟩)

/-- A finite radial limit of a holomorphic disk bijection lies on the
frontier of its target. An interior limit would, under the continuous
inverse, converge to an interior preimage, whereas the radius
converges to the unit circle. -/
theorem radial_limit_mem_frontier {F : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hb : BijOn F (ball 0 1) U) {θ : ℝ} {L : ℂ}
    (hL : Tendsto (fun r : ℝ => F (circleMap 0 r θ)) (𝓝[<] 1) (𝓝 L)) :
    L ∈ frontier U := by
  have hmem : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), circleMap 0 r θ ∈ ball 0 1 := by
    filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
    exact sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1.le θ)
  have htarget : ∀ᶠ r : ℝ in 𝓝[<] (1 : ℝ), F (circleMap 0 r θ) ∈ U :=
    hmem.mono fun r hr => hb.mapsTo hr
  have hclosure : L ∈ closure U := mem_closure_of_tendsto hL htarget
  rw [frontier, ho.interior_eq]
  refine ⟨hclosure, ?_⟩
  intro hLU
  let G := Function.invFunOn F (ball 0 1)
  have hG := DifferentiableOn.invFunOn hd isOpen_ball hb.injOn
  rw [hb.image_eq] at hG
  have hGc : ContinuousAt G L :=
    (hG.differentiableAt (ho.mem_nhds hLU)).continuousAt
  have hcomp : Tendsto (fun r : ℝ => G (F (circleMap 0 r θ))) (𝓝[<] 1) (𝓝 (G L)) :=
    hGc.tendsto.comp hL
  have hrad : Tendsto (fun r : ℝ => circleMap 0 r θ) (𝓝[<] 1) (𝓝 (G L)) :=
    hcomp.congr' (hmem.mono fun r hr => hb.injOn.leftInvOn_invFunOn hr)
  have hcont : ContinuousAt (fun r : ℝ => circleMap 0 r θ) 1 :=
    (TauCeti.hasDerivAt_circleMap_radius 0 1 θ).continuousAt
  have hEq : G L = circleMap 0 1 θ :=
    tendsto_nhds_unique hrad (hcont.tendsto.mono_left nhdsWithin_le_nhds)
  obtain ⟨z, hz, hzL⟩ := hb.surjOn hLU
  have hGL : G L ∈ ball (0 : ℂ) 1 := by
    rw [← hzL]
    change Function.invFunOn F (ball 0 1) (F z) ∈ ball 0 1
    rw [hb.injOn.leftInvOn_invFunOn hz]
    exact hz
  rw [hEq] at hGL
  have hsphere : circleMap (0 : ℂ) 1 θ ∈ sphere 0 1 :=
    circleMap_mem_sphere 0 zero_le_one θ
  exact (not_lt_of_ge (le_of_eq (mem_sphere.mp hsphere).symm)) (mem_ball.mp hGL)

end Erdos514.ShortAscent
