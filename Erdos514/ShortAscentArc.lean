module

public import Erdos514.ShortAscentRadial
public import Erdos514.LocalToGlobalAscent
import TauCeti.MeasureTheory.Integral.DominatedIncrement
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap

/-! A chosen good ray of finite integrated speed produces the actual
FiniteAscent structure consumed by the verified global assembly.
No global continuity of the disk map, boundary accessibility or
rectifiability hypothesis is assumed. -/

public section

open Set Metric Complex MeasureTheory Filter
open scoped ENNReal Topology

namespace Erdos514.ShortAscent

/-- Extension of an integrable-speed radial curve to its endpoint,
preserving the total variation bound. -/
theorem exists_radial_arc {F : ℂ → ℂ} {U : Set ℂ}
    (ho : IsOpen U) (hd : DifferentiableOn ℂ F (ball 0 1))
    (hb : BijOn F (ball 0 1) U) (θ : ℝ)
    (hfin : (∫⁻ r in Ico (0 : ℝ) 1, ‖deriv F (circleMap 0 r θ)‖ₑ) ≠ ⊤) :
    ∃ p : ℝ → ℂ, ContinuousOn p (Icc 0 1) ∧
      (∀ r ∈ Ico (0 : ℝ) 1, p r = F (circleMap 0 r θ)) ∧
      p 1 ∈ frontier U ∧
      eVariationOn p (Icc 0 1) ≤ ∫⁻ r in Ico (0 : ℝ) 1, ‖deriv F (circleMap 0 r θ)‖ₑ := by
  let q : ℝ → ℂ := fun r => F (circleMap 0 r θ)
  let m : ℝ → ℝ≥0∞ := fun r => ‖deriv F (circleMap 0 r θ)‖ₑ
  have hmem (r : ℝ) (hr : r ∈ Ico (0 : ℝ) 1) : circleMap 0 r θ ∈ ball 0 1 :=
    sphere_subset_ball hr.2 (circleMap_mem_sphere 0 hr.1 θ)
  have hchord : ∀ x ∈ Ico (0 : ℝ) 1, ∀ y ∈ Ico (0 : ℝ) 1, x ≤ y →
      edist (q x) (q y) ≤ ∫⁻ r in Ioc x y, m r := by
    intro x hx y hy hxy
    exact TauCeti.edist_comp_circleMap_le_lintegral_Ioc isOpen_ball hd 0 θ hxy
      (fun r hr => hmem r ⟨hx.1.trans hr.1, hr.2.trans_lt hy.2⟩)
  have huc : UniformContinuousOn q (Ico (0 : ℝ) 1) :=
    ordConnected_Ico.uniformContinuousOn_of_edist_le_setLIntegral hchord hfin
  have hnear : Ico (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
    mem_of_superset (Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)) Ioo_subset_Ico_self
  have hcau : Cauchy (map q (𝓝[<] (1 : ℝ))) :=
    (cauchy_nhds.mono nhdsWithin_le_nhds).map_of_le huc (le_principal_iff.2 hnear)
  obtain ⟨L, hL⟩ := cauchy_map_iff_exists_tendsto.1 hcau
  let p : ℝ → ℂ := fun r => if r < 1 then q r else L
  have heq : EqOn p q (Ico (0 : ℝ) 1) := fun r hr => if_pos hr.2
  have hp1 : p 1 = L := by simp [p]
  have hpLim : Tendsto p (𝓝[<] (1 : ℝ)) (𝓝 (p 1)) := by
    rw [hp1]
    apply hL.congr'
    filter_upwards [hnear] with r hr
    exact (heq hr).symm
  have hpAt1 : ContinuousWithinAt p (Iic (1 : ℝ)) 1 :=
    continuousWithinAt_Iio_iff_Iic.1 hpLim
  have hpcont : ContinuousOn p (Icc (0 : ℝ) 1) := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hr1 | hr1
    · have hF : ContinuousAt F (circleMap 0 r θ) :=
        (hd.differentiableAt (isOpen_ball.mem_nhds (hmem r ⟨hr.1, hr1⟩))).continuousAt
      have hray : ContinuousAt (fun x : ℝ => circleMap 0 x θ) r :=
        (TauCeti.hasDerivAt_circleMap_radius 0 r θ).continuousAt
      have hq : ContinuousAt q r := hF.comp hray
      have hp : ContinuousAt p r := by
        apply hq.congr_of_eventuallyEq
        filter_upwards [Iio_mem_nhds hr1] with y hy
        exact if_pos hy
      exact hp.continuousWithinAt
    · subst r
      exact hpAt1.mono Icc_subset_Iic_self
  have hqvar : eVariationOn q (Ico (0 : ℝ) 1) ≤ ∫⁻ r in Ico (0 : ℝ) 1, m r := by
    by_contra! hh
    obtain ⟨a, ha, b, hb', hab, hlt⟩ := eVariationOn.exists_lt_eVariationOn_inter_Icc hh
    have hbound := (eVariationOn.mono q
      (show Ico (0 : ℝ) 1 ∩ Icc a b ⊆ Icc a b from inter_subset_right)).trans
      (radial_variation_le hd ha.1 hab.le hb'.2)
    have hsub : Ioc a b ⊆ Ico (0 : ℝ) 1 :=
      fun r hr => ⟨ha.1.trans hr.1.le, hr.2.trans_lt hb'.2⟩
    exact (not_lt_of_ge (hbound.trans (lintegral_mono_set hsub))) hlt
  have hN : (𝓝[Ici (0 : ℝ) ∩ Iio 1] (1 : ℝ)).NeBot := by
    rw [nhdsWithin_inter_of_mem
      (mem_nhdsWithin_of_mem_nhds (Ici_mem_nhds (show (0 : ℝ) < 1 by norm_num)))]
    infer_instance
  have hV := eVariationOn.eVariationOn_inter_Iio_eq_inter_Iic_of_continuousWithinAt
    hN (hpAt1.mono (show Ici (0 : ℝ) ∩ Iic 1 ⊆ Iic 1 from inter_subset_right))
  have hco : Ici (0 : ℝ) ∩ Iio 1 = Ico 0 1 := by ext x; rfl
  have hcc : Ici (0 : ℝ) ∩ Iic 1 = Icc 0 1 := by ext x; rfl
  rw [hco, hcc] at hV
  have hvar : eVariationOn p (Icc (0 : ℝ) 1) ≤ ∫⁻ r in Ico (0 : ℝ) 1, m r := by
    rw [← hV, eVariationOn.congr heq]
    exact hqvar
  have hfront : L ∈ frontier U := radial_limit_mem_frontier ho hd hb hL
  exact ⟨p, hpcont, fun r hr => heq hr, (by rw [hp1]; exact hfront), hvar⟩

/-- The single remaining analytic selection step can now supply a
ray with the modulus floor and a finite speed budget. This theorem
turns it directly into the global assembly's FiniteAscent witness. -/
theorem finite_ascent_of_good_radial_speed {f F : ℂ → ℂ} {a : ℂ} {s t : ℝ}
    (hf : Differentiable ℂ f) (hs : 0 < s) (hst : s < t)
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hb : BijOn F (ball 0 1) (connectedComponentIn {z : ℂ | ‖f z‖ < Real.exp t} a))
    (hbase : F 0 = a) (θ : ℝ)
    (hgood : ∀ r ∈ Ico (0 : ℝ) 1, Real.exp (s/2) ≤ ‖f (F (circleMap 0 r θ))‖)
    (hfin : (∫⁻ r in Ico (0 : ℝ) 1, ‖deriv F (circleMap 0 r θ)‖ₑ) ≠ ⊤) :
    ∃ p : Erdos514.ArcTime.FiniteAscent f a s t,
      Erdos514.ArcTime.variationClock p.path 1 ≤
        (∫⁻ r in Ico (0 : ℝ) 1, ‖deriv F (circleMap 0 r θ)‖ₑ).toReal := by
  have ho : IsOpen {z : ℂ | ‖f z‖ < Real.exp t} :=
    isOpen_lt hf.continuous.norm continuous_const
  obtain ⟨p, hc, heq, hfront, hvar⟩ := exists_radial_arc ho.connectedComponentIn hd hb θ hfin
  have hBV : BoundedVariationOn p (Icc (0 : ℝ) 1) := ne_top_of_le_ne_top hfin hvar
  have hend : ‖f (p 1)‖ = Real.exp t :=
    norm_eq_of_mem_frontier_sublevel_component hf.continuous hfront
  have hstart : p 0 = a := by
    rw [heq 0 (by norm_num : (0 : ℝ) ∈ Ico 0 1)]
    simpa using hbase
  have hlower : ∀ r ∈ Icc (0 : ℝ) 1, Real.exp (s/2) ≤ ‖f (p r)‖ := by
    intro r hr
    rcases lt_or_eq_of_le hr.2 with hlt | he
    · rw [heq r ⟨hr.1, hlt⟩]
      exact hgood r ⟨hr.1, hlt⟩
    · rw [he, hend]
      exact Real.exp_le_exp.mpr (by linarith)
  refine ⟨⟨p, hc, hBV, hstart, hend, hlower⟩, ?_⟩
  exact ENNReal.toReal_mono hfin hvar

end Erdos514.ShortAscent
