module

public import Erdos514.ShortAscentOmittedPoint
public import TauCeti.Analysis.Complex.Conformal.LengthArea
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import Mathlib.Analysis.Complex.Liouville

/-! Uniform central control without the Koebe quarter theorem.
Wolff's lemma selects a short truncated image circle on a fixed annulus.
A crossing argument forces its entire image inside the cutoff ball. -/

public section

open Set Metric Complex MeasureTheory Bornology
open scoped ENNReal Real

namespace Erdos514.ShortAscent

/-- First threshold hit on a compact interval, with no monotonicity
assumption on the continuous scalar function. -/
theorem exists_first_hit_le {q : ℝ → ℝ} (hq : Continuous q)
    {a b M : ℝ} (hab : a ≤ b) (ha : q a ≤ M) (hb : M ≤ q b) :
    ∃ c ∈ Icc a b, q c = M ∧ ∀ x ∈ Icc a c, q x ≤ M := by
  let T : Set ℝ := Icc a b ∩ q ⁻¹' {M}
  have hT : IsCompact T :=
    isCompact_Icc.inter_right (isClosed_singleton.preimage hq)
  obtain ⟨x, hx, he⟩ := intermediate_value_Icc hab hq.continuousOn ⟨ha, hb⟩
  have hne : T.Nonempty := ⟨x, hx, he⟩
  obtain ⟨c, hc⟩ := hT.exists_isLeast hne
  have hcI : c ∈ Icc a b := hc.1.1
  have hce : q c = M := hc.1.2
  refine ⟨c, hcI, hce, ?_⟩
  intro y hy
  by_contra! hyM
  obtain ⟨z, hz, hzM⟩ :=
    intermediate_value_Icc hy.1 hq.continuousOn ⟨ha, hyM.le⟩
  have hzT : z ∈ T := ⟨⟨hz.1, hz.2.trans (hy.2.trans hcI.2)⟩, hzM⟩
  have hcz := hc.2 hzT
  have hyc : y = c := le_antisymm hy.2 (hcz.trans hz.2)
  exact (not_lt_of_ge (show q y ≤ M by rw [hyc, hce])) hyM

/-- If a truncated image circle is shorter than one and has a point
within the unit target ball, then it cannot reach the radius two.
This is the step for which a bound on the whole image circle would
be circular reasoning. -/
theorem norm_le_two_of_short_truncated_circle {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1)) (_hzero : F 0 = 0)
    {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    (hnear : ∃ z ∈ sphere (0 : ℂ) r, ‖F z‖ ≤ 1)
    (hshort : TauCeti.circleImageLength F
        (ball (0 : ℂ) 1 ∩ F ⁻¹' closedBall 0 2) 0 r < 1) :
    ∀ z ∈ sphere (0 : ℂ) r, ‖F z‖ ≤ 2 := by
  obtain ⟨u, hu, huF⟩ := hnear
  intro z hz
  by_contra! hfar
  have hpolar (v : ℂ) (hv : v ∈ sphere (0 : ℂ) r) :
      circleMap 0 r (arg v) = v := by
    have hn : ‖v‖ = r := by simpa [dist_zero_right] using mem_sphere.mp hv
    simpa [hn] using TauCeti.circleMap_norm_arg 0 v
  let a := arg u
  obtain ⟨b, hab, hbmap⟩ : ∃ b : ℝ, a ≤ b ∧ circleMap 0 r b = z := by
    by_cases h : a ≤ arg z
    · exact ⟨arg z, h, hpolar z hz⟩
    · refine ⟨arg z + 2 * π, (arg_lt_arg_add_two_pi u z).le, ?_⟩
      rw [periodic_circleMap 0 r (arg z), hpolar z hz]
  have hamap : circleMap 0 r a = u := hpolar u hu
  have hmem (θ : ℝ) : circleMap 0 r θ ∈ ball (0 : ℂ) 1 :=
    sphere_subset_ball hr1 (circleMap_mem_sphere 0 hr.le θ)
  let q : ℝ → ℝ := fun θ => ‖F (circleMap 0 r θ)‖
  have hq : Continuous q := by
    apply Continuous.norm
    exact hd.continuousOn.comp_continuous (continuous_circleMap 0 r) hmem
  have hqa : q a ≤ 1 := by simpa [q, hamap] using huF
  have hqb : 2 ≤ q b := by simpa [q, hbmap] using hfar.le
  obtain ⟨c, hc, hqc, hqle⟩ :=
    exists_first_hit_le hq hab (hqa.trans (by norm_num)) hqb
  have hcut : ∀ θ ∈ Icc a c,
      circleMap 0 r θ ∈ ball (0 : ℂ) 1 ∩ F ⁻¹' closedBall 0 2 := by
    intro θ hθ
    exact ⟨hmem θ, mem_closedBall.mpr (by simpa [dist_zero_right, q] using hqle θ hθ)⟩
  have hchord := TauCeti.ofReal_dist_le_circleImageLength isOpen_ball hd 0 hr hc.1 hcut
    (fun θ _ => hmem θ)
  have hdist : 1 ≤ dist (F (circleMap 0 r a)) (F (circleMap 0 r c)) := by
    have htri := norm_sub_norm_le (F (circleMap 0 r c)) (F (circleMap 0 r a))
    rw [dist_eq_norm, norm_sub_rev]
    change ‖F (circleMap 0 r c)‖ = 2 at hqc
    change ‖F (circleMap 0 r a)‖ ≤ 1 at hqa
    linarith
  have hone : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (dist (F (circleMap 0 r a)) (F (circleMap 0 r c))) := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hdist
  exact (not_lt_of_ge (hone.trans hchord)) hshort

/-- Uniform radius independent of the disk injection and the omitted
point, in normalized coordinates. The radius is selected from the
finite area of the fixed target disk, not from a derivative bound
depending on the map. -/
theorem exists_uniform_central_disk :
    ∃ δ : ℝ, 0 < δ ∧ δ < 1/2 ∧
      ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (ball 0 1) →
        InjOn F (ball 0 1) → F 0 = 0 →
        ∀ w : ℂ, ‖w‖ = 1 → w ∉ F '' ball 0 1 →
        ∀ z ∈ closedBall (0 : ℂ) δ, ‖F z‖ ≤ 2 := by
  let A : ℝ≥0∞ := ENNReal.ofReal (2 * π) * volume (closedBall (0 : ℂ) 2)
  have hA : A ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne
  let K : ℝ := A.toReal + 1
  have hK : 0 < K := by dsimp [K]; positivity
  let δ : ℝ := (1/2) / Real.exp K
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδhalf : δ < 1/2 := div_lt_self (by norm_num) (Real.one_lt_exp_iff.mpr hK)
  have hlog : Real.log ((1/2) / δ) = K := by
    have he : (1/2 : ℝ) / δ = Real.exp K := by
      dsimp [δ]
      field_simp [Real.exp_ne_zero]
    rw [he, Real.log_exp]
  have hbudget : A < ENNReal.ofReal (Real.log ((1/2) / δ)) := by
    rw [hlog]
    calc
      A = ENNReal.ofReal A.toReal := (ENNReal.ofReal_toReal hA).symm
      _ < ENNReal.ofReal K := (ENNReal.ofReal_lt_ofReal_iff hK).2 (by dsimp [K]; linarith)
  refine ⟨δ, hδ, hδhalf, ?_⟩
  intro F hd hi hzero w hw hwom
  classical
  let D : Set ℂ := ball 0 1
  let S : Set ℂ := D ∩ F ⁻¹' closedBall 0 2
  have hF : Measurable (D.piecewise F (fun _ => 0)) :=
    hd.continuousOn.measurable_piecewise continuousOn_const measurableSet_ball
  have hS_eq : S = D ∩ (D.piecewise F (fun _ => 0)) ⁻¹' closedBall 0 2 := by
    ext z
    constructor <;> rintro ⟨hz, h⟩ <;> refine ⟨hz, ?_⟩
    · simpa only [mem_preimage, piecewise_eq_of_mem _ _ _ hz] using h
    · simpa only [mem_preimage, piecewise_eq_of_mem _ _ _ hz] using h
  have hS : MeasurableSet S := by
    rw [hS_eq]
    exact measurableSet_ball.inter (hF measurableSet_closedBall)
  have himage : F '' S ⊆ closedBall (0 : ℂ) 2 := by
    rintro z ⟨x, hx, rfl⟩
    exact hx.2
  have hc : ENNReal.ofReal (2 * π) * volume (F '' S) <
      (1 : ℝ≥0∞) * ENNReal.ofReal (Real.log ((1/2) / δ)) := by
    rw [one_mul]
    apply lt_of_le_of_lt _ hbudget
    dsimp [A]
    gcongr <;> exact measure_mono himage
  obtain ⟨r, hr, hshortSq⟩ := TauCeti.exists_circleImageLength_sq_lt_of_volume_image
    (s := S) (fun z hz => hd.differentiableAt (isOpen_ball.mem_nhds (show z ∈ D from hz.1)))
    hS.nullMeasurableSet (hi.mono inter_subset_left) 0 hδ hδhalf hc
  have hr0 : 0 < r := hδ.trans hr.1
  have hr1 : r < 1 := hr.2.trans (by norm_num)
  have hshort : TauCeti.circleImageLength F S 0 r < 1 := by
    by_contra! h
    have hsq : (1 : ℝ≥0∞) ^ 2 ≤ (TauCeti.circleImageLength F S 0 r) ^ 2 := by gcongr
    norm_num at hsq
    exact (not_lt_of_ge hsq) hshortSq
  obtain ⟨u, hu, huF⟩ := exists_circle_image_near_omitted hd hi hwom hr0 hr1
  have hnear : ‖F u‖ ≤ 1 := by simpa [hzero, dist_zero_right, dist_zero_left, hw] using huF
  have hcircle := norm_le_two_of_short_truncated_circle hd hzero hr0 hr1 ⟨u, hu, hnear⟩ hshort
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := ball (0 : ℂ) r) isBounded_ball (hd.diffContOnCl_ball (closedBall_subset_ball hr1))
  · intro x hx
    exact hcircle x (frontier_ball_subset_sphere hx)
  · exact subset_closure (mem_ball.mpr ((mem_closedBall.mp hz).trans_lt hr.1))

/-- Cauchy's derivative estimate converts the universal central disk
into a uniform initial radial speed budget, independent of the map.
The same fixed cutoff works for all angular directions. -/
theorem exists_uniform_initial_speed :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧
      ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (ball 0 1) →
        InjOn F (ball 0 1) → F 0 = 0 →
        ∀ w : ℂ, ‖w‖ = 1 → w ∉ F '' ball 0 1 →
        (∀ z ∈ closedBall (0 : ℂ) a, ‖F z‖ ≤ 2) ∧
        ∀ θ : ℝ, (∫⁻ r in Icc (0 : ℝ) a, ‖deriv F (circleMap 0 r θ)‖ₑ) ≤ 2 := by
  obtain ⟨δ, hδ, hδhalf, hcentral⟩ := exists_uniform_central_disk
  let a := δ / 2
  have ha : 0 < a := half_pos hδ
  have haδ : a < δ := half_lt_self hδ
  have ha1 : a < 1 := by linarith
  refine ⟨a, ha, ha1, ?_⟩
  intro F hd hi hzero w hw hwom
  have hbound := hcentral F hd hi hzero w hw hwom
  have hderiv (z : ℂ) (hz : z ∈ closedBall (0 : ℂ) a) :
      ‖deriv F z‖ ≤ 2/a := by
    have hinc : closedBall z a ⊆ closedBall (0 : ℂ) δ := by
      intro x hx
      apply mem_closedBall.mpr
      have h := dist_triangle x z (0 : ℂ)
      have hz' := mem_closedBall.mp hz
      have hx' := mem_closedBall.mp hx
      dsimp [a] at *
      linarith
    have hinc' : closedBall z a ⊆ ball (0 : ℂ) 1 :=
      hinc.trans (closedBall_subset_ball (by linarith))
    exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le ha
      (hd.diffContOnCl_ball hinc') (fun x hx => hbound x (hinc (sphere_subset_closedBall hx)))
  refine ⟨fun z hz => hbound z (closedBall_subset_closedBall haδ.le hz), ?_⟩
  intro θ
  calc
    (∫⁻ r in Icc (0 : ℝ) a, ‖deriv F (circleMap 0 r θ)‖ₑ)
        ≤ ∫⁻ r in Icc (0 : ℝ) a, ENNReal.ofReal (2/a) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro r hr
      have hm : circleMap (0 : ℂ) r θ ∈ closedBall 0 a :=
        (closedBall_subset_closedBall hr.2) (sphere_subset_closedBall (circleMap_mem_sphere 0 hr.1 θ))
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hderiv _ hm)
    _ = 2 := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
      rw [div_mul_cancel₀ _ ha.ne']
      norm_num

end Erdos514.ShortAscent
