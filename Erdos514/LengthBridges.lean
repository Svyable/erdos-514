module

public import Erdos514.PathLength
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! Bridges from the arc-time proof to weighted escape and the proposed
length-envelope classification. All visits are counted. No first-hit
selection, inverse maximum-modulus function, or new analytic hypothesis
is needed for these implications. -/

@[expose] public section

open Filter Set MeasureTheory Polynomial
open scoped Topology ENNReal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.LengthBridges

open PathLength

/-- Every initial arclength interval shorter than the radius minus
the initial norm lies in the disk. In particular the radial lower
bound does not need escape, continuity, or a first hitting time. -/
theorem radial_length_lower {γ : ℝ → ℂ} (hp : IsArcLengthParam γ) (r : ℝ) :
    ENNReal.ofReal (r - ‖γ 0‖) ≤ lengthInDisc γ r := by
  have hs : Ico (0 : ℝ) (r - ‖γ 0‖) ⊆ {t | 0 ≤ t ∧ ‖γ t‖ < r} := by
    intro t ht
    have hd := dist_le_duration hp (a := 0) (b := t) le_rfl ht.1
    have hnorm : ‖γ t‖ ≤ ‖γ 0‖ + t := by
      calc
        ‖γ t‖ = ‖(γ t - γ 0) + γ 0‖ := by rw [sub_add_cancel]
        _ ≤ ‖γ t - γ 0‖ + ‖γ 0‖ := norm_add_le _ _
        _ ≤ ‖γ 0‖ + t := by
          rw [← dist_eq_norm, dist_comm]
          linarith
    exact ⟨ht.1, by linarith [ht.2]⟩
  calc
    _ = volume (Ico (0:ℝ) (r - ‖γ 0‖)) := by rw [Real.volume_Ico, sub_zero]
    _ ≤ _ := measure_mono hs

/-- The entire set of visit times lies below an arbitrarily small
multiple of each positive power of the maximum modulus. This is
stronger than the corresponding measure bound: it controls the
last visit as well as the total time spent in the disk. -/
theorem all_visits_subpower {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hg : TimePowerGrowth f γ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ r : ℝ in atTop, {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ⊆
      Icc 0 (δ * maxModulus f r ^ ε) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (1 / (ε / 2))
  have hhalf : 0 < ε / 2 := by positivity
  have hnε : 1 ≤ (n : ℝ) * (ε / 2) := (div_le_iff₀ hhalf).1 hn
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg n)
  have hM := maxModulus_tendsto_of_escape hf (value_escape_of_time_power hg)
  have hMp : Tendsto (fun r : ℝ => maxModulus f r ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hhalf).comp hM
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    hM.eventually_ge_atTop 1,
    hMp.eventually_ge_atTop (max T 1),
    hMp.eventually_ge_atTop (1 / δ)] with r hr hMr hlarge hsmall
  have hfac : 1 ≤ δ * maxModulus f r ^ (ε / 2) := by
    have hh := (div_le_iff₀ hδ).1 hsmall
    simpa only [mul_comm] using hh
  have hscale : maxModulus f r ^ (ε / 2) ≤ δ * maxModulus f r ^ ε := by
    calc
      _ = 1 * maxModulus f r ^ (ε / 2) := (one_mul _).symm
      _ ≤ (δ * maxModulus f r ^ (ε / 2)) * maxModulus f r ^ (ε / 2) :=
        mul_le_mul_of_nonneg_right hfac (Real.rpow_nonneg (by linarith) _)
      _ = _ := by
        rw [mul_assoc, ← Real.rpow_add (by linarith : 0 < maxModulus f r)]
        rw [show ε / 2 + ε / 2 = ε by ring]
  intro t ht
  refine ⟨ht.1, ?_⟩
  apply le_trans _ hscale
  by_cases htT : t < max T 1
  · exact htT.le.trans hlarge
  have ht1 : 1 ≤ t := (le_max_right T 1).trans (le_of_not_gt htT)
  have htT' : T ≤ t := (le_max_left T 1).trans (le_of_not_gt htT)
  have htn : t ^ n ≤ maxModulus f r :=
    (hT t htT').trans (norm_le_maxModulus_disk hf hr ht.2.le)
  calc
    t = t ^ (1 : ℝ) := (Real.rpow_one t).symm
    _ ≤ t ^ ((n : ℝ) * (ε/2)) := Real.rpow_le_rpow_of_exponent_le ht1 hnε
    _ = (t ^ n) ^ (ε/2) := by
      rw [Real.rpow_mul (zero_le_one.trans ht1), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow (by positivity) htn hhalf.le

/-- Arc-time power growth implies every positive weighted-length
integral is finite, on precisely the same curve. The compact prefix
costs at most its duration and the tail is bounded by t^(-2). -/
theorem weightedLength_of_time_power {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hg : TimePowerGrowth f γ) {ε : ℝ} (hε : 0 < ε) :
    weightedLength (fun t => f (γ t)) ε < ⊤ := by
  obtain ⟨n, hn⟩ := exists_nat_ge (2 / ε)
  have hnε : 2 ≤ (n : ℝ) * ε := (div_le_iff₀ hε).1 hn
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hg n)
  let R : ℝ := max T 1
  have hR : 1 ≤ R := le_max_right _ _
  let W : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (1 / (max 1 ‖f (γ t)‖) ^ ε)
  have hW (t : ℝ) : W t ≤ 1 := by
    have hden : 1 ≤ (max 1 ‖f (γ t)‖) ^ ε := Real.one_le_rpow (le_max_left _ _) hε.le
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal ((div_le_iff₀ (zero_lt_one.trans_le hden)).2 (by simpa using hden))
  have htail (t : ℝ) (ht : t ∈ Ioi R) :
      W t ≤ ENNReal.ofReal (t ^ (-2 : ℝ)) := by
    have ht1 : 1 ≤ t := hR.trans ht.le
    have htp : 0 < t := zero_lt_one.trans_le ht1
    have htn := hT t ((le_max_left T 1).trans ht.le)
    have hpow : t ^ (2 : ℝ) ≤ (max 1 ‖f (γ t)‖) ^ ε := by
      calc
        _ ≤ t ^ ((n : ℝ) * ε) := Real.rpow_le_rpow_of_exponent_le ht1 hnε
        _ = (t ^ n) ^ ε := by rw [Real.rpow_mul htp.le, Real.rpow_natCast]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (htn.trans (le_max_right _ _)) hε.le
    change ENNReal.ofReal (1 / (max 1 ‖f (γ t)‖) ^ ε) ≤ _
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_neg htp.le, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one
      (Real.rpow_pos_of_pos htp _) hpow
  have hI : IntegrableOn (fun t : ℝ => t ^ (-2 : ℝ)) (Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) (zero_lt_one.trans_le hR)
  have htailint : (∫⁻ t in Ioi R, W t) < ⊤ := by
    calc
      _ ≤ ∫⁻ t in Ioi R, ENNReal.ofReal (t ^ (-2 : ℝ)) :=
        lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall htail))
      _ = ENNReal.ofReal (∫ t in Ioi R, t ^ (-2 : ℝ)) := by
        symm
        apply ofReal_integral_eq_lintegral_ofReal hI
        exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
          Real.rpow_nonneg (zero_le_one.trans (hR.trans ht.le)) _)
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hprefix : (∫⁻ t in Icc 0 R, W t) < ⊤ := by
    calc
      _ ≤ ∫⁻ t in Icc 0 R, (1 : ℝ≥0∞) := lintegral_mono hW
      _ = ENNReal.ofReal R := by rw [setLIntegral_one, Real.volume_Icc, sub_zero]
      _ < ⊤ := ENNReal.ofReal_lt_top
  have hsub : Ici (0 : ℝ) ⊆ Icc 0 R ∪ Ioi R := by
    intro t ht
    by_cases h : t ≤ R
    · exact Or.inl ⟨ht,h⟩
    · exact Or.inr (lt_of_not_ge h)
  change (∫⁻ t in Ici (0 : ℝ), W t) < ⊤
  exact lt_of_le_of_lt ((lintegral_mono_set hsub).trans
    (lintegral_union_le W (Icc 0 R) (Ioi R)))
    (ENNReal.add_lt_top.mpr ⟨hprefix,htailint⟩)

/-- The older weighted escape target is now a direct consequence of
the stronger elapsed-time certificate, rather than a separate
existence theorem to formalize. -/
theorem weighted_escape_of_time_power (h : TimePowerEscapeExistence) :
    WeightedEscapeExistence := by
  intro f hf ht
  obtain ⟨γ,hc,hp,hg⟩ := h f hf ht
  exact ⟨γ,hc,hp,⟨hc,spatial_escape_of_value_escape hf.continuous
    (value_escape_of_time_power hg)⟩,spatial_power_of_time_power hf.continuous hp hg,
    fun ε hε => weightedLength_of_time_power hg hε⟩

/-- The positive-power side of the fixed length-envelope classification.
The envelope need not be monotone or continuous. A single path has
little-o length relative to any H that eventually dominates a positive
power. No inverse of the maximum modulus is used. -/
theorem envelope_of_power_lower (h : TimePowerEscapeExistence)
    {H : ℝ → ℝ} {α c : ℝ} (hα : 0 < α) (hc : 0 < c)
    (hH : ∀ᶠ x : ℝ in atTop, c*x^α ≤ H x) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        lengthInDisc γ r ≤ ENNReal.ofReal (δ * H (maxModulus f r)) := by
  intro f hf ht
  obtain ⟨γ,hp,he,hg,hl⟩ := length_variant_of_time_power h f hf ht
  have hv : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero,div_one] using hg 0
  have hm := maxModulus_tendsto_of_escape hf hv
  refine ⟨γ,hp,he,hg,?_⟩
  intro δ hδ
  filter_upwards [hl α hα (δ*c) (mul_pos hδ hc),hm.eventually hH] with r hr hHr
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hHr hδ.le

end Erdos514.LengthBridges
