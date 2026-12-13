import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Topology.Order.IntermediateValue
import research.PeakPathObstruction

namespace Peak514
open Set

/-- A continuous separator with different radii on the two half-planes. -/
noncomputable def annulusSignal (a b : ℝ) (z : ℂ) : ℝ :=
  max (max (min z.re (‖z‖ - a)) (min (-z.re) (‖z‖ - b)))
    (‖z‖ - max a b)

lemma annulusSignal_continuous (a b : ℝ) : Continuous (annulusSignal a b) := by
  unfold annulusSignal
  exact ((Complex.continuous_re.min (continuous_norm.sub continuous_const)).max
    (Complex.continuous_re.neg.min (continuous_norm.sub continuous_const))).max
    (continuous_norm.sub continuous_const)

lemma annulusSignal_neg {a b : ℝ} {z : ℂ} (ha : ‖z‖ < a) (hb : ‖z‖ < b) :
    annulusSignal a b z < 0 := by
  unfold annulusSignal
  exact max_lt (max_lt ((min_le_right _ _).trans_lt (sub_neg.mpr ha))
    ((min_le_right _ _).trans_lt (sub_neg.mpr hb)))
    (sub_neg.mpr (ha.trans_le (le_max_left _ _)))

lemma annulusSignal_pos {a b : ℝ} {z : ℂ} (h : max a b < ‖z‖) :
    0 < annulusSignal a b z :=
  (sub_pos.mpr h).trans_le (le_max_right _ _)

lemma annulusSignal_zero_right {a b : ℝ} {z : ℂ}
    (hx : 0 < z.re) (hz : annulusSignal a b z = 0) : ‖z‖ = a := by
  have hle : min z.re (‖z‖ - a) ≤ annulusSignal a b z :=
    (le_max_left _ _).trans (le_max_left _ _)
  rw [hz] at hle
  apply le_antisymm
  · by_contra! hh
    exact (not_lt_of_ge hle) (lt_min hx (sub_pos.mpr hh))
  · by_contra! hh
    have h : annulusSignal a b z < 0 := by
      unfold annulusSignal
      exact max_lt (max_lt ((min_le_right _ _).trans_lt (sub_neg.mpr hh))
        ((min_le_left _ _).trans_lt (neg_neg_of_pos hx)))
        (sub_neg.mpr (hh.trans_le (le_max_left _ _)))
    linarith

lemma annulusSignal_zero_left {a b : ℝ} {z : ℂ}
    (hx : z.re < 0) (hz : annulusSignal a b z = 0) : ‖z‖ = b := by
  have hle : min (-z.re) (‖z‖ - b) ≤ annulusSignal a b z :=
    (le_max_right _ _).trans (le_max_left _ _)
  rw [hz] at hle
  apply le_antisymm
  · by_contra! hh
    exact (not_lt_of_ge hle) (lt_min (neg_pos.mpr hx) (sub_pos.mpr hh))
  · by_contra! hh
    have h : annulusSignal a b z < 0 := by
      unfold annulusSignal
      exact max_lt (max_lt ((min_le_left _ _).trans_lt hx)
        ((min_le_right _ _).trans_lt (sub_neg.mpr hh)))
        (sub_neg.mpr (hh.trans_le (le_max_right _ _)))
    linarith

lemma radius_in_period (R c : ℝ) :
    ∃ k : ℤ, c + (k : ℝ) * (2 * Real.pi) ∈ Ico R (R + 2 * Real.pi) := by
  have hpi : 0 < 2 * Real.pi := by positivity
  refine ⟨⌈(R - c) / (2 * Real.pi)⌉, ?_, ?_⟩
  · have h := (div_le_iff₀ hpi).mp (Int.le_ceil ((R - c) / (2 * Real.pi)))
    linarith
  · have h := (lt_div_iff₀ hpi).mp
        (show (⌈(R - c) / (2 * Real.pi)⌉ : ℝ) - 1 < (R - c) / (2 * Real.pi) by
          linarith [Int.ceil_lt_add_one ((R - c) / (2 * Real.pi))])
    linarith

/-- Even a preconnected set crossing one annulus must hit the low-ratio barrier. -/
theorem annular_peak_barrier {S : Set ℂ} (hS : IsPreconnected S) {R : ℝ}
    (hR : 4 ≤ R) {u v : ℂ} (hu : u ∈ S) (hv : v ∈ S)
    (hinner : ‖u‖ < R) (houter : R + 2 * Real.pi < ‖v‖) :
    ∃ z ∈ S, R ≤ ‖z‖ ∧ ‖z‖ ≤ R + 2 * Real.pi ∧
      ‖f z‖ / Erdos514.maxModulus f ‖z‖ ≤ 8 / R ^ 2 := by
  obtain ⟨i, hi⟩ := radius_in_period R (Real.pi / 2 + Real.pi)
  obtain ⟨j, hj⟩ := radius_in_period R (Real.pi / 2)
  let a := Real.pi / 2 + Real.pi + (i : ℝ) * (2 * Real.pi)
  let b := Real.pi / 2 + (j : ℝ) * (2 * Real.pi)
  change R ≤ a ∧ a < R + 2 * Real.pi at hi
  change R ≤ b ∧ b < R + 2 * Real.pi at hj
  have h₁ : annulusSignal a b u < 0 :=
    annulusSignal_neg (hinner.trans_le hi.1) (hinner.trans_le hj.1)
  have h₂ : 0 < annulusSignal a b v :=
    annulusSignal_pos ((max_lt hi.2 hj.2).trans houter)
  obtain ⟨z, hzS, hz⟩ := hS.intermediate_value hu hv
    (annulusSignal_continuous a b).continuousOn
    (show (0 : ℝ) ∈ Icc (annulusSignal a b u) (annulusSignal a b v) from ⟨h₁.le, h₂.le⟩)
  have hlow : R ≤ ‖z‖ := by
    by_contra! hh
    have h := annulusSignal_neg (hh.trans_le hi.1) (hh.trans_le hj.1) (z := z)
    linarith
  have hhi : ‖z‖ ≤ R + 2 * Real.pi := by
    by_contra! hh
    have h := annulusSignal_pos ((max_lt hi.2 hj.2).trans hh) (z := z)
    linarith
  have hR0 : 0 < R := by linarith
  have hr : 4 ≤ ‖z‖ := hR.trans hlow
  have hq : q z ≤ 8 / ‖z‖ ^ 2 := by
    rcases lt_trichotomy z.re 0 with hneg | heq | hpos
    · have hb := annulusSignal_zero_left hneg hz
      have hs : Complex.sin ((-b : ℝ) : ℂ) = -1 := by
        rw [Complex.ofReal_neg, Complex.sin_neg, ← Complex.ofReal_sin]
        simp [b, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
      exact q_bad hr (Or.inr (congrArg Neg.neg hb.symm))
        (mul_nonneg_of_nonpos_of_nonpos (by linarith [hj.1]) hneg.le) hs
    · exact axis_q hr heq
    · have ha := annulusSignal_zero_right hpos hz
      have hs : Complex.sin (a : ℂ) = -1 := by
        rw [← Complex.ofReal_sin]
        simp [a, Real.sin_add_int_mul_two_pi, Real.sin_add_pi, Real.sin_pi_div_two]
      exact q_bad hr (Or.inl ha.symm) (mul_nonneg (by linarith [hi.1]) hpos.le) hs
  refine ⟨z, hzS, hlow, hhi, ?_⟩
  calc
    _ ≤ q z := div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _)
      (exp_base_le_maxModulus ‖z‖ (norm_nonneg _))
    _ ≤ 8 / ‖z‖ ^ 2 := hq
    _ ≤ 8 / R ^ 2 := div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (by nlinarith [mul_nonneg (sub_nonneg.mpr hlow) (show 0 ≤ ‖z‖ + R by positivity)])

#print axioms annular_peak_barrier

/-- Every preconnected subset of a fixed positive fraction of the circle maximum is bounded. -/
theorem bounded_preconnected_fraction {S : Set ℂ} (hS : IsPreconnected S) {ε : ℝ}
    (hε : 0 < ε)
    (hf : ∀ z ∈ S, ε ≤ ‖f z‖ / Erdos514.maxModulus f ‖z‖) :
    Bornology.IsBounded S := by
  by_cases hn : S.Nonempty
  · obtain ⟨u, hu⟩ := hn
    let R := max 4 (max (‖u‖ + 1) (8 / ε + 1))
    have hR : 4 ≤ R := le_max_left _ _
    have huR : ‖u‖ < R := by
      have : ‖u‖ + 1 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
      linarith
    have heR : 8 / ε + 1 ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    have hR_sq : R ≤ R ^ 2 := by nlinarith
    have hsmall : 8 / R ^ 2 < ε := by
      apply (div_lt_iff₀ (by positivity : 0 < R ^ 2)).2
      have h : 8 / ε < R ^ 2 := by linarith
      have h' := (div_lt_iff₀ hε).1 h
      linarith
    refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := R + 2 * Real.pi)).subset ?_
    intro v hv
    have hvR : ‖v‖ ≤ R + 2 * Real.pi := by
      by_contra! houter
      obtain ⟨z, hz, _, _, hq⟩ := annular_peak_barrier hS hR hu hv huR houter
      exact (not_lt_of_ge (hf z hz)) (hq.trans_lt hsmall)
    simpa only [Metric.mem_closedBall, dist_zero_right] using hvR
  · rw [Set.not_nonempty_iff_eq_empty.mp hn]
    exact Bornology.isBounded_empty

#print axioms bounded_preconnected_fraction

end Peak514
