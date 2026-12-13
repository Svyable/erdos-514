import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

import Erdos514.Defs

/-!
# A finite-order obstruction to following maximum-modulus peaks

This concerns a stronger, fixed-fraction request, not either of the
power-comparison or path-length statements in Erdős Problem 514.
The explicit witness is `exp (z ^ 4 + z ^ 2) * (1 + sin z)`.
-/

namespace Peak514
open Filter

noncomputable def f (z : ℂ) : ℂ := Complex.exp (z ^ 4 + z ^ 2) * (1 + Complex.sin z)

lemma entire_f : Differentiable ℂ f := by
  unfold f
  fun_prop

lemma exponent_drop (z : ℂ) :
    ‖z‖ ^ 4 + ‖z‖ ^ 2 - (z ^ 4 + z ^ 2).re =
      8 * z.im ^ 2 * (‖z‖ ^ 2 - z.im ^ 2) + 2 * z.im ^ 2 := by
  rw [show ‖z‖ ^ 4 = (‖z‖ ^ 2)^2 by ring, Complex.sq_norm, Complex.normSq_apply]
  simp only [pow_succ, pow_zero, one_mul, Complex.add_re, Complex.mul_re, Complex.mul_im]
  ring

lemma near_real_dist {z : ℂ} {r : ℝ} (hr : ‖z‖ = r) (hs : 0 ≤ z.re) :
    ‖z - (r : ℂ)‖ ^ 2 ≤ 2 * z.im ^ 2 := by
  have h := Complex.sq_norm z
  rw [hr, Complex.normSq_apply] at h
  have hle := Complex.abs_re_le_norm z
  rw [hr, abs_of_nonneg hs] at hle
  have hm := mul_nonneg hs (sub_nonneg.mpr hle)
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  nlinarith

lemma norm_sin_le (z : ℂ) : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
  rw [Complex.sin]
  have h₁ : ((z * Complex.I).re) ≤ |z.im| := by simpa using neg_le_abs z.im
  have h₂ : ((-z * Complex.I).re) ≤ |z.im| := by simpa using le_abs_self z.im
  rw [norm_div]
  have h := norm_sub_le (Complex.exp (z * Complex.I)) (Complex.exp (-z * Complex.I))
  rw [norm_sub_rev] at h
  norm_num [norm_mul, Complex.norm_I, Complex.norm_exp] at h ⊢
  have hh₁ : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (neg_le_abs _)
  have hh₂ : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.mpr (le_abs_self _)
  linarith

lemma norm_one_sub_cos {z : ℂ} (hz : ‖z‖ ≤ 1) : ‖1 - Complex.cos z‖ ≤ 2 * ‖z‖^2 := by
  have h₁ : ‖z * Complex.I‖ ≤ 1 := by simpa [norm_mul] using hz
  have h₂ : ‖-z * Complex.I‖ ≤ 1 := by simpa [norm_mul] using hz
  have h := Complex.norm_exp_sub_one_le h₁
  have h' := Complex.norm_exp_sub_one_le h₂
  have hi : Complex.exp (z * Complex.I) * Complex.exp (-z * Complex.I) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hh : 1 - Complex.cos z =
      ((Complex.exp (z * Complex.I) - 1) * (Complex.exp (-z * Complex.I) - 1)) / 2 := by
    rw [Complex.cos, sub_mul, mul_sub, one_mul, mul_one, hi]
    ring
  rw [hh, norm_div, norm_mul]
  norm_num [norm_mul, Complex.norm_I] at h h' ⊢
  have hm := mul_le_mul h h' (norm_nonneg _) (by positivity : 0 ≤ 2 * ‖z‖)
  nlinarith


noncomputable def q (z : ℂ) : ℝ :=
  ‖f z‖ / Real.exp (‖z‖^4 + ‖z‖^2)

lemma q_eq (z : ℂ) :
    q z = Real.exp (-(8 * z.im^2 * (‖z‖^2-z.im^2) + 2*z.im^2)) *
      ‖1 + Complex.sin z‖ := by
  unfold q f
  rw [norm_mul, Complex.norm_exp, mul_comm (Real.exp _), mul_div_assoc, ← Real.exp_sub]
  rw [mul_comm]
  congr 2
  linarith [exponent_drop z]

lemma norm_one_add_sin_le (z : ℂ) :
  ‖1 + Complex.sin z‖ ≤ 2 * Real.exp |z.im| := by
  calc
    _ ≤ ‖(1 : ℂ)‖ + ‖Complex.sin z‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [norm_one]
      linarith [norm_sin_le z, Real.add_one_le_exp |z.im|, abs_nonneg z.im]

lemma far_q {z : ℂ} (hr : 4 ≤ ‖z‖) (hx : 1/2 ≤ |z.im|) :
    q z ≤ 8 / ‖z‖^2 := by
  set r := ‖z‖
  set x := |z.im| with hx'
  have hxle : x ≤ r := Complex.abs_im_le_norm _
  have hxx : x^2 = z.im^2 := sq_abs _
  have hdrop : r^2/2 ≤ 8*x^2*(r^2-x^2) + 2*x^2 := by
    by_cases hh : r/2 ≤ x
    · have hh' : r^2/4 ≤ x^2 := by nlinarith
      have hpos : 0 ≤ r^2-x^2 := by nlinarith
      nlinarith [mul_nonneg (sq_nonneg x) hpos]
    · have hh' : x^2 ≤ r^2/4 := by nlinarith
      have hh'' : 1/4 ≤ x^2 := by nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hh'') (show 0 ≤ r^2-x^2 by nlinarith)]
  have hrate : r^2/4 ≤ 8*x^2*(r^2-x^2) + 2*x^2 - x := by nlinarith
  have hr2 : 0 < r^2 := by positivity
  calc
    q z ≤ 2 * Real.exp (- (8*x^2*(r^2-x^2) + 2*x^2 - x)) := by
      rw [q_eq, ← hxx]
      rw [show -(8*x^2*(r^2-x^2) + 2*x^2 - x) =
        -(8*x^2*(r^2-x^2) + 2*x^2) + x by ring, Real.exp_add]
      have h := mul_le_mul_of_nonneg_left (norm_one_add_sin_le z)
        (Real.exp_nonneg (-(8*x^2*(r^2-x^2) + 2*x^2)))
      nlinarith
    _ ≤ 2 * Real.exp (-(r^2/4)) := by gcongr
    _ ≤ 8/r^2 := by
      rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) hr2]
      linarith [Real.add_one_le_exp (r^2/4)]

lemma near_q {z : ℂ} (hr : 4 ≤ ‖z‖) (hx : |z.im| < 1/2)
    (hsmall : ‖1 + Complex.sin z‖ ≤ 4*z.im^2) :
    q z ≤ 8 / ‖z‖^2 := by
  set r := ‖z‖
  set x := |z.im| with hx'
  have hx0 : 0 ≤ x := abs_nonneg _
  have hxx : x^2 = z.im^2 := sq_abs _
  have hdrop : 6*r^2*x^2 ≤ 8*x^2*(r^2-x^2) + 2*x^2 := by
    have h : 0 ≤ r^2 - 4*x^2 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg x) h]
  rw [← hxx] at hsmall
  have hr2 : 0 < r^2 := by positivity
  calc
    q z ≤ Real.exp (-(6*r^2*x^2)) * (4*x^2) := by
      rw [q_eq, ← hxx]
      gcongr
    _ ≤ 8/r^2 := by
      rw [Real.exp_neg, inv_mul_eq_div, div_le_div_iff₀ (Real.exp_pos _) hr2]
      nlinarith [Real.add_one_le_exp (6*r^2*x^2)]

lemma near_real_dist' {z : ℂ} {r a : ℝ} (hr : ‖z‖ = r) (hr0 : 0 < r)
    (ha : a = r ∨ a = -r) (hs : 0 ≤ a * z.re) :
    ‖z - (a : ℂ)‖ ^ 2 ≤ 2 * z.im ^ 2 := by
  rcases ha with h | h
  · rw [h] at hs ⊢
    exact near_real_dist hr (nonneg_of_mul_nonneg_right hs hr0)
  · rw [h] at hs ⊢
    have hz : z.re ≤ 0 := by
      have hn : 0 ≤ r * (-z.re) := by nlinarith
      have := nonneg_of_mul_nonneg_right hn hr0
      linarith
    have hh := near_real_dist (z := -z) (r := r) (by simpa using hr) (by simpa using hz)
    have he : -z - (r : ℂ) = -(z - ((-r : ℝ) : ℂ)) := by push_cast; ring
    rw [he, norm_neg, Complex.neg_im, neg_sq] at hh
    exact hh

lemma q_bad {z : ℂ} {a : ℝ} (hr : 4 ≤ ‖z‖)
    (ha : a = ‖z‖ ∨ a = -‖z‖) (hs : 0 ≤ a * z.re)
    (hsa : Complex.sin (a : ℂ) = -1) :
    q z ≤ 8 / ‖z‖^2 := by
  by_cases hf : 1/2 ≤ |z.im|
  · exact far_q hr hf
  · have hx : |z.im| < 1/2 := lt_of_not_ge hf
    apply near_q hr hx
    have hc : Complex.cos (a : ℂ) = 0 := by
      have he := Complex.sin_sq_add_cos_sq (a : ℂ)
      rw [hsa, neg_sq, one_pow] at he
      exact by simpa [sq] using (by linear_combination he : Complex.cos (a : ℂ)^2 = 0)
    have hh : 1 + Complex.sin z = 1 - Complex.cos (z - (a : ℂ)) := by
      rw [Complex.cos_sub, hc, hsa]
      ring
    have hd := near_real_dist' rfl (by linarith : 0 < ‖z‖) ha hs
    have hx' := sq_abs z.im
    have hw : ‖z - (a : ℂ)‖ ≤ 1 := by
      nlinarith [abs_nonneg z.im, norm_nonneg (z - (a : ℂ))]
    rw [hh]
    calc
      _ ≤ 2 * ‖z - (a : ℂ)‖^2 := norm_one_sub_cos hw
      _ ≤ _ := by linarith

open Set

lemma axis_q {z : ℂ} (hr : 4 ≤ ‖z‖) (hz : z.re = 0) :
    q z ≤ 8 / ‖z‖ ^ 2 := by
  have he := Complex.sq_norm_sub_sq_re z
  rw [hz, zero_pow (by decide : (2:ℕ) ≠ 0), sub_zero, ← sq_abs z.im] at he
  have habs : |z.im| = ‖z‖ := by nlinarith [abs_nonneg z.im, norm_nonneg z]
  exact far_q hr (by rw [habs]; linarith)

lemma radius_bad (B : ℝ) (s : Bool) :
    ∃ r : ℝ, B ≤ r ∧ 0 < r ∧
      Complex.sin ((if s then r else -r : ℝ) : ℂ) = -1 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (max B 1)
  have hπ := Real.pi_gt_three
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hnB := (le_max_left B 1).trans_lt hn
  cases s with
  | false =>
    refine ⟨Real.pi/2 + n*(2*Real.pi), by nlinarith, by positivity, ?_⟩
    simp only [Bool.false_eq_true, ite_false, Complex.ofReal_neg, Complex.sin_neg, neg_inj]
    rw [← Complex.ofReal_sin, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two, Complex.ofReal_one]
  | true =>
    refine ⟨Real.pi/2 + Real.pi + n*(2*Real.pi), by nlinarith, by positivity, ?_⟩
    simp only [ite_true, ← Complex.ofReal_sin, Real.sin_add_nat_mul_two_pi,
      Real.sin_add_pi, Real.sin_pi_div_two, Complex.ofReal_neg, Complex.ofReal_one]

lemma peak_q (γ : ℝ → ℂ) (hc : Continuous γ)
    (ht : Tendsto (fun t => ‖γ t‖) atTop atTop) :
    ∀ ε > (0 : ℝ), ∃ᶠ t in atTop, q (γ t) < ε := by
  intro ε hε
  by_contra hnot
  have hq : ∀ᶠ t in atTop, ε ≤ q (γ t) := by
    simpa [Filter.Frequently, not_lt] using hnot
  set R := max 4 (8/ε + 1) with hR
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hq.and (ht.eventually_ge_atTop R))
  have hsmall (t : ℝ) (htT : T ≤ t) : 8 / ‖γ t‖^2 < ε := by
    have hr := (hT t htT).2
    have h4 := (le_max_left 4 (8/ε + 1)).trans hr
    have h8 := (le_max_right 4 (8/ε + 1)).trans hr
    have hsq : ‖γ t‖ ≤ ‖γ t‖^2 := by nlinarith
    have hh : 8 < ‖γ t‖^2 * ε := by
      have hhh : 8/ε < ‖γ t‖^2 := by linarith
      exact (div_lt_iff₀ hε).mp hhh
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  have hnz (t : ℝ) (h : T ≤ t) : (γ t).re ≠ 0 := by
    intro hz
    have hr := (le_max_left 4 (8/ε + 1)).trans (hT t h).2
    exact (not_lt_of_ge (hT t h).1) ((axis_q hr hz).trans_lt (hsmall t h))
  have hcont : Continuous (fun t => (γ t).re) := Complex.continuous_re.comp hc
  by_cases hsign : 0 ≤ (γ T).re
  · have hpos (t : ℝ) (htT : T ≤ t) : 0 ≤ (γ t).re := by
      by_contra hh
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc' htT hcont.continuousOn
        ⟨(lt_of_not_ge hh).le, hsign⟩
      exact hnz u hu.1 he
    obtain ⟨r, hr, hr0, hs⟩ := radius_bad ‖γ T‖ true
    obtain ⟨t, htT, he⟩ := intermediate_value_Ici hc.norm.continuousOn ht hr
    have h4 := (le_max_left 4 (8/ε + 1)).trans (hT t htT).2
    have h := q_bad (z := γ t) (a := r) h4 (Or.inl he.symm)
      (mul_nonneg hr0.le (hpos t htT)) (by simpa using hs)
    exact (not_lt_of_ge (hT t htT).1) (h.trans_lt (hsmall t htT))
  · have hneg (t : ℝ) (htT : T ≤ t) : (γ t).re ≤ 0 := by
      by_contra hh
      obtain ⟨u, hu, he⟩ := intermediate_value_Icc htT hcont.continuousOn
        ⟨(lt_of_not_ge hsign).le, (lt_of_not_ge hh).le⟩
      exact hnz u hu.1 he
    obtain ⟨r, hr, hr0, hs⟩ := radius_bad ‖γ T‖ false
    obtain ⟨t, htT, he⟩ := intermediate_value_Ici hc.norm.continuousOn ht hr
    have h4 := (le_max_left 4 (8/ε + 1)).trans (hT t htT).2
    have h := q_bad (z := γ t) (a := -r) h4 (Or.inr (congrArg Neg.neg he.symm))
      (mul_nonneg_of_nonpos_of_nonpos (by linarith) (hneg t htT)) (by simpa using hs)
    exact (not_lt_of_ge (hT t htT).1) (h.trans_lt (hsmall t htT))


lemma exp_base_le_maxModulus (r : ℝ) (hr : 0 ≤ r) :
    Real.exp (r^4 + r^2) ≤ Erdos514.maxModulus f r := by
  have hb : BddAbove (Set.range (fun z : {z : ℂ // ‖z‖ = r} => ‖f z.1‖)) := by
    apply BddAbove.mono _ ((isCompact_sphere (0 : ℂ) r).bddAbove_image entire_f.continuous.norm.continuousOn)
    rintro _ ⟨⟨z, hz⟩, rfl⟩
    exact ⟨z, by simpa [Metric.mem_sphere, dist_zero_right] using hz, rfl⟩
  obtain ⟨a, ha, hsa⟩ : ∃ a : ℝ, |a| = r ∧ 0 ≤ Real.sin a := by
    by_cases hs : 0 ≤ Real.sin r
    · exact ⟨r, abs_of_nonneg hr, hs⟩
    · exact ⟨-r, by rw [abs_neg, abs_of_nonneg hr], by rw [Real.sin_neg]; linarith⟩
  have hnorm : ‖(a : ℂ)‖ = r := by simpa using ha
  have ha₂ : a^2 = r^2 := by rw [← ha, sq_abs]
  have ha₄ : a^4 = r^4 := by nlinarith [congrArg (· ^ 2) ha₂]
  have hf : ‖f (a : ℂ)‖ = Real.exp (r^4 + r^2) * (1 + Real.sin a) := by
    unfold f
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_sin, ← Complex.ofReal_one, ← Complex.ofReal_add]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ 1 + Real.sin a)]
    rw [ha₂, ha₄]
  calc
    _ ≤ ‖f (a : ℂ)‖ := by rw [hf]; nlinarith [mul_nonneg (Real.exp_nonneg (r^4+r^2)) hsa]
    _ ≤ Erdos514.maxModulus f r := le_ciSup hb ⟨a, hnorm⟩

theorem peak_path_obstruction (γ : ℝ → ℂ) (hγ : Erdos514.IsPathToInfinity γ) :
    ∀ ε > (0 : ℝ), ∃ᶠ t in atTop, ‖f (γ t)‖ / Erdos514.maxModulus f ‖γ t‖ < ε := by
  intro ε hε
  refine (peak_q γ hγ.1 hγ.2 ε hε).mono fun t ht => ?_
  have h := exp_base_le_maxModulus ‖γ t‖ (norm_nonneg _)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (Real.exp_pos _) h).trans_lt ht

theorem finite_order_four :
    ∀ r ≥ (2 : ℝ), Erdos514.maxModulus f r ≤ Real.exp (2*r^4) := by
  intro r hr
  have hr0 : 0 ≤ r := by linarith
  let : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨(r : ℂ), by simpa using abs_of_nonneg hr0⟩⟩
  apply ciSup_le
  rintro ⟨z, hz⟩
  have hdrop := exponent_drop z
  rw [hz] at hdrop
  have hnon : 0 ≤ r^2 - z.im^2 := by rw [← hz, Complex.sq_norm_sub_sq_im]; positivity
  have he : (z^4 + z^2).re ≤ r^4 + r^2 := by
    nlinarith [mul_nonneg (sq_nonneg z.im) hnon, sq_nonneg z.im]
  have ha : |z.im| ≤ r := hz ▸ Complex.abs_im_le_norm z
  have hr2 : r^2 + r + 1 ≤ r^4 := by
    nlinarith [mul_nonneg (show 0 ≤ r^2 - 4 by nlinarith) (sq_nonneg r)]
  calc
    ‖f z‖ ≤ Real.exp (r^4+r^2) * (2*Real.exp r) := by
      unfold f
      rw [norm_mul, Complex.norm_exp]
      exact mul_le_mul (Real.exp_le_exp.mpr he) ((norm_one_add_sin_le z).trans (by gcongr))
        (norm_nonneg _) (Real.exp_nonneg _)
    _ ≤ Real.exp (r^4+r^2) * (Real.exp 1 * Real.exp r) := by gcongr; linarith [Real.add_one_le_exp 1]
    _ ≤ _ := by rw [← Real.exp_add, ← Real.exp_add]; gcongr; linarith

end Peak514

#print axioms Peak514.entire_f
#print axioms Peak514.peak_path_obstruction
#print axioms Peak514.finite_order_four
