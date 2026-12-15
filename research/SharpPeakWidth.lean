import research.PeakPathObstruction

/-!
# Shorter annuli cannot force a vanishing modulus ratio

A positive-real interval strictly inside consecutive bad radii stays
uniformly above a positive fraction of maximum modulus. This shows
the width of the annular upper obstruction is asymptotically sharp.
-/

namespace Peak514
open Set

lemma maxModulus_tight_upper (r : ℝ) (hr : 0 ≤ r) :
    Erdos514.maxModulus f r ≤ (2 * Real.exp (1/8)) * Real.exp (r^4+r^2) := by
  let : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨(r : ℂ), by simpa using abs_of_nonneg hr⟩⟩
  apply ciSup_le
  rintro ⟨z, hz⟩
  have hd := exponent_drop z
  rw [hz] at hd
  have hs : 0 ≤ r^2-z.im^2 := by rw [← hz, Complex.sq_norm_sub_sq_im]; positivity
  have he : (z^4+z^2).re + |z.im| ≤ r^4+r^2+1/8 := by
    nlinarith [mul_nonneg (sq_nonneg z.im) hs, sq_nonneg (|z.im|-1/4), sq_abs z.im]
  calc
    ‖f z‖ ≤ Real.exp (z^4+z^2).re * (2 * Real.exp |z.im|) := by
      unfold f
      rw [norm_mul, Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (norm_one_add_sin_le z) (Real.exp_nonneg _)
    _ = 2 * Real.exp ((z^4+z^2).re + |z.im|) := by rw [Real.exp_add]; ring
    _ ≤ 2 * Real.exp (r^4+r^2+1/8) := by gcongr
    _ = (2 * Real.exp (1/8)) * Real.exp (r^4+r^2) := by rw [Real.exp_add]; ring

lemma real_ratio_lower {t L : ℝ} (ht : 0 ≤ t) (hL : 0 ≤ L)
    (h : L ≤ 1 + Real.sin t) :
    L / (2 * Real.exp (1/8)) ≤ ‖f (t : ℂ)‖ / Erdos514.maxModulus f t := by
  have H : ‖f (t : ℂ)‖ = Real.exp (t^4+t^2) * (1+Real.sin t) := by
    unfold f
    rw [norm_mul, Complex.norm_exp, ← Complex.ofReal_sin, ← Complex.ofReal_one, ← Complex.ofReal_add]
    simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, Complex.ofReal_re,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hL.trans h)]
  calc
    _ ≤ (1+Real.sin t) / (2 * Real.exp (1/8)) := by gcongr
    _ = ‖f (t : ℂ)‖ / ((2 * Real.exp (1/8))*Real.exp (t^4+t^2)) := by
      rw [H]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_left (norm_nonneg _)
      ((Real.exp_pos _).trans_le (exp_base_le_maxModulus t ht)) (maxModulus_tight_upper t ht)

lemma cosine_on_trimmed_period {δ x : ℝ} (hδ0 : 0 ≤ δ) (hδx : δ ≤ x)
    (hx : x ≤ 2*Real.pi-δ) : Real.cos x ≤ Real.cos δ := by
  by_cases h : x ≤ Real.pi
  · exact Real.cos_le_cos_of_nonneg_of_le_pi hδ0 h hδx
  · rw [← Real.cos_two_pi_sub x]
    apply Real.cos_le_cos_of_nonneg_of_le_pi hδ0 <;> linarith

theorem no_shorter_uniform_annulus (W : ℝ) (hW0 : 0 ≤ W) (hW : W < 2*Real.pi) :
    ∃ ε > (0 : ℝ), ∀ R₀ : ℝ, ∃ (R : ℝ) (S : Set ℂ) (u v : ℂ),
      R₀ ≤ R ∧ 4 ≤ R ∧ IsPreconnected S ∧ u ∈ S ∧ v ∈ S ∧
      ‖u‖ < R ∧ R + W < ‖v‖ ∧
      ∀ z ∈ S, ε ≤ ‖f z‖ / Erdos514.maxModulus f ‖z‖ := by
  let δ := (2*Real.pi-W)/4
  have hδ : 0 < δ := by dsimp [δ]; linarith
  have hδπ : δ ≤ Real.pi := by dsimp [δ]; linarith [Real.pi_pos]
  have hc : Real.cos δ < 1 := by
    have hh := Real.strictAntiOn_cos
      (show (0 : ℝ) ∈ Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
      (show δ ∈ Icc 0 Real.pi from ⟨hδ.le,hδπ⟩) hδ
    simpa using hh
  refine ⟨(1-Real.cos δ)/(2*Real.exp (1/8)), by positivity, ?_⟩
  intro R₀
  obtain ⟨n, hn⟩ := exists_nat_gt (max R₀ 4)
  let a := Real.pi/2 + Real.pi + (n : ℝ) * (2*Real.pi)
  let l := a+δ
  let r := a+2*Real.pi-δ
  have han : (n : ℝ) ≤ a := by
    have hp := Real.pi_gt_three
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
    dsimp [a]
    nlinarith
  have ha0 : 0 ≤ a := (Nat.cast_nonneg n).trans han
  have hrl : l ≤ r := by dsimp [l,r,δ]; linarith [Real.pi_pos]
  have hln : 0 ≤ l := add_nonneg ha0 hδ.le
  have hrn := hln.trans hrl
  let S := (fun t : ℝ => (t : ℂ)) '' Icc l r
  refine ⟨a+2*δ, S, (l : ℂ), (r : ℂ), ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hh := (le_max_left R₀ 4).trans (hn.le.trans han)
    linarith
  · have hh := (le_max_right R₀ 4).trans (hn.le.trans han)
    linarith
  · exact isPreconnected_Icc.image _ Complex.continuous_ofReal.continuousOn
  · exact ⟨l, ⟨le_rfl,hrl⟩, rfl⟩
  · exact ⟨r, ⟨hrl,le_rfl⟩, rfl⟩
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hln]
    dsimp [l]; linarith
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hrn]
    dsimp [r,δ] at *; linarith
  · rintro z ⟨t, ht, rfl⟩
    have ht0 := hln.trans ht.1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    refine real_ratio_lower ht0 (by linarith) ?_
    have hvalue : Real.sin t = -Real.cos (t-a) := by
      calc
        Real.sin t = Real.sin ((t-a + Real.pi/2 + Real.pi) + n*(2*Real.pi)) := by
          congr 1
          dsimp [a]
          ring
        _ = -Real.cos (t-a) := by
          rw [Real.sin_add_nat_mul_two_pi, Real.sin_add_pi, Real.sin_add_pi_div_two]
    rw [hvalue]
    have htrim := cosine_on_trimmed_period hδ.le
      (show δ ≤ t-a by dsimp [l] at ht; linarith [ht.1])
      (show t-a ≤ 2*Real.pi-δ by dsimp [r] at ht; linarith [ht.2])
    linarith

#print axioms no_shorter_uniform_annulus

end Peak514
