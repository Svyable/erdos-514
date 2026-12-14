import Mathlib

/-! Elementary pieces of "Lemma 2" (arbitrarily long polynomial-growth windows) and of the
weak-envelope witness extraction in `research/UniversalLengthEnvelopes.md`. -/

open Filter Topology

namespace Erdos514.EnvelopeWindows

/-- The finite minimum `min ({1} ∪ {R_j^(-k) : 1 ≤ j < k})`. -/
noncomputable def minFactor (R : ℕ → ℝ) (k : ℕ) : ℝ :=
  (insert (1 : ℝ) ((Finset.Ico 1 k).image fun j => R j ^ (-(k : ℝ)))).min'
    (Finset.insert_nonempty _ _)

/-- The coefficient `a_k = 2^(-k) exp(-k²) min({1} ∪ {R_j^(-k) : 1 ≤ j < k})`. -/
noncomputable def coef (R : ℕ → ℝ) (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k

theorem minFactor_le_one (R : ℕ → ℝ) (k : ℕ) : minFactor R k ≤ 1 :=
  Finset.min'_le _ _ (Finset.mem_insert_self _ _)

theorem minFactor_le_rpow (R : ℕ → ℝ) {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    minFactor R k ≤ R j ^ (-(k : ℝ)) :=
  Finset.min'_le _ _ (Finset.mem_insert_of_mem
    (Finset.mem_image.2 ⟨j, Finset.mem_Ico.2 ⟨hj, hjk⟩, rfl⟩))

theorem minFactor_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) : 0 < minFactor R k := by
  unfold minFactor
  rw [Finset.lt_min'_iff]
  intro y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact one_pos
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hy
    exact Real.rpow_pos_of_pos (hR j) _

theorem coef_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) : 0 < coef R k := by
  unfold coef
  have := minFactor_pos hR k
  positivity

/-- Gaussian bound: `a_k r^k ≤ 2^(-k) exp((log r)^2/4)` for every `r ≥ 1`. -/
theorem coef_mul_pow_le_gaussian {R : ℕ → ℝ} (k : ℕ) {r : ℝ} (hr : 1 ≤ r) :
    coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * Real.exp (Real.log r ^ 2 / 4) := by
  have hr0 : 0 < r := by linarith
  have hm : minFactor R k ≤ 1 := minFactor_le_one R k
  have hpow : r ^ k = Real.exp ((k : ℝ) * Real.log r) := by
    rw [mul_comm, Real.exp_mul, Real.exp_log hr0, Real.rpow_natCast]
  have hexp : Real.exp (-((k : ℝ) ^ 2)) * r ^ k ≤ Real.exp (Real.log r ^ 2 / 4) := by
    rw [hpow, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [sq_nonneg ((k : ℝ) - Real.log r / 2)]
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hmm : 0 ≤ Real.exp (-((k : ℝ) ^ 2)) * r ^ k := by positivity
  unfold coef
  calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k * r ^ k
      = (1 / 2 : ℝ) ^ k * (minFactor R k * (Real.exp (-((k : ℝ) ^ 2)) * r ^ k)) := by ring
    _ ≤ (1 / 2 : ℝ) ^ k * (1 * Real.exp (Real.log r ^ 2 / 4)) := by
        gcongr
    _ = _ := by ring

/-- Window bound: if `1 ≤ n` and `1 ≤ r ≤ R_n` then `a_k r^k ≤ 2^(-k) r^n` for all `k`. -/
theorem coef_mul_pow_le_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) (k : ℕ) :
    coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * r ^ n := by
  have hr0 : 0 < r := by linarith
  have hhalf : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
  have hm0 := minFactor_pos hR k
  have hm1 := minFactor_le_one R k
  have hex : Real.exp (-((k : ℝ) ^ 2)) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith [sq_nonneg (k : ℝ)])
  have hex0 : 0 < Real.exp (-((k : ℝ) ^ 2)) := Real.exp_pos _
  have hcoef : coef R k ≤ (1 / 2 : ℝ) ^ k := by
    unfold coef
    have : Real.exp (-((k : ℝ) ^ 2)) * minFactor R k ≤ 1 := by
      calc _ ≤ 1 * 1 := mul_le_mul hex hm1 hm0.le zero_le_one
        _ = 1 := one_mul 1
    calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k
        = (1 / 2 : ℝ) ^ k * (Real.exp (-((k : ℝ) ^ 2)) * minFactor R k) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * 1 := by gcongr
      _ = _ := mul_one _
  by_cases hkn : k ≤ n
  · calc coef R k * r ^ k ≤ (1 / 2 : ℝ) ^ k * r ^ k := by gcongr
      _ ≤ (1 / 2 : ℝ) ^ k * r ^ n := by gcongr
  · have hnk : n < k := lt_of_not_ge hkn
    have hle := minFactor_le_rpow R hn hnk
    have hunit : minFactor R k * r ^ k ≤ 1 := by
      calc minFactor R k * r ^ k ≤ R n ^ (-(k : ℝ)) * r ^ k := by
            exact mul_le_mul_of_nonneg_right hle (by positivity)
        _ ≤ R n ^ (-(k : ℝ)) * R n ^ k := by
            have := (hR n).le
            have h0 : 0 ≤ R n ^ (-(k : ℝ)) := Real.rpow_nonneg this _
            gcongr
        _ = 1 := by
          rw [← Real.rpow_natCast, ← Real.rpow_add (hR n)]
          simp
    have hrn : 1 ≤ r ^ n := one_le_pow₀ hr1
    have hrk : 0 ≤ r ^ k := by positivity
    unfold coef
    calc (1 / 2 : ℝ) ^ k * Real.exp (-((k : ℝ) ^ 2)) * minFactor R k * r ^ k
        = (1 / 2 : ℝ) ^ k * (Real.exp (-((k : ℝ) ^ 2)) * (minFactor R k * r ^ k)) := by ring
      _ ≤ (1 / 2 : ℝ) ^ k * (1 * 1) := by
          gcongr
      _ ≤ (1 / 2 : ℝ) ^ k * r ^ n := by simpa using mul_le_mul_of_nonneg_left hrn hhalf

/-- Weak-envelope witnesses: an envelope that does not eventually dominate any positive
power (with positive constant) has, for every `n ≥ 1`, arbitrarily large points `x` with
`H x < x^(1/(2n))`; in particular one can take `x ≥ exp (2 n²)`. -/
theorem weak_envelope_witness (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (n : ℕ) (hn : 1 ≤ n) :
    ∃ x : ℝ, Real.exp (2 * (n : ℝ) ^ 2) ≤ x ∧ H x < x ^ (1 / (2 * (n : ℝ))) := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hα : (0 : ℝ) < 1 / (2 * (n : ℝ)) := by positivity
  have hnot : ¬ ∀ᶠ x : ℝ in atTop, 1 * x ^ (1 / (2 * (n : ℝ))) ≤ H x :=
    fun h => hweak ⟨1, _, one_pos, hα, h⟩
  have hfreq : ∃ᶠ x : ℝ in atTop, ¬ (1 * x ^ (1 / (2 * (n : ℝ))) ≤ H x) := not_eventually.1 hnot
  obtain ⟨x, hx1, hx2⟩ := (hfreq.and_eventually (eventually_ge_atTop (Real.exp (2 * (n : ℝ) ^ 2)))).exists
  refine ⟨x, hx2, ?_⟩
  simpa using hx1

/-- The positive-ray series `∑_{k ≥ 1} a_k r^k` (indexed from `0` as `k+1`). -/
noncomputable def series (R : ℕ → ℝ) (r : ℝ) : ℝ :=
  ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)

private theorem summable_half_succ : Summable fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1) := by
  simpa [pow_succ] using (summable_geometric_two.mul_right (1 / 2 : ℝ))

private theorem tsum_half_succ : ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = 1 := by
  have h : ∀ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) * (1 / 2 : ℝ) ^ k := fun k => by ring
  simp_rw [h]
  rw [tsum_mul_left]
  have : ∑' k : ℕ, (1 / 2 : ℝ) ^ k = 2 := by simpa using tsum_geometric_two
  rw [this]; norm_num

/-- Summability on the window `1 ≤ r ≤ R_n`. -/
theorem summable_coef_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1)))
    (fun k => coef_mul_pow_le_window hR hn hr1 hrR (k + 1))
    (summable_half_succ.mul_right _)

/-- `M_f(r) ≤ r^n` on the window `1 ≤ r ≤ R_n` (the summed form of Lemma 2). -/
theorem series_le_window {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    {r : ℝ} (hr1 : 1 ≤ r) (hrR : r ≤ R n) : series R r ≤ r ^ n := by
  unfold series
  calc ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * r ^ n :=
        (summable_coef_window hR hn hr1 hrR).tsum_le_tsum
          (fun k => coef_mul_pow_le_window hR hn hr1 hrR (k + 1))
          (summable_half_succ.mul_right _)
    _ = r ^ n := by rw [tsum_mul_right, tsum_half_succ, one_mul]

/-- Summability for every `r ≥ 1` (Gaussian domination). -/
theorem summable_coef_gaussian {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) :=
  Summable.of_nonneg_of_le
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1)))
    (fun k => coef_mul_pow_le_gaussian (R := R) (k + 1) hr)
    (summable_half_succ.mul_right _)

/-- `M_f(r) ≤ exp((log r)^2/4)` for all `r ≥ 1`, i.e. `log M_f(r) ≤ (log r)^2/4`. -/
theorem series_le_gaussian {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) :
    series R r ≤ Real.exp (Real.log r ^ 2 / 4) := by
  unfold series
  calc ∑' k : ℕ, coef R (k + 1) * r ^ (k + 1)
      ≤ ∑' k : ℕ, (1 / 2 : ℝ) ^ (k + 1) * Real.exp (Real.log r ^ 2 / 4) :=
        (summable_coef_gaussian hR hr).tsum_le_tsum
          (fun k => coef_mul_pow_le_gaussian (R := R) (k + 1) hr)
          (summable_half_succ.mul_right _)
    _ = _ := by rw [tsum_mul_right, tsum_half_succ, one_mul]

theorem series_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 1 ≤ r) : 0 < series R r := by
  unfold series
  exact (summable_coef_gaussian hR hr).tsum_pos
    (fun k => mul_nonneg (coef_pos hR _).le (by positivity : (0 : ℝ) ≤ r ^ (k + 1))) 0
    (mul_pos (coef_pos hR _) (by positivity))

end Erdos514.EnvelopeWindows

#print axioms Erdos514.EnvelopeWindows.coef_pos
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_gaussian
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_window
#print axioms Erdos514.EnvelopeWindows.weak_envelope_witness
#print axioms Erdos514.EnvelopeWindows.summable_coef_window
#print axioms Erdos514.EnvelopeWindows.series_le_window
#print axioms Erdos514.EnvelopeWindows.summable_coef_gaussian
#print axioms Erdos514.EnvelopeWindows.series_le_gaussian
#print axioms Erdos514.EnvelopeWindows.series_pos
