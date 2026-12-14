import Mathlib

/-! Elementary pieces of "Lemma 2" (arbitrarily long polynomial-growth windows) and of the
weak-envelope witness extraction in `research/UniversalLengthEnvelopes.md`, plus the
complex entire function `f(z) = ∑_{k ≥ 1} a_k z^k` built from the same coefficients. -/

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

/-- The complex power series `f(z) = ∑_{k ≥ 1} a_k z^k` (indexed from `0` as `k+1`). -/
noncomputable def entire (R : ℕ → ℝ) (z : ℂ) : ℂ :=
  ∑' k : ℕ, (coef R (k + 1) : ℂ) * z ^ (k + 1)

theorem norm_coef_mul_pow {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (k : ℕ) (z : ℂ) :
    ‖(coef R k : ℂ) * z ^ k‖ = coef R k * ‖z‖ ^ k := by
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (coef_pos hR k).le]

/-- (a) The complex series converges absolutely at every `z : ℂ`. -/
theorem summable_norm_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    Summable fun k : ℕ => ‖(coef R (k + 1) : ℂ) * z ^ (k + 1)‖ := by
  refine Summable.of_nonneg_of_le (fun k => norm_nonneg _) (fun k => ?_)
    (summable_coef_gaussian hR (le_max_left 1 ‖z‖))
  rw [norm_coef_mul_pow hR]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg z) (le_max_right _ _) _)
    (coef_pos hR _).le

theorem summable_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    Summable fun k : ℕ => (coef R (k + 1) : ℂ) * z ^ (k + 1) :=
  (summable_norm_entire hR z).of_norm

/-- (b) `|f(z)| ≤ M(|z|)` where `M(r) = ∑ a_k r^k`, valid for every `z` (no `|z| ≥ 1` needed). -/
theorem norm_entire_le {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (z : ℂ) :
    ‖entire R z‖ ≤ series R ‖z‖ := by
  unfold entire series
  refine (norm_tsum_le_tsum_norm (summable_norm_entire hR z)).trans (le_of_eq ?_)
  exact tsum_congr fun k => norm_coef_mul_pow hR (k + 1) z

/-- (b) On the positive real axis `f(r) = M(r)` (for every real `r`). -/
theorem entire_ofReal (R : ℕ → ℝ) (r : ℝ) : entire R (r : ℂ) = (series R r : ℂ) := by
  unfold entire series
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun k => by push_cast; ring

/-- (b) The maximum modulus of `f` on the circle `|z| = r` (`r ≥ 0`) is attained at `z = r`
and equals `series R r`. -/
theorem norm_entire_ofReal {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    ‖entire R (r : ℂ)‖ = series R r := by
  rw [entire_ofReal, Complex.norm_real, Real.norm_of_nonneg]
  unfold series
  exact tsum_nonneg fun k => mul_nonneg (coef_pos hR _).le (pow_nonneg hr _)

theorem isGreatest_norm_entire_sphere {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r) := by
  refine ⟨⟨(r : ℂ), by simp [abs_of_nonneg hr], norm_entire_ofReal hR hr⟩, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have : ‖z‖ = r := by simpa using hz
  simpa [this] using norm_entire_le hR z

/-- Scalar coefficients `c 0 = 0`, `c k = a_k` for `k ≥ 1`. -/
noncomputable def scalarCoef (R : ℕ → ℝ) (n : ℕ) : ℂ :=
  if n = 0 then 0 else (coef R n : ℂ)

/-- The formal power series of `f`. -/
noncomputable def powerSeries (R : ℕ → ℝ) : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ (scalarCoef R)

theorem powerSeries_radius {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : (powerSeries R).radius = ⊤ := by
  refine (powerSeries R).radius_eq_top_of_summable_norm fun r => ?_
  have hs := summable_norm_entire hR ((r : ℝ) : ℂ)
  rw [← summable_nat_add_iff 1]
  refine hs.congr fun k => ?_
  simp only [powerSeries, FormalMultilinearSeries.ofScalars_norm, scalarCoef,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ite_false]
  rw [norm_coef_mul_pow hR]
  simp only [Complex.norm_real, Real.norm_of_nonneg (coef_pos hR _).le,
    Complex.norm_of_nonneg r.coe_nonneg]

theorem entire_eq_sum {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : entire R = (powerSeries R).sum := by
  funext z
  change _ = FormalMultilinearSeries.ofScalarsSum (scalarCoef R) z
  rw [FormalMultilinearSeries.ofScalars_sum_eq, tsum_eq_zero_add']
  · simp [scalarCoef, entire]
  · simpa [scalarCoef] using summable_entire hR z

/-- (c) `f` has the power series expansion `powerSeries R` on the whole plane. -/
theorem hasFPowerSeriesOnBall_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    HasFPowerSeriesOnBall (entire R) (powerSeries R) 0 ⊤ := by
  have h := (powerSeries R).hasFPowerSeriesOnBall (by rw [powerSeries_radius hR]; exact ENNReal.zero_lt_top)
  rw [powerSeries_radius hR, ← entire_eq_sum hR] at h
  exact h

/-- (c) `f` is entire. -/
theorem analyticOnNhd_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    AnalyticOnNhd ℂ (entire R) Set.univ :=
  fun _ _ => (hasFPowerSeriesOnBall_entire hR).analyticAt_of_mem (by simp)

theorem differentiable_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : Differentiable ℂ (entire R) :=
  fun z => (analyticOnNhd_entire hR z (Set.mem_univ z)).differentiableAt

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
#print axioms Erdos514.EnvelopeWindows.norm_coef_mul_pow
#print axioms Erdos514.EnvelopeWindows.summable_norm_entire
#print axioms Erdos514.EnvelopeWindows.summable_entire
#print axioms Erdos514.EnvelopeWindows.norm_entire_le
#print axioms Erdos514.EnvelopeWindows.entire_ofReal
#print axioms Erdos514.EnvelopeWindows.norm_entire_ofReal
#print axioms Erdos514.EnvelopeWindows.isGreatest_norm_entire_sphere
#print axioms Erdos514.EnvelopeWindows.powerSeries_radius
#print axioms Erdos514.EnvelopeWindows.entire_eq_sum
#print axioms Erdos514.EnvelopeWindows.hasFPowerSeriesOnBall_entire
#print axioms Erdos514.EnvelopeWindows.analyticOnNhd_entire
#print axioms Erdos514.EnvelopeWindows.differentiable_entire
