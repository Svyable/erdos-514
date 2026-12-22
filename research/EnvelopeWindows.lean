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


/-! ### Superpolynomial growth, transcendence, and invertibility of `M_f(r) = series R r` -/

/-- Each term is dominated by `max 1 |r|`-Gaussian terms, so the real series converges at every
real `r`. -/
theorem summable_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (r : ℝ) :
    Summable fun k : ℕ => coef R (k + 1) * r ^ (k + 1) := by
  refine Summable.of_norm_bounded (summable_coef_gaussian hR (le_max_left 1 |r|)) fun _k => ?_
  rw [norm_mul, norm_pow, Real.norm_of_nonneg (coef_pos hR _).le, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg r) (le_max_right _ _) _)
    (coef_pos hR _).le

/-- Single-term lower bound: `a_{n+1} r^{n+1} ≤ M_f(r)` for `r ≥ 0`. -/
theorem coef_mul_pow_le_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    coef R (n + 1) * r ^ (n + 1) ≤ series R r :=
  (summable_series hR r).le_tsum n fun _ _ => mul_nonneg (coef_pos hR _).le (pow_nonneg hr _)

/-- Superpolynomial growth on the positive ray: `M_f(r) / r^n → ∞` for every `n`. -/
theorem tendsto_series_div_pow_atTop {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (n : ℕ) :
    Tendsto (fun r => series R r / r ^ n) atTop atTop := by
  have hlin : Tendsto (fun r : ℝ => r * coef R (n + 1)) atTop atTop :=
    tendsto_id.atTop_mul_const (coef_pos hR (n + 1))
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  rw [le_div_iff₀ (pow_pos hr n)]
  calc r * coef R (n + 1) * r ^ n = coef R (n + 1) * r ^ (n + 1) := by ring
    _ ≤ series R r := coef_mul_pow_le_series hR n hr.le

/-- `M_f(r) → ∞` as `r → ∞`. -/
theorem tendsto_series_atTop {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Tendsto (series R) atTop atTop := by
  simpa using tendsto_series_div_pow_atTop hR 0

/-- `f` is not a polynomial: there is no `p : ℂ[X]` with `f z = p.eval z` for all `z : ℂ`. -/
theorem not_exists_polynomial_eq_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    ¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z := by
  rintro ⟨p, hp⟩
  set d := p.natDegree
  set C := ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖
  have hbound : ∀ r : ℝ, 1 ≤ r → series R r / r ^ d ≤ C := by
    intro r hr
    have hr0 : 0 < r := by linarith
    rw [div_le_iff₀ (pow_pos hr0 d)]
    rw [← norm_entire_ofReal hR hr0.le, hp, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
  obtain ⟨r, hr, hr1⟩ :=
    (((tendsto_series_div_pow_atTop hR d).eventually_gt_atTop C).and
      (eventually_ge_atTop (1 : ℝ))).exists
  exact absurd (hbound r hr1) (not_le.2 hr)

theorem series_zero (R : ℕ → ℝ) : series R 0 = 0 := by
  simp [series]

/-- `M_f` is continuous on all of `ℝ` (it is the real part of `f` on the real axis). -/
theorem continuous_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) : Continuous (series R) := by
  have h : series R = fun r : ℝ => (entire R (r : ℂ)).re := by
    funext r; rw [entire_ofReal, Complex.ofReal_re]
  rw [h]
  exact Complex.continuous_re.comp ((differentiable_entire hR).continuous.comp
    Complex.continuous_ofReal)

/-- `M_f` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    StrictMonoOn (series R) (Set.Ici 0) := by
  intro a ha b _ hab
  have ha : (0 : ℝ) ≤ a := ha
  have hb : 0 < b := lt_of_le_of_lt ha hab
  refine Summable.tsum_lt_tsum (i := 0) (fun _ => ?_) ?_ (summable_series hR a)
    (summable_series hR b)
  · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha hab.le _) (coef_pos hR _).le
  · simpa using mul_lt_mul_of_pos_left hab (coef_pos hR 1)

theorem series_pos_of_pos {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 < r) :
    0 < series R r := by
  simpa [series_zero] using
    strictMonoOn_series hR (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hr.le) hr

/-- `M_f` maps `(0, ∞)` bijectively onto `(0, ∞)`. -/
theorem bijOn_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Set.BijOn (series R) (Set.Ioi 0) (Set.Ioi 0) := by
  refine ⟨fun r hr => series_pos_of_pos hR hr,
    (strictMonoOn_series hR).injOn.mono Set.Ioi_subset_Ici_self, fun y hy => ?_⟩
  have hy : (0 : ℝ) < y := hy
  obtain ⟨b, hb⟩ := ((tendsto_series_atTop hR).eventually_ge_atTop y).and
    (eventually_ge_atTop (0 : ℝ)) |>.exists
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hb.2 (continuous_series hR).continuousOn
    ⟨by rw [series_zero]; exact hy.le, hb.1⟩
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, hxy⟩
  rintro rfl
  rw [series_zero] at hxy
  exact hy.ne hxy

/-- The inverse `s = M_f⁻¹` on positive reals, packaged as an order isomorphism of `(0, ∞)`. -/
noncomputable def seriesOrderIso {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Set.Ioi (0 : ℝ) ≃o Set.Ioi (0 : ℝ) :=
  StrictMono.orderIsoOfSurjective ((bijOn_series hR).mapsTo.restrict _ _ _)
    (fun a b hab => (strictMonoOn_series hR) (Set.mem_Ici.2 (le_of_lt a.2))
      (Set.mem_Ici.2 (le_of_lt b.2)) hab)
    (fun y => by
      obtain ⟨x, hx, hxy⟩ := (bijOn_series hR).surjOn y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩)

@[simp] theorem seriesOrderIso_apply {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (r : Set.Ioi (0 : ℝ)) :
    (seriesOrderIso hR r : ℝ) = series R r := rfl

/-- Inverse-function lower bound from an upper bound on `M_f`: if `M_f(r) ≤ x` with `r > 0`,
then `r ≤ s(x)` where `s = M_f⁻¹`. -/
theorem le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (x : Set.Ioi (0 : ℝ))
    {r : ℝ} (hr : 0 < r) (hrx : series R r ≤ x) :
    r ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have h : (⟨r, hr⟩ : Set.Ioi (0 : ℝ)) ≤ (seriesOrderIso hR).symm x :=
    (OrderIso.le_symm_apply _).2 (by
      change (seriesOrderIso hR ⟨r, hr⟩ : ℝ) ≤ x
      simpa using hrx)
  exact h

/-- The window bound for the inverse (`research/UniversalLengthEnvelopes.md`, Lemma 2):
for `1 ≤ n` and `1 ≤ x ≤ R_n^n`, `s(x) ≥ x^(1/n)`. -/
theorem rpow_inv_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ} (hn : 1 ≤ n)
    (x : Set.Ioi (0 : ℝ)) (hx1 : 1 ≤ (x : ℝ)) (hxR : (x : ℝ) ≤ R n ^ n) :
    (x : ℝ) ^ (1 / (n : ℝ)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hx0 : (0 : ℝ) ≤ x := le_of_lt x.2
  set r : ℝ := (x : ℝ) ^ (1 / (n : ℝ)) with hr_def
  have hr1 : 1 ≤ r := Real.one_le_rpow hx1 (by positivity)
  have hrn : r ^ n = x := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hx0, one_div_mul_cancel hn0, Real.rpow_one]
  have hrR : r ≤ R n := by
    have : r ^ n ≤ R n ^ n := hrn ▸ hxR
    exact le_of_pow_le_pow_left₀ (by omega) (hR n).le this
  refine le_seriesOrderIso_symm hR x (by linarith) ?_
  calc series R r ≤ r ^ n := series_le_window hR hn hr1 hrR
    _ = x := hrn

/-- The Gaussian bound for the inverse: for every `x ≥ 1`, `s(x) ≥ exp(2 √(log x))`. -/
theorem exp_two_sqrt_log_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j)
    (x : Set.Ioi (0 : ℝ)) (hx1 : 1 ≤ (x : ℝ)) :
    Real.exp (2 * Real.sqrt (Real.log x)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  refine le_seriesOrderIso_symm hR x (Real.exp_pos _) ?_
  calc series R (Real.exp (2 * Real.sqrt (Real.log x)))
      ≤ Real.exp (Real.log (Real.exp (2 * Real.sqrt (Real.log x))) ^ 2 / 4) :=
        series_le_gaussian hR (Real.one_le_exp (by positivity))
    _ = x := by
        rw [Real.log_exp, mul_pow, Real.sq_sqrt hlog]
        rw [show (2 : ℝ) ^ 2 * Real.log x / 4 = Real.log x by ring]
        exact Real.exp_log x.2

/-- The step used in the proof of Theorem A: if additionally `x ≥ exp(2n²)`, then
`s(x) ≥ exp(2n)`. -/
theorem exp_two_mul_le_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {n : ℕ}
    (hn : 1 ≤ n) (x : Set.Ioi (0 : ℝ)) (hxR : (x : ℝ) ≤ R n ^ n)
    (hxe : Real.exp (2 * (n : ℝ) ^ 2) ≤ x) :
    Real.exp (2 * (n : ℝ)) ≤ ((seriesOrderIso hR).symm x : ℝ) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx1 : 1 ≤ (x : ℝ) := le_trans (Real.one_le_exp (by positivity)) hxe
  refine le_trans ?_ (rpow_inv_le_seriesOrderIso_symm hR hn x hx1 hxR)
  calc Real.exp (2 * (n : ℝ)) = Real.exp (2 * (n : ℝ) ^ 2) ^ (1 / (n : ℝ)) := by
        rw [← Real.exp_mul]; congr 1; field_simp
    _ ≤ (x : ℝ) ^ (1 / (n : ℝ)) :=
        Real.rpow_le_rpow (Real.exp_pos _).le hxe (by positivity)

/-- Arithmetic core of the converse in Theorem A (`research/UniversalLengthEnvelopes.md`):
if `x ≥ exp(2n²)`, `0 < h < x^(1/(2n))`, `s ≥ x^(1/n)` and `2c ≤ s`, then
`(s - c)/h ≥ exp(n)/2`. Here `s = M_f⁻¹(x)`, `h = H(x)` and `c = |γ(0)|`. -/
theorem half_exp_le_ratio {s c h x : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hxe : Real.exp (2 * (n : ℝ) ^ 2) ≤ x) (hh : 0 < h)
    (hhx : h < x ^ (1 / (2 * (n : ℝ)))) (hs : x ^ (1 / (n : ℝ)) ≤ s) (hc : 2 * c ≤ s) :
    Real.exp (n : ℝ) / 2 ≤ (s - c) / h := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx0 : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hxe
  set t : ℝ := x ^ (1 / (2 * (n : ℝ))) with ht
  have ht0 : 0 < t := Real.rpow_pos_of_pos hx0 _
  have hsq : x ^ (1 / (n : ℝ)) = t ^ 2 := by
    rw [← Real.rpow_natCast, ht, ← Real.rpow_mul hx0.le]
    congr 1
    push_cast
    field_simp
  have hte : Real.exp (n : ℝ) ≤ t := by
    calc Real.exp (n : ℝ) = Real.exp (2 * (n : ℝ) ^ 2) ^ (1 / (2 * (n : ℝ))) := by
          rw [← Real.exp_mul]; congr 1; field_simp
      _ ≤ t := Real.rpow_le_rpow (Real.exp_pos _).le hxe (by positivity)
  have hts : t ^ 2 ≤ s := hsq ▸ hs
  have hsc : t ^ 2 / 2 ≤ s - c := by linarith
  rw [le_div_iff₀ hh]
  calc Real.exp (n : ℝ) / 2 * h ≤ t / 2 * t :=
        mul_le_mul (by linarith) hhx.le hh.le (by linarith)
    _ = t ^ 2 / 2 := by ring
    _ ≤ s - c := hsc

/-- Witness points `x_n` for a weak envelope (Theorem A); `x_0 = 1` is a dummy value. -/
noncomputable def weakPoint (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) : ℝ :=
  if h : 1 ≤ n then Classical.choose (weak_envelope_witness H hweak n h) else 1

theorem weakPoint_spec (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (2 * (n : ℝ) ^ 2) ≤ weakPoint H hweak n ∧
      H (weakPoint H hweak n) < weakPoint H hweak n ^ (1 / (2 * (n : ℝ))) := by
  unfold weakPoint
  simp only [hn, ↓reduceDIte]
  exact Classical.choose_spec (weak_envelope_witness H hweak n hn)

theorem weakPoint_pos (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) :
    0 < weakPoint H hweak n := by
  by_cases hn : 1 ≤ n
  · exact lt_of_lt_of_le (Real.exp_pos _) (weakPoint_spec H hweak hn).1
  · unfold weakPoint
    simp only [hn, ↓reduceDIte]
    exact one_pos

/-- Window radii `R_n = x_n^(1/n)` used to build `f` in Theorem A. -/
noncomputable def weakRadius (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) : ℝ :=
  weakPoint H hweak n ^ (1 / (n : ℝ))

theorem weakRadius_pos (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) (n : ℕ) :
    0 < weakRadius H hweak n :=
  Real.rpow_pos_of_pos (weakPoint_pos H hweak n) _

theorem weakRadius_pow (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    {n : ℕ} (hn : 1 ≤ n) :
    weakRadius H hweak n ^ n = weakPoint H hweak n := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  unfold weakRadius
  rw [← Real.rpow_natCast, ← Real.rpow_mul (weakPoint_pos H hweak n).le,
    one_div_mul_cancel hn0, Real.rpow_one]

/-- Radial divergence in the converse of Theorem A. For a weak envelope `H` that is positive
on `(0, ∞)`, build `f` from the window radii `R_n = x_n^(1/n)` and let `s = M_f⁻¹`. Then for
every constant `c` (later `c = |γ(0)|`), `(s(x_n) - c)/H(x_n) → ∞`. Combined with the
radial Lemma 1 (`Lγ(s) ≥ s - |γ(0)|`, `radial_length_lower_bound` below) this gives the
stated failure of any `O(H(M_f))` length bound along `s_n` (`theoremA_not_length_bound`). -/
theorem theoremA_radial_divergence (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) (c : ℝ) :
    Tendsto (fun n : ℕ =>
      ((((seriesOrderIso (weakRadius_pos H hweak)).symm
          ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) - c)
        / H (weakPoint H hweak n)) atTop atTop := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num)
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  refine tendsto_atTop_mono' atTop ?_ hexp
  have h2 : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1, h2.eventually_ge_atTop (2 * c)] with n hn hc
  obtain ⟨hxe, hHx⟩ := weakPoint_spec H hweak hn
  have hxR : ((⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) ≤
      weakRadius H hweak n ^ n := (weakRadius_pow H hweak hn).ge
  have hx1 : 1 ≤ weakPoint H hweak n := le_trans (Real.one_le_exp (by positivity)) hxe
  have hs := rpow_inv_le_seriesOrderIso_symm (weakRadius_pos H hweak) hn
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ hx1 hxR
  have hs2 := exp_two_mul_le_seriesOrderIso_symm (weakRadius_pos H hweak) hn
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ hxR hxe
  exact half_exp_le_ratio hn hxe (hHpos _ (weakPoint_pos H hweak n)) hHx hs (le_trans hc hs2)

/-- Arc-length parametrization on `[0, ∞)` (the convention of `Erdos514.PathLength`) gives the
endpoint bound `dist (γ a) (γ b) ≤ b - a` for `0 ≤ a ≤ b`. -/
theorem dist_le_of_arcLength {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
  have hh := eVariationOn.edist_le γ (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
  rw [hγ a b ha hab, edist_dist] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal, dist_nonneg, sub_nonneg.mpr hab] using h

/-- Lemma 1, first-hit form (`research/UniversalLengthEnvelopes.md`): along an arc-length path,
any time `t ≥ 0` with `|γ(t)| ≥ r` satisfies `t ≥ r - |γ(0)|`. -/
theorem sub_norm_le_of_le_norm {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    {r t : ℝ} (ht : 0 ≤ t) (hr : r ≤ ‖γ t‖) : r - ‖γ 0‖ ≤ t := by
  have hd := dist_le_of_arcLength hγ le_rfl ht
  have htri : ‖γ t‖ ≤ ‖γ 0‖ + dist (γ 0) (γ t) := by
    rw [dist_comm, dist_eq_norm]
    calc ‖γ t‖ = ‖γ 0 + (γ t - γ 0)‖ := by congr 1; ring
      _ ≤ ‖γ 0‖ + ‖γ t - γ 0‖ := norm_add_le _ _
  linarith

/-- Lemma 1, full-disc form: the measure of `{t ≥ 0 : |γ(t)| < r}` (returns included) is at
least `r - |γ(0)|` for every arc-length path `γ` and every real `r`. -/
theorem radial_length_lower_bound {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (r : ℝ) :
    ENNReal.ofReal (r - ‖γ 0‖) ≤ MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} := by
  have h0 : ENNReal.ofReal (r - ‖γ 0‖) = MeasureTheory.volume (Set.Ico (0 : ℝ) (r - ‖γ 0‖)) := by
    rw [Real.volume_Ico, sub_zero]
  rw [h0]
  refine MeasureTheory.measure_mono fun t ht => ⟨ht.1, ?_⟩
  by_contra h
  have := sub_norm_le_of_le_norm hγ ht.1 (not_lt.1 h)
  exact absurd ht.2 (not_lt.2 this)

/-- `M_f(s(x)) = x`: the inverse really inverts the positive-ray maximum modulus. -/
theorem series_seriesOrderIso_symm {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (x : Set.Ioi (0 : ℝ)) :
    series R ((seriesOrderIso hR).symm x : ℝ) = x := by
  rw [← seriesOrderIso_apply hR, OrderIso.apply_symm_apply]

/-- Converse of Theorem A, path-length form. For a weak envelope `H` positive on `(0, ∞)`, build
`f` from the window radii `R_n = x_n^(1/n)` and put `s_n = M_f⁻¹(x_n)`. Then for every
arc-length path `γ` on `[0, ∞)` and every real constant `C`, eventually in `n`
`C · H(M_f(s_n)) < |{t ≥ 0 : |γ(t)| < s_n}|`. So no bound `Lγ(r) = O(H(M_f(r)))` holds along
`r = s_n`, for any path. `M_f(s_n)` is written `series R s_n`, the circle maximum by
`isGreatest_norm_entire_sphere`. -/
theorem theoremA_not_length_bound (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * H (series (weakRadius H hweak)
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ))) <
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ <
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)} := by
  filter_upwards [(theoremA_radial_divergence H hweak hHpos ‖γ 0‖).eventually_gt_atTop
    (max C 0)] with n hn
  set s : ℝ := (((seriesOrderIso (weakRadius_pos H hweak)).symm
    ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)
  rw [series_seriesOrderIso_symm]
  have hH := hHpos _ (weakPoint_pos H hweak n)
  rw [lt_div_iff₀ hH] at hn
  have hpos : 0 < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hH.le) hn
  have hlt : C * H (weakPoint H hweak n) < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt)
    (radial_length_lower_bound hγ s)

/-- First-hit form of the same failure: eventually in `n`, every time `t ≥ 0` at which `γ`
reaches `|γ(t)| ≥ s_n` satisfies `t > C · H(M_f(s_n))`. -/
theorem theoremA_not_firstHit_bound (H : ℝ → ℝ)
    (hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      (((seriesOrderIso (weakRadius_pos H hweak)).symm
          ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ) ≤ ‖γ t‖ →
      C * H (series (weakRadius H hweak)
          (((seriesOrderIso (weakRadius_pos H hweak)).symm
            ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ)) < t := by
  filter_upwards [(theoremA_radial_divergence H hweak hHpos ‖γ 0‖).eventually_gt_atTop
    (max C 0)] with n hn t ht hst
  rw [series_seriesOrderIso_symm]
  have hH := hHpos _ (weakPoint_pos H hweak n)
  rw [lt_div_iff₀ hH] at hn
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le hlt (sub_norm_le_of_le_norm hγ ht hst)

/-- Theorem A, (3) ⇔ (4) in eventual form. For `H` eventually positive, `H x ≥ c x^α` eventually
for some `c, α > 0` iff `log H(x) / log x ≥ β` eventually for some `β > 0`. -/
theorem theoremA_three_iff_eventually_log_ratio {H : ℝ → ℝ}
    (hHpos : ∀ᶠ x : ℝ in atTop, 0 < H x) :
    (∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) ↔
      ∃ β : ℝ, 0 < β ∧ ∀ᶠ x : ℝ in atTop, β ≤ Real.log (H x) / Real.log x := by
  constructor
  · rintro ⟨c, α, hc, hα, h⟩
    refine ⟨α / 2, by positivity, ?_⟩
    have hlim : Tendsto (fun x : ℝ => Real.log c / Real.log x) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop Real.tendsto_log_atTop
    have hev : ∀ᶠ x : ℝ in atTop, -(α / 2) < Real.log c / Real.log x :=
      hlim.eventually (lt_mem_nhds (by linarith))
    filter_upwards [h, hev, eventually_gt_atTop (1 : ℝ)] with x hx hx2 hx1
    have hx0 : 0 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos hx1
    have hxa : 0 < x ^ α := Real.rpow_pos_of_pos hx0 _
    have hcx : 0 < c * x ^ α := mul_pos hc hxa
    have hlog : Real.log c + α * Real.log x ≤ Real.log (H x) := by
      rw [← Real.log_rpow hx0, ← Real.log_mul hc.ne' hxa.ne']
      exact Real.log_le_log hcx hx
    rw [le_div_iff₀ hlx]
    rw [lt_div_iff₀ hlx] at hx2
    nlinarith
  · rintro ⟨β, hβ, h⟩
    refine ⟨1, β, one_pos, hβ, ?_⟩
    filter_upwards [h, hHpos, eventually_gt_atTop (1 : ℝ)] with x hx hHx hx1
    have hx0 : 0 < x := by linarith
    have hlx : 0 < Real.log x := Real.log_pos hx1
    rw [le_div_iff₀ hlx] at hx
    rw [one_mul, ← Real.exp_log hHx, ← Real.exp_log (Real.rpow_pos_of_pos hx0 β),
      Real.log_rpow hx0]
    exact Real.exp_le_exp.2 (by linarith)

/-- Theorem A, (3) ⇔ (4), with condition (4) stated as a genuine `liminf` in `EReal` (a complete
lattice, so no junk values): for `H` eventually positive, `H x ≥ c x^α` eventually for some
`c, α > 0` iff `liminf_{x → ∞} log H(x) / log x > 0`. -/
theorem theoremA_three_iff_four {H : ℝ → ℝ} (hHpos : ∀ᶠ x : ℝ in atTop, 0 < H x) :
    (∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) ↔
      0 < liminf (fun x : ℝ => ((Real.log (H x) / Real.log x : ℝ) : EReal)) atTop := by
  rw [theoremA_three_iff_eventually_log_ratio hHpos]
  constructor
  · rintro ⟨β, hβ, h⟩
    calc (0 : EReal) < (β : EReal) := by exact_mod_cast hβ
      _ ≤ _ := le_liminf_of_le (by isBoundedDefault)
          (h.mono fun x hx => by exact_mod_cast hx)
  · intro h
    obtain ⟨β, h0β, hβl⟩ := EReal.lt_iff_exists_real_btwn.1 h
    refine ⟨β, by exact_mod_cast h0β, ?_⟩
    filter_upwards [eventually_lt_of_lt_liminf hβl] with x hx
    exact (EReal.coe_lt_coe_iff.1 hx).le

/-- Weakness (failure of (3)) is exactly `liminf_{x → ∞} log H(x) / log x ≤ 0`, as stated in
`research/UniversalLengthEnvelopes.md`. -/
theorem weak_iff_liminf_nonpos {H : ℝ → ℝ} (hHpos : ∀ᶠ x : ℝ in atTop, 0 < H x) :
    (¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x) ↔
      liminf (fun x : ℝ => ((Real.log (H x) / Real.log x : ℝ) : EReal)) atTop ≤ 0 := by
  rw [theoremA_three_iff_four hHpos, not_lt]

/-- Packaged converse of Theorem A, ¬(4) ⇒ failure of (1) on one explicit function, collecting the
pieces proved above. If `H` is positive on `(0, ∞)` and `liminf log H(x) / log x ≤ 0`, there are
positive radii `R` such that `f = entire R` is entire and not a polynomial, `M_f = series R` is
the circle maximum with `log M_f(r) ≤ (log r)²/4`, and radii `s_n → ∞` with: for every arc-length
path `γ` on `[0, ∞)` and every real `C`, eventually `C · H(M_f(s_n)) < |{t ≥ 0 : |γ(t)| < s_n}|`
and every `t ≥ 0` with `|γ(t)| ≥ s_n` has `t > C · H(M_f(s_n))`. -/
theorem theoremA_converse_of_liminf_nonpos (H : ℝ → ℝ) (hHpos : ∀ x : ℝ, 0 < x → 0 < H x)
    (h4 : liminf (fun x : ℝ => ((Real.log (H x) / Real.log x : ℝ) : EReal)) atTop ≤ 0) :
    ∃ R : ℕ → ℝ, (∀ j, 0 < R j) ∧
      Differentiable ℂ (entire R) ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z) ∧
      (∀ r : ℝ, 0 ≤ r →
        IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r)) ∧
      (∀ r : ℝ, 1 ≤ r → series R r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
      ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
        ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
            eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
          ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
            ENNReal.ofReal (C * H (series R (s n))) <
                MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ∧
              ∀ t : ℝ, 0 ≤ t → s n ≤ ‖γ t‖ → C * H (series R (s n)) < t := by
  have hweak : ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x :=
    (weak_iff_liminf_nonpos ((eventually_gt_atTop 0).mono hHpos)).2 h4
  have hR := weakRadius_pos H hweak
  refine ⟨weakRadius H hweak, hR, differentiable_entire hR,
    not_exists_polynomial_eq_entire hR, fun r hr => isGreatest_norm_entire_sphere hR hr,
    fun r hr => series_le_gaussian hR hr,
    fun n => (((seriesOrderIso (weakRadius_pos H hweak)).symm
      ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩ : Set.Ioi (0 : ℝ)) : ℝ),
    fun n => ((seriesOrderIso (weakRadius_pos H hweak)).symm
      ⟨weakPoint H hweak n, weakPoint_pos H hweak n⟩).2, ?_, ?_⟩
  · have hexp : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ))) atTop atTop :=
      Real.tendsto_exp_atTop.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)
    refine tendsto_atTop_mono' atTop ?_ hexp
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact exp_two_mul_le_seriesOrderIso_symm (weakRadius_pos H hweak) hn _
      (weakRadius_pow H hweak hn).ge (weakPoint_spec H hweak hn).1
  · intro γ hγ C
    filter_upwards [theoremA_not_length_bound H hweak hHpos hγ C,
      theoremA_not_firstHit_bound H hweak hHpos hγ C] with n h1 h2
    exact ⟨h1, h2⟩

/-! ### Theorem A, (3) ⇒ (2) ⇒ (1), relative to the weighted escape path

The classical weighted escape path (Lewis–Rossi–Weitsman 1984, Theorem 1) is not available in this
Mathlib-only file: in this repository it is the conclusion of
`Erdos514.ShortAscent.erdos514_ii_of_sublevel` (root, conditional on roadmap L15) and of
`Erdos514.TauL15.erdos514_ii` (Lean v4.36 package `experiments/tauceti-l15`). Below it enters as
the explicit hypothesis `hW`, stated with the same definitions unfolded (arc length on `[0, ∞)`,
`Continuous γ ∧ |γ| → ∞`, superpolynomial growth, and `lengthInDisc γ r ≤ δ · M_f(r)^ε`
eventually for every `ε, δ > 0`), so that `hW` has exactly the type of those conclusions. -/

-- As in the root (`Erdos514.PathLength`): `Transcendental ℂ[X] f` uses `Polynomial.algebraPi`.
attribute [local instance] Polynomial.algebraPi

/-- Maximum modulus principle on a closed disk, for the circle maximum
`⨆ z : {z // |z| = r}, |f z|` (port of `Erdos514.PathLength.norm_le_maxModulus_disk`). -/
theorem norm_le_circleMax_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) :
    ‖f z‖ ≤ ⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖ := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hne : U.Nonempty := Metric.nonempty_ball.mpr hr
  have hd : DiffContOnCl ℂ f U := hf.diffContOnCl
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
  have hwr : ‖w‖ = r := by
    simpa [U, frontier_ball (0 : ℂ) hr.ne', Metric.mem_sphere, dist_zero_right] using hw
  have hzcl : z ∈ closure U := by
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbound : BddAbove (Set.range (fun v : {v : ℂ // ‖v‖ = r} => ‖f v‖)) := by
    refine ⟨‖f w‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    apply hmax
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simp [Metric.mem_closedBall, dist_zero_right, v.property]
  exact (hmax hzcl).trans (le_ciSup hbound ⟨w, hwr⟩)

/-- If `|f| → ∞` along some path, the circle maximum `M_f(r)` tends to infinity (port of
`Erdos514.PathLength.maxModulus_tendsto_of_escape`). -/
theorem tendsto_circleMax_of_escape {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hg : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) :
    Tendsto (fun r : ℝ => ⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  obtain ⟨t, ht⟩ := (hg.eventually_ge_atTop b).exists
  filter_upwards [eventually_ge_atTop (max 1 ‖γ t‖)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  exact ht.trans (norm_le_circleMax_disk hf hr0 ((le_max_right _ _).trans hr))

/-- The analytic core of (3) ⇒ (2): if `M → ∞`, `H x ≥ c x^α` eventually, and
`L(r) ≤ δ M(r)^ε` eventually for every `ε, δ > 0`, then `L(r) = o(H(M(r)))`, i.e.
`L(r) ≤ δ H(M(r))` eventually for every `δ > 0`. -/
theorem littleO_of_power_bounds {M H : ℝ → ℝ} {L : ℝ → ENNReal}
    (hM : Tendsto M atTop atTop)
    (h3 : ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hL : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop, L r ≤ ENNReal.ofReal (δ * M r ^ ε)) :
    ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop, L r ≤ ENNReal.ofReal (δ * H (M r)) := by
  obtain ⟨c, α, hc, hα, hH⟩ := h3
  intro δ hδ
  filter_upwards [hL α hα (δ * c) (mul_pos hδ hc), hM.eventually hH] with r hr hHr
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  calc δ * c * M r ^ α = δ * (c * M r ^ α) := by ring
    _ ≤ δ * H (M r) := mul_le_mul_of_nonneg_left hHr hδ.le

/-- **Theorem A, (3) ⇒ (2), relative to the weighted escape path.** Let `hW` be the classical
weighted escape path for every transcendental entire `f` (the exact conclusion of
`Erdos514.ShortAscent.erdos514_ii_of_sublevel` / `Erdos514.TauL15.erdos514_ii`, definitions
unfolded). If `H x ≥ c x^α` eventually for some `c, α > 0`, then `H` is little-o universal on
superpolynomial escape paths: every transcendental entire `f` has an arc-length superpolynomial
escape path with `|{t ≥ 0 : |γ(t)| < r}| ≤ δ · H(M_f(r))` eventually, for every `δ > 0`,
where `M_f(r) = ⨆_{|z| = r} |f z|`. -/
theorem theoremA_three_imp_two_of_weightedPath (H : ℝ → ℝ)
    (h3 : ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hW : ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) ^ ε)) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * H (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖)) := by
  intro f hf ht
  obtain ⟨γ, harc, hesc, hpoly, hlen⟩ := hW f hf ht
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hpoly 0
  exact ⟨γ, harc, hesc, hpoly,
    littleO_of_power_bounds (tendsto_circleMax_of_escape hf hval) h3 hlen⟩

/-- **Theorem A, (3) ⇒ (1), relative to the weighted escape path.** Under the same hypotheses,
`H` is universal for full-disc path length: `|{t ≥ 0 : |γ(t)| < r}| = O(H(M_f(r)))`, with an
explicit constant (`C = 1`, from the little-o bound with `δ = 1`). -/
theorem theoremA_three_imp_one_of_weightedPath (H : ℝ → ℝ)
    (h3 : ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x)
    (hW : ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) ^ ε)) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (C * H (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖)) := by
  intro f hf ht
  obtain ⟨γ, harc, hesc, hpoly, hlen⟩ := theoremA_three_imp_two_of_weightedPath H h3 hW f hf ht
  exact ⟨γ, harc, hesc, hpoly, 1, hlen 1 one_pos⟩

/-- Theorem B upper bound: the index `k_b(x) = max ({1} ∪ {n ≥ 1 : b n ≤ x})`.
For strictly increasing `b : ℕ → ℕ`, `b n ≤ x` forces `n ≤ ⌊x⌋₊`, so `Nat.findGreatest`
over `⌊x⌋₊` computes the maximum. -/
noncomputable def menuIndex (b : ℕ → ℕ) (x : ℝ) : ℕ :=
  max 1 (Nat.findGreatest (fun n => (b n : ℝ) ≤ x) ⌊x⌋₊)

/-- Theorem B upper bound: the envelope candidate `P_b(x) = x^(1/k_b(x))`. -/
noncomputable def menuPower (b : ℕ → ℕ) (x : ℝ) : ℝ :=
  x ^ ((menuIndex b x : ℝ)⁻¹)

theorem one_le_menuIndex (b : ℕ → ℕ) (x : ℝ) : 1 ≤ menuIndex b x := le_max_left _ _

/-- If `b m ≤ x` then `m ≤ k_b(x)`. -/
theorem le_menuIndex {b : ℕ → ℕ} (hb : StrictMono b) {m : ℕ} {x : ℝ} (hx : (b m : ℝ) ≤ x) :
    m ≤ menuIndex b x := by
  have hm : m ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    exact le_trans (by exact_mod_cast hb.id_le m) hx
  exact le_trans (Nat.le_findGreatest hm hx) (le_max_right _ _)

/-- Once `x ≥ b 1`, the index is attained: `b (k_b x) ≤ x`. -/
theorem menuIndex_spec {b : ℕ → ℕ} (hb : StrictMono b) {x : ℝ} (hx : (b 1 : ℝ) ≤ x) :
    (b (menuIndex b x) : ℝ) ≤ x := by
  have h1 : 1 ≤ Nat.findGreatest (fun n => (b n : ℝ) ≤ x) ⌊x⌋₊ := by
    have hm : 1 ≤ ⌊x⌋₊ :=
      Nat.le_floor (le_trans (by exact_mod_cast hb.id_le 1) hx)
    exact Nat.le_findGreatest hm hx
  have : menuIndex b x = Nat.findGreatest (fun n => (b n : ℝ) ≤ x) ⌊x⌋₊ :=
    max_eq_right h1
  rw [this]
  exact Nat.findGreatest_spec (P := fun n => (b n : ℝ) ≤ x) (m := 1)
    (Nat.le_floor (le_trans (by exact_mod_cast hb.id_le 1) hx)) hx

/-- `k_b(x) → ∞`. -/
theorem tendsto_menuIndex {b : ℕ → ℕ} (hb : StrictMono b) :
    Tendsto (menuIndex b) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro m
  exact ⟨b m, fun x hx => le_menuIndex hb hx⟩

/-- `P_b` is subpower: for every `ε > 0`, eventually `P_b(x) ≤ x^ε`. -/
theorem menuPower_le_rpow {b : ℕ → ℕ} (hb : StrictMono b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, menuPower b x ≤ x ^ ε := by
  have hk : Tendsto (fun x => ((menuIndex b x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_menuIndex hb))
  filter_upwards [hk.eventually (gt_mem_nhds hε), eventually_ge_atTop (1 : ℝ)] with x hx hx1
  exact Real.rpow_le_rpow_of_exponent_le hx1 hx.le

/-- The comparison step of the Theorem B upper bound (`research/UniversalLengthEnvelopes.md`):
if `A(x) ≤ x^(1/n)/n` for `x ≥ q n`, and the strictly increasing `b` eventually dominates `q`,
then `A(x)/P_b(x) ≤ 1/k_b(x)` eventually, hence `A = o(P_b)`. -/
theorem tendsto_div_menuPower {A : ℝ → ℝ} {q b : ℕ → ℕ} (hb : StrictMono b)
    (hA0 : ∀ x, 0 ≤ A x)
    (hq : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (q n : ℝ) ≤ x → A x ≤ x ^ ((n : ℝ)⁻¹) / n)
    (hdom : ∀ᶠ n in atTop, q n ≤ b n) :
    Tendsto (fun x => A x / menuPower b x) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hdom
  have hk : Tendsto (fun x => ((menuIndex b x : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_menuIndex hb))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hk ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact div_nonneg (hA0 x) (Real.rpow_nonneg hx.le _)
  · filter_upwards [eventually_ge_atTop ((b (max N 1) : ℝ)), eventually_gt_atTop (0 : ℝ)]
      with x hx hx0
    set k := menuIndex b x with hkdef
    have hNk : max N 1 ≤ k := le_menuIndex hb hx
    have hb1 : (b 1 : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hb.monotone (le_max_right N 1)) hx
    have hbk : (b k : ℝ) ≤ x := menuIndex_spec hb hb1
    have hqk : (q k : ℝ) ≤ x :=
      le_trans (by exact_mod_cast hN k (le_trans (le_max_left _ _) hNk)) hbk
    have hk1 : 1 ≤ k := one_le_menuIndex b x
    have hAk := hq k hk1 x hqk
    have hP : 0 < menuPower b x := Real.rpow_pos_of_pos hx0 _
    have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
    rw [div_le_iff₀ hP]
    calc A x ≤ x ^ ((k : ℝ)⁻¹) / k := hAk
      _ = (k : ℝ)⁻¹ * menuPower b x := by
        simp only [menuPower, ← hkdef]; field_simp


/-- Theorem B upper bound: `P_b(x) ≥ 1` for `x ≥ 1`. -/
theorem one_le_menuPower (b : ℕ → ℕ) {x : ℝ} (hx : 1 ≤ x) : 1 ≤ menuPower b x :=
  Real.one_le_rpow hx (inv_nonneg.2 (Nat.cast_nonneg _))

/-- Theorem B upper bound: `P_b(x) ≤ x` for `x ≥ 1`. -/
theorem menuPower_le_self (b : ℕ → ℕ) {x : ℝ} (hx : 1 ≤ x) : menuPower b x ≤ x := by
  have hk : (1 : ℝ) ≤ menuIndex b x := by exact_mod_cast one_le_menuIndex b x
  calc menuPower b x ≤ x ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx (inv_le_one_of_one_le₀ hk)
    _ = x := Real.rpow_one x

/-- Theorem B upper bound: the nondecreasing hull `H_b(x) = sup_{1 ≤ y ≤ x} P_b(y)`
(`sSup ∅ = 0` for `x < 1`). -/
noncomputable def menuHull (b : ℕ → ℕ) (x : ℝ) : ℝ :=
  sSup (menuPower b '' Set.Icc 1 x)

theorem bddAbove_menuPower_image (b : ℕ → ℕ) (x : ℝ) :
    BddAbove (menuPower b '' Set.Icc 1 x) := by
  refine ⟨x, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  exact (menuPower_le_self b hy.1).trans hy.2

/-- `P_b(y) ≤ H_b(x)` for `1 ≤ y ≤ x`. -/
theorem menuPower_le_menuHull (b : ℕ → ℕ) {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    menuPower b y ≤ menuHull b x :=
  le_csSup (bddAbove_menuPower_image b x) ⟨y, ⟨hy, hyx⟩, rfl⟩

theorem menuHull_nonneg (b : ℕ → ℕ) (x : ℝ) : 0 ≤ menuHull b x :=
  Real.sSup_nonneg (by
    rintro _ ⟨y, hy, rfl⟩
    exact zero_le_one.trans (one_le_menuPower b hy.1))

/-- `H_b` is nondecreasing on all of `ℝ`. -/
theorem monotone_menuHull (b : ℕ → ℕ) : Monotone (menuHull b) := by
  intro x x' hxx'
  rcases lt_or_ge x 1 with hx | hx
  · have he : Set.Icc (1 : ℝ) x = ∅ := Set.Icc_eq_empty (not_le.2 hx)
    show sSup (menuPower b '' Set.Icc 1 x) ≤ menuHull b x'
    rw [he, Set.image_empty, Real.sSup_empty]
    exact menuHull_nonneg b x'
  · exact csSup_le_csSup (bddAbove_menuPower_image b x')
      ((Set.nonempty_Icc.2 hx).image _) (Set.image_mono (Set.Icc_subset_Icc_right hxx'))

/-- `H_b` is subpower: for every `ε > 0`, eventually `H_b(x) ≤ x^ε`. -/
theorem menuHull_le_rpow {b : ℕ → ℕ} (hb : StrictMono b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in atTop, menuHull b x ≤ x ^ ε := by
  obtain ⟨X, hX⟩ := eventually_atTop.1 (menuPower_le_rpow hb hε)
  have hpow : Tendsto (fun x : ℝ => x ^ ε) atTop atTop := tendsto_rpow_atTop hε
  filter_upwards [hpow.eventually (eventually_ge_atTop X), eventually_ge_atTop (1 : ℝ)]
    with x hxX hx1
  apply csSup_le ((Set.nonempty_Icc.2 hx1).image _)
  rintro _ ⟨y, ⟨hy1, hyx⟩, rfl⟩
  rcases le_total X y with hXy | hyX
  · exact (hX y hXy).trans (Real.rpow_le_rpow (zero_le_one.trans hy1) hyx hε.le)
  · exact ((menuPower_le_self b hy1).trans hyX).trans hxX

/-- If `b n ≥ exp(n²)` then `P_b(x) ≥ exp(k_b(x))` once `x ≥ b 1`
(because `k² ≤ log x`, so `log P_b(x) = log x / k ≥ k`). -/
theorem exp_menuIndex_le_menuPower {b : ℕ → ℕ} (hb : StrictMono b)
    (hexp : ∀ n : ℕ, Real.exp ((n : ℝ) ^ 2) ≤ b n) {x : ℝ} (hx : (b 1 : ℝ) ≤ x) :
    Real.exp (menuIndex b x) ≤ menuPower b x := by
  set k := menuIndex b x with hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast one_le_menuIndex b x
  have hkpos : (0 : ℝ) < k := by linarith
  have hbk : Real.exp ((k : ℝ) ^ 2) ≤ x := (hexp k).trans (menuIndex_spec hb hx)
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hbk
  have hlog : (k : ℝ) ^ 2 ≤ Real.log x := by
    rw [Real.le_log_iff_exp_le hx0]; exact hbk
  rw [menuPower, ← hk, Real.rpow_def_of_pos hx0, Real.exp_le_exp, ← div_eq_mul_inv,
    le_div_iff₀ hkpos]
  nlinarith

/-- If `b n ≥ exp(n²)` then `P_b → ∞`. -/
theorem tendsto_menuPower_atTop {b : ℕ → ℕ} (hb : StrictMono b)
    (hexp : ∀ n : ℕ, Real.exp ((n : ℝ) ^ 2) ≤ b n) :
    Tendsto (menuPower b) atTop atTop := by
  have h : Tendsto (fun x => Real.exp (menuIndex b x)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_menuIndex hb))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [eventually_ge_atTop (b 1 : ℝ)] with x hx
  exact exp_menuIndex_le_menuPower hb hexp hx

/-- If `b n ≥ exp(n²)` then the hull `H_b` diverges. -/
theorem tendsto_menuHull_atTop {b : ℕ → ℕ} (hb : StrictMono b)
    (hexp : ∀ n : ℕ, Real.exp ((n : ℝ) ^ 2) ≤ b n) :
    Tendsto (menuHull b) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ (tendsto_menuPower_atTop hb hexp)
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact menuPower_le_menuHull b hx le_rfl

/-- The comparison step for the hull: under the hypotheses of `tendsto_div_menuPower`,
`A = o(H_b)`. -/
theorem tendsto_div_menuHull {A : ℝ → ℝ} {q b : ℕ → ℕ} (hb : StrictMono b)
    (hA0 : ∀ x, 0 ≤ A x)
    (hq : ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (q n : ℝ) ≤ x → A x ≤ x ^ ((n : ℝ)⁻¹) / n)
    (hdom : ∀ᶠ n in atTop, q n ≤ b n) :
    Tendsto (fun x => A x / menuHull b x) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_div_menuPower hb hA0 hq hdom) ?_ ?_
  · filter_upwards with x
    exact div_nonneg (hA0 x) (menuHull_nonneg b x)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    exact div_le_div_of_nonneg_left (hA0 x)
      (zero_lt_one.trans_le (one_le_menuPower b hx)) (menuPower_le_menuHull b hx le_rfl)

/-- Threshold extraction: if `A = o(x^(1/n))` for every `n ≥ 1`, there are integer thresholds
`q n` with `A(x) ≤ x^(1/n)/n` for all `x ≥ q n`. -/
theorem exists_menuThreshold {A : ℝ → ℝ}
    (hA : ∀ n : ℕ, 1 ≤ n → A =o[atTop] fun x => x ^ ((n : ℝ)⁻¹)) :
    ∃ q : ℕ → ℕ, ∀ n : ℕ, 1 ≤ n → ∀ x : ℝ, (q n : ℝ) ≤ x → A x ≤ x ^ ((n : ℝ)⁻¹) / n := by
  have h : ∀ n : ℕ, ∃ X : ℕ,
      1 ≤ n → ∀ x : ℝ, (X : ℝ) ≤ x → A x ≤ x ^ ((n : ℝ)⁻¹) / n := by
    intro n
    by_cases hn : 1 ≤ n
    · have hpos : (0 : ℝ) < (n : ℝ)⁻¹ := by
        have : (0 : ℝ) < n := by exact_mod_cast hn
        positivity
      obtain ⟨X, hX⟩ :=
        eventually_atTop.1 (((hA n hn).bound hpos).and (eventually_ge_atTop (0 : ℝ)))
      refine ⟨⌈X⌉₊, fun _ x hx => ?_⟩
      obtain ⟨h1, h0⟩ := hX x ((Nat.le_ceil X).trans hx)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg h0 _)] at h1
      calc A x ≤ |A x| := le_abs_self _
        _ ≤ (n : ℝ)⁻¹ * x ^ ((n : ℝ)⁻¹) := h1
        _ = x ^ ((n : ℝ)⁻¹) / n := by rw [div_eq_inv_mul]
    · exact ⟨0, fun h => absurd h hn⟩
  choose q hq using h
  exact ⟨q, fun n hn => hq n hn⟩

/-- The integer majorant `b_h(n) = ∑_{i ≤ n} (h i + ⌈exp(i²)⌉₊ + 1)`: strictly increasing,
`b_h ≥ h` and `b_h(n) ≥ exp(n²)`. -/
noncomputable def menuMajorant (h : ℕ → ℕ) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (n + 1), (h i + ⌈Real.exp ((i : ℝ) ^ 2)⌉₊ + 1)

theorem strictMono_menuMajorant (h : ℕ → ℕ) : StrictMono (menuMajorant h) := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  simp only [menuMajorant]
  rw [Finset.sum_range_succ _ (n + 1)]
  omega

theorem term_le_menuMajorant (h : ℕ → ℕ) (n : ℕ) :
    h n + ⌈Real.exp ((n : ℝ) ^ 2)⌉₊ + 1 ≤ menuMajorant h n :=
  Finset.single_le_sum (f := fun i => h i + ⌈Real.exp ((i : ℝ) ^ 2)⌉₊ + 1)
    (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ n)

theorem le_menuMajorant (h : ℕ → ℕ) (n : ℕ) : h n ≤ menuMajorant h n := by
  have := term_le_menuMajorant h n
  omega

theorem exp_le_menuMajorant (h : ℕ → ℕ) (n : ℕ) :
    Real.exp ((n : ℝ) ^ 2) ≤ menuMajorant h n := by
  have h1 : ⌈Real.exp ((n : ℝ) ^ 2)⌉₊ ≤ menuMajorant h n := by
    have := term_le_menuMajorant h n
    omega
  exact (Nat.le_ceil _).trans (by exact_mod_cast h1)

/-- Theorem B upper bound, elementary core (`research/UniversalLengthEnvelopes.md`, "Upper
bound"), with the length function abstracted as `A`. From any dominating family
`D : ι → ℕ → ℕ` it builds the menu `i ↦ H_{b_{D i}}` (indexed by the same `ι`, so of size at
most `#ι`). Every member is nondecreasing, divergent and subpower, and every nonnegative `A`
with `A = o(x^(1/n))` for all `n ≥ 1` satisfies `A = o(H)` for some member `H`.
The substitution `A = L_γ ∘ M_f⁻¹` is carried out below, relative to the weighted
escape path `hW`. -/
theorem theoremB_upper_core {ι : Type*} {D : ι → ℕ → ℕ}
    (hD : ∀ g : ℕ → ℕ, ∃ i, ∀ᶠ n in atTop, g n ≤ D i n) :
    (∀ i, Monotone (menuHull (menuMajorant (D i))) ∧
        Tendsto (menuHull (menuMajorant (D i))) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, menuHull (menuMajorant (D i)) x ≤ x ^ ε) ∧
    ∀ A : ℝ → ℝ, (∀ x, 0 ≤ A x) →
      (∀ n : ℕ, 1 ≤ n → A =o[atTop] fun x => x ^ ((n : ℝ)⁻¹)) →
      ∃ i, Tendsto (fun x => A x / menuHull (menuMajorant (D i)) x) atTop (𝓝 0) := by
  refine ⟨fun i => ⟨monotone_menuHull _,
    tendsto_menuHull_atTop (strictMono_menuMajorant _) (exp_le_menuMajorant _),
    fun ε hε => menuHull_le_rpow (strictMono_menuMajorant _) hε⟩, ?_⟩
  intro A hA0 hA
  obtain ⟨q, hq⟩ := exists_menuThreshold hA
  obtain ⟨i, hi⟩ := hD q
  refine ⟨i, tendsto_div_menuHull (strictMono_menuMajorant _) hA0 hq ?_⟩
  filter_upwards [hi] with n hn
  exact hn.trans (le_menuMajorant _ n)

/-! ### Cardinal restatement of `theoremB_upper_core`

`dominatingSizes`, `dominatingNumber` below are a local copy of the definitions in
`Erdos514/CardinalThreshold.lean` (this file imports only Mathlib). -/

/-- Feasible sizes of dominating families (representative type of each small cardinal). -/
def dominatingSizes : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℕ → ℕ, ∀ g : ℕ → ℕ, ∃ i, ∀ᶠ n in atTop, g n ≤ H i n}

/-- The dominating number `𝔡` of `ℕ → ℕ` under eventual domination. -/
noncomputable def dominatingNumber : Cardinal.{0} := sInf dominatingSizes

theorem dominatingSizes_nonempty : dominatingSizes.Nonempty := by
  refine ⟨Cardinal.mk (ℕ → ℕ), ?_⟩
  let e : (Cardinal.mk (ℕ → ℕ)).out ≃ (ℕ → ℕ) := Cardinal.outMkEquiv
  refine ⟨fun i => e i, fun g => ⟨e.symm g, Eventually.of_forall fun n => ?_⟩⟩
  simp only [Equiv.apply_symm_apply, le_refl]

/-- Cardinal form of the Theorem B upper-bound core: there is a menu of `dominatingNumber`
many comparison functions (index type of cardinality exactly `𝔡`), each nondecreasing,
divergent and subpower, such that every nonnegative `A = o(x^(1/n))` for all `n ≥ 1`
satisfies `A = o(H)` for some member `H`. -/
theorem theoremB_upper_cardinal :
    ∃ H : dominatingNumber.out → ℝ → ℝ,
      Cardinal.mk dominatingNumber.out = dominatingNumber ∧
      (∀ i, Monotone (H i) ∧ Tendsto (H i) atTop atTop ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H i x ≤ x ^ ε) ∧
      ∀ A : ℝ → ℝ, (∀ x, 0 ≤ A x) →
        (∀ n : ℕ, 1 ≤ n → A =o[atTop] fun x => x ^ ((n : ℝ)⁻¹)) →
        ∃ i, Tendsto (fun x => A x / H i x) atTop (𝓝 0) := by
  obtain ⟨D, hD⟩ : dominatingNumber ∈ dominatingSizes := csInf_mem dominatingSizes_nonempty
  exact ⟨fun i => menuHull (menuMajorant (D i)), Cardinal.mk_out _, theoremB_upper_core hD⟩

/-! ### Unconditional Theorem B lower bound

If a family of positive weak envelopes is indexed by a type of cardinality strictly less
than `dominatingNumber`, a single sequence of window radii produces one entire
transcendental function of Gaussian growth that simultaneously defeats every member of
the family, on every arc-length escaping path, for both full-disc and first-hit length.
No monotonicity of the envelopes is assumed. -/

/-- A dominating family indexed by any small type witnesses that its cardinality lies in
`dominatingSizes`. Local copy of the corresponding `SmallMenu` argument (this file is
Mathlib-only). -/
theorem mk_mem_dominatingSizes {ι : Type} (H : ι → ℕ → ℕ)
    (hH : ∀ g : ℕ → ℕ, ∃ i, ∀ᶠ n in atTop, g n ≤ H i n) :
    Cardinal.mk ι ∈ dominatingSizes := by
  let e : (Cardinal.mk ι).out ≃ ι := Cardinal.outMkEquiv
  refine ⟨fun j => H (e j), fun g => ?_⟩
  obtain ⟨i, hi⟩ := hH g
  exact ⟨e.symm i, by simpa using hi⟩

/-- A family of integer sequences indexed by a type of cardinality strictly less than
`dominatingNumber` is not dominating. -/
theorem not_dominating_of_mk_lt {ι : Type} (H : ι → ℕ → ℕ)
    (h : Cardinal.mk ι < dominatingNumber) :
    ¬ ∀ g : ℕ → ℕ, ∃ i, ∀ᶠ n in atTop, g n ≤ H i n := fun hH =>
  (not_le_of_gt h) (csInf_le' (mk_mem_dominatingSizes H hH))

/-- Failure of domination: some `g` frequently strictly exceeds every member of the family. -/
theorem exists_frequently_lt_of_not_dominating {ι : Type} {H : ι → ℕ → ℕ}
    (h : ¬ ∀ g : ℕ → ℕ, ∃ i, ∀ᶠ n in atTop, g n ≤ H i n) :
    ∃ g : ℕ → ℕ, ∀ i, ∃ᶠ n in atTop, H i n < g n := by
  rw [not_forall] at h
  obtain ⟨g, hg⟩ := h
  refine ⟨g, fun i => ?_⟩
  have hi : ¬ ∀ᶠ n in atTop, g n ≤ H i n := fun hle => hg ⟨i, hle⟩
  exact (not_eventually.1 hi).mono fun n hn => lt_of_not_ge hn

/-- Integer sizes `h_i(n) = ⌈x_{i,n}⌉₊` of the weak-envelope witnesses (`n = 0` is a dummy). -/
noncomputable def familySize {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (i : ι) (n : ℕ) : ℕ :=
  ⌈weakPoint (F i) (hweak i) n⌉₊

theorem weakPoint_le_familySize {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (i : ι) (n : ℕ) :
    weakPoint (F i) (hweak i) n ≤ familySize F hweak i n :=
  Nat.le_ceil _

/-- From `Cardinal.mk ι < dominatingNumber`, the witness sizes `{h_i}` are not dominating. -/
theorem exists_frequently_familySize_lt {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ g : ℕ → ℕ, ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n :=
  exists_frequently_lt_of_not_dominating (not_dominating_of_mk_lt (familySize F hweak) hsmall)

/-- Simultaneous window radii: `R_n = max(g n, exp(2 n²))^(1/n)` for `n ≥ 1`, and `R_0 = 1`. -/
noncomputable def familyRadius (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  if 1 ≤ n then max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2)) ^ (1 / (n : ℝ)) else 1

theorem familyRadius_pos (g : ℕ → ℕ) (n : ℕ) : 0 < familyRadius g n := by
  unfold familyRadius
  split_ifs with hn
  · exact Real.rpow_pos_of_pos
      (lt_of_lt_of_le (Real.exp_pos _) (le_max_right _ _)) _
  · exact one_pos

theorem familyRadius_pow (g : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    familyRadius g n ^ n = max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hbase : 0 ≤ max (g n : ℝ) (Real.exp (2 * (n : ℝ) ^ 2)) :=
    le_trans (Real.exp_pos _).le (le_max_right _ _)
  unfold familyRadius
  simp only [hn, ↓reduceIte]
  rw [← Real.rpow_natCast, ← Real.rpow_mul hbase, one_div_mul_cancel hn0, Real.rpow_one]

/-- Whenever `n ≥ 1` and `h_i(n) < g n`, the witness `x_{i,n}` lies in the window
`x ≤ R_n^n`. -/
theorem weakPoint_le_familyRadius_pow {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {g : ℕ → ℕ} {i : ι} {n : ℕ} (hn : 1 ≤ n)
    (hlt : familySize F hweak i n < g n) :
    weakPoint (F i) (hweak i) n ≤ familyRadius g n ^ n := by
  have hx : weakPoint (F i) (hweak i) n ≤ (g n : ℝ) :=
    (weakPoint_le_familySize F hweak i n).trans (by exact_mod_cast Nat.le_of_lt hlt)
  rw [familyRadius_pow g hn]
  exact hx.trans (le_max_left _ _)

/-- The inverse radius attached to the `i`-th witness sequence, for a fixed radius sequence `R`. -/
noncomputable def familyInverseRadius {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (i : ι) (n : ℕ) : ℝ :=
  ((seriesOrderIso hR).symm
    ⟨weakPoint (F i) (hweak i) n, weakPoint_pos (F i) (hweak i) n⟩ : Set.Ioi (0 : ℝ))

theorem familyInverseRadius_pos {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (i : ι) (n : ℕ) :
    0 < familyInverseRadius F hweak hR i n :=
  ((seriesOrderIso hR).symm
    ⟨weakPoint (F i) (hweak i) n, weakPoint_pos (F i) (hweak i) n⟩).2

/-- Gaussian inversion: `x ≥ exp(2 n²)` forces `s(x) ≥ exp(2 √2 · n)`, independently of the
window radii. -/
theorem exp_two_sqrt_two_mul_le_familyInverseRadius {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (i : ι) {n : ℕ} (hn : 1 ≤ n) :
    Real.exp (2 * Real.sqrt 2 * (n : ℝ)) ≤ familyInverseRadius F hweak hR i n := by
  obtain ⟨hxe, _⟩ := weakPoint_spec (F i) (hweak i) hn
  have hx1 : 1 ≤ weakPoint (F i) (hweak i) n :=
    le_trans (Real.one_le_exp (by positivity)) hxe
  have hlog : 2 * (n : ℝ) ^ 2 ≤ Real.log (weakPoint (F i) (hweak i) n) := by
    rw [Real.le_log_iff_exp_le (weakPoint_pos (F i) (hweak i) n)]
    exact hxe
  have hsqrt : Real.sqrt 2 * (n : ℝ) ≤ Real.sqrt (Real.log (weakPoint (F i) (hweak i) n)) := by
    have h2n : 0 ≤ 2 * (n : ℝ) ^ 2 := by positivity
    have := Real.sqrt_le_sqrt hlog
    rwa [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2), Real.sqrt_sq (Nat.cast_nonneg n)] at this
  refine le_trans ?_ (exp_two_sqrt_log_le_seriesOrderIso_symm hR
    ⟨weakPoint (F i) (hweak i) n, weakPoint_pos (F i) (hweak i) n⟩ hx1)
  exact Real.exp_le_exp.2 (by nlinarith)

/-- The inverse radii attached to any weak-envelope witness sequence tend to infinity. -/
theorem tendsto_familyInverseRadius_atTop {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (i : ι) :
    Tendsto (familyInverseRadius F hweak hR i) atTop atTop := by
  have hexp : Tendsto (fun n : ℕ => Real.exp (2 * Real.sqrt 2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity : (0 : ℝ) < 2 * Real.sqrt 2))
  refine tendsto_atTop_mono' atTop ?_ hexp
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact exp_two_sqrt_two_mul_le_familyInverseRadius F hweak hR i hn

/-- On a window index, the inverse radius satisfies the same lower bounds as in Theorem A:
`s_{i,n} ≥ x_{i,n}^{1/n} ≥ exp(2 n)`. -/
theorem familyInverseRadius_window {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {g : ℕ → ℕ} {i : ι} {n : ℕ} (hn : 1 ≤ n)
    (hlt : familySize F hweak i n < g n) :
    weakPoint (F i) (hweak i) n ^ (1 / (n : ℝ)) ≤
        familyInverseRadius F hweak (familyRadius_pos g) i n ∧
      Real.exp (2 * (n : ℝ)) ≤ familyInverseRadius F hweak (familyRadius_pos g) i n := by
  obtain ⟨hxe, _⟩ := weakPoint_spec (F i) (hweak i) hn
  have hx1 : 1 ≤ weakPoint (F i) (hweak i) n :=
    le_trans (Real.one_le_exp (by positivity)) hxe
  have hxR : ((⟨weakPoint (F i) (hweak i) n, weakPoint_pos (F i) (hweak i) n⟩ :
      Set.Ioi (0 : ℝ)) : ℝ) ≤ familyRadius g n ^ n :=
    weakPoint_le_familyRadius_pow F hweak hn hlt
  exact ⟨rpow_inv_le_seriesOrderIso_symm (familyRadius_pos g) hn _ hx1 hxR,
    exp_two_mul_le_seriesOrderIso_symm (familyRadius_pos g) hn _ hxR hxe⟩

/-- Radial ratio on a window index: `(s_{i,n} - c) / F_i(x_{i,n}) ≥ exp(n)/2` once
`2 c ≤ s_{i,n}`. Same arithmetic as `half_exp_le_ratio`. -/
theorem family_half_exp_le_ratio {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hFpos : ∀ i, ∀ x : ℝ, 0 < x → 0 < F i x)
    {g : ℕ → ℕ} {i : ι} {n : ℕ} (hn : 1 ≤ n)
    (hlt : familySize F hweak i n < g n) {c : ℝ}
    (hc : 2 * c ≤ familyInverseRadius F hweak (familyRadius_pos g) i n) :
    Real.exp (n : ℝ) / 2 ≤
      (familyInverseRadius F hweak (familyRadius_pos g) i n - c) /
        F i (weakPoint (F i) (hweak i) n) := by
  obtain ⟨hxe, hFx⟩ := weakPoint_spec (F i) (hweak i) hn
  obtain ⟨hs, _⟩ := familyInverseRadius_window F hweak hn hlt
  exact half_exp_le_ratio hn hxe (hFpos i _ (weakPoint_pos (F i) (hweak i) n)) hFx hs hc

/-- For every index `i` and every constant `c`, the radial ratio is frequently arbitrarily
large: `limsup_n (s_{i,n} - c) / F_i(M_f(s_{i,n})) = +∞`. -/
theorem theoremB_lower_ratio_frequently {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hFpos : ∀ i, ∀ x : ℝ, 0 < x → 0 < F i x)
    {g : ℕ → ℕ} (hg : ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n)
    (i : ι) (c M : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      M < (familyInverseRadius F hweak (familyRadius_pos g) i n - c) /
        F i (series (familyRadius g) (familyInverseRadius F hweak (familyRadius_pos g) i n)) := by
  have h2 : Tendsto (fun n : ℕ => Real.exp (2 * (n : ℝ))) atTop atTop :=
    Real.tendsto_exp_atTop.comp
      (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop)
  have hexp : Tendsto (fun n : ℕ => Real.exp (n : ℝ) / 2) atTop atTop :=
    Tendsto.atTop_div_const (by norm_num)
      (Real.tendsto_exp_atTop.comp tendsto_natCast_atTop_atTop)
  have hev : ∀ᶠ n : ℕ in atTop,
      1 ≤ n ∧ 2 * c ≤ Real.exp (2 * (n : ℝ)) ∧ M < Real.exp (n : ℝ) / 2 := by
    filter_upwards [eventually_ge_atTop 1, h2.eventually_ge_atTop (2 * c),
      hexp.eventually_gt_atTop M] with n hn hc hM
    exact ⟨hn, hc, hM⟩
  refine ((hg i).and_eventually hev).mono fun n hn => ?_
  obtain ⟨hlt, hn1, hc, hM⟩ := hn
  have hs2 := (familyInverseRadius_window F hweak hn1 hlt).2
  have hratio := family_half_exp_le_ratio F hweak hFpos hn1 hlt (le_trans hc hs2)
  have hser : series (familyRadius g) (familyInverseRadius F hweak (familyRadius_pos g) i n) =
      weakPoint (F i) (hweak i) n :=
    series_seriesOrderIso_symm (familyRadius_pos g) _
  rw [hser]
  exact hM.trans_le hratio

/-- Full-disc length form: for every index, every arc-length path and every constant `C`,
there are infinitely many witness radii at which the length exceeds `C · F_i(M_f)`. -/
theorem theoremB_lower_not_length_bound {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hFpos : ∀ i, ∀ x : ℝ, 0 < x → 0 < F i x)
    {g : ℕ → ℕ} (hg : ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n)
    (i : ι) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * F i (series (familyRadius g)
          (familyInverseRadius F hweak (familyRadius_pos g) i n))) <
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ <
          familyInverseRadius F hweak (familyRadius_pos g) i n} := by
  refine (theoremB_lower_ratio_frequently F hweak hFpos hg i ‖γ 0‖ (max C 0)).mono fun n hn => ?_
  set s : ℝ := familyInverseRadius F hweak (familyRadius_pos g) i n
  have hser : series (familyRadius g) s = weakPoint (F i) (hweak i) n :=
    series_seriesOrderIso_symm (familyRadius_pos g) _
  rw [hser] at hn ⊢
  have hH := hFpos i _ (weakPoint_pos (F i) (hweak i) n)
  rw [lt_div_iff₀ hH] at hn
  have hpos : 0 < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hH.le) hn
  have hlt : C * F i (weakPoint (F i) (hweak i) n) < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt)
    (radial_length_lower_bound hγ s)

/-- First-hit form of the same simultaneous failure. -/
theorem theoremB_lower_not_firstHit_bound {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hFpos : ∀ i, ∀ x : ℝ, 0 < x → 0 < F i x)
    {g : ℕ → ℕ} (hg : ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n)
    (i : ι) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∃ᶠ n : ℕ in atTop, ∀ t : ℝ, 0 ≤ t →
      familyInverseRadius F hweak (familyRadius_pos g) i n ≤ ‖γ t‖ →
      C * F i (series (familyRadius g)
          (familyInverseRadius F hweak (familyRadius_pos g) i n)) < t := by
  refine (theoremB_lower_ratio_frequently F hweak hFpos hg i ‖γ 0‖ (max C 0)).mono
    fun n hn t ht hst => ?_
  set s : ℝ := familyInverseRadius F hweak (familyRadius_pos g) i n
  have hser : series (familyRadius g) s = weakPoint (F i) (hweak i) n :=
    series_seriesOrderIso_symm (familyRadius_pos g) _
  rw [hser] at hn ⊢
  have hH := hFpos i _ (weakPoint_pos (F i) (hweak i) n)
  rw [lt_div_iff₀ hH] at hn
  have hlt := lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  exact lt_of_lt_of_le hlt (sub_norm_le_of_le_norm hγ ht hst)

/-- Combined path form: the same frequent indices witness both the full-disc and the
first-hit length failures. -/
theorem theoremB_lower_path_frequently {ι : Type} (F : ι → ℝ → ℝ)
    (hweak : ∀ i, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hFpos : ∀ i, ∀ x : ℝ, 0 < x → 0 < F i x)
    {g : ℕ → ℕ} (hg : ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n)
    (i : ι) {γ : ℝ → ℂ}
    (hγ : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a))
    (C : ℝ) :
    ∃ᶠ n : ℕ in atTop,
      ENNReal.ofReal (C * F i (series (familyRadius g)
          (familyInverseRadius F hweak (familyRadius_pos g) i n))) <
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ <
          familyInverseRadius F hweak (familyRadius_pos g) i n} ∧
      ∀ t : ℝ, 0 ≤ t →
        familyInverseRadius F hweak (familyRadius_pos g) i n ≤ ‖γ t‖ →
        C * F i (series (familyRadius g)
          (familyInverseRadius F hweak (familyRadius_pos g) i n)) < t := by
  refine (theoremB_lower_ratio_frequently F hweak hFpos hg i ‖γ 0‖ (max C 0)).mono fun n hn => ?_
  set s : ℝ := familyInverseRadius F hweak (familyRadius_pos g) i n
  have hser : series (familyRadius g) s = weakPoint (F i) (hweak i) n :=
    series_seriesOrderIso_symm (familyRadius_pos g) _
  rw [hser] at hn ⊢
  have hH := hFpos i _ (weakPoint_pos (F i) (hweak i) n)
  rw [lt_div_iff₀ hH] at hn
  have hpos : 0 < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_nonneg (le_max_right _ _) hH.le) hn
  have hlt : C * F i (weakPoint (F i) (hweak i) n) < s - ‖γ 0‖ :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_left _ _) hH.le) hn
  refine ⟨lt_of_lt_of_le ((ENNReal.ofReal_lt_ofReal_iff hpos).2 hlt)
      (radial_length_lower_bound hγ s), ?_⟩
  intro t ht hst
  exact lt_of_lt_of_le hlt (sub_norm_le_of_le_norm hγ ht hst)

/-- Theorem B lower bound from a frequently escaping integer sequence `g`. The radii
`familyRadius g` produce one entire function that defeats every weak envelope of the family. -/
theorem theoremB_lower_of_not_dominating {ι : Type} (F : ι → ℝ → ℝ)
    (hFpos : ∀ i : ι, ∀ x : ℝ, 0 < x → 0 < F i x)
    (hweak : ∀ i : ι, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    {g : ℕ → ℕ} (hg : ∀ i, ∃ᶠ n in atTop, familySize F hweak i n < g n) :
    (∀ j, 0 < familyRadius g j) ∧
      Differentiable ℂ (entire (familyRadius g)) ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z, entire (familyRadius g) z = p.eval z) ∧
      (∀ r : ℝ, 0 ≤ r →
        IsGreatest ((fun z => ‖entire (familyRadius g) z‖) '' Metric.sphere (0 : ℂ) r)
          (series (familyRadius g) r)) ∧
      (∀ r : ℝ, 1 ≤ r → series (familyRadius g) r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
      ∀ i : ι,
        (∀ n, 0 < familyInverseRadius F hweak (familyRadius_pos g) i n) ∧
        Tendsto (familyInverseRadius F hweak (familyRadius_pos g) i) atTop atTop ∧
        (∀ c M : ℝ, ∃ᶠ n : ℕ in atTop,
          M < (familyInverseRadius F hweak (familyRadius_pos g) i n - c) /
            F i (series (familyRadius g)
              (familyInverseRadius F hweak (familyRadius_pos g) i n))) ∧
        ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
            eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
          ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
            ENNReal.ofReal (C * F i (series (familyRadius g)
                (familyInverseRadius F hweak (familyRadius_pos g) i n))) <
                MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ <
                  familyInverseRadius F hweak (familyRadius_pos g) i n} ∧
              ∀ t : ℝ, 0 ≤ t →
                familyInverseRadius F hweak (familyRadius_pos g) i n ≤ ‖γ t‖ →
                C * F i (series (familyRadius g)
                  (familyInverseRadius F hweak (familyRadius_pos g) i n)) < t := by
  have hR := familyRadius_pos g
  refine ⟨hR, differentiable_entire hR, not_exists_polynomial_eq_entire hR,
    fun r hr => isGreatest_norm_entire_sphere hR hr, fun r hr => series_le_gaussian hR hr, ?_⟩
  intro i
  refine ⟨familyInverseRadius_pos F hweak hR i, tendsto_familyInverseRadius_atTop F hweak hR i,
    fun c M => theoremB_lower_ratio_frequently F hweak hFpos hg i c M, ?_⟩
  intro γ hγ C
  exact theoremB_lower_path_frequently F hweak hFpos hg i hγ C

/-- Unconditional Theorem B lower bound, core form. A family of positive weak envelopes
indexed by a type of cardinality strictly less than `dominatingNumber` is simultaneously
defeated by one entire transcendental function of Gaussian growth. -/
theorem theoremB_lower_core {ι : Type} (F : ι → ℝ → ℝ)
    (hFpos : ∀ i : ι, ∀ x : ℝ, 0 < x → 0 < F i x)
    (hweak : ∀ i : ι, ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ F i x)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ R : ℕ → ℝ, (∀ j, 0 < R j) ∧
      Differentiable ℂ (entire R) ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z) ∧
      (∀ r : ℝ, 0 ≤ r →
        IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r)) ∧
      (∀ r : ℝ, 1 ≤ r → series R r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
      ∀ i : ι, ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
        (∀ c M : ℝ, ∃ᶠ n : ℕ in atTop, M < (s n - c) / F i (series R (s n))) ∧
        ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
            eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
          ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
            ENNReal.ofReal (C * F i (series R (s n))) <
                MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ∧
              ∀ t : ℝ, 0 ≤ t → s n ≤ ‖γ t‖ → C * F i (series R (s n)) < t := by
  obtain ⟨g, hg⟩ := exists_frequently_familySize_lt F hweak hsmall
  have hR := familyRadius_pos g
  refine ⟨familyRadius g, hR, differentiable_entire hR, not_exists_polynomial_eq_entire hR,
    fun r hr => isGreatest_norm_entire_sphere hR hr, fun r hr => series_le_gaussian hR hr, ?_⟩
  intro i
  refine ⟨familyInverseRadius F hweak hR i, familyInverseRadius_pos F hweak hR i,
    tendsto_familyInverseRadius_atTop F hweak hR i,
    fun c M => theoremB_lower_ratio_frequently F hweak hFpos hg i c M, ?_⟩
  intro γ hγ C
  exact theoremB_lower_path_frequently F hweak hFpos hg i hγ C

/-- Packaged Theorem B lower bound, `liminf` form. If every `F i` is positive on `(0, ∞)`
and `liminf log (F i x) / log x ≤ 0`, and the index type has cardinality strictly less than
`dominatingNumber`, the same simultaneous defeat holds. -/
theorem theoremB_lower_cardinal {ι : Type} (F : ι → ℝ → ℝ)
    (hFpos : ∀ i : ι, ∀ x : ℝ, 0 < x → 0 < F i x)
    (h4 : ∀ i : ι,
      liminf (fun x : ℝ => ((Real.log (F i x) / Real.log x : ℝ) : EReal)) atTop ≤ 0)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ R : ℕ → ℝ, (∀ j, 0 < R j) ∧
      Differentiable ℂ (entire R) ∧
      (¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z) ∧
      (∀ r : ℝ, 0 ≤ r →
        IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r)) ∧
      (∀ r : ℝ, 1 ≤ r → series R r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
      ∀ i : ι, ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
        (∀ c M : ℝ, ∃ᶠ n : ℕ in atTop, M < (s n - c) / F i (series R (s n))) ∧
        ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
            eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
          ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
            ENNReal.ofReal (C * F i (series R (s n))) <
                MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ∧
              ∀ t : ℝ, 0 ≤ t → s n ≤ ‖γ t‖ → C * F i (series R (s n)) < t :=
  theoremB_lower_core F hFpos
    (fun i => (weak_iff_liminf_nonpos ((eventually_gt_atTop 0).mono (hFpos i))).2 (h4 i))
    hsmall

/-! ### Theorem B upper bound: substitution `A = L_γ ∘ M_f⁻¹`, relative to `hW`

No strict monotonicity of the circle maximum and no explicit inverse are used.
For an escaping path `γ` and entire `f`, write `L_γ(r)` for the full-disc length and
`M_f(r)` for the circle maximum. The comparison function is the running supremum
`A(x) = sup { L_γ(r) : r ≥ 0, M_f(r) ≤ x }`. Spatial escape makes `L_γ(r)` finite
and monotone, and `M_f(r) → ∞` makes the supremum finite. The weighted little-o
power bounds on `L_γ` then give `A = o(x^(1/n))` for every `n ≥ 1`, so
`theoremB_upper_cardinal` supplies a menu member with `A = o(H)`. Substituting
`x = M_f(r)` yields the little-o length bound. The menu is independent of `f`.

`menuHull` is `0` for `x < 1`, so the constructed envelopes are eventually
positive (`H → ∞`) rather than positive on all of `(0, ∞)`. -/

/-- Full-disc length `L_γ(r) = |{t ≥ 0 : |γ(t)| < r}|`. -/
noncomputable def pathLength (γ : ℝ → ℂ) (r : ℝ) : ENNReal :=
  MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

/-- Circle maximum `M_f(r) = ⨆_{|w| = r} |f w|`. -/
noncomputable def circleMax (f : ℂ → ℂ) (r : ℝ) : ℝ :=
  ⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖

theorem circleMax_nonneg (f : ℂ → ℂ) (r : ℝ) : 0 ≤ circleMax f r :=
  Real.sSup_nonneg fun _ ⟨_, hw⟩ => hw ▸ norm_nonneg _

theorem monotone_pathLength (γ : ℝ → ℂ) : Monotone (pathLength γ) := by
  intro r r' hrr'
  exact MeasureTheory.measure_mono fun t ht => ⟨ht.1, ht.2.trans_le hrr'⟩

/-- Spatial escape makes the full-disc length finite: `{t ≥ 0 : |γ(t)| < r}` is
contained in a compact interval. -/
theorem pathLength_ne_top_of_escape {γ : ℝ → ℂ}
    (hesc : Tendsto (fun t => ‖γ t‖) atTop atTop) (r : ℝ) :
    pathLength γ r ≠ ⊤ := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hesc.eventually_ge_atTop r)
  let T' : ℝ := max T 0
  have hsub : {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ⊆ Set.Icc 0 T' := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    by_contra hgt
    have htT : T ≤ t := (le_max_left T 0).trans (not_le.1 hgt).le
    exact (not_le.2 ht.2) (hT t htT)
  have hfin : MeasureTheory.volume (Set.Icc (0 : ℝ) T') ≠ ⊤ := by
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  exact ne_top_of_le_ne_top hfin (MeasureTheory.measure_mono hsub)

/-- The comparison function `A(x) = sup { L_γ(r).toReal : r ≥ 0, M_f(r) ≤ x }`. -/
noncomputable def lengthEnvelope (γ : ℝ → ℂ) (f : ℂ → ℂ) (x : ℝ) : ℝ :=
  sSup {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ circleMax f r ≤ x ∧ y = (pathLength γ r).toReal}

theorem bddAbove_lengthEnvelope_set {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hesc : Tendsto (fun t => ‖γ t‖) atTop atTop)
    (hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) (x : ℝ) :
    BddAbove {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ circleMax f r ≤ x ∧ y = (pathLength γ r).toReal} := by
  have hM : Tendsto (circleMax f) atTop atTop := tendsto_circleMax_of_escape hf hval
  obtain ⟨R1, hR1⟩ := eventually_atTop.1 (hM.eventually_gt_atTop x)
  let R : ℝ := max R1 0
  refine ⟨(pathLength γ R).toReal, ?_⟩
  rintro y ⟨r, hr0, hMr, rfl⟩
  have hrR : r ≤ R := by
    by_contra h
    have hR1r : R1 ≤ r := (le_max_left R1 0).trans (not_le.1 h).le
    exact (not_le.2 (hR1 r hR1r)) hMr
  exact ENNReal.toReal_mono (pathLength_ne_top_of_escape hesc R) (monotone_pathLength γ hrR)

theorem lengthEnvelope_nonneg (γ : ℝ → ℂ) (f : ℂ → ℂ) (x : ℝ) :
    0 ≤ lengthEnvelope γ f x :=
  Real.sSup_nonneg fun y hy => by
    obtain ⟨r, -, -, rfl⟩ := hy
    exact ENNReal.toReal_nonneg

theorem pathLength_toReal_le_lengthEnvelope {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hesc : Tendsto (fun t => ‖γ t‖) atTop atTop)
    (hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) {r : ℝ} (hr : 0 ≤ r) :
    (pathLength γ r).toReal ≤ lengthEnvelope γ f (circleMax f r) :=
  le_csSup (bddAbove_lengthEnvelope_set hf hesc hval _) ⟨r, hr, le_rfl, rfl⟩

/-- Weighted little-o power bounds on `L_γ` imply the same little-o bounds on `A`. -/
theorem lengthEnvelope_eventually_le_mul_rpow {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hesc : Tendsto (fun t => ‖γ t‖) atTop atTop)
    (hlen : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      pathLength γ r ≤ ENNReal.ofReal (δ * circleMax f r ^ ε))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∀ᶠ x in atTop, lengthEnvelope γ f x ≤ δ * x ^ ε := by
  obtain ⟨R0, hR0⟩ := eventually_atTop.1 (hlen ε hε (δ / 2) (half_pos hδ))
  let R0' : ℝ := max R0 0
  let C : ℝ := (pathLength γ R0').toReal
  have hδ2 : 0 < δ / 2 := half_pos hδ
  have hpow : Tendsto (fun x : ℝ => x ^ ε) atTop atTop := tendsto_rpow_atTop hε
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      hpow.eventually_ge_atTop (C / (δ / 2))] with x hx1 hxpow
  have hx0 : 0 ≤ x := zero_le_one.trans hx1
  have hxε : 0 ≤ x ^ ε := Real.rpow_nonneg hx0 _
  have hC : C ≤ (δ / 2) * x ^ ε := by
    have := mul_le_mul_of_nonneg_left hxpow hδ2.le
    rwa [mul_div_cancel₀ C hδ2.ne'] at this
  let S : Set ℝ :=
    {y : ℝ | ∃ r : ℝ, 0 ≤ r ∧ circleMax f r ≤ x ∧ y = (pathLength γ r).toReal}
  change sSup S ≤ δ * x ^ ε
  rcases S.eq_empty_or_nonempty with hE | hNE
  · rw [hE, Real.sSup_empty]
    exact mul_nonneg hδ.le hxε
  · refine csSup_le hNE ?_
    rintro y ⟨r, hr0, hMx, rfl⟩
    by_cases hrR : r ≤ R0'
    · have hyC : (pathLength γ r).toReal ≤ C :=
        ENNReal.toReal_mono (pathLength_ne_top_of_escape hesc R0')
          (monotone_pathLength γ hrR)
      have hhalf : (δ / 2) * x ^ ε ≤ δ * x ^ ε :=
        mul_le_mul_of_nonneg_right (by linarith) hxε
      exact hyC.trans (hC.trans hhalf)
    · have hrR0 : R0 ≤ r := (le_max_left R0 0).trans (not_le.1 hrR).le
      have hLr := hR0 r hrR0
      have hM0 : 0 ≤ circleMax f r := circleMax_nonneg f r
      have hnn : 0 ≤ (δ / 2) * circleMax f r ^ ε :=
        mul_nonneg hδ2.le (Real.rpow_nonneg hM0 _)
      have hto : (pathLength γ r).toReal ≤ (δ / 2) * circleMax f r ^ ε := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hLr
        rwa [ENNReal.toReal_ofReal hnn] at this
      have hlepow : circleMax f r ^ ε ≤ x ^ ε := Real.rpow_le_rpow hM0 hMx hε.le
      have hhalf : (δ / 2) * x ^ ε ≤ δ * x ^ ε :=
        mul_le_mul_of_nonneg_right (by linarith) hxε
      calc (pathLength γ r).toReal
          ≤ (δ / 2) * circleMax f r ^ ε := hto
        _ ≤ (δ / 2) * x ^ ε := mul_le_mul_of_nonneg_left hlepow hδ2.le
        _ ≤ δ * x ^ ε := hhalf

theorem lengthEnvelope_isLittleO {f : ℂ → ℂ} {γ : ℝ → ℂ}
    (hesc : Tendsto (fun t => ‖γ t‖) atTop atTop)
    (hlen : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      pathLength γ r ≤ ENNReal.ofReal (δ * circleMax f r ^ ε))
    {n : ℕ} (hn : 1 ≤ n) :
    lengthEnvelope γ f =o[atTop] fun x => x ^ ((n : ℝ)⁻¹) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hε : 0 < (n : ℝ)⁻¹ := inv_pos.2 hn0
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [lengthEnvelope_eventually_le_mul_rpow hesc hlen hε hc,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  have hA := lengthEnvelope_nonneg γ f x
  have hp : 0 ≤ x ^ ((n : ℝ)⁻¹) := Real.rpow_nonneg hx0 _
  simpa [Real.norm_eq_abs, abs_of_nonneg hA, abs_of_nonneg hp] using hx

/-- A subpower envelope cannot eventually dominate a positive multiple of a
positive power, so it is weak. -/
theorem subpower_imp_weak {H : ℝ → ℝ}
    (hH : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H x ≤ x ^ ε) :
    ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x := by
  rintro ⟨c, α, hc, hα, hle⟩
  have hα2 : 0 < α / 2 := half_pos hα
  have hpow : Tendsto (fun x : ℝ => x ^ (α / 2)) atTop atTop := tendsto_rpow_atTop hα2
  have hdiv : ∀ᶠ x : ℝ in atTop, c * x ^ (α / 2) ≤ 1 := by
    filter_upwards [hle, hH (α / 2) hα2, eventually_gt_atTop (0 : ℝ)] with x hx hxH hx0
    have hxα : 0 < x ^ (α / 2) := Real.rpow_pos_of_pos hx0 _
    have hsum : x ^ α = x ^ (α / 2) * x ^ (α / 2) := by
      rw [← Real.rpow_add hx0, add_halves]
    have : c * x ^ (α / 2) * x ^ (α / 2) ≤ x ^ (α / 2) := by
      calc c * x ^ (α / 2) * x ^ (α / 2)
          = c * x ^ α := by rw [hsum]; ring
        _ ≤ H x := hx
        _ ≤ x ^ (α / 2) := hxH
    exact (mul_le_mul_iff_of_pos_right hxα).1 (by simpa [mul_assoc] using this)
  obtain ⟨x, hx, hx1⟩ :=
    ((hpow.eventually_gt_atTop (1 / c)).and hdiv).exists
  have : 1 < c * x ^ (α / 2) := by
    rwa [div_lt_iff₀ hc, mul_comm] at hx
  exact (not_le.2 this) hx1

/-- **Theorem B upper bound, relative to the weighted escape path.** Let `hW` be
the same weighted-escape hypothesis as in `theoremA_three_imp_two_of_weightedPath`.
There is a menu of cardinality `dominatingNumber` whose members are nondecreasing,
divergent, subpower and eventually positive, such that every transcendental entire
`f` has a member `H i` and an arc-length superpolynomial escape path with
`|{t ≥ 0 : |γ(t)| < r}| ≤ δ · H i (M_f(r))` eventually, for every `δ > 0`.
The menu is independent of `f`. This does not claim `hW` unconditionally. -/
theorem theoremB_upper_of_weightedPath
    (hW : ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) ^ ε)) :
    ∃ H : dominatingNumber.out → ℝ → ℝ,
      Cardinal.mk dominatingNumber.out = dominatingNumber ∧
      (∀ i, Monotone (H i) ∧ Tendsto (H i) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H i x ≤ x ^ ε) ∧
        ∀ᶠ x in atTop, 0 < H i x) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
        ∃ i : dominatingNumber.out, ∃ γ : ℝ → ℂ,
          (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
          (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
          ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
            MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
              ENNReal.ofReal (δ * H i (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖)) := by
  obtain ⟨H, hcard, hH, hcore⟩ := theoremB_upper_cardinal
  refine ⟨H, hcard, fun i => ⟨(hH i).1, (hH i).2.1, (hH i).2.2,
    (hH i).2.1.eventually_gt_atTop 0⟩, ?_⟩
  intro f hf ht
  obtain ⟨γ, harc, hesc, hpoly, hlen⟩ := hW f hf ht
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hpoly 0
  have hM : Tendsto (circleMax f) atTop atTop := tendsto_circleMax_of_escape hf hval
  have hlen' : ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      pathLength γ r ≤ ENNReal.ofReal (δ * circleMax f r ^ ε) := by
    intro ε hε δ hδ
    simpa [pathLength, circleMax] using hlen ε hε δ hδ
  let A : ℝ → ℝ := lengthEnvelope γ f
  have hA0 : ∀ x, 0 ≤ A x := lengthEnvelope_nonneg γ f
  have hAo : ∀ n : ℕ, 1 ≤ n → A =o[atTop] fun x => x ^ ((n : ℝ)⁻¹) :=
    fun n hn => lengthEnvelope_isLittleO hesc.2 hlen' hn
  obtain ⟨i, hi⟩ := hcore A hA0 hAo
  refine ⟨i, γ, harc, hesc, hpoly, ?_⟩
  intro δ hδ
  have hHpos : ∀ᶠ x : ℝ in atTop, 0 < H i x := (hH i).2.1.eventually_gt_atTop 0
  have hAle : ∀ᶠ x : ℝ in atTop, A x ≤ δ * H i x := by
    filter_upwards [hi.eventually (Iio_mem_nhds hδ), hHpos] with x hx hpos
    exact ((div_lt_iff₀ hpos).1 hx).le
  filter_upwards [hM.eventually hAle, eventually_ge_atTop (0 : ℝ),
      hM.eventually hHpos] with r hA hr0 hHp
  have hL : (pathLength γ r).toReal ≤ A (circleMax f r) :=
    pathLength_toReal_le_lengthEnvelope hf hesc.2 hval hr0
  have hfin : pathLength γ r ≠ ⊤ := pathLength_ne_top_of_escape hesc.2 r
  have hnn : 0 ≤ δ * H i (circleMax f r) := mul_nonneg hδ.le hHp.le
  change pathLength γ r ≤ ENNReal.ofReal (δ * H i (circleMax f r))
  rw [← ENNReal.ofReal_toReal hfin]
  exact ENNReal.ofReal_le_ofReal (hL.trans hA)

/-- Exact cardinal threshold for universal weak/subpower length-envelope menus,
relative to the weighted escape path `hW`. Under `hW`, a menu of size
`dominatingNumber` consisting of nondecreasing divergent subpower (hence weak)
envelopes is little-o universal. Unconditionally, every family of positive weak
envelopes of cardinality strictly less than `dominatingNumber` fails to be
O-universal: one entire function of Gaussian growth simultaneously defeats every
member, on every arc-length path. This keeps `hW` as a hypothesis on the upper
side and does not claim that Erdős #514 is solved. -/
theorem theoremB_cardinal_threshold_of_weightedPath
    (hW : ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) ^ ε)) :
    (∃ H : dominatingNumber.out → ℝ → ℝ,
      Cardinal.mk dominatingNumber.out = dominatingNumber ∧
      (∀ i, Monotone (H i) ∧ Tendsto (H i) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H i x ≤ x ^ ε) ∧
        (∀ᶠ x in atTop, 0 < H i x) ∧
        ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H i x) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
        ∃ i : dominatingNumber.out, ∃ γ : ℝ → ℂ,
          (∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
          (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
          ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
            MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
              ENNReal.ofReal (δ * H i (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖))) ∧
    ∀ {ι : Type} (F : ι → ℝ → ℝ),
      (∀ i : ι, ∀ x : ℝ, 0 < x → 0 < F i x) →
      (∀ i : ι,
        liminf (fun x : ℝ => ((Real.log (F i x) / Real.log x : ℝ) : EReal)) atTop ≤ 0) →
      Cardinal.mk ι < dominatingNumber →
      ∃ R : ℕ → ℝ, (∀ j, 0 < R j) ∧
        Differentiable ℂ (entire R) ∧
        (¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z) ∧
        (∀ r : ℝ, 0 ≤ r →
          IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r)) ∧
        (∀ r : ℝ, 1 ≤ r → series R r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
        ∀ i : ι, ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
          (∀ c M : ℝ, ∃ᶠ n : ℕ in atTop, M < (s n - c) / F i (series R (s n))) ∧
          ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
              eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
            ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
              ENNReal.ofReal (C * F i (series R (s n))) <
                  MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ∧
                ∀ t : ℝ, 0 ≤ t → s n ≤ ‖γ t‖ → C * F i (series R (s n)) < t := by
  obtain ⟨H, hcard, hH, huniv⟩ := theoremB_upper_of_weightedPath hW
  refine ⟨⟨H, hcard, fun i => ⟨(hH i).1, (hH i).2.1, (hH i).2.2.1, (hH i).2.2.2,
    subpower_imp_weak (hH i).2.2.1⟩, huniv⟩, ?_⟩
  intro ι F hFpos h4 hsmall
  exact theoremB_lower_cardinal F hFpos h4 hsmall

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
#print axioms Erdos514.EnvelopeWindows.summable_series
#print axioms Erdos514.EnvelopeWindows.coef_mul_pow_le_series
#print axioms Erdos514.EnvelopeWindows.tendsto_series_div_pow_atTop
#print axioms Erdos514.EnvelopeWindows.tendsto_series_atTop
#print axioms Erdos514.EnvelopeWindows.not_exists_polynomial_eq_entire
#print axioms Erdos514.EnvelopeWindows.series_zero
#print axioms Erdos514.EnvelopeWindows.continuous_series
#print axioms Erdos514.EnvelopeWindows.strictMonoOn_series
#print axioms Erdos514.EnvelopeWindows.series_pos_of_pos
#print axioms Erdos514.EnvelopeWindows.bijOn_series
#print axioms Erdos514.EnvelopeWindows.seriesOrderIso
#print axioms Erdos514.EnvelopeWindows.seriesOrderIso_apply
#print axioms Erdos514.EnvelopeWindows.le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.rpow_inv_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.exp_two_sqrt_log_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.exp_two_mul_le_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.half_exp_le_ratio
#print axioms Erdos514.EnvelopeWindows.weakPoint_spec
#print axioms Erdos514.EnvelopeWindows.weakPoint_pos
#print axioms Erdos514.EnvelopeWindows.weakRadius_pos
#print axioms Erdos514.EnvelopeWindows.weakRadius_pow
#print axioms Erdos514.EnvelopeWindows.theoremA_radial_divergence

#print axioms Erdos514.EnvelopeWindows.dist_le_of_arcLength
#print axioms Erdos514.EnvelopeWindows.sub_norm_le_of_le_norm
#print axioms Erdos514.EnvelopeWindows.radial_length_lower_bound
#print axioms Erdos514.EnvelopeWindows.series_seriesOrderIso_symm
#print axioms Erdos514.EnvelopeWindows.theoremA_not_length_bound
#print axioms Erdos514.EnvelopeWindows.theoremA_not_firstHit_bound

#print axioms Erdos514.EnvelopeWindows.theoremA_three_iff_eventually_log_ratio
#print axioms Erdos514.EnvelopeWindows.theoremA_three_iff_four
#print axioms Erdos514.EnvelopeWindows.weak_iff_liminf_nonpos
#print axioms Erdos514.EnvelopeWindows.theoremA_converse_of_liminf_nonpos

#print axioms Erdos514.EnvelopeWindows.norm_le_circleMax_disk
#print axioms Erdos514.EnvelopeWindows.tendsto_circleMax_of_escape
#print axioms Erdos514.EnvelopeWindows.littleO_of_power_bounds
#print axioms Erdos514.EnvelopeWindows.theoremA_three_imp_two_of_weightedPath
#print axioms Erdos514.EnvelopeWindows.theoremA_three_imp_one_of_weightedPath

#print axioms Erdos514.EnvelopeWindows.le_menuIndex
#print axioms Erdos514.EnvelopeWindows.menuIndex_spec
#print axioms Erdos514.EnvelopeWindows.tendsto_menuIndex
#print axioms Erdos514.EnvelopeWindows.menuPower_le_rpow
#print axioms Erdos514.EnvelopeWindows.tendsto_div_menuPower

#print axioms Erdos514.EnvelopeWindows.menuPower_le_self
#print axioms Erdos514.EnvelopeWindows.monotone_menuHull
#print axioms Erdos514.EnvelopeWindows.menuHull_le_rpow
#print axioms Erdos514.EnvelopeWindows.tendsto_menuHull_atTop
#print axioms Erdos514.EnvelopeWindows.tendsto_div_menuHull
#print axioms Erdos514.EnvelopeWindows.exists_menuThreshold
#print axioms Erdos514.EnvelopeWindows.strictMono_menuMajorant
#print axioms Erdos514.EnvelopeWindows.theoremB_upper_core
#print axioms Erdos514.EnvelopeWindows.dominatingSizes_nonempty
#print axioms Erdos514.EnvelopeWindows.theoremB_upper_cardinal

#print axioms Erdos514.EnvelopeWindows.mk_mem_dominatingSizes
#print axioms Erdos514.EnvelopeWindows.not_dominating_of_mk_lt
#print axioms Erdos514.EnvelopeWindows.exists_frequently_lt_of_not_dominating
#print axioms Erdos514.EnvelopeWindows.weakPoint_le_familySize
#print axioms Erdos514.EnvelopeWindows.exists_frequently_familySize_lt
#print axioms Erdos514.EnvelopeWindows.familyRadius_pos
#print axioms Erdos514.EnvelopeWindows.familyRadius_pow
#print axioms Erdos514.EnvelopeWindows.weakPoint_le_familyRadius_pow
#print axioms Erdos514.EnvelopeWindows.familyInverseRadius_pos
#print axioms Erdos514.EnvelopeWindows.exp_two_sqrt_two_mul_le_familyInverseRadius
#print axioms Erdos514.EnvelopeWindows.tendsto_familyInverseRadius_atTop
#print axioms Erdos514.EnvelopeWindows.familyInverseRadius_window
#print axioms Erdos514.EnvelopeWindows.family_half_exp_le_ratio
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_ratio_frequently
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_not_length_bound
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_not_firstHit_bound
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_path_frequently
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_of_not_dominating
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_core
#print axioms Erdos514.EnvelopeWindows.theoremB_lower_cardinal

#print axioms Erdos514.EnvelopeWindows.circleMax_nonneg
#print axioms Erdos514.EnvelopeWindows.monotone_pathLength
#print axioms Erdos514.EnvelopeWindows.pathLength_ne_top_of_escape
#print axioms Erdos514.EnvelopeWindows.bddAbove_lengthEnvelope_set
#print axioms Erdos514.EnvelopeWindows.lengthEnvelope_nonneg
#print axioms Erdos514.EnvelopeWindows.pathLength_toReal_le_lengthEnvelope
#print axioms Erdos514.EnvelopeWindows.lengthEnvelope_eventually_le_mul_rpow
#print axioms Erdos514.EnvelopeWindows.lengthEnvelope_isLittleO
#print axioms Erdos514.EnvelopeWindows.subpower_imp_weak
#print axioms Erdos514.EnvelopeWindows.theoremB_upper_of_weightedPath
#print axioms Erdos514.EnvelopeWindows.theoremB_cardinal_threshold_of_weightedPath
