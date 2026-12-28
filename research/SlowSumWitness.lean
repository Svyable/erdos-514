module

public import Erdos514.JointGrowth
public import Erdos514.Defs
public import Erdos514.Transcendence

/-!
# Transcendental entire witness for the joint-clock slow series

`research/JointClockGrowth.md` records that the slow family
`slowSum g` is entire, but that transcendence, identification of the
circle maximum with the positive ray, and the order-zero Gaussian
majorant were still missing from Lean. This file closes those witness
facts. It does not assemble the joint cardinal classification, and it
does not settle Erdős #514.

The numerical checks in `experiments/slow-sum-witness/check.py` test
positivity of the coefficients, attainment of the circle maximum on
the positive ray, the Gaussian majorant, and eventual superpolynomial
growth. Superpolynomial growth is eventual: on a short window the
ratio `f(r)/r^n` can decrease.
-/

@[expose] public section

open Filter Set Polynomial Bornology Asymptotics
open scoped Topology BigOperators

attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SlowSumWitness

open LocalizedEnvelope JointGrowth

/-- Taylor coefficient `a_n = exp(-n) / R_n^n` of `slowSum g`. -/
noncomputable def slowCoeff (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  weight n / slowRadius g n ^ n

theorem slowRadius_pos (g : ℕ → ℕ) (n : ℕ) : 0 < slowRadius g n :=
  zero_lt_one.trans_le (slowRadius_one_le g n)

theorem slowCoeff_pos (g : ℕ → ℕ) (n : ℕ) : 0 < slowCoeff g n := by
  unfold slowCoeff
  exact div_pos (Real.exp_pos _) (pow_pos (slowRadius_pos g n) _)

theorem slowTerm_eq_coeff (g : ℕ → ℕ) (n : ℕ) (z : ℂ) :
    slowTerm g n z = (slowCoeff g n : ℂ) * z ^ n := by
  simp [slowTerm, slowCoeff]

theorem norm_slowTerm (g : ℕ → ℕ) (n : ℕ) (z : ℂ) :
    ‖slowTerm g n z‖ = slowCoeff g n * ‖z‖ ^ n := by
  rw [slowTerm_eq_coeff, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (slowCoeff_pos g n).le]

/-- Real majorant series `∑ a_n r^n`. -/
noncomputable def slowSeries (g : ℕ → ℕ) (r : ℝ) : ℝ :=
  ∑' n : ℕ, slowCoeff g n * r ^ n

theorem slowCoeff_mul_pow_nonneg (g : ℕ → ℕ) {r : ℝ} (hr : 0 ≤ r) (n : ℕ) :
    0 ≤ slowCoeff g n * r ^ n :=
  mul_nonneg (slowCoeff_pos g n).le (pow_nonneg hr _)

theorem summable_slowSeries {g : ℕ → ℕ} (hg : Monotone g) {r : ℝ} (hr : 0 ≤ r) :
    Summable fun n : ℕ => slowCoeff g n * r ^ n := by
  have hs : Summable fun n : ℕ => ‖slowTerm g n (r : ℂ)‖ :=
    (slowTerm_summable hg (r : ℂ)).norm
  refine hs.congr fun n => ?_
  rw [norm_slowTerm, Complex.norm_real, Real.norm_of_nonneg hr]

theorem slowSum_ofReal {g : ℕ → ℕ} (_hg : Monotone g) (r : ℝ) :
    slowSum g (r : ℂ) = (slowSeries g r : ℂ) := by
  unfold slowSum slowSeries
  rw [Complex.ofReal_tsum]
  exact tsum_congr fun n => by
    rw [slowTerm_eq_coeff]
    push_cast
    ring

theorem slowSeries_nonneg {g : ℕ → ℕ} (_hg : Monotone g) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ slowSeries g r :=
  tsum_nonneg (slowCoeff_mul_pow_nonneg g hr)

theorem norm_slowSum_ofReal {g : ℕ → ℕ} (hg : Monotone g) {r : ℝ} (hr : 0 ≤ r) :
    ‖slowSum g (r : ℂ)‖ = slowSeries g r := by
  rw [slowSum_ofReal hg, Complex.norm_real, Real.norm_of_nonneg (slowSeries_nonneg hg hr)]

theorem norm_slowSum_le_series {g : ℕ → ℕ} (hg : Monotone g) (z : ℂ) :
    ‖slowSum g z‖ ≤ slowSeries g ‖z‖ := by
  have hs : Summable fun n : ℕ => ‖slowTerm g n z‖ := (slowTerm_summable hg z).norm
  unfold slowSum slowSeries
  refine (norm_tsum_le_tsum_norm hs).trans_eq ?_
  exact tsum_congr fun n => norm_slowTerm g n z

/-- The circle maximum of `slowSum g` is attained on the positive ray. -/
theorem slowSum_maxModulus_eq {g : ℕ → ℕ} (hg : Monotone g) {r : ℝ} (hr : 0 ≤ r) :
    maxModulus (slowSum g) r = ‖slowSum g (r : ℂ)‖ := by
  have hpt : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨(r : ℂ), hpt⟩⟩
  apply le_antisymm
  · rw [norm_slowSum_ofReal hg hr]
    refine ciSup_le fun z => ?_
    simpa [z.property] using norm_slowSum_le_series hg (z : ℂ)
  · have hb : BddAbove (range fun z : {z : ℂ // ‖z‖ = r} => ‖slowSum g z‖) := by
      refine ⟨slowSeries g r, ?_⟩
      rintro _ ⟨z, rfl⟩
      simpa [z.property] using norm_slowSum_le_series hg (z : ℂ)
    exact le_ciSup hb ⟨(r : ℂ), hpt⟩

theorem slowRadius_ge_exp (g : ℕ → ℕ) (n : ℕ) :
    Real.exp (n : ℝ) ≤ slowRadius g n :=
  le_max_left _ _

/-- Completing the square: `n log r - n² ≤ (log r)² / 4`. -/
theorem nat_mul_log_sub_sq_le (n : ℕ) {r : ℝ} (_hr : 0 < r) :
    (n : ℝ) * Real.log r - (n : ℝ) ^ 2 ≤ Real.log r ^ 2 / 4 := by
  have hsq :
      (n : ℝ) * Real.log r - (n : ℝ) ^ 2 =
        Real.log r ^ 2 / 4 - ((n : ℝ) - Real.log r / 2) ^ 2 := by
    ring
  rw [hsq]
  linarith [sq_nonneg ((n : ℝ) - Real.log r / 2)]

theorem slowCoeff_mul_pow_le_gaussian (g : ℕ → ℕ) {r : ℝ} (hr : 1 ≤ r) (n : ℕ) :
    slowCoeff g n * r ^ n ≤ weight n * Real.exp (Real.log r ^ 2 / 4) := by
  have hrpos : 0 < r := zero_lt_one.trans_le hr
  have hRpos := slowRadius_pos g n
  have hratio : r / slowRadius g n ≤ r / Real.exp (n : ℝ) :=
    div_le_div_of_nonneg_left hrpos.le (Real.exp_pos _) (slowRadius_ge_exp g n)
  have hpow :
      (r / slowRadius g n) ^ n ≤ (r / Real.exp (n : ℝ)) ^ n :=
    pow_le_pow_left₀ (div_nonneg hrpos.le hRpos.le) hratio _
  have hexp : (r / Real.exp (n : ℝ)) ^ n = r ^ n * Real.exp (-(n : ℝ) ^ 2) := by
    rw [div_pow, div_eq_mul_inv]
    have hden : Real.exp (n : ℝ) ^ n = Real.exp ((n : ℝ) * n) :=
      (Real.exp_nat_mul (n : ℝ) n).symm
    rw [hden, ← Real.exp_neg, sq]
  have hlog :
      r ^ n * Real.exp (-(n : ℝ) ^ 2) =
        Real.exp ((n : ℝ) * Real.log r - (n : ℝ) ^ 2) := by
    have hrpow : r ^ n = Real.exp ((n : ℝ) * Real.log r) := by
      calc
        r ^ n = Real.exp (Real.log r) ^ n := by rw [Real.exp_log hrpos]
        _ = Real.exp ((n : ℝ) * Real.log r) := (Real.exp_nat_mul _ _).symm
    rw [hrpow, ← Real.exp_add, sub_eq_add_neg]
  have hbound :
      (r / slowRadius g n) ^ n ≤ Real.exp (Real.log r ^ 2 / 4) := by
    refine hpow.trans ?_
    rw [hexp, hlog]
    exact Real.exp_le_exp.mpr (nat_mul_log_sub_sq_le n hrpos)
  unfold slowCoeff
  calc
    weight n / slowRadius g n ^ n * r ^ n
        = weight n * (r / slowRadius g n) ^ n := by
          rw [div_pow]
          ring
    _ ≤ weight n * Real.exp (Real.log r ^ 2 / 4) :=
          mul_le_mul_of_nonneg_left hbound (weight_nonneg n)

/-- Gaussian/order-zero majorant: `M(r) ≤ E_* exp((log r)² / 4)` for `r ≥ 1`. -/
theorem slowSeries_le_gaussian {g : ℕ → ℕ} (hg : Monotone g) {r : ℝ} (hr : 1 ≤ r) :
    slowSeries g r ≤ error * Real.exp (Real.log r ^ 2 / 4) := by
  have hs := summable_slowSeries hg (zero_le_one.trans hr)
  have hmaj : Summable fun n : ℕ => weight n * Real.exp (Real.log r ^ 2 / 4) :=
    summable_weight.mul_right _
  unfold slowSeries error
  calc
    ∑' n : ℕ, slowCoeff g n * r ^ n
        ≤ ∑' n : ℕ, weight n * Real.exp (Real.log r ^ 2 / 4) :=
          hs.tsum_le_tsum (fun n => slowCoeff_mul_pow_le_gaussian g hr n) hmaj
    _ = (∑' n : ℕ, weight n) * Real.exp (Real.log r ^ 2 / 4) := tsum_mul_right

theorem slowSum_norm_le_gaussian {g : ℕ → ℕ} (hg : Monotone g) {z : ℂ}
    (hz : 1 ≤ ‖z‖) :
    ‖slowSum g z‖ ≤ error * Real.exp (Real.log ‖z‖ ^ 2 / 4) :=
  (norm_slowSum_le_series hg z).trans (slowSeries_le_gaussian hg hz)

theorem slowSum_maxModulus_le_gaussian {g : ℕ → ℕ} (hg : Monotone g) {r : ℝ}
    (hr : 1 ≤ r) :
    maxModulus (slowSum g) r ≤ error * Real.exp (Real.log r ^ 2 / 4) := by
  rw [slowSum_maxModulus_eq hg (zero_le_one.trans hr),
    norm_slowSum_ofReal hg (zero_le_one.trans hr)]
  exact slowSeries_le_gaussian hg hr

theorem error_pos : 0 < error :=
  summable_weight.tsum_pos (fun n => weight_nonneg n) 0 (Real.exp_pos _)

/-- The positive ray, hence the circle maximum, tends to infinity. -/
theorem slowSum_maxModulus_tendsto {g : ℕ → ℕ} (hg : Monotone g) :
    Tendsto (maxModulus (slowSum g)) atTop atTop := by
  have hray : Tendsto (fun r : ℝ => ‖slowSum g (r : ℂ)‖) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [slowSum_ray_time_power hg 1, eventually_ge_atTop (0 : ℝ)] with r hr _
    simpa using hr
  refine (hray.congr' ?_)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  exact (slowSum_maxModulus_eq hg hr).symm

/-- Superpolynomial growth of the circle maximum. -/
theorem slowSum_maxModulus_div_pow {g : ℕ → ℕ} (hg : Monotone g) (n : ℕ) :
    Tendsto (fun r : ℝ => maxModulus (slowSum g) r / r ^ n) atTop atTop := by
  let c : ℝ := slowCoeff g (n + 1)
  have hc : 0 < c := slowCoeff_pos g (n + 1)
  have hlin : Tendsto (fun r : ℝ => c * r) atTop atTop :=
    tendsto_id.const_mul_atTop hc
  refine tendsto_atTop_mono' atTop ?_ hlin
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
  have hM : maxModulus (slowSum g) r = ‖slowSum g (r : ℂ)‖ :=
    slowSum_maxModulus_eq hg hr.le
  have hlow : c * r ^ (n + 1) ≤ ‖slowSum g (r : ℂ)‖ := by
    simpa [c, slowCoeff] using slowSum_ray_lower hg hr.le (n + 1)
  rw [hM, le_div_iff₀ (pow_pos hr n)]
  calc
    c * r * r ^ n = c * r ^ (n + 1) := by ring
    _ ≤ ‖slowSum g (r : ℂ)‖ := hlow

/-- Order zero: for every positive exponent the maximum modulus is
eventually below `exp(r^ρ)`. -/
theorem slowSum_order_zero {g : ℕ → ℕ} (hg : Monotone g) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ r : ℝ in atTop, maxModulus (slowSum g) r ≤ Real.exp (r ^ ρ) := by
  have hlog :
      (fun r : ℝ => Real.log r ^ (2 : ℝ)) =o[atTop] fun r : ℝ => r ^ ρ :=
    isLittleO_log_rpow_rpow_atTop (2 : ℝ) hρ
  have hsmall :
      ∀ᶠ r : ℝ in atTop, Real.log error + Real.log r ^ 2 / 4 ≤ r ^ ρ := by
    have h1 : ∀ᶠ r : ℝ in atTop, Real.log r ^ 2 ≤ (1 / 2) * r ^ ρ := by
      have := hlog.bound (by norm_num : (0 : ℝ) < 1 / 2)
      filter_upwards [this, eventually_ge_atTop (1 : ℝ)] with r hr hr1
      have hpow : 0 ≤ r ^ ρ := Real.rpow_nonneg (zero_le_one.trans hr1) _
      have hlog0 : 0 ≤ Real.log r := Real.log_nonneg hr1
      have hbd : ‖Real.log r ^ (2 : ℝ)‖ ≤ (1 / 2) * ‖r ^ ρ‖ := hr
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog0 _),
        Real.norm_of_nonneg hpow, Real.rpow_two] at hbd
      exact hbd
    filter_upwards [h1, eventually_ge_atTop (1 : ℝ),
      ((tendsto_rpow_atTop hρ).eventually_ge_atTop (2 * |Real.log error| + 1))] with
      r hsq hr1 hlarge
    have hpow : 0 ≤ r ^ ρ := Real.rpow_nonneg (zero_le_one.trans hr1) _
    have : Real.log error + Real.log r ^ 2 / 4 ≤ |Real.log error| + r ^ ρ / 8 := by
      have hlogerr : Real.log error ≤ |Real.log error| := le_abs_self _
      nlinarith
    have : |Real.log error| + r ^ ρ / 8 ≤ r ^ ρ := by
      nlinarith
    linarith
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with r hle hr
  have hM := slowSum_maxModulus_le_gaussian hg hr
  have hpos : 0 < error * Real.exp (Real.log r ^ 2 / 4) :=
    mul_pos error_pos (Real.exp_pos _)
  have hlogM :
      Real.log (maxModulus (slowSum g) r) ≤ Real.log error + Real.log r ^ 2 / 4 := by
    have hMpos : 0 < maxModulus (slowSum g) r := by
      rw [slowSum_maxModulus_eq hg (zero_le_one.trans hr)]
      exact (norm_pos_iff.mpr (by
        intro h0
        have : slowSeries g r = 0 := by
          simpa [norm_slowSum_ofReal hg (zero_le_one.trans hr)] using congrArg norm h0
        have hterm : slowCoeff g 0 * r ^ 0 ≤ slowSeries g r :=
          (summable_slowSeries hg (zero_le_one.trans hr)).le_tsum 0
            (fun n _ => slowCoeff_mul_pow_nonneg g (zero_le_one.trans hr) n)
        have : 0 < slowSeries g r :=
          lt_of_lt_of_le (by simpa using slowCoeff_pos g 0) hterm
        linarith))
    have := Real.log_le_log hMpos hM
    rwa [Real.log_mul error_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  have hMpos : 0 < maxModulus (slowSum g) r := by
    rw [slowSum_maxModulus_eq hg (zero_le_one.trans hr),
      norm_slowSum_ofReal hg (zero_le_one.trans hr)]
    exact (summable_slowSeries hg (zero_le_one.trans hr)).tsum_pos
      (slowCoeff_mul_pow_nonneg g (zero_le_one.trans hr)) 0
      (by simpa using slowCoeff_pos g 0)
  exact (Real.log_le_iff_le_exp hMpos).mp (hlogM.trans hle)

theorem slowSum_ray_tendsto_norm {g : ℕ → ℕ} (hg : Monotone g) :
    Tendsto (fun x : ℝ => ‖slowSum g (x : ℂ)‖) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ tendsto_id
  filter_upwards [slowSum_ray_time_power hg 1] with x hx
  simpa using hx

theorem norm_slowSum_real_eventually_ge_one {g : ℕ → ℕ} (hg : Monotone g) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ‖slowSum g (x : ℂ)‖ :=
  (slowSum_ray_tendsto_norm hg).eventually_ge_atTop 1

/-- Every polynomial is negligible compared with `slowSum g` on the real line. -/
theorem polynomial_littleO_slowSum {g : ℕ → ℕ} (hg : Monotone g) (p : ℂ[X]) :
    (fun x : ℝ => p.eval (x : ℂ)) =o[atTop]
      (fun x : ℝ => slowSum g (x : ℂ)) := by
  have hmono : (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree) =O[cobounded ℂ]
      (fun z : ℂ => z ^ p.natDegree) := by
    apply IsBigO.of_bound ‖p.leadingCoeff‖
    exact Eventually.of_forall (fun z => by rw [norm_mul])
  have hp : (fun x : ℝ => p.eval (x : ℂ)) =O[atTop]
      (fun x : ℝ => (x : ℂ) ^ p.natDegree) :=
    ((Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).isBigO.trans
      hmono).comp_tendsto DirectConstruction.real_coe_cobounded
  have hpow : (fun x : ℝ => (x : ℂ) ^ p.natDegree) =o[atTop]
      (fun x : ℝ => slowSum g (x : ℂ)) := by
    refine IsLittleO.of_bound fun c hc => ?_
    have hratio := slowSum_maxModulus_div_pow hg p.natDegree
    filter_upwards [eventually_gt_atTop (0 : ℝ),
      hratio.eventually_ge_atTop (1 / c)] with x hx hdiv
    have hM : maxModulus (slowSum g) x = ‖slowSum g (x : ℂ)‖ :=
      slowSum_maxModulus_eq hg hx.le
    have hxpow : 0 < x ^ p.natDegree := pow_pos hx _
    have hdiv' : 1 / c ≤ ‖slowSum g (x : ℂ)‖ / x ^ p.natDegree := by
      simpa [hM] using hdiv
    have hmul : (1 / c) * x ^ p.natDegree ≤ ‖slowSum g (x : ℂ)‖ := by
      have := mul_le_mul_of_nonneg_right hdiv' hxpow.le
      rwa [div_mul_cancel₀ _ hxpow.ne'] at this
    have hpowle : x ^ p.natDegree ≤ c * ‖slowSum g (x : ℂ)‖ := by
      have := mul_le_mul_of_nonneg_left hmul hc.le
      field_simp [hc.ne'] at this
      linarith
    simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx.le] using hpowle
  exact hp.trans_isLittleO hpow

/-- `slowSum g` is not a polynomial function. -/
theorem slowSum_not_polynomial {g : ℕ → ℕ} (hg : Monotone g) :
    ¬ ∃ p : ℂ[X], ∀ z, slowSum g z = p.eval z := by
  rintro ⟨p, hp⟩
  set d := p.natDegree
  set C := ∑ i ∈ Finset.range (d + 1), ‖p.coeff i‖
  have hbound : ∀ r : ℝ, 1 ≤ r → ‖slowSum g (r : ℂ)‖ / r ^ d ≤ C := by
    intro r hr
    have hr0 : 0 < r := zero_lt_one.trans_le hr
    rw [div_le_iff₀ (pow_pos hr0 d), hp, Polynomial.eval_eq_sum_range]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0.le]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hr (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))) (norm_nonneg _)
  obtain ⟨r, hr, hr1⟩ :=
    (((slowSum_maxModulus_div_pow hg d).eventually_gt_atTop C).and
      (eventually_ge_atTop (1 : ℝ))).exists
  have : ‖slowSum g (r : ℂ)‖ / r ^ d = maxModulus (slowSum g) r / r ^ d := by
    rw [slowSum_maxModulus_eq hg (zero_le_one.trans hr1)]
  exact absurd (hbound r hr1) (not_le.2 (this ▸ hr))

/-- Algebraic transcendence of the slow series over `ℂ[X]`. -/
theorem slowSum_transcendental {g : ℕ → ℕ} (hg : Monotone g) :
    Transcendental ℂ[X] (slowSum g) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := DirectConstruction.one_bigO_polynomial hlc
  have hrel (x : ℝ) :
      (∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * slowSum g (x : ℂ) ^ i) +
      p.leadingCoeff.eval (x : ℂ) * slowSum g (x : ℂ) ^ p.natDegree = 0 := by
    have h := congrFun hp (x : ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℝ => ∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * slowSum g (x : ℂ) ^ i) =o[atTop]
      (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
        slowSum g (x : ℂ) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℝ => slowSum g (x : ℂ) ^ (i + 1)) =O[atTop]
        (fun x : ℝ => slowSum g (x : ℂ) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [norm_slowSum_real_eventually_ge_one hg] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℝ => (p.coeff i).eval (x : ℂ) *
        slowSum g (x : ℂ) ^ i) =o[atTop]
        (fun x : ℝ => slowSum g (x : ℂ) ^ (i + 1)) := by
      simpa only [pow_succ'] using (polynomial_littleO_slowSum hg (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℝ => slowSum g (x : ℂ) ^ i) atTop)
    have h₂ : (fun x : ℝ => slowSum g (x : ℂ) ^ p.natDegree) =O[atTop]
        (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
          slowSum g (x : ℂ) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℝ => slowSum g (x : ℂ) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℝ in atTop,
      0 < ‖p.leadingCoeff.eval (x : ℂ) * slowSum g (x : ℂ) ^ p.natDegree‖ := by
    filter_upwards [hC, norm_slowSum_real_eventually_ge_one hg] with x hx hf
    have hpne : p.leadingCoeff.eval (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : slowSum g (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact (lt_irrefl _ hx)

/-- Packaged witness: entire, transcendental, divergent maximum modulus,
superpolynomial positive ray, and order zero. -/
theorem slowSum_witness {g : ℕ → ℕ} (hg : Monotone g) :
    Differentiable ℂ (slowSum g) ∧
      Transcendental ℂ[X] (slowSum g) ∧
      Tendsto (maxModulus (slowSum g)) atTop atTop ∧
      (∀ n : ℕ, Tendsto (fun r : ℝ => maxModulus (slowSum g) r / r ^ n) atTop atTop) ∧
      ∀ ρ : ℝ, 0 < ρ → ∀ᶠ r : ℝ in atTop,
        maxModulus (slowSum g) r ≤ Real.exp (r ^ ρ) :=
  ⟨slowSum_entire hg, slowSum_transcendental hg, slowSum_maxModulus_tendsto hg,
    slowSum_maxModulus_div_pow hg, fun _ hρ => slowSum_order_zero hg hρ⟩

end Erdos514.SlowSumWitness

#print axioms Erdos514.SlowSumWitness.slowCoeff_pos
#print axioms Erdos514.SlowSumWitness.slowSum_maxModulus_eq
#print axioms Erdos514.SlowSumWitness.slowSeries_le_gaussian
#print axioms Erdos514.SlowSumWitness.slowSum_maxModulus_le_gaussian
#print axioms Erdos514.SlowSumWitness.slowSum_maxModulus_tendsto
#print axioms Erdos514.SlowSumWitness.slowSum_maxModulus_div_pow
#print axioms Erdos514.SlowSumWitness.slowSum_order_zero
#print axioms Erdos514.SlowSumWitness.slowSum_not_polynomial
#print axioms Erdos514.SlowSumWitness.slowSum_transcendental
#print axioms Erdos514.SlowSumWitness.slowSum_witness
