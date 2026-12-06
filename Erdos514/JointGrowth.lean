module

public import Erdos514.TukeyThreshold
public import Erdos514.PathLength

/-! Joint time-clock and maximum-modulus comparison. The analytic
time-power existence target remains explicit in PathLength; no new
axiom or admitted result is used here. -/

@[expose] public section

open Filter Set
open scoped Topology BigOperators

namespace Erdos514.JointGrowth

open DominatingThreshold GrowthThreshold

noncomputable def clock (h : ℕ → ℕ) (t : ℝ) : ℝ :=
  (max 1 t) ^ stepComparison h t

theorem clock_pos (h : ℕ → ℕ) (t : ℝ) : 0 < clock h t := by
  unfold clock
  exact Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _

theorem clock_time_power (h : ℕ → ℕ) (n : ℕ) :
    ∀ᶠ t : ℝ in atTop, t ^ n ≤ clock h t := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (stepComparison_tendsto h).eventually_ge_atTop (n : ℝ)] with t ht hn
  unfold clock
  rw [max_eq_right ht, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le ht hn

/-- One unbounded integer code simultaneously controls the clock
and the comparison, along the very same sequence of successful times.
No regularity hypothesis on B is needed for this intermittent result. -/
theorem joint_weak_of_unbounded {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) (A B : ℝ → ℝ)
    (hA : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, t ^ n ≤ A t) :
    ∃ i : ι, ∀ L T : ℝ, ∃ t : ℝ, T ≤ t ∧
      L ≤ A t / (clock (hull (H i)) t * stepComparison (hull (H i)) (B t)) := by
  have hex (n : ℕ) : ∃ t : ℝ, max 2 (n : ℝ) ≤ t ∧ t ^ (n + 2) ≤ A t := by
    obtain ⟨t, ht, ha⟩ := ((eventually_ge_atTop (max 2 (n : ℝ))).and
      (hA (n + 2))).exists
    exact ⟨t, ht, ha⟩
  choose t ht ha using hex
  choose g hg using fun n => exists_nat_ge (max (t n) (B (t n)))
  obtain ⟨i, hi⟩ := hH g
  refine ⟨i, fun L T => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max L T))
  obtain ⟨n, hn, hnN⟩ := (hi.and_eventually (eventually_ge_atTop N)).exists
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hlarge := hN.trans hncast
  have hn1' : (1 : ℝ) ≤ n := (le_max_left _ _).trans hlarge
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'
  have hL : L ≤ (n : ℝ) := (le_max_left L T).trans ((le_max_right _ _).trans hlarge)
  have hT : T ≤ (n : ℝ) := (le_max_right L T).trans ((le_max_right _ _).trans hlarge)
  have hnt : (n : ℝ) ≤ t n := (le_max_right _ _).trans (ht n)
  have ht1 : 1 ≤ t n := hn1'.trans hnt
  have hlt : (g n : ℝ) < (H i n : ℝ) := by exact_mod_cast hn
  have htlt : t n < (H i n : ℝ) :=
    ((le_max_left _ _).trans (hg n)).trans_lt hlt
  have hBlt : B (t n) < (H i n : ℝ) :=
    ((le_max_right _ _).trans (hg n)).trans_lt hlt
  have hpT := step_hull_le (h := H i) hn1 htlt
  have hpB := step_hull_le (h := H i) hn1 hBlt
  have hpPos : 0 < stepComparison (hull (H i)) (B (t n)) :=
    zero_lt_one.trans_le (stepComparison_one_le _ _)
  have hclock : clock (hull (H i)) (t n) ≤ (t n) ^ n := by
    unfold clock
    rw [max_eq_right ht1, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le ht1 hpT
  have hden : 0 < clock (hull (H i)) (t n) *
      stepComparison (hull (H i)) (B (t n)) :=
    mul_pos (clock_pos _ _) hpPos
  refine ⟨t n, hT.trans hnt, (le_div_iff₀ hden).2 ?_⟩
  calc
    L * (clock (hull (H i)) (t n) * stepComparison (hull (H i)) (B (t n)))
        ≤ (t n) * (clock (hull (H i)) (t n) *
          stepComparison (hull (H i)) (B (t n))) :=
      mul_le_mul_of_nonneg_right (hL.trans hnt) hden.le
    _ ≤ (t n) * ((t n) ^ n * t n) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hclock (hpB.trans hnt) hpPos.le (by positivity)) (by positivity)
    _ = (t n) ^ (n + 2) := by rw [pow_add, pow_two]; ring
    _ ≤ A (t n) := ha n

open LocalizedEnvelope

noncomputable def slowRadius (g : ℕ → ℕ) (n : ℕ) : ℝ :=
  max (Real.exp (n : ℝ)) ((g n : ℝ) + n + 1)

theorem slowRadius_one_le (g : ℕ → ℕ) (n : ℕ) : 1 ≤ slowRadius g n := by
  unfold slowRadius
  exact (Real.one_le_exp (by positivity : (0 : ℝ) ≤ n)).trans (le_max_left _ _)

theorem slowRadius_mono {g : ℕ → ℕ} (hg : Monotone g) : Monotone (slowRadius g) := by
  intro n m hnm
  have hnm' : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast hnm
  have hgm : (g n : ℝ) ≤ (g m : ℝ) := by exact_mod_cast hg hnm
  unfold slowRadius
  exact max_le_max (Real.exp_le_exp.mpr hnm')
    (add_le_add_right (add_le_add hgm hnm') 1)

noncomputable def slowTerm (g : ℕ → ℕ) (n : ℕ) (z : ℂ) : ℂ :=
  ((weight n / slowRadius g n ^ n : ℝ) : ℂ) * z ^ n

noncomputable def slowSum (g : ℕ → ℕ) (z : ℂ) : ℂ := ∑' n : ℕ, slowTerm g n z

/-- Uniform coefficient majorant on a whole disk. The same bound
controls the head and tail, including all possible speed-bounded paths. -/
theorem slowTerm_bound {g : ℕ → ℕ} (hg : Monotone g) {R : ℝ} {k : ℕ}
    (hR : R ≤ slowRadius g (k + 1)) {z : ℂ} (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖slowTerm g n z‖ ≤ weight n * (max 1 R) ^ k := by
  have hr1 : 1 ≤ slowRadius g n := slowRadius_one_le _ _
  have hrp : 0 < slowRadius g n := zero_lt_one.trans_le hr1
  have hden : 0 < slowRadius g n ^ n := pow_pos hrp _
  have hM1 : 1 ≤ max 1 R := le_max_left _ _
  have hM0 : 0 ≤ max 1 R := zero_le_one.trans hM1
  have hw := weight_nonneg n
  unfold slowTerm
  rw [norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg hw hden.le)]
  by_cases hn : n ≤ k
  · have hcoef : weight n / slowRadius g n ^ n ≤ weight n := by
      apply (div_le_iff₀ hden).2
      exact le_mul_of_one_le_right hw (one_le_pow₀ hr1)
    have hpow : ‖z‖ ^ n ≤ (max 1 R) ^ k :=
      (pow_le_pow_left₀ (norm_nonneg _) (hz.trans (le_max_right _ _)) _).trans
        (pow_le_pow_right₀ hM1 hn)
    exact mul_le_mul hcoef hpow (by positivity) hw
  · have hkn : k + 1 ≤ n := by omega
    have hzrad : ‖z‖ ≤ slowRadius g n :=
      hz.trans (hR.trans (slowRadius_mono hg hkn))
    have hp : ‖z‖ ^ n ≤ slowRadius g n ^ n :=
      pow_le_pow_left₀ (norm_nonneg _) hzrad _
    calc
      weight n / slowRadius g n ^ n * ‖z‖ ^ n ≤
          weight n / slowRadius g n ^ n * slowRadius g n ^ n :=
        mul_le_mul_of_nonneg_left hp (div_nonneg hw hden.le)
      _ = weight n := div_mul_cancel₀ _ hden.ne'
      _ ≤ weight n * (max 1 R) ^ k := le_mul_of_one_le_right hw (one_le_pow₀ hM1)

theorem slowSum_disk_bound {g : ℕ → ℕ} (hg : Monotone g) {R : ℝ} {k : ℕ}
    (hR : R ≤ slowRadius g (k + 1)) {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖slowSum g z‖ ≤ error * (max 1 R) ^ k := by
  have hs : Summable (fun n => weight n * (max 1 R) ^ k) :=
    summable_weight.mul_right _
  unfold slowSum error
  have h := tsum_of_norm_bounded hs.hasSum (slowTerm_bound hg hR hz)
  simpa only [tsum_mul_right] using h

theorem slowSum_entire {g : ℕ → ℕ} (hg : Monotone g) :
    Differentiable ℂ (slowSum g) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  obtain ⟨k, hk⟩ := exists_nat_ge R
  have hR : R ≤ slowRadius g (k + 1) := by
    unfold slowRadius
    apply hk.trans
    apply le_trans _ (le_max_right _ _)
    push_cast
    linarith [show (0 : ℝ) ≤ g (k + 1) by positivity]
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  have hd : DifferentiableOn ℂ (slowSum g) (Metric.ball (0 : ℂ) R) := by
    unfold slowSum
    apply Complex.differentiableOn_tsum_of_summable_norm
      (summable_weight.mul_right ((max 1 R) ^ k))
    · intro n
      apply Differentiable.differentiableOn
      unfold slowTerm
      fun_prop
    · exact Metric.isOpen_ball
    · intro n w hw
      have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
      exact slowTerm_bound hg hR hw'.le n
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

end Erdos514.JointGrowth
