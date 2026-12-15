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

/-- The clock outruns each fixed power, in the ratio sense rather
than only by an eventual weak inequality. -/
theorem clock_superpolynomial (h : ℕ → ℕ) (k : ℕ) :
    Tendsto (fun t : ℝ => clock h t / t ^ k) atTop atTop := by
  apply tendsto_atTop.2
  intro L
  filter_upwards [clock_time_power h (k + 1),
    eventually_ge_atTop (max 1 L)] with t ht hlarge
  have ht1 : 1 ≤ t := (le_max_left _ _).trans hlarge
  have hp : 0 < t ^ k := pow_pos (zero_lt_one.trans_le ht1) _
  apply (le_div_iff₀ hp).2
  calc
    L * t ^ k ≤ t * t ^ k :=
      mul_le_mul_of_nonneg_right ((le_max_right _ _).trans hlarge) hp.le
    _ = t ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ clock h t := ht

/-- The real supremum used by stepComparison is actually a member
of its finite set of natural-valued candidates. -/
theorem stepComparison_attained (h : ℕ → ℕ) (u : ℝ) :
    stepComparison h u ∈ stepCandidates h u := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 u)
  have hfinite : (Set.range (fun k : Fin (N + 1) => (k.val : ℝ))).Finite :=
    Set.finite_range _
  have hsub : stepCandidates h u ⊆
      insert 1 (Set.range (fun k : Fin (N + 1) => (k.val : ℝ))) := by
    intro y hy
    rcases Set.mem_insert_iff.mp hy with hy | hy
    · rw [hy]
      exact Set.mem_insert _ _
    · obtain ⟨n, hn, rfl⟩ := hy
      have hncast : (n : ℝ) ≤ ((max n (h n) : ℕ) : ℝ) := by
        exact_mod_cast le_max_left n (h n)
      have hnN : n ≤ N := by
        exact_mod_cast hncast.trans (hn.trans ((le_max_right _ _).trans hN))
      exact Set.mem_insert_of_mem _ ⟨⟨n, Nat.lt_succ_of_le hnN⟩, rfl⟩
  exact (stepCandidates_nonempty h u).csSup_mem ((hfinite.insert 1).subset hsub)

theorem stepComparison_index {h : ℕ → ℕ} {u : ℝ}
    (hu : 1 < stepComparison h u) :
    ∃ n : ℕ, stepComparison h u = (n : ℝ) ∧ (h n : ℝ) ≤ u := by
  rcases Set.mem_insert_iff.mp (stepComparison_attained h u) with he | he
  · exfalso
    linarith
  · obtain ⟨n, hn, heq⟩ := he
    have hcast : (h n : ℝ) ≤ ((max n (h n) : ℕ) : ℝ) := by
      exact_mod_cast le_max_right n (h n)
    exact ⟨n, heq, hcast.trans hn⟩

/-- Stronger than sustained success: the residual joint quotient
still exceeds every fixed power of traversal time. One integer code
controls both denominator factors. The only analytic inputs here are
the time-power numerator and locally bounded divergent comparison input. -/
theorem joint_strong_code (A B : ℝ → ℝ)
    (hA : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, t ^ n ≤ A t)
    (hB : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, B t ≤ C)
    (hBt : Tendsto B atTop atTop) :
    ∃ g : ℕ → ℕ, ∀ h : ℕ → ℕ, (∀ᶠ n in atTop, g n ≤ h n) →
      ∀ k : ℕ, ∀ᶠ t : ℝ in atTop,
        t ^ k ≤ A t / (clock h t * stepComparison h (B t)) := by
  have hex (n : ℕ) : ∃ T : ℝ, max 1 (n : ℝ) ≤ T ∧
      ∀ t ≥ T, t ^ (2 * n + 2) ≤ A t := by
    obtain ⟨U, hU⟩ := eventually_atTop.1 (hA (2 * n + 2))
    refine ⟨max (max 1 (n : ℝ)) U, le_max_left _ _, ?_⟩
    intro t ht
    exact hU t ((le_max_right _ _).trans ht)
  choose S hS hpow using hex
  choose C hC using hB
  choose g hg using fun n => exists_nat_ge (max (S n) (C (S n) + 1))
  refine ⟨g, fun h hh k => ?_⟩
  obtain ⟨N, hN⟩ := eventually_atTop.1 hh
  let D : ℝ := (max (max N k) 2 : ℕ)
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    (stepComparison_tendsto h).eventually_ge_atTop D,
    ((stepComparison_tendsto h).comp hBt).eventually_ge_atTop D] with t ht hp hq
  change D ≤ stepComparison h (B t) at hq
  have hD2 : (2 : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast le_max_right (max N k) 2
  obtain ⟨p, hpe, hpt⟩ := stepComparison_index (show 1 < stepComparison h t by linarith)
  obtain ⟨q, hqe, hqB⟩ := stepComparison_index
    (show 1 < stepComparison h (B t) by linarith)
  have hDN : (N : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast (le_max_left N k).trans (le_max_left (max N k) 2)
  have hDk : (k : ℝ) ≤ D := by
    dsimp [D]
    exact_mod_cast (le_max_right N k).trans (le_max_left (max N k) 2)
  have hpN : N ≤ p := by
    rw [hpe] at hp
    exact_mod_cast hDN.trans hp
  have hqN : N ≤ q := by
    rw [hqe] at hq
    exact_mod_cast hDN.trans hq
  have hkp : k ≤ p := by
    rw [hpe] at hp
    exact_mod_cast hDk.trans hp
  have hgp : (g p : ℝ) ≤ (h p : ℝ) := by exact_mod_cast hN p hpN
  have hgq : (g q : ℝ) ≤ (h q : ℝ) := by exact_mod_cast hN q hqN
  have hSt : S p ≤ t :=
    (le_max_left _ _).trans ((hg p).trans (hgp.trans hpt))
  have hqS : S q < t := by
    by_contra hn
    have htS : t ≤ S q := le_of_not_gt hn
    have hbt := hC (S q) t ⟨zero_le_one.trans ht, htS⟩
    have hcontra : C (S q) + 1 ≤ B t :=
      (le_max_right _ _).trans ((hg q).trans (hgq.trans hqB))
    linarith
  have hqt : (q : ℝ) ≤ t :=
    (le_max_right _ _).trans ((hS q).trans hqS.le)
  have hclock : clock h t = t ^ p := by
    unfold clock
    rw [max_eq_right ht, hpe, Real.rpow_natCast]
  have hden : 0 < clock h t * stepComparison h (B t) :=
    mul_pos (clock_pos _ _) (zero_lt_one.trans_le (stepComparison_one_le _ _))
  apply (le_div_iff₀ hden).2
  calc
    t ^ k * (clock h t * stepComparison h (B t))
        ≤ t ^ k * (t ^ p * t) := by
      rw [hclock, hqe]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hqt (by positivity)) (by positivity)
    _ = t ^ (k + p + 1) := by rw [pow_succ, pow_add]; ring
    _ ≤ t ^ (2 * p + 2) := pow_le_pow_right₀ ht (by omega)
    _ ≤ A t := hpow p t hSt

theorem joint_strong_of_dominating {ι : Type} (H : ι → ℕ → ℕ)
    (hH : Dominating H) (A B : ℝ → ℝ)
    (hA : ∀ n : ℕ, ∀ᶠ t : ℝ in atTop, t ^ n ≤ A t)
    (hB : ∀ T : ℝ, ∃ C : ℝ, ∀ t ∈ Icc 0 T, B t ≤ C)
    (hBt : Tendsto B atTop atTop) :
    ∃ i : ι, ∀ k : ℕ, ∀ᶠ t : ℝ in atTop,
      t ^ k ≤ A t / (clock (H i) t * stepComparison (H i) (B t)) := by
  obtain ⟨g, hg⟩ := joint_strong_code A B hA hB hBt
  obtain ⟨i, hi⟩ := hH g
  exact ⟨i, hg (H i) hi⟩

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
    (by linarith)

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

/-- Absolute convergence at every point, independently of the
differentiability theorem. -/
theorem slowTerm_summable {g : ℕ → ℕ} (hg : Monotone g) (z : ℂ) :
    Summable (fun n => slowTerm g n z) := by
  obtain ⟨k, hk⟩ := exists_nat_ge ‖z‖
  have hR : ‖z‖ ≤ slowRadius g (k + 1) := by
    unfold slowRadius
    apply hk.trans
    apply le_trans _ (le_max_right _ _)
    push_cast
    linarith [show (0 : ℝ) ≤ g (k + 1) by positivity]
  exact (summable_weight.mul_right ((max 1 ‖z‖) ^ k)).of_norm_bounded
    (slowTerm_bound hg hR le_rfl)

/-- No cancellation on the positive ray: every individual Taylor
term is a lower bound for the sum. -/
theorem slowSum_ray_lower {g : ℕ → ℕ} (hg : Monotone g)
    {t : ℝ} (ht : 0 ≤ t) (k : ℕ) :
    weight k / slowRadius g k ^ k * t ^ k ≤ ‖slowSum g (t : ℂ)‖ := by
  let a : ℕ → ℝ := fun n => weight n / slowRadius g n ^ n * t ^ n
  have hcast (n : ℕ) : (a n : ℂ) = slowTerm g n (t : ℂ) := by
    simp [a, slowTerm]
  have hsC : Summable (fun n => (a n : ℂ)) :=
    (slowTerm_summable hg (t : ℂ)).congr (fun n => (hcast n).symm)
  have hs : Summable a := Complex.summable_ofReal.mp hsC
  have hnon (n : ℕ) : 0 ≤ a n := by
    dsimp [a]
    exact mul_nonneg (div_nonneg (weight_nonneg _) (pow_nonneg
      (zero_le_one.trans (slowRadius_one_le _ _)) _)) (pow_nonneg ht _)
  have hsum : slowSum g (t : ℂ) = ((∑' n, a n : ℝ) : ℂ) := by
    unfold slowSum
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => (hcast n).symm)
  rw [hsum, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hnon)]
  have hb := hs.sum_le_tsum ({k} : Finset ℕ) (fun n _ => hnon n)
  simpa [a] using hb

/-- The explicitly slow entire witness still grows faster than every
polynomial on its straight positive ray. Failure of a fixed clock is
not caused by absence of a fast escape trajectory. -/
theorem slowSum_ray_time_power {g : ℕ → ℕ} (hg : Monotone g) :
    ∀ k : ℕ, ∀ᶠ t : ℝ in atTop, t ^ k ≤ ‖slowSum g (t : ℂ)‖ := by
  intro k
  let c : ℝ := weight (k + 1) / slowRadius g (k + 1) ^ (k + 1)
  have hc : 0 < c := by
    unfold c weight
    exact div_pos (Real.exp_pos _) (pow_pos
      (zero_lt_one.trans_le (slowRadius_one_le _ _)) _)
  filter_upwards [eventually_ge_atTop (max 1 (1 / c))] with t ht
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have hct : 1 ≤ c * t := by
    have h := (div_le_iff₀ hc).mp ((le_max_right _ _).trans ht)
    linarith
  calc
    t ^ k = 1 * t ^ k := (one_mul _).symm
    _ ≤ (c * t) * t ^ k := mul_le_mul_of_nonneg_right hct (by positivity)
    _ = c * t ^ (k + 1) := by rw [pow_succ]; ring
    _ ≤ ‖slowSum g (t : ℂ)‖ := slowSum_ray_lower hg (zero_le_one.trans ht1) _

/-- At a clock-good time, the entire reachable disk has a uniform
exponentially small relative-growth bound. The initial radial offset
may be any C satisfying the displayed finite inequalities. -/
theorem slowSum_reachable_clock_bound {g : ℕ → ℕ} (hg : Monotone g)
    {k : ℕ} {t C W : ℝ} {z : ℂ}
    (ht : 4 ≤ t) (hC : 0 ≤ C) (hCt : C ≤ t)
    (hCk : C ≤ (k : ℝ) + 2) (htg : t ≤ (g (k + 1) : ℝ))
    (hz : ‖z‖ ≤ t + C) (hW : t ^ (2 * k) ≤ W) :
    ‖slowSum g z‖ / W ≤ error / (2 : ℝ) ^ k := by
  have ht0 : 0 ≤ t := by linarith
  have htpos : 0 < t := by linarith
  have hWpos : 0 < W := (pow_pos htpos _).trans_le hW
  have hR : t + C ≤ slowRadius g (k + 1) := by
    unfold slowRadius
    apply le_trans _ (le_max_right _ _)
    push_cast
    linarith
  have hb := slowSum_disk_bound hg hR hz
  have hR1 : 1 ≤ t + C := by linarith
  rw [max_eq_right hR1] at hb
  have he : 0 ≤ error := tsum_nonneg weight_nonneg
  have hpow : (2 : ℝ) ^ k * (t + C) ^ k ≤ t ^ (2 * k) := by
    rw [← mul_pow, show 2 * k = k + k by omega, pow_add, ← mul_pow]
    apply pow_le_pow_left₀ (by linarith)
    nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht)]
  have htwo : 0 < (2 : ℝ) ^ k := by positivity
  apply (div_le_div_iff₀ hWpos htwo).2
  calc
    ‖slowSum g z‖ * (2 : ℝ) ^ k ≤
        (error * (t + C) ^ k) * (2 : ℝ) ^ k :=
      mul_le_mul_of_nonneg_right hb htwo.le
    _ = error * ((2 : ℝ) ^ k * (t + C) ^ k) := by ring
    _ ≤ error * W := mul_le_mul_of_nonneg_left (hpow.trans hW) he

/-- Adding a comparison factor at least one can only strengthen the
same spatially uniform obstruction. No regularity of the clock or
comparison is needed at the selected time. -/
theorem slowSum_reachable_joint_bound {g : ℕ → ℕ} (hg : Monotone g)
    {k : ℕ} {t C W P : ℝ} {z : ℂ}
    (ht : 4 ≤ t) (hC : 0 ≤ C) (hCt : C ≤ t)
    (hCk : C ≤ (k : ℝ) + 2) (htg : t ≤ (g (k + 1) : ℝ))
    (hz : ‖z‖ ≤ t + C) (hW : t ^ (2 * k) ≤ W) (hP : 1 ≤ P) :
    ‖slowSum g z‖ / (W * P) ≤ error / (2 : ℝ) ^ k := by
  have htpos : 0 < t := by linarith
  have hWpos : 0 < W := (pow_pos htpos _).trans_le hW
  have hWP : W ≤ W * P := le_mul_of_one_le_right hWpos.le hP
  exact (div_le_div₀ (norm_nonneg _) le_rfl hWpos hWP).trans
    (slowSum_reachable_clock_bound hg ht hC hCt hCk htg hz hW)


end Erdos514.JointGrowth
