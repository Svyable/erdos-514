module

public import Erdos514.JointGrowth
public import Erdos514.SmallMenu
public import Erdos514.GrowthThreshold
public import Erdos514.Defs
public import Erdos514.Transcendence
public import research.SlowSumWitness

/-!
# Negative joint-clock bounds on the slow order-zero family

`research/JointClockGrowth.md` §§2–3 records the uniform head/tail
estimate, the superpolynomial clock thresholds, and the two small-menu
obstructions on `E0+`. This file checks those negative bounds in Lean.
It does not assemble the four-threshold joint classification, and it
does not settle Erdős #514.

The disk estimate `slowSum_disk_bound` and the coarser reachable-disk
clock bound `slowSum_reachable_clock_bound` are reused from
`Erdos514.JointGrowth`. The max-modulus identification, positive
coefficients, transcendence and order zero are reused from
`research/SlowSumWitness`. The bounding and dominating numbers are the
existing `boundingNumber` and `dominatingNumber`.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.JointClockNegative

open LocalizedEnvelope JointGrowth DominatingThreshold GrowthThreshold
open SlowSumWitness

/-- Superpolynomial clock: positive, and `W(t)/t^k → ∞` for every `k`. -/
def SuperpolynomialClock (W : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 < W t) ∧
    ∀ k : ℕ, Tendsto (fun t : ℝ => W t / t ^ k) atTop atTop

/-- Speed-bounded escape: `|γ(t)| ≤ t + C` for some finite offset `C`. -/
def SpeedBounded (γ : ℝ → ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 ≤ t → ‖γ t‖ ≤ t + C

/-- Joint quotient `|f(γ(t))| / (W(t) Φ(M_f(|γ(t)|)))`. -/
noncomputable def jointQuotient (f : ℂ → ℂ) (W Φ : ℝ → ℝ) (γ : ℝ → ℂ) (t : ℝ) : ℝ :=
  ‖f (γ t)‖ / (W t * Φ (maxModulus f ‖γ t‖))

theorem error_nonneg : 0 ≤ error :=
  tsum_nonneg weight_nonneg

/-- Head/tail estimate (1), in max-modulus form. The disk form is
`slowSum_disk_bound`. -/
theorem slowSum_maxModulus_head_tail {g : ℕ → ℕ} (hg : Monotone g) {n : ℕ} {r : ℝ}
    (hr : 0 ≤ r) (hR : r ≤ slowRadius g (n + 1)) :
    maxModulus (slowSum g) r ≤ error * (max 1 r) ^ n := by
  have hpt : ‖(r : ℂ)‖ = r := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr]
  rw [slowSum_maxModulus_eq hg hr]
  exact slowSum_disk_bound hg hR hpt.le

/-- Sharp clock consequence (2): on the reachable disk of radius `t+C`,
`|f_g(z)| / W ≤ E_* (2/t)^n` whenever `W ≥ t^{2n}`. -/
theorem slowSum_clock_ratio_bound {g : ℕ → ℕ} (hg : Monotone g)
    {n : ℕ} {t C W : ℝ} {z : ℂ}
    (hnC : C ≤ (n : ℝ)) (hC : 0 ≤ C) (ht : max 2 C ≤ t)
    (htg : t ≤ (g (n + 1) : ℝ)) (hz : ‖z‖ ≤ t + C)
    (hW : t ^ (2 * n) ≤ W) :
    ‖slowSum g z‖ / W ≤ error * (2 / t) ^ n := by
  have ht2 : (2 : ℝ) ≤ t := (le_max_left _ _).trans ht
  have htC : C ≤ t := (le_max_right _ _).trans ht
  have htpos : 0 < t := by linarith
  have hWpos : 0 < W := (pow_pos htpos _).trans_le hW
  have hR : t + C ≤ slowRadius g (n + 1) := by
    unfold slowRadius
    refine le_trans ?_ (le_max_right _ _)
    have : t + C ≤ (g (n + 1) : ℝ) + n := by linarith
    have : (g (n + 1) : ℝ) + n ≤ (g (n + 1) : ℝ) + (n + 1) + 1 := by linarith
    push_cast
    linarith
  have hb := slowSum_disk_bound hg hR hz
  have hrad : 1 ≤ t + C := by linarith
  rw [max_eq_right hrad] at hb
  have hfrac : (t + C) / t ^ 2 ≤ 2 / t := by
    rw [div_le_div_iff₀ (pow_pos htpos 2) htpos]
    nlinarith
  have hpow :
      (t + C) ^ n / t ^ (2 * n) ≤ (2 / t) ^ n := by
    have hsq : t ^ (2 * n) = (t ^ 2) ^ n := pow_mul t 2 n
    rw [hsq, ← div_pow]
    exact pow_le_pow_left₀ (div_nonneg (by linarith) (pow_nonneg htpos.le _)) hfrac _
  have hden : 0 < t ^ (2 * n) := pow_pos htpos _
  apply (div_le_iff₀ hWpos).2
  calc
    ‖slowSum g z‖ ≤ error * (t + C) ^ n := hb
    _ = error * ((t + C) ^ n / t ^ (2 * n) * t ^ (2 * n)) := by
          field_simp [hden.ne']
    _ ≤ error * ((2 / t) ^ n * t ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow hden.le) error_nonneg
    _ ≤ error * ((2 / t) ^ n * W) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hW (pow_nonneg (div_nonneg (by norm_num) htpos.le) _))
            error_nonneg
    _ = error * (2 / t) ^ n * W := by ring

/-- A comparison factor at least one can only strengthen (2). -/
theorem slowSum_joint_ratio_bound {g : ℕ → ℕ} (hg : Monotone g)
    {n : ℕ} {t C W P : ℝ} {z : ℂ}
    (hnC : C ≤ (n : ℝ)) (hC : 0 ≤ C) (ht : max 2 C ≤ t)
    (htg : t ≤ (g (n + 1) : ℝ)) (hz : ‖z‖ ≤ t + C)
    (hW : t ^ (2 * n) ≤ W) (hP : 1 ≤ P) :
    ‖slowSum g z‖ / (W * P) ≤ error * (2 / t) ^ n := by
  have ht2 : (2 : ℝ) ≤ t := (le_max_left _ _).trans ht
  have htpos : 0 < t := by linarith
  have hWpos : 0 < W := (pow_pos htpos _).trans_le hW
  have hWP : W ≤ W * P := le_mul_of_one_le_right hWpos.le hP
  exact (div_le_div₀ (norm_nonneg _) le_rfl hWpos hWP).trans
    (slowSum_clock_ratio_bound hg hnC hC ht htg hz hW)

/-- Superpolynomial growth produces integer thresholds `a_W(n) ≥ 2`. -/
theorem exists_clockThreshold {W : ℝ → ℝ} (hW : SuperpolynomialClock W) (n : ℕ) :
    ∃ a : ℕ, 2 ≤ a ∧ ∀ t : ℝ, (a : ℝ) ≤ t → t ^ (2 * n) ≤ W t := by
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hW.2 (2 * n)).eventually_ge_atTop 1)
  obtain ⟨a, ha⟩ := exists_nat_ge (max 2 T)
  refine ⟨a, ?_, fun t ht => ?_⟩
  · exact_mod_cast (le_max_left (2 : ℝ) T).trans ha
  · have htT : T ≤ t := ((le_max_right (2 : ℝ) T).trans ha).trans ht
    have ht2 : (2 : ℝ) ≤ t := ((le_max_left (2 : ℝ) T).trans ha).trans ht
    have hpow : 0 < t ^ (2 * n) := pow_pos (by linarith) _
    have hratio : 1 ≤ W t / t ^ (2 * n) := hT t htT
    rwa [le_div_iff₀ hpow, one_mul] at hratio

noncomputable def clockThreshold (W : ℝ → ℝ) (hW : SuperpolynomialClock W)
    (n : ℕ) : ℕ :=
  Classical.choose (exists_clockThreshold hW n)

theorem clockThreshold_two_le {W : ℝ → ℝ} (hW : SuperpolynomialClock W) (n : ℕ) :
    2 ≤ clockThreshold W hW n :=
  (Classical.choose_spec (exists_clockThreshold hW n)).1

theorem clockThreshold_spec {W : ℝ → ℝ} (hW : SuperpolynomialClock W) (n : ℕ)
    {t : ℝ} (ht : (clockThreshold W hW n : ℝ) ≤ t) :
    t ^ (2 * n) ≤ W t :=
  (Classical.choose_spec (exists_clockThreshold hW n)).2 t ht

/-- Strictly increasing majorant with `g n ≥ n+1` and `g ≥ g₀`. -/
def increasingMajorant (g0 : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (g0 0) 1
  | n + 1 =>
      max (increasingMajorant g0 n + 1) (max (g0 (n + 1)) (n + 2))

theorem increasingMajorant_ge (g0 : ℕ → ℕ) (n : ℕ) :
    g0 n ≤ increasingMajorant g0 n := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact (le_max_left _ _).trans (le_max_right _ _)

theorem increasingMajorant_ge_succ (g0 : ℕ → ℕ) (n : ℕ) :
    n + 1 ≤ increasingMajorant g0 n := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact (le_max_right _ _).trans (le_max_right _ _)

theorem increasingMajorant_succ_gt (g0 : ℕ → ℕ) (n : ℕ) :
    increasingMajorant g0 n < increasingMajorant g0 (n + 1) := by
  have : increasingMajorant g0 n + 1 ≤ increasingMajorant g0 (n + 1) :=
    le_max_left _ _
  exact Nat.lt_of_succ_le this

theorem increasingMajorant_strictMono (g0 : ℕ → ℕ) :
    StrictMono (increasingMajorant g0) :=
  strictMono_nat_of_lt_succ (increasingMajorant_succ_gt g0)

theorem increasingMajorant_mono (g0 : ℕ → ℕ) :
    Monotone (increasingMajorant g0) :=
  (increasingMajorant_strictMono g0).monotone

/-- Last index `n` with `g n ≤ t`, for a strictly increasing unbounded `g`. -/
theorem exists_intervalIndex {g : ℕ → ℕ} (_hg : StrictMono g)
    (hge : ∀ n, n ≤ g n) {t : ℝ} (ht : (g 0 : ℝ) ≤ t) :
    ∃ n : ℕ, (g n : ℝ) ≤ t ∧ t < (g (n + 1) : ℝ) := by
  have hex : ∃ m : ℕ, t < (g m : ℝ) := by
    obtain ⟨m, hm⟩ := exists_nat_gt t
    refine ⟨m, hm.trans_le ?_⟩
    exact_mod_cast hge m
  let m := Nat.find hex
  have hmpos : m ≠ 0 := by
    intro h0
    have : t < (g 0 : ℝ) := by
      simpa [m, h0] using Nat.find_spec hex
    exact (not_lt_of_ge ht) this
  let n := m - 1
  have hn1 : n + 1 = m := Nat.succ_pred_eq_of_pos (Nat.pos_of_ne_zero hmpos)
  refine ⟨n, ?_, ?_⟩
  · have : ¬ t < (g n : ℝ) :=
      Nat.find_min hex (Nat.pred_lt hmpos)
    exact le_of_not_gt this
  · simpa [hn1] using Nat.find_spec hex

theorem intervalIndex_ge {g : ℕ → ℕ} (hg : StrictMono g)
    {n N : ℕ} {t : ℝ} (_hn : (g n : ℝ) ≤ t) (ht : t < (g (n + 1) : ℝ))
    (hN : (g N : ℝ) ≤ t) : N ≤ n := by
  by_contra h
  have : n + 1 ≤ N := Nat.succ_le_of_lt (lt_of_not_ge h)
  have : (g (n + 1) : ℝ) ≤ (g N : ℝ) := by exact_mod_cast hg.monotone this
  linarith

theorem mk_mem_unboundedSizes {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) : Cardinal.mk ι ∈ unboundedSizes := by
  let e : (Cardinal.mk ι).out ≃ ι := Cardinal.outMkEquiv
  refine ⟨fun j => H (e j), fun g => ?_⟩
  obtain ⟨i, hi⟩ := hH g
  exact ⟨e.symm i, by simpa using hi⟩

theorem not_unbounded_of_lt {ι : Type} (H : ι → ℕ → ℕ)
    (h : Cardinal.mk ι < boundingNumber) : ¬ UnboundedFamily H := fun hH =>
  (boundingNumber_isLeast.2 (mk_mem_unboundedSizes H hH)).not_gt h

theorem exists_frequently_clock_lt {ι : Type} (a : ι → ℕ → ℕ)
    (h : ¬ Dominating a) : ∃ g0 : ℕ → ℕ, ∀ i, ∃ᶠ n : ℕ in atTop, a i n < g0 n := by
  simp only [Dominating, not_forall, not_exists] at h
  obtain ⟨g0, hg0⟩ := h
  refine ⟨g0, fun i => ?_⟩
  exact (not_eventually.mp (hg0 i)).mono fun n hn => lt_of_not_ge hn

theorem slowSum_maxModulus_comp_escape {g : ℕ → ℕ} (hg : Monotone g)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) :
    Tendsto (fun t : ℝ => maxModulus (slowSum g) ‖γ t‖) atTop atTop :=
  (slowSum_maxModulus_tendsto hg).comp hγ.2

theorem comparison_eventually_one {g : ℕ → ℕ} (hg : Monotone g)
    {Φ : ℝ → ℝ} (hΦ : Tendsto Φ atTop atTop)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) :
    ∀ᶠ t : ℝ in atTop, 1 ≤ Φ (maxModulus (slowSum g) ‖γ t‖) :=
  (hΦ.comp (slowSum_maxModulus_comp_escape hg hγ)).eventually_ge_atTop 1

/-- The ratio `E_* (2/t)^n` is small once `t ≥ 4` and `n ≥ 2`. -/
theorem error_two_div_pow_le {n : ℕ} {t : ℝ} (ht : 4 ≤ t) (hn : 2 ≤ n) :
    error * (2 / t) ^ n ≤ error / 4 := by
  have htpos : 0 < t := by linarith
  have hfrac : 2 / t ≤ 1 / 2 := by
    rw [div_le_div_iff₀ htpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hpow : (2 / t) ^ n ≤ (1 / 2 : ℝ) ^ n :=
    pow_le_pow_left₀ (div_nonneg (by norm_num) htpos.le) hfrac _
  have hhalf : (1 / 2 : ℝ) ^ n ≤ (1 / 2 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hn
  have : (2 / t) ^ n ≤ 1 / 4 := by
    have : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
    linarith
  have := mul_le_mul_of_nonneg_left this error_nonneg
  rwa [mul_one_div] at this

theorem error_div_four_lt_one : error / 4 < 1 := by
  have hweight (n : ℕ) : weight n = Real.exp (-1) ^ n := by
    unfold weight
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  have hgeom : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hsum : error = (1 - Real.exp (-1))⁻¹ := by
    unfold error
    simp_rw [hweight]
    exact tsum_geometric_of_lt_one (Real.exp_pos (-1)).le hgeom
  have he : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have hhalf : Real.exp (-1) < 1 / 2 := by
    rw [Real.exp_neg]
    simpa [one_div] using
      (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr he
  have hpos : 0 < 1 - Real.exp (-1) := by linarith
  have : error < 2 := by
    rw [hsum, inv_lt_iff_one_lt_mul₀ hpos]
    linarith
  linarith

/-- A menu of clocks and comparisons of size `< 𝔡` is defeated, for
strong success, by one slow function in `E0+` on every speed-bounded
escaping path. -/
theorem small_dominating_defeats_strong {ι : Type}
    (W Φ : ι → ℝ → ℝ)
    (hW : ∀ i, SuperpolynomialClock (W i))
    (hΦ : ∀ i, Tendsto (Φ i) atTop atTop)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ g : ℕ → ℕ,
      Monotone g ∧
        Differentiable ℂ (slowSum g) ∧
          Transcendental ℂ[X] (slowSum g) ∧
            (∀ n, 0 < slowCoeff g n) ∧
              (∀ ρ : ℝ, 0 < ρ →
                ∀ᶠ r : ℝ in atTop,
                  maxModulus (slowSum g) r ≤ Real.exp (r ^ ρ)) ∧
                ∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ → SpeedBounded γ →
                  ¬ Tendsto (jointQuotient (slowSum g) (W i) (Φ i) γ)
                    atTop atTop := by
  let a : ι → ℕ → ℕ := fun i => clockThreshold (W i) (hW i)
  have hnd := SmallMenu.not_dominating_of_lt a hsmall
  obtain ⟨g0, hg0⟩ := exists_frequently_clock_lt a hnd
  let g := increasingMajorant g0
  have hg := increasingMajorant_mono g0
  refine ⟨g, hg, slowSum_entire hg, slowSum_transcendental hg, slowCoeff_pos g,
    fun _ hρ => slowSum_order_zero hg hρ, ?_⟩
  intro i γ hγ hspeed htend
  obtain ⟨C, hC, hγC⟩ := hspeed
  obtain ⟨T1, hT1⟩ := eventually_atTop.1 (htend.eventually_ge_atTop 1)
  obtain ⟨T2, hT2⟩ :=
    eventually_atTop.1 (comparison_eventually_one hg (hΦ i) hγ)
  obtain ⟨N, hN⟩ := exists_nat_ge (max (C + 2) (max 4 (max T1 T2)))
  obtain ⟨n, hnfreq, hnN⟩ :=
    ((hg0 i).and_eventually (eventually_ge_atTop N)).exists
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hnlarge := hN.trans hncast
  have hnC : C ≤ (n : ℝ) := by
    have : C + 2 ≤ (n : ℝ) := (le_max_left _ _).trans hnlarge
    linarith
  have hn2 : 2 ≤ n := by
    have : (4 : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnlarge)
    exact_mod_cast (show (2 : ℝ) ≤ n by linarith)
  have htn : (4 : ℝ) ≤ (g n : ℝ) := by
    have : (4 : ℝ) ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hnlarge)
    have : (n : ℝ) + 1 ≤ (g n : ℝ) := by
      exact_mod_cast increasingMajorant_ge_succ g0 n
    linarith
  have htT1 : T1 ≤ (g n : ℝ) := by
    have : T1 ≤ (n : ℝ) :=
      (le_max_left T1 T2).trans ((le_max_right (4 : ℝ) _).trans
        ((le_max_right (C + 2) _).trans hnlarge))
    have : (n : ℝ) ≤ (g n : ℝ) := by
      exact_mod_cast (Nat.le_succ n).trans (increasingMajorant_ge_succ g0 n)
    linarith
  have htT2 : T2 ≤ (g n : ℝ) := by
    have : T2 ≤ (n : ℝ) :=
      (le_max_right T1 T2).trans ((le_max_right (4 : ℝ) _).trans
        ((le_max_right (C + 2) _).trans hnlarge))
    have : (n : ℝ) ≤ (g n : ℝ) := by
      exact_mod_cast (Nat.le_succ n).trans (increasingMajorant_ge_succ g0 n)
    linarith
  have hclock : a i n < g n :=
    hnfreq.trans_le (increasingMajorant_ge g0 n)
  have hthr : (clockThreshold (W i) (hW i) n : ℝ) ≤ (g n : ℝ) := by
    exact_mod_cast (Nat.le_of_lt hclock)
  have hWpow : (g n : ℝ) ^ (2 * n) ≤ W i (g n) :=
    clockThreshold_spec (hW i) n hthr
  have htle : (g n : ℝ) ≤ (g (n + 1) : ℝ) := by
    exact_mod_cast (increasingMajorant_strictMono g0).le_iff_le.mpr (Nat.le_succ n)
  have htmax : max 2 C ≤ (g n : ℝ) :=
    max_le (by linarith) (hnC.trans (by
      exact_mod_cast (Nat.le_succ n).trans (increasingMajorant_ge_succ g0 n)))
  have hγt : ‖γ (g n)‖ ≤ (g n : ℝ) + C :=
    hγC _ (by linarith)
  have hP : 1 ≤ Φ i (maxModulus (slowSum g) ‖γ (g n)‖) := hT2 _ htT2
  have hJ := slowSum_joint_ratio_bound hg hnC hC htmax htle hγt hWpow hP
  have hsmallJ : jointQuotient (slowSum g) (W i) (Φ i) γ (g n) < 1 := by
    have := hJ.trans (error_two_div_pow_le htn hn2)
    exact this.trans_lt error_div_four_lt_one
  have : 1 ≤ jointQuotient (slowSum g) (W i) (Φ i) γ (g n) := hT1 _ htT1
  linarith

/-- A menu of size `< 𝔟` is defeated, for weak success: the joint
quotient tends to zero at all late times on every speed-bounded
escaping path. -/
theorem small_bounding_defeats_weak {ι : Type}
    (W Φ : ι → ℝ → ℝ)
    (hW : ∀ i, SuperpolynomialClock (W i))
    (hΦ : ∀ i, Tendsto (Φ i) atTop atTop)
    (hsmall : Cardinal.mk ι < boundingNumber) :
    ∃ g : ℕ → ℕ,
      Monotone g ∧
        Differentiable ℂ (slowSum g) ∧
          Transcendental ℂ[X] (slowSum g) ∧
            (∀ n, 0 < slowCoeff g n) ∧
              (∀ ρ : ℝ, 0 < ρ →
                ∀ᶠ r : ℝ in atTop,
                  maxModulus (slowSum g) r ≤ Real.exp (r ^ ρ)) ∧
                ∀ i : ι, ∀ γ : ℝ → ℂ, IsPathToInfinity γ → SpeedBounded γ →
                  Tendsto (jointQuotient (slowSum g) (W i) (Φ i) γ)
                    atTop (𝓝 0) := by
  let a : ι → ℕ → ℕ := fun i => clockThreshold (W i) (hW i)
  have hnot := not_unbounded_of_lt a hsmall
  obtain ⟨g0, hg0⟩ := common_bound_of_not_unbounded a hnot
  let g := increasingMajorant g0
  have hg := increasingMajorant_mono g0
  have hstrict := increasingMajorant_strictMono g0
  have hge : ∀ n, n ≤ g n := fun n =>
    (Nat.le_succ n).trans (increasingMajorant_ge_succ g0 n)
  refine ⟨g, hg, slowSum_entire hg, slowSum_transcendental hg, slowCoeff_pos g,
    fun _ hρ => slowSum_order_zero hg hρ, ?_⟩
  intro i γ hγ hspeed
  obtain ⟨C, hC, hγC⟩ := hspeed
  obtain ⟨Nclk, hNclk⟩ := eventually_atTop.1 (hg0 i)
  obtain ⟨TΦ, hTΦ⟩ :=
    eventually_atTop.1 (comparison_eventually_one hg (hΦ i) hγ)
  refine Metric.tendsto_atTop.2 fun ε hε => ?_
  have hratio :
      Tendsto (fun t : ℝ => error * (2 / t) ^ 2) atTop (𝓝 0) := by
    have : Tendsto (fun t : ℝ => (2 / t) ^ 2) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun t : ℝ => 2 / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using hdiv.pow 2
    simpa using this.const_mul error
  obtain ⟨Tε, hTε⟩ := Metric.tendsto_atTop.1 hratio ε hε
  obtain ⟨Nc, hNc⟩ := exists_nat_ge C
  let N : ℕ := max Nclk (max Nc 2)
  let T0 : ℝ := max (g N : ℝ) (max 4 (max C (max TΦ Tε)))
  refine ⟨T0, fun t ht => ?_⟩
  have htN : (g N : ℝ) ≤ t := (le_max_left _ _).trans ht
  have ht0 : (g 0 : ℝ) ≤ t :=
    (Nat.cast_le.mpr (hstrict.monotone (Nat.zero_le N))).trans htN
  obtain ⟨n, hng, htn⟩ := exists_intervalIndex hstrict hge ht0
  have hnN : N ≤ n := intervalIndex_ge hstrict hng htn htN
  have ht4 : (4 : ℝ) ≤ t :=
    (le_max_left (4 : ℝ) _).trans ((le_max_right (g N : ℝ) _).trans ht)
  have htC : C ≤ t :=
    (le_max_left C _).trans ((le_max_right (4 : ℝ) _).trans
      ((le_max_right (g N : ℝ) _).trans ht))
  have htΦ : TΦ ≤ t :=
    (le_max_left TΦ _).trans ((le_max_right C _).trans
      ((le_max_right (4 : ℝ) _).trans ((le_max_right (g N : ℝ) _).trans ht)))
  have htε : Tε ≤ t :=
    (le_max_right TΦ Tε).trans ((le_max_right C _).trans
      ((le_max_right (4 : ℝ) _).trans ((le_max_right (g N : ℝ) _).trans ht)))
  have hNclk_n : Nclk ≤ n := (le_max_left Nclk _).trans hnN
  have hnC : C ≤ (n : ℝ) :=
    hNc.trans (Nat.cast_le.mpr ((le_max_left Nc 2).trans ((le_max_right Nclk _).trans hnN)))
  have hclock : a i n ≤ g0 n := hNclk n hNclk_n
  have hthr : (clockThreshold (W i) (hW i) n : ℝ) ≤ t := by
    have : (a i n : ℝ) ≤ (g n : ℝ) := by
      exact_mod_cast hclock.trans (increasingMajorant_ge g0 n)
    exact this.trans hng
  have hWpow : t ^ (2 * n) ≤ W i t := clockThreshold_spec (hW i) n hthr
  have htle : t ≤ (g (n + 1) : ℝ) := htn.le
  have htmax : max 2 C ≤ t := max_le (by linarith) htC
  have hγt : ‖γ t‖ ≤ t + C := hγC t (by linarith)
  have hP : 1 ≤ Φ i (maxModulus (slowSum g) ‖γ t‖) := hTΦ t htΦ
  have hJ := slowSum_joint_ratio_bound hg hnC hC htmax htle hγt hWpow hP
  have hn2 : 2 ≤ n := (le_max_right Nc 2).trans ((le_max_right Nclk _).trans hnN)
  have hpowle : (2 / t) ^ n ≤ (2 / t) ^ 2 :=
    pow_le_pow_of_le_one (div_nonneg (by norm_num) (by linarith))
      (by
        rw [div_le_one (by linarith : (0 : ℝ) < t)]
        linarith)
      hn2
  have hbound : jointQuotient (slowSum g) (W i) (Φ i) γ t ≤ error * (2 / t) ^ 2 :=
    hJ.trans (mul_le_mul_of_nonneg_left hpowle error_nonneg)
  have hnonneg : 0 ≤ jointQuotient (slowSum g) (W i) (Φ i) γ t := by
    unfold jointQuotient
    have hWpos : 0 < W i t := (hW i).1 t
    have hPpos : 0 < Φ i (maxModulus (slowSum g) ‖γ t‖) :=
      zero_lt_one.trans_le hP
    exact div_nonneg (norm_nonneg _) (mul_pos hWpos hPpos).le
  have hdist : dist (jointQuotient (slowSum g) (W i) (Φ i) γ t) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnonneg]
    have hεt := hTε t htε
    rw [Real.dist_eq, sub_zero] at hεt
    have hratio_nonneg : 0 ≤ error * (2 / t) ^ 2 :=
      mul_nonneg error_nonneg (pow_nonneg (div_nonneg (by norm_num) (by linarith)) _)
    have : |error * (2 / t) ^ 2| = error * (2 / t) ^ 2 := abs_of_nonneg hratio_nonneg
    exact hbound.trans_lt (this ▸ hεt)
  exact hdist

end Erdos514.JointClockNegative

#print axioms Erdos514.JointClockNegative.SuperpolynomialClock
#print axioms Erdos514.JointClockNegative.SpeedBounded
#print axioms Erdos514.JointClockNegative.jointQuotient
#print axioms Erdos514.JointClockNegative.error_nonneg
#print axioms Erdos514.JointClockNegative.slowSum_maxModulus_head_tail
#print axioms Erdos514.JointClockNegative.slowSum_clock_ratio_bound
#print axioms Erdos514.JointClockNegative.slowSum_joint_ratio_bound
#print axioms Erdos514.JointClockNegative.exists_clockThreshold
#print axioms Erdos514.JointClockNegative.clockThreshold
#print axioms Erdos514.JointClockNegative.clockThreshold_two_le
#print axioms Erdos514.JointClockNegative.clockThreshold_spec
#print axioms Erdos514.JointClockNegative.increasingMajorant
#print axioms Erdos514.JointClockNegative.increasingMajorant_ge
#print axioms Erdos514.JointClockNegative.increasingMajorant_ge_succ
#print axioms Erdos514.JointClockNegative.increasingMajorant_succ_gt
#print axioms Erdos514.JointClockNegative.increasingMajorant_strictMono
#print axioms Erdos514.JointClockNegative.increasingMajorant_mono
#print axioms Erdos514.JointClockNegative.exists_intervalIndex
#print axioms Erdos514.JointClockNegative.intervalIndex_ge
#print axioms Erdos514.JointClockNegative.mk_mem_unboundedSizes
#print axioms Erdos514.JointClockNegative.not_unbounded_of_lt
#print axioms Erdos514.JointClockNegative.exists_frequently_clock_lt
#print axioms Erdos514.JointClockNegative.slowSum_maxModulus_comp_escape
#print axioms Erdos514.JointClockNegative.comparison_eventually_one
#print axioms Erdos514.JointClockNegative.error_two_div_pow_le
#print axioms Erdos514.JointClockNegative.error_div_four_lt_one
#print axioms Erdos514.JointClockNegative.small_dominating_defeats_strong
#print axioms Erdos514.JointClockNegative.small_bounding_defeats_weak
