module

public import Solution
public import Erdos514.PathLength

/-! Independent growth and scalar estimates for the short-ascent route to
514(ii). The existing verified part-(i) path supplies the global radial
growth input; it is not used as a quantitative length certificate. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.ArcTime

/-- The tail of a continuous escaping path meets every sufficiently large
circle. No rectifiability or restriction on earlier visits is needed. -/
theorem tail_hits_circle {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ)
    (T : ℝ) {r : ℝ} (hr : ‖γ T‖ ≤ r) :
    ∃ t : ℝ, T ≤ t ∧ ‖γ t‖ = r := by
  obtain ⟨s, hs, hsR⟩ := ((eventually_ge_atTop T).and
    (hγ.2.eventually_ge_atTop r)).exists
  have himg : IsPreconnected ((fun t : ℝ => ‖γ t‖) '' Ici T) :=
    isPreconnected_Ici.image _ hγ.1.norm.continuousOn
  have hsub := himg.Icc_subset
    (Set.mem_image_of_mem (fun t : ℝ => ‖γ t‖) (show T ∈ Ici T from le_rfl))
    (Set.mem_image_of_mem (fun t : ℝ => ‖γ t‖) (show s ∈ Ici T from hs))
  obtain ⟨t, ht, heq⟩ := hsub ⟨hr, hsR⟩
  exact ⟨t, ht, heq⟩

/-- Part (i), already proved unconditionally, implies the required global
lower bound at EVERY sufficiently large radius, not merely a subsequence. -/
theorem eventual_pow_le_maxModulus {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (n : ℕ) :
    ∀ᶠ r : ℝ in atTop, r ^ n ≤ maxModulus f r := by
  obtain ⟨γ, hγ, hg, _⟩ := adaptive_comparison f hf ht
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((hg n).eventually_ge_atTop 1)
  filter_upwards [eventually_ge_atTop (max 1 ‖γ T‖)] with r hr
  obtain ⟨t, htT, htr⟩ := tail_hits_circle hγ T ((le_max_right _ _).trans hr)
  have hrp : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hp : 0 < ‖γ t‖ ^ n := by rw [htr]; positivity
  have hq := hT t htT
  rw [norm_div, norm_pow, one_le_div hp] at hq
  rw [htr] at hq
  exact hq.trans (PathLength.norm_le_maxModulus_disk hf hrp htr.le)

/-- Exponentially small inverse-radius scale. At level exp(b*s), radii
exp(η*s) suffice eventually for every fixed positive η. -/
theorem eventual_exp_le_maxModulus {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) (b : ℝ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ s : ℝ in atTop, Real.exp (b * s) ≤ maxModulus f (Real.exp (η * s)) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (b / η)
  have hnη : b ≤ (n : ℝ) * η := (div_le_iff₀ hη).1 hn
  have hscale : Tendsto (fun s : ℝ => Real.exp (η * s)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hη)
  filter_upwards [hscale.eventually (eventual_pow_le_maxModulus hf ht n),
    eventually_ge_atTop (0 : ℝ)] with s hs hs0
  calc
    Real.exp (b * s) ≤ Real.exp ((n : ℝ) * (η * s)) := by
      apply Real.exp_le_exp.mpr
      calc
        b * s ≤ ((n : ℝ) * η) * s := mul_le_mul_of_nonneg_right hnη hs0
        _ = _ := by ring
    _ = Real.exp (η * s) ^ n := by rw [Real.exp_nat_mul]
    _ ≤ _ := hs

/-- A geometric majorant for a nonnegative scalar recurrence. Its forcing
term has a common nondecreasing envelope E. The constant absorbs the initial
value. No complex analysis or path-length theory occurs in this step. -/
theorem recurrence_majorant {S R E : ℕ → ℝ} {A C K Q B : ℝ}
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K) (hQ : 1 ≤ Q)
    (hAQ : A + C * K ≤ Q) (hB : 1 ≤ B)
    (hE : Monotone E) (hE1 : ∀ n, 1 ≤ E n)
    (hR : ∀ n, R n ≤ K * E n)
    (hS0 : S 0 ≤ B)
    (hstep : ∀ n, S (n+1) ≤ A * S n + C * R n) :
    ∀ n, S n ≤ B * Q ^ n * E n := by
  intro n
  induction n with
  | zero =>
    simp only [pow_zero, mul_one]
    exact hS0.trans (le_mul_of_one_le_right (zero_le_one.trans hB) (hE1 0))
  | succ n ih =>
    have hQn : 1 ≤ Q ^ n := one_le_pow₀ hQ
    have hBQ : 1 ≤ B * Q ^ n := by
      calc
        1 ≤ B := hB
        _ ≤ B * Q ^ n := le_mul_of_one_le_right (zero_le_one.trans hB) hQn
    have hEn : 0 ≤ E n := zero_le_one.trans (hE1 n)
    have hbase : 0 ≤ B * Q ^ n * E n := by positivity
    calc
      S (n+1) ≤ A * S n + C * R n := hstep n
      _ ≤ A * (B * Q ^ n * E n) + C * (K * E n) :=
        add_le_add (mul_le_mul_of_nonneg_left ih hA)
          (mul_le_mul_of_nonneg_left (hR n) hC)
      _ ≤ A * (B * Q ^ n * E n) + (C * K) * (B * Q ^ n * E n) := by
        have hforce : C * (K * E n) ≤ (C * K) * (B * Q ^ n * E n) := by
          calc
            C * (K * E n) = (C * K) * E n := by ring
            _ ≤ (C * K) * (B * Q ^ n * E n) :=
              mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hEn hBQ) (mul_nonneg hC hK)
        exact add_le_add le_rfl hforce
      _ = (A + C * K) * (B * Q ^ n * E n) := by ring
      _ ≤ Q * (B * Q ^ n * E n) := mul_le_mul_of_nonneg_right hAQ hbase
      _ = B * Q ^ (n+1) * E n := by rw [pow_succ]; ring
      _ ≤ B * Q ^ (n+1) * E (n+1) :=
        mul_le_mul_of_nonneg_left (hE (Nat.le_succ n)) (by positivity)

end Erdos514.ArcTime
