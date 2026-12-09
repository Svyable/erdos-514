module

public import Erdos514.RadialDecay

/-! # Synchronized prescribed radial decay below the dominating number -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SynchronizedRadialDecay

open DominatingThreshold GrowthThreshold SimultaneousTukey RadialDecay

/-- The family of finite submenus is still smaller than d. -/
theorem finset_mk_lt_d {ι : Type} (hsmall : Cardinal.mk ι < dominatingNumber) :
    Cardinal.mk (Finset ι) < dominatingNumber := by
  rcases finite_or_infinite ι with h | h
  · letI : Finite ι := h
    exact (Cardinal.mk_lt_aleph0_iff.mpr (inferInstance : Finite (Finset ι))).trans
      SmallMenu.aleph0_lt_dominatingNumber
  · letI : Infinite ι := h
    simpa only [Cardinal.mk_finset_of_infinite] using hsmall

/-- One sequence beats each finite submenu simultaneously infinitely often. -/
theorem finite_submenu_escape {ι : Type} (a : ι → Code)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ g : Code, ∀ s : Finset ι, ∃ᶠ n in atTop, ∀ i ∈ s, a i n ≤ g n := by
  classical
  let H : Finset ι → Code := fun s n => ∑ i ∈ s, a i n
  have hnd := SmallMenu.not_dominating_of_lt H (finset_mk_lt_d hsmall)
  simp only [Dominating, not_forall, not_exists] at hnd
  obtain ⟨g, hg⟩ := hnd
  refine ⟨g, fun s => ?_⟩
  exact (not_eventually.mp (hg s)).mono fun n hn i hi =>
    (show a i n ≤ H s n from Finset.single_le_sum
      (f := fun j => a j n) (fun _ _ => Nat.zero_le _) hi).trans
      (le_of_lt (lt_of_not_ge hn))

/-- The cutoff precedes the choices of comparison and schedule. -/
theorem spike_decay_uniform_on_good_annuli {g : Code} (S : LocalizedEnvelope.SpikeFamily g)
    (γ : ℝ → ℂ) (hγ : IsPathToInfinity γ)
    (hesc : Tendsto (fun t => ‖S.sum (γ t)‖) atTop atTop)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in atTop, ∀ (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (R : ℕ → ℝ),
      decayCode Φ hΦ R ⌊‖γ t‖⌋₊ ≤ g ⌊‖γ t‖⌋₊ →
      0 ≤ ‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖) ∧
      max 1 (R ⌊‖γ t‖⌋₊) *
        (‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖)) < η := by
  obtain ⟨C, hC⟩ := S.finite_order_on_paths γ hγ hesc
  obtain ⟨K, hK⟩ := exists_nat_ge (max 2 (max C (1 / η)))
  filter_upwards [hC, hγ.2.eventually_ge_atTop (K : ℝ)] with t ht hr
  intro Φ hΦ R hb
  let r : ℝ := ‖γ t‖
  let n : ℕ := ⌊r⌋₊
  have hnr : (n : ℝ) ≤ r := Nat.floor_le (norm_nonneg _)
  have hrn : r < (n : ℝ) + 1 := Nat.lt_floor_add_one r
  have hKn : K ≤ n := by
    by_contra h
    have hle : n + 1 ≤ K := by omega
    have hle' : (n : ℝ) + 1 ≤ (K : ℝ) := by exact_mod_cast hle
    exact (not_lt_of_ge (hle'.trans hr)) hrn
  have hcast : (K : ℝ) ≤ (n : ℝ) := by exact_mod_cast hKn
  have hall := hK.trans hcast
  have hn2' : (2 : ℝ) ≤ n :=
    (le_max_left (2 : ℝ) _).trans hall
  have hn2 : 2 ≤ n := by exact_mod_cast hn2'
  have hCn : C ≤ (n : ℝ) :=
    (le_max_left C _).trans ((le_max_right _ _).trans hall)
  have hηn : 1 / η ≤ (n : ℝ) :=
    (le_max_right C _).trans ((le_max_right _ _).trans hall)
  have hr1 : 1 ≤ r := by linarith
  have hpeak : (g n : ℝ) ≤ maxModulus S.sum r := by
    obtain ⟨k, hk⟩ : ∃ k : ℕ, n = k + 2 := ⟨n - 2, by omega⟩
    have hpoint : ‖S.point k‖ ≤ r := by
      rw [S.point_norm]
      rw [hk] at hnr
      push_cast at hnr
      exact hnr
    have hlow := S.peak_lower k
    rw [hk]
    exact (show (g (k + 2) : ℝ) ≤ ‖S.sum (S.point k)‖ by
      linarith [Real.exp_pos ((k : ℝ) + 2)]).trans
      (S.le_maxModulus_of_norm_le (by linarith : 0 < r) hpoint)
  have hthreshold : (decayCode Φ hΦ R n : ℝ) ≤ (g n : ℝ) := by
    exact_mod_cast hb
  let x : ℝ := (n : ℝ) + 1
  let K : ℝ := max 1 (R n)
  have hKpos : 0 < K := zero_lt_one.trans_le (le_max_left _ _)
  have hbig : K * Real.exp (x ^ x) ≤ Φ (maxModulus S.sum r) :=
    threshold_spec Φ hΦ _ _ (hthreshold.trans hpeak)
  have hden : 0 < Φ (maxModulus S.sum r) :=
    (mul_pos hKpos (Real.exp_pos _)).trans_le hbig
  have hx : 1 ≤ x := by dsimp [x]; linarith
  have hpow : r ^ C ≤ x ^ (x - 1) := by
    calc
      _ ≤ r ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 hCn
      _ ≤ x ^ (n : ℝ) := Real.rpow_le_rpow (by linarith : 0 ≤ r) hrn.le (by positivity)
      _ = x ^ (x - 1) := by congr 1; dsimp [x]; ring
  have hnum : ‖S.sum (γ t)‖ ≤ Real.exp (x ^ (x - 1)) :=
    ht.trans (Real.exp_le_exp.mpr hpow)
  have hxpos : 0 < x := by linarith
  have hinv : 1 / x < η := by
    have hlt : 1 / η < x := by dsimp [x]; linarith
    apply (div_lt_iff₀ hxpos).2
    nlinarith [(div_lt_iff₀ hη).mp hlt]
  refine ⟨div_nonneg (norm_nonneg _) hden.le, ?_⟩
  change K * (‖S.sum (γ t)‖ / Φ (maxModulus S.sum r)) < η
  apply lt_of_le_of_lt _ hinv
  rw [← mul_div_assoc, div_le_iff₀ hden]
  calc
    K * ‖S.sum (γ t)‖ ≤ K * Real.exp (x ^ (x - 1)) :=
      mul_le_mul_of_nonneg_left hnum hKpos.le
    _ ≤ K * (Real.exp (x ^ x) * (1 / x)) :=
      mul_le_mul_of_nonneg_left (SmallMenu.exp_rpow_le hx (le_refl (x - 1))) hKpos.le
    _ = (1 / x) * (K * Real.exp (x ^ x)) := by ring
    _ ≤ (1 / x) * Φ (maxModulus S.sum r) :=
      mul_le_mul_of_nonneg_left hbig (by positivity)

/-- Good annuli are selected before the path and tolerance. -/
theorem synchronized_prescribed_decay {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (R : ι → ℕ → ℝ)
    (hsmall : Cardinal.mk ι < dominatingNumber) (E : Code) :
    ∃ (f : ℂ → ℂ) (A : Finset ι → Set ℕ),
      Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ HasFiniteOrderOnAsymptoticPaths f ∧
      (∀ᶠ n : ℕ in atTop, (E n : ℝ) ≤ maxModulus f (n : ℝ)) ∧
      (∀ s, ∃ᶠ n in atTop, n ∈ A s) ∧
      (∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, ∀ s : Finset ι,
          ⌊‖γ t‖⌋₊ ∈ A s → ∀ i ∈ s,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          max 1 (R i ⌊‖γ t‖⌋₊) * (‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) < η) := by
  let a : ι → Code := fun i => decayCode (F i) (hF i) (R i)
  obtain ⟨g, hg⟩ := finite_submenu_escape a hsmall
  let G : Code := fun n => max (g n) (E n)
  let S := Classical.choice (spikeFamily_exists G)
  let A : Finset ι → Set ℕ := fun s => {n | ∀ i ∈ s, a i n ≤ G n}
  refine ⟨S.sum, A, S.differentiable_sum, S.transcendental_sum,
    S.maxModulus_tendsto, S.finite_order_on_paths, ?_, ?_, ?_⟩
  · filter_upwards [S.discrete_envelope] with n hn
    exact (show (E n : ℝ) ≤ (G n : ℝ) by
      exact_mod_cast le_max_right (g n) (E n)).trans hn
  · intro s
    exact (hg s).mono fun n hn i hi => (hn i hi).trans (le_max_left (g n) (E n))
  · intro γ hγ he η hη
    filter_upwards [spike_decay_uniform_on_good_annuli S γ hγ he η hη] with t ht
    intro s hs i hi
    exact ht (F i) (hF i) (R i) (hs i hi)

/-- Every escaping continuous path visits arbitrarily late points in
any unbounded collection of integer annuli. -/
theorem crosses_good_annuli (A : Set ℕ) (hA : ∃ᶠ n in atTop, n ∈ A)
    (γ : ℝ → ℂ) (hγ : IsPathToInfinity γ) (T : ℝ) :
    ∃ t : ℝ, T ≤ t ∧ ⌊‖γ t‖⌋₊ ∈ A := by
  obtain ⟨N, hN⟩ := exists_nat_ge ‖γ T‖
  obtain ⟨n, hn, hnN⟩ := (hA.and_eventually (eventually_ge_atTop N)).exists
  have hc : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  obtain ⟨t, htt, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 (hN.trans hc)
  simp only at htr
  refine ⟨t, htt, ?_⟩
  simpa only [htr, Nat.floor_natCast] using hn

end Erdos514.SynchronizedRadialDecay
