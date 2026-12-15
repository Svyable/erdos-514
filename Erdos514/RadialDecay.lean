module

public import Erdos514.SimultaneousTukey

/-! # Prescribed radial decay below the bounding number

A single entire function can enforce independently prescribed decay
schedules against every member of a small comparison menu, on every
admissible path. Its maximum modulus may simultaneously exceed an
arbitrary integer envelope. No regularity of the schedules is needed.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.RadialDecay

open DominatingThreshold GrowthThreshold SimultaneousTukey

noncomputable def decayCode (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop)
    (R : ℕ → ℝ) (n : ℕ) : ℕ :=
  threshold Φ hΦ (max 1 (R n) * Real.exp (((n : ℝ) + 1) ^ ((n : ℝ) + 1)))

/-- Prescribe the weight of the quotient separately in every radial
unit interval. The cutoff may depend on the path and the comparison. -/
theorem spike_prescribed_decay {g : Code} (S : LocalizedEnvelope.SpikeFamily g)
    (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (R : ℕ → ℝ)
    (hb : EventuallyLe (decayCode Φ hΦ R) g)
    (γ : ℝ → ℂ) (hγ : IsPathToInfinity γ)
    (hesc : Tendsto (fun t => ‖S.sum (γ t)‖) atTop atTop)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in atTop,
      0 ≤ ‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖) ∧
      max 1 (R ⌊‖γ t‖⌋₊) *
        (‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖)) < η := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨C, hC⟩ := S.finite_order_on_paths γ hγ hesc
  obtain ⟨K, hK⟩ := exists_nat_ge (max (N : ℝ) (max 2 (max C (1 / η))))
  filter_upwards [hC, hγ.2.eventually_ge_atTop (K : ℝ)] with t ht hr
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
  have hNN : N ≤ n := by exact_mod_cast (le_max_left (N : ℝ) _).trans hall
  have hn2' : (2 : ℝ) ≤ n :=
    (le_max_left (2 : ℝ) _).trans ((le_max_right _ _).trans hall)
  have hn2 : 2 ≤ n := by exact_mod_cast hn2'
  have hCn : C ≤ (n : ℝ) :=
    (le_max_left C _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hall))
  have hηn : 1 / η ≤ (n : ℝ) :=
    (le_max_right C _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hall))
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
    exact_mod_cast hN n hNN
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

/-- Below b, every menu of comparison/decay-schedule pairs admits one
counterexample, with arbitrary simultaneous radial maximum growth. -/
theorem small_menu_prescribed_decay {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (R : ι → ℕ → ℝ)
    (hsmall : Cardinal.mk ι < boundingNumber) (E : Code) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ HasFiniteOrderOnAsymptoticPaths f ∧
      (∀ᶠ n : ℕ in atTop, (E n : ℝ) ≤ maxModulus f (n : ℝ)) ∧
      ∀ i, ∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          max 1 (R i ⌊‖γ t‖⌋₊) * (‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) < η := by
  let a : ι → Code := fun i => decayCode (F i) (hF i) (R i)
  have hnot : ¬ UnboundedFamily a := by
    intro ha
    let e : (Cardinal.mk ι).out ≃ ι := Cardinal.outMkEquiv
    have hm : Cardinal.mk ι ∈ unboundedSizes := by
      refine ⟨fun i => a (e i), ?_⟩
      intro g
      obtain ⟨i, hi⟩ := ha g
      refine ⟨e.symm i, ?_⟩
      simpa only [Equiv.apply_symm_apply] using hi
    exact (not_le_of_gt hsmall) (boundingNumber_isLeast.2 hm)
  obtain ⟨g, hg⟩ := common_bound_of_not_unbounded a hnot
  let G : Code := fun n => max (g n) (E n)
  let S := Classical.choice (spikeFamily_exists G)
  refine ⟨S.sum, S.differentiable_sum, S.transcendental_sum,
    S.maxModulus_tendsto, S.finite_order_on_paths, ?_, ?_⟩
  · filter_upwards [S.discrete_envelope] with n hn
    exact (show (E n : ℝ) ≤ (G n : ℝ) by
      exact_mod_cast le_max_right (g n) (E n)).trans hn
  · intro i γ hγ he η hη
    apply spike_prescribed_decay S (F i) (hF i) (R i) _ γ hγ he η hη
    filter_upwards [hg i] with n hn
    exact hn.trans (le_max_left (g n) (E n))

end Erdos514.RadialDecay
