module

public import Erdos514.TukeyThreshold

/-!
# Simultaneous Galois–Tukey coding for entire-function growth

The four existing cardinal identities do not themselves give a common
choice of morphisms for both the sustained and intermittent relations.
Here the *same* four maps witness both pairs of relational reductions.
No additional analytic existence theorem is required.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SimultaneousTukey

open DominatingThreshold GrowthThreshold TukeyThreshold

abbrev Entire := {f : ℂ → ℂ // Differentiable ℂ f ∧ Transcendental ℂ[X] f}

abbrev Comparison := {Φ : ℝ → ℝ // Tendsto Φ atTop atTop}

abbrev Code := ℕ → ℕ

/-- Eventual domination, as a relation between codes. -/
def EventuallyLe (g h : Code) : Prop :=
  ∀ᶠ n in atTop, g n ≤ h n

/-- Strict inequality infinitely often, the intermittent relation. -/
def FrequentlyLt (g h : Code) : Prop :=
  ∃ᶠ n in atTop, g n < h n

/-- One collection of four maps witnesses both pairs of relational
reductions. These are implications, not an isomorphism of relations. -/
structure JointCoding where
  functionCode : Entire → Code
  comparisonOfCode : Code → Comparison
  functionOfCode : Code → Entire
  comparisonCode : Comparison → Code
  forwardStrong : ∀ f h, EventuallyLe (functionCode f) h →
    StrongSuccess f.val (comparisonOfCode h).val
  forwardWeak : ∀ f h, FrequentlyLt (functionCode f) h →
    WeakSuccess f.val (comparisonOfCode h).val
  backwardStrong : ∀ g Φ, StrongSuccess (functionOfCode g).val Φ.val →
    EventuallyLe g (comparisonCode Φ)
  backwardWeak : ∀ g Φ, WeakSuccess (functionOfCode g).val Φ.val →
    FrequentlyLt g (comparisonCode Φ)

/-- The eventual-zero estimate from GrowthThreshold, now for an arbitrary
fixed spike family. In particular the witness need not be chosen after
the comparison is given. The proof is adapted from the already proved
eventual_zero_of_bounded_thresholds. -/
theorem spike_eventual_zero {g : Code} (S : LocalizedEnvelope.SpikeFamily g)
    (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop)
    (hb : EventuallyLe (shiftedThreshold Φ hΦ) g)
    (γ : ℝ → ℂ) (hγ : IsPathToInfinity γ)
    (hesc : Tendsto (fun t => ‖S.sum (γ t)‖) atTop atTop)
    (η : ℝ) (hη : 0 < η) :
    ∀ᶠ t in atTop,
      0 ≤ ‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖) ∧
      ‖S.sum (γ t)‖ / Φ (maxModulus S.sum ‖γ t‖) < η := by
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
  have hthreshold : (shiftedThreshold Φ hΦ n : ℝ) ≤ (g n : ℝ) := by
    exact_mod_cast hN n hNN
  let x : ℝ := (n : ℝ) + 1
  have hbig : Real.exp (x ^ x) ≤ Φ (maxModulus S.sum r) :=
    threshold_spec Φ hΦ _ _ (hthreshold.trans hpeak)
  have hden : 0 < Φ (maxModulus S.sum r) := (Real.exp_pos _).trans_le hbig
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
  calc
    ‖S.sum (γ t)‖ / Φ (maxModulus S.sum r)
        ≤ Real.exp (x ^ (x - 1)) / Real.exp (x ^ x) :=
      div_le_div₀ (Real.exp_pos _).le hnum (Real.exp_pos _) hbig
    _ ≤ 1 / x := by
      rw [div_le_iff₀ (Real.exp_pos _)]
      linarith [SmallMenu.exp_rpow_le hx (le_refl (x - 1))]
    _ < η := hinv

/-- The spike family can be fixed solely from its integer envelope. -/
theorem spikeFamily_exists (g : Code) : Nonempty (LocalizedEnvelope.SpikeFamily g) := by
  obtain ⟨U, ho, hd, hex⟩ := SectorSpikes.localized_spikes
  exact ⟨⟨U, ho, hd, fun n => Classical.choice (hex n _)⟩⟩

/-- Simultaneous strong and weak Galois–Tukey equivalences, witnessed
by a single coding of functions and comparisons in each direction. -/
theorem exists_jointCoding : Nonempty JointCoding := by
  classical
  choose s hs using fun f : Entire =>
    strong_success_of_dominates f.property.1 f.property.2
  choose w hw using fun f : Entire =>
    weak_success_of_frequently f.property.1 f.property.2
  let S : (g : Code) → LocalizedEnvelope.SpikeFamily g :=
    fun g => Classical.choice (spikeFamily_exists g)
  refine ⟨{
    functionCode := fun f n => max (s f n) (w f n)
    comparisonOfCode := fun h => ⟨stepComparison (hull h), stepComparison_tendsto _⟩
    functionOfCode := fun g => ⟨(S g).sum, (S g).differentiable_sum, (S g).transcendental_sum⟩
    comparisonCode := fun Φ n =>
      max (threshold Φ.val Φ.property (Real.exp ((n : ℝ) ^ (n : ℝ))))
        (shiftedThreshold Φ.val Φ.property n)
    forwardStrong := ?_
    forwardWeak := ?_
    backwardStrong := ?_
    backwardWeak := ?_ }⟩
  · intro f h hh
    apply hs f (hull h)
    filter_upwards [hh] with n hn
    exact (le_max_left (s f n) (w f n)).trans (hn.trans (le_hull le_rfl))
  · intro f h hh
    apply hw f h
    exact hh.mono fun n hn => lt_of_le_of_lt (le_max_right (s f n) (w f n)) hn
  · intro g Φ hsucc
    have he := threshold_ge_of_strong_success (S g).maxModulus_tendsto
      (S g).finite_order_on_paths (S g).discrete_envelope Φ.property hsucc
    exact he.mono fun n hn => hn.trans (le_max_left _ _)
  · intro g Φ hsucc
    by_contra hnot
    have hbound : ∀ᶠ n in atTop, shiftedThreshold Φ.val Φ.property n ≤ g n := by
      have he := not_frequently.mp hnot
      exact he.mono fun n hn =>
        (le_max_right _ _).trans (le_of_not_gt hn)
    obtain ⟨γ, hγ, he, hlarge⟩ := hsucc
    obtain ⟨T, hT⟩ := eventually_atTop.1
      (spike_eventual_zero (S g) Φ.val Φ.property hbound γ hγ he 1 zero_lt_one)
    obtain ⟨t, htt, hq⟩ := hlarge 1 T
    exact (not_lt_of_ge hq) (hT t htt).2

end Erdos514.SimultaneousTukey
