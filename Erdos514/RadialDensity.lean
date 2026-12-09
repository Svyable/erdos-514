module

public import Erdos514.RadialDecayWindows

/-! # Upper-density-one synchronized radial obstruction

A single entire witness for a menu below the dominating number admits
a coherent family of good radial sets: each has upper natural density
one, and the set for a union of finite submenus is the intersection of
their good sets. The path cutoff is uniform over all such submenus.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.RadialDensity

open DominatingThreshold GrowthThreshold SimultaneousTukey RadialDecay
open SynchronizedRadialDecay RadialDecayWindows

/-- The bad integer radii in the inclusive prefix [0,N]. -/
noncomputable def badPrefix (A : Set ℕ) (N : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (N + 1)).filter (fun k => k ∉ A)

/-- Exact integer formulation of upper natural density one.
For every q>0, the fraction of bad radii is at most 1/q on
arbitrarily large prefixes. Including q=0 adds only a trivial case. -/
def UpperDensityOne (A : Set ℕ) : Prop :=
  ∀ q N₀ : ℕ, ∃ N : ℕ, N₀ ≤ N ∧ q * (badPrefix A N).card ≤ N + 1

/-- Quadratic good windows force upper natural density one. -/
theorem upperDensityOne_of_quadratic_windows {A : Set ℕ}
    (h : ∃ᶠ n : ℕ in atTop, ∀ k : ℕ, n ≤ k → k ≤ n + n * n → k ∈ A) :
    UpperDensityOne A := by
  classical
  intro q N₀
  obtain ⟨n, hn, hb⟩ := (h.and_eventually (eventually_ge_atTop (max q N₀))).exists
  have hqn : q ≤ n := (le_max_left q N₀).trans hb
  have hNn : N₀ ≤ n := (le_max_right q N₀).trans hb
  let N := n + n * n
  have hsub : badPrefix A N ⊆ Finset.range n := by
    intro k hk
    have hk' : k ∈ (Finset.range (N + 1)).filter (fun k => k ∉ A) := by
      simpa only [badPrefix] using hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hk'
    have hkN' := Finset.mem_range.mp hkN
    apply Finset.mem_range.mpr
    by_contra hnot
    exact hbad (hn k (by omega) (by dsimp [N] at hkN'; omega))
  have hc := Finset.card_le_card hsub
  rw [Finset.card_range] at hc
  refine ⟨N, by dsimp [N]; omega, ?_⟩
  calc
    q * (badPrefix A N).card ≤ n * (badPrefix A N).card :=
      Nat.mul_le_mul_right _ hqn
    _ ≤ n * n := Nat.mul_le_mul_left _ hc
    _ ≤ N + 1 := by dsimp [N]; omega

/-- Upper density one is preserved by supersets. -/
theorem upperDensityOne_mono {A B : Set ℕ} (h : UpperDensityOne A)
    (hAB : A ⊆ B) : UpperDensityOne B := by
  classical
  intro q N₀
  obtain ⟨N, hN, hb⟩ := h q N₀
  have hsub : badPrefix B N ⊆ badPrefix A N := by
    intro k hk
    have hk' : k ∈ (Finset.range (N + 1)).filter (fun k => k ∉ B) := by
      simpa only [badPrefix] using hk
    obtain ⟨hkN, hbad⟩ := Finset.mem_filter.mp hk'
    unfold badPrefix
    exact Finset.mem_filter.mpr ⟨hkN, fun ha => hbad (hAB ha)⟩
  exact ⟨N, hN, (Nat.mul_le_mul_left q (Finset.card_le_card hsub)).trans hb⟩

/-- A coherent family of upper-density-one radial sets and one entire
witness realizes independently prescribed decay for every finite submenu.
The cutoff is chosen before the submenu and good radius. -/
theorem density_one_synchronized_decay {ι : Type} [DecidableEq ι]
    (F : ι → ℝ → ℝ) (hF : ∀ i, Tendsto (F i) atTop atTop)
    (R : ι → ℕ → ℝ) (hsmall : Cardinal.mk ι < dominatingNumber) (E : Code) :
    ∃ (f : ℂ → ℂ) (A : Finset ι → Set ℕ),
      Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ HasFiniteOrderOnAsymptoticPaths f ∧
      (∀ᶠ n : ℕ in atTop, (E n : ℝ) ≤ maxModulus f (n : ℝ)) ∧
      (A ∅ = Set.univ) ∧
      (∀ s u, A (s ∪ u) = A s ∩ A u) ∧
      (∀ s, UpperDensityOne (A s) ∧ ∃ᶠ n in atTop, n ∈ A s) ∧
      (∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, ∀ s : Finset ι,
          ⌊‖γ t‖⌋₊ ∈ A s → ∀ i ∈ s,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          max 1 (R i ⌊‖γ t‖⌋₊) * (‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) < η) := by
  let a : ι → Code := fun i => decayCode (F i) (hF i) (R i)
  obtain ⟨g, hg⟩ := finite_block_escape a hsmall
    (fun n => Finset.Icc n (n + n * n)) (fun n k hk => (Finset.mem_Icc.mp hk).1)
  let G : Code := fun n => max (g n) (E n)
  let S := Classical.choice (spikeFamily_exists G)
  let A : Finset ι → Set ℕ := fun s => {k | ∀ i ∈ s, a i k ≤ G k}
  have hw : ∀ s : Finset ι, ∃ᶠ n : ℕ in atTop,
      ∀ k : ℕ, n ≤ k → k ≤ n + n * n → k ∈ A s := by
    intro s
    apply (hg s).mono
    intro n hn k hnk hkn i hi
    exact (hn k (Finset.mem_Icc.mpr ⟨hnk, hkn⟩) i hi).trans (le_max_left (g k) (E k))
  refine ⟨S.sum, A, S.differentiable_sum, S.transcendental_sum,
    S.maxModulus_tendsto, S.finite_order_on_paths, ?_, ?_, ?_, ?_, ?_⟩
  · filter_upwards [S.discrete_envelope] with n hn
    exact (show (E n : ℝ) ≤ (G n : ℝ) by
      exact_mod_cast le_max_right (g n) (E n)).trans hn
  · ext k
    simp [A]
  · intro s u
    ext k
    change (∀ i ∈ s ∪ u, a i k ≤ G k) ↔
      (∀ i ∈ s, a i k ≤ G k) ∧ (∀ i ∈ u, a i k ≤ G k)
    constructor
    · intro h
      exact ⟨fun i hi => h i (Finset.mem_union.mpr (Or.inl hi)),
        fun i hi => h i (Finset.mem_union.mpr (Or.inr hi))⟩
    · rintro ⟨hs, hu⟩ i hi
      rcases Finset.mem_union.mp hi with hi | hi
      · exact hs i hi
      · exact hu i hi
  · intro s
    exact ⟨upperDensityOne_of_quadratic_windows (hw s),
      (hw s).mono fun n hn => hn n le_rfl (Nat.le_add_right _ _)⟩
  · intro γ hγ he η hη
    filter_upwards [spike_decay_uniform_on_good_annuli S γ hγ he η hη] with t ht
    intro s hs i hi
    exact ht (F i) (hF i) (R i) (hs i hi)

end Erdos514.RadialDensity
