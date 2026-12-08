module

public import Erdos514.SynchronizedRadialDecay

/-! # Arbitrarily long synchronized radial decay windows

Below the dominating number, prescribed radial decay can be synchronized
on whole finite windows, rather than just on isolated annuli.
The window sizes may be chosen in advance without any growth restriction.
-/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.RadialDecayWindows

open DominatingThreshold GrowthThreshold SimultaneousTukey RadialDecay
open SynchronizedRadialDecay

/-- A single envelope beats the thresholds for every finite submenu
on arbitrarily remote prescribed finite blocks. The blocks may overlap.
The only restriction is that each index in block n is at least n. -/
theorem finite_block_escape {ι : Type} (a : ι → Code)
    (hsmall : Cardinal.mk ι < dominatingNumber)
    (B : ℕ → Finset ℕ) (hB : ∀ n k, k ∈ B n → n ≤ k) :
    ∃ G : Code, ∀ s : Finset ι, ∃ᶠ n in atTop,
      ∀ k ∈ B n, ∀ i ∈ s, a i k ≤ G k := by
  classical
  let c : ι → Code := fun i n => ∑ k ∈ B n, a i k
  obtain ⟨g, hg⟩ := finite_submenu_escape c hsmall
  refine ⟨hull g, fun s => (hg s).mono ?_⟩
  intro n hn k hk i hi
  have hle : a i k ≤ c i n :=
    Finset.single_le_sum (f := fun j => a i j) (fun _ _ => Nat.zero_le _) hk
  exact hle.trans ((hn i hi).trans (le_hull (hB n k hk)))

/-- One entire witness simultaneously enforces every prescribed
comparison/schedule in each finite submenu on infinitely many of its
prescribed blocks, with a common eventual cutoff along each admissible
path. The arbitrary additional growth envelope is preserved. -/
theorem prescribed_blocks {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (R : ι → ℕ → ℝ)
    (hsmall : Cardinal.mk ι < dominatingNumber) (E : Code)
    (B : ℕ → Finset ℕ) (hB : ∀ n k, k ∈ B n → n ≤ k) :
    ∃ (f : ℂ → ℂ) (A : Finset ι → Set ℕ),
      Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ HasFiniteOrderOnAsymptoticPaths f ∧
      (∀ᶠ n : ℕ in atTop, (E n : ℝ) ≤ maxModulus f (n : ℝ)) ∧
      (∀ s, ∃ᶠ n in atTop, n ∈ A s) ∧
      (∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, ∀ (s : Finset ι) (n : ℕ),
          n ∈ A s → ⌊‖γ t‖⌋₊ ∈ B n → ∀ i ∈ s,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          max 1 (R i ⌊‖γ t‖⌋₊) * (‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) < η) := by
  let a : ι → Code := fun i => decayCode (F i) (hF i) (R i)
  obtain ⟨g, hg⟩ := finite_block_escape a hsmall B hB
  let G : Code := fun n => max (g n) (E n)
  let S := Classical.choice (spikeFamily_exists G)
  let A : Finset ι → Set ℕ := fun s => {n | ∀ k ∈ B n, ∀ i ∈ s, a i k ≤ G k}
  refine ⟨S.sum, A, S.differentiable_sum, S.transcendental_sum,
    S.maxModulus_tendsto, S.finite_order_on_paths, ?_, ?_, ?_⟩
  · filter_upwards [S.discrete_envelope] with n hn
    exact (show (E n : ℝ) ≤ (G n : ℝ) by
      exact_mod_cast le_max_right (g n) (E n)).trans hn
  · intro s
    exact (hg s).mono fun n hn k hk i hi => (hn k hk i hi).trans (le_max_left (g k) (E k))
  · intro γ hγ he η hη
    filter_upwards [spike_decay_uniform_on_good_annuli S γ hγ he η hη] with t ht
    intro s n hs hk i hi
    exact ht (F i) (hF i) (R i) (hs _ hk i hi)

/-- In particular the lengths of consecutive good annular windows can
be prescribed arbitrarily as a function of their starting radius. -/
theorem prescribed_intervals {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (R : ι → ℕ → ℝ)
    (hsmall : Cardinal.mk ι < dominatingNumber) (E L : Code) :
    ∃ (f : ℂ → ℂ) (A : Finset ι → Set ℕ),
      Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧
      Tendsto (maxModulus f) atTop atTop ∧ HasFiniteOrderOnAsymptoticPaths f ∧
      (∀ᶠ n : ℕ in atTop, (E n : ℝ) ≤ maxModulus f (n : ℝ)) ∧
      (∀ s, ∃ᶠ n in atTop, n ∈ A s) ∧
      (∀ γ : ℝ → ℂ, IsPathToInfinity γ →
        Tendsto (fun t => ‖f (γ t)‖) atTop atTop →
        ∀ η : ℝ, 0 < η → ∀ᶠ t in atTop, ∀ (s : Finset ι) (n : ℕ),
          n ∈ A s → n ≤ ⌊‖γ t‖⌋₊ → ⌊‖γ t‖⌋₊ ≤ n + L n → ∀ i ∈ s,
          0 ≤ ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖) ∧
          max 1 (R i ⌊‖γ t‖⌋₊) * (‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) < η) := by
  obtain ⟨f, A, hf, htr, hM, hfin, hE, hA, hd⟩ :=
    prescribed_blocks F hF R hsmall E (fun n => Finset.Icc n (n + L n))
      (fun n k hk => (Finset.mem_Icc.mp hk).1)
  refine ⟨f, A, hf, htr, hM, hfin, hE, hA, ?_⟩
  intro γ hγ he η hη
  filter_upwards [hd γ hγ he η hη] with t ht
  intro s n hn h1 h2 i hi
  exact ht s n hn (Finset.mem_Icc.mpr ⟨h1, h2⟩) i hi

end Erdos514.RadialDecayWindows
