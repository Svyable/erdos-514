module

public import Erdos514.SmallMenu

/-! Core adaptive jump lemma for the proposed synchronized
geometric growth barrier theorem. The analytic separator
construction remains a written proof. -/

@[expose] public section

open Filter
open scoped Cardinal

namespace Erdos514.GrowthJumps

open DominatingThreshold

def advance (T : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, a => a
  | n + 1, a => T (advance T n a)

theorem advance_mono (T : ℕ → ℕ) (hT : Monotone T) (m : ℕ) :
    Monotone (advance T m) := by
  induction m with
  | zero =>
    intro a b hab
    exact hab
  | succ m ih =>
    intro a b hab
    exact hT (ih hab)

theorem advance_steps_le (T : ℕ → ℕ) (hT : ∀ k, k ≤ T k)
    (a : ℕ) {m n : ℕ} (hmn : m ≤ n) :
    advance T m a ≤ advance T n a := by
  obtain ⟨k, hk⟩ : ∃ k : ℕ, n = m + k := ⟨n - m, by omega⟩
  rw [hk]
  clear hk hmn
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, advance]
    exact ih.trans (hT _)

/-- Eventual one-step domination implies an explicit eventual
iteration bound independent of the starting state. -/
theorem eventual_step_implies_bound (T x : ℕ → ℕ)
    (hT : Monotone T) (hE : ∀ k, k ≤ T k)
    (hstep : ∀ᶠ n in atTop, x (n + 1) ≤ T (x n)) :
    ∀ᶠ n in atTop, x n ≤ advance T n n := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 hstep
  have hiter (k : ℕ) : x (N + k) ≤ advance T k (x N) := by
    induction k with
    | zero => simp [advance]
    | succ k ih =>
      rw [Nat.add_succ, advance]
      exact (hN (N + k) (by omega)).trans (hT ih)
  filter_upwards [eventually_ge_atTop (max N (x N))] with n hn
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hxNn : x N ≤ n := (le_max_right _ _).trans hn
  have hrep : N + (n - N) = n := by omega
  have h := hiter (n - N)
  rw [hrep] at h
  exact h.trans ((advance_mono T hT (n - N) hxNn).trans
    (advance_steps_le T hE n (Nat.sub_le n N)))

def majorant (g e : ℕ → ℕ) : ℕ → ℕ
  | 0 => max (g 0) (e 0)
  | n + 1 => max (majorant g e n + 1) (max (g (n + 1)) (e (n + 1)))

theorem majorant_ge_g (g e : ℕ → ℕ) (n : ℕ) : g n ≤ majorant g e n := by
  cases n with
  | zero => exact le_max_left _ _
  | succ n => exact (le_max_left _ _).trans (le_max_right _ _)

theorem majorant_ge_e (g e : ℕ → ℕ) (n : ℕ) : e n ≤ majorant g e n := by
  cases n with
  | zero => exact le_max_right _ _
  | succ n => exact (le_max_right _ _).trans (le_max_right _ _)

theorem majorant_step (g e : ℕ → ℕ) (n : ℕ) :
    majorant g e n < majorant g e (n + 1) := by
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

/-- Fewer than d state-dependent monotone expansive thresholds
can each be exceeded infinitely often, on one increasing sequence,
even in the presence of an arbitrary lower envelope. -/
theorem frequently_exceed_adaptive {ι : Type} (T : ι → ℕ → ℕ)
    (hT : ∀ i, Monotone (T i)) (hE : ∀ i k, k ≤ T i k)
    (hsmall : Cardinal.mk ι < dominatingNumber) (e : ℕ → ℕ) :
    ∃ x : ℕ → ℕ, (∀ n, x n < x (n + 1)) ∧ (∀ n, e n ≤ x n) ∧
      ∀ i, ∃ᶠ n in atTop, T i (x n) < x (n + 1) := by
  have hnd := SmallMenu.not_dominating_of_lt
    (fun i n => advance (T i) n n) hsmall
  simp only [Dominating, not_forall, not_exists] at hnd
  obtain ⟨g, hg⟩ := hnd
  let x := majorant g e
  refine ⟨x, majorant_step g e, majorant_ge_e g e, fun i => ?_⟩
  have hnot : ¬ (∀ᶠ n in atTop, x (n + 1) ≤ T i (x n)) := by
    intro hstep
    exact hg i ((eventual_step_implies_bound (T i) x (hT i) (hE i) hstep).mono
      fun n h => (majorant_ge_g g e n).trans h)
  exact (not_eventually.mp hnot).mono fun _ h => lt_of_not_ge h

end Erdos514.GrowthJumps
