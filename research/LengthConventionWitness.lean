/-
Copyright 2026 Svyable contributors.
Licensed under the Apache License, Version 2.0.
-/
module

public import Lean

/-! Arithmetic certificates for a radial path that visits peak 4^n, backtracks
to 2^n, and returns to 4^n before advancing. This file does not formalize the
continuous interpolation or the identification with real arc length. -/
@[expose] public section

namespace LengthConventionWitness

def peak (n : Nat) : Nat := 4 ^ n
def trough (n : Nat) : Nat := 2 ^ n

def previousDelay : Nat → Nat
  | 0 => 0
  | n + 1 => previousDelay n + 2 * (peak n - trough n)

def firstHitAtPeak (m : Nat) : Nat := peak m + previousDelay m

theorem prior_bound (m : Nat) : 3 * previousDelay m ≤ 2 * peak m := by
  induction m with
  | zero => decide
  | succ m ih =>
    have hnext : peak (m + 1) = peak m * 4 := Nat.pow_succ 4 m
    rw [previousDelay, hnext]
    omega

theorem first_hit_bound (m : Nat) : 3 * firstHitAtPeak m ≤ 5 * peak m := by
  have := prior_bound m
  unfold firstHitAtPeak
  omega

def laterVisit (m n : Nat) : Nat := 2 * (peak m - trough n)

def laterSubtotal (m : Nat) : Nat → Nat
  | 0 => 0
  | j + 1 => laterSubtotal m j + laterVisit m (m + j)

theorem later_visit_lower {m j : Nat} (hj : j < m) :
    peak m ≤ laterVisit m (m + j) := by
  have hpow : 2 ^ (m + j + 1) ≤ 2 ^ (m * 2) :=
    Nat.pow_le_pow_right (by decide) (by omega)
  rw [Nat.pow_succ, Nat.mul_comm m 2, Nat.pow_mul] at hpow
  change trough (m + j) * 2 ≤ peak m at hpow
  unfold laterVisit
  omega

theorem later_subtotal_lower (m j : Nat) (hj : j ≤ m) :
    j * peak m ≤ laterSubtotal m j := by
  induction j with
  | zero => simp [laterSubtotal]
  | succ j ih =>
    have h1 := ih (Nat.le_trans (Nat.le_succ _) hj)
    have h2 := later_visit_lower (m := m) (j := j) (by omega)
    rw [laterSubtotal, Nat.succ_mul]
    exact Nat.add_le_add h1 h2

/-- Given any natural constant C, at peak C the initial crossing plus just the
next C round trips already spends more than C times the peak in the disk. -/
theorem beats_every_linear_constant (C : Nat) :
    C * peak C < peak C + laterSubtotal C C := by
  have hm := later_subtotal_lower C C (Nat.le_refl _)
  have hp : 0 < peak C := Nat.pow_pos (by decide)
  omega

/-- Every proposed linear coefficient fails beyond every prescribed peak index. -/
theorem beats_linear_beyond (C M : Nat) :
    ∃ m ≥ M, C * peak m < peak m + laterSubtotal m m := by
  let m := max C M
  have hC : C ≤ m := Nat.le_max_left C M
  have hM : M ≤ m := Nat.le_max_right C M
  have hprod := Nat.mul_le_mul_right (peak m) hC
  have hsum := later_subtotal_lower m m (Nat.le_refl _)
  have hp : 0 < peak m := Nat.pow_pos (by decide)
  exact ⟨m, hM, by omega⟩

end LengthConventionWitness

#print axioms LengthConventionWitness.first_hit_bound
#print axioms LengthConventionWitness.beats_every_linear_constant
#print axioms LengthConventionWitness.beats_linear_beyond
