module

public import Erdos514.CountableComparison

/-! The exact lower-limit form of the every-path obstruction. -/

@[expose] public section

open Filter Set
open scoped Topology

namespace Erdos514.Liminf

/-- The eventual lower bounds of an eventually nonnegative function
with arbitrarily late small values have greatest element zero.
This handles the boundedness issue for the real-valued filter liminf. -/
theorem liminf_eq_zero_of_small {q : ℝ → ℝ}
    (hnonneg : ∀ᶠ t in atTop, 0 ≤ q t)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ T : ℝ, ∃ t : ℝ, T ≤ t ∧ q t < η) :
    Filter.liminf q atTop = 0 := by
  rw [Filter.liminf_eq]
  apply IsGreatest.csSup_eq
  constructor
  · exact hnonneg
  · intro b hb
    change ∀ᶠ t in atTop, b ≤ q t at hb
    by_contra hn
    have hp : 0 < b := lt_of_not_ge hn
    obtain ⟨T, hT⟩ := eventually_atTop.1 hb
    obtain ⟨t, ht, hlt⟩ := hsmall b hp T
    exact (not_lt_of_ge (hT t ht)) hlt

/-- A diverging positive denominator makes the quotient eventually nonnegative. -/
theorem ratio_liminf_eq_zero {A B : ℝ → ℝ}
    (hA : ∀ t, 0 ≤ A t) (hB : Tendsto B atTop atTop)
    (hsmall : ∀ η : ℝ, 0 < η → ∀ T : ℝ,
      ∃ t : ℝ, T ≤ t ∧ A t / B t < η) :
    Filter.liminf (fun t => A t / B t) atTop = 0 := by
  apply liminf_eq_zero_of_small _ hsmall
  filter_upwards [hB.eventually_ge_atTop (0 : ℝ)] with t ht
  exact div_nonneg (hA t) ht

end Erdos514.Liminf
