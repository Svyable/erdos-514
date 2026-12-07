module

public import Mathlib
public import Mathlib.MeasureTheory.Function.Jacobian

/-! Independent pieces of the truncated-annulus proof of short ascent.
The area budget uses the actual real Jacobian change-of-variables theorem;
the specialized polar/radial inequalities and Hall lemma remain to prove. -/

@[expose] public section

open Set MeasureTheory
open scoped ENNReal

namespace Erdos514.ShortAscent

/-- If the two exceptional sets have combined angular measure strictly
less than the good-ray set, a direction survives both. This abstract
statement does not require measurability of the sets. -/
theorem exists_good_direction {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G A B : Set X)
    (h : μ A + μ B < μ G) :
    ∃ x ∈ G, x ∉ A ∧ x ∉ B := by
  classical
  by_contra hn
  have hs : G ⊆ A ∪ B := by
    intro x hx
    by_contra hnot
    have ha : x ∉ A := fun hA => hnot (Or.inl hA)
    have hb : x ∉ B := fun hB => hnot (Or.inr hB)
    exact hn ⟨x, hx, ha, hb⟩
  exact (not_le_of_gt h) ((measure_mono hs).trans (measure_union_le A B))

/-- The injective Jacobian formula gives the precise area budget for a
nonnegative metric in the image. Unlike a maximal-function estimate,
this applies to arbitrary truncated metrics, including annular weights
and disk indicators. Real derivatives are explicit. -/
theorem injective_area_budget {f : ℂ → ℂ} {f' : ℂ → ℂ →L[ℝ] ℂ}
    {s t : Set ℂ} (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, HasFDerivWithinAt f (f' x) s x)
    (hi : InjOn f s) (hst : f '' s ⊆ t) (g : ℂ → ℝ≥0∞) :
    (∫⁻ x in s, ENNReal.ofReal |(f' x).det| * g (f x) ∂volume) ≤
      ∫⁻ y in t, g y ∂volume := by
  rw [← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
    (volume : Measure ℂ) hs hd hi g]
  exact lintegral_mono_set hst


/-- Two finite integral budgets select a single good direction with both
energies below prescribed thresholds. No independence, probability
normalization, or measurability of the good set is needed. -/
theorem exists_good_direction_of_energy_budgets {X : Type*} [MeasurableSpace X]
    (μ : Measure X) (G : Set X) (E₁ E₂ : X → ℝ≥0∞)
    (hm₁ : AEMeasurable E₁ μ) (hm₂ : AEMeasurable E₂ μ)
    {K₁ K₂ A B : ℝ≥0∞}
    (hA : A ≠ 0) (hAt : A ≠ ⊤) (hB : B ≠ 0) (hBt : B ≠ ⊤)
    (h₁ : (∫⁻ x, E₁ x ∂μ) ≤ K₁)
    (h₂ : (∫⁻ x, E₂ x ∂μ) ≤ K₂)
    (hG : K₁ / A + K₂ / B < μ G) :
    ∃ x ∈ G, E₁ x < A ∧ E₂ x < B := by
  have hbad₁ : μ {x | A ≤ E₁ x} ≤ K₁ / A :=
    (meas_ge_le_lintegral_div hm₁ hA hAt).trans (ENNReal.div_le_div h₁ le_rfl)
  have hbad₂ : μ {x | B ≤ E₂ x} ≤ K₂ / B :=
    (meas_ge_le_lintegral_div hm₂ hB hBt).trans (ENNReal.div_le_div h₂ le_rfl)
  obtain ⟨x, hx, hxa, hxb⟩ := exists_good_direction μ G
    {x | A ≤ E₁ x} {x | B ≤ E₂ x}
    (lt_of_le_of_lt (add_le_add hbad₁ hbad₂) hG)
  exact ⟨x, hx, lt_of_not_ge hxa, lt_of_not_ge hxb⟩

end Erdos514.ShortAscent
