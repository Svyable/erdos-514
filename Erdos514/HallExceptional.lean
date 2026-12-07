module

public import Erdos514.HallConvolution

/-! Uniform exceptional-set assembly for the holomorphic Hall argument.
This isolates the passage from an arbitrary positive angular measure and
an integrable singular envelope to one set of bad directions, uniformly
over every positive radial scale. The weak maximal estimate is an
explicit premise here, to be supplied by HallMaximal after integration.
The analytic Green/Poisson decomposition is a separate obligation. -/

@[expose] public section

open Set Metric MeasureTheory
open scoped ENNReal

namespace Erdos514.HallExceptional

/-- Centers failing the bounded-radius ball density test. -/
def densityBad {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (ν : Measure X) (R lam : ℝ) : Set X :=
  {a | ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ENNReal.ofReal (lam*r) ≤ ν (ball a r)}

/-- On a bounded metric space a good center controls all positive
radii, even those beyond the chosen radius cutoff. This step handles
the full-circle/antipodal issue without any nonatomicity hypothesis
on the input measure. -/
theorem ball_budget_of_good_center {X : Type*} [MetricSpace X]
    [MeasurableSpace X] (ν : Measure X) (a : X) {R lam : ℝ}
    (hR : 0 < R) (hlam : 0 ≤ lam) (hfull : ball a R = univ)
    (ha : a ∉ densityBad ν R lam) :
    ∀ r : ℝ, 0 < r → ν (ball a r) ≤ ENNReal.ofReal (lam*r) := by
  have hsmall (r : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      ν (ball a r) ≤ ENNReal.ofReal (lam*r) := by
    apply le_of_lt
    apply lt_of_not_ge
    intro hb
    exact ha ⟨r, hr, hrR, hb⟩
  intro r hr
  by_cases hrR : r ≤ R
  · exact hsmall r hr hrR
  · calc
      ν (ball a r) ≤ ν univ := measure_mono (subset_univ _)
      _ = ν (ball a R) := by rw [hfull]
      _ ≤ ENNReal.ofReal (lam*R) := hsmall R hR le_rfl
      _ ≤ ENNReal.ofReal (lam*r) :=
        ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (le_of_not_ge hrR) hlam)

/-- All scales of the Poisson-type convolution are bounded at a good
center, with a single exceptional set independent of the scale. -/
theorem uniform_poisson_of_good_center {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X) (a : X)
    {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) (hfull : ball a R = univ)
    (ha : a ∉ densityBad ν R lam) :
    ∀ x : ℝ, 0 < x →
      (∫⁻ b, ENNReal.ofReal (HallConvolution.poisson x (dist b a)) ∂ν) ≤
        ENNReal.ofReal (8*lam) := by
  intro x hx
  exact HallConvolution.poisson_lintegral_le ν a hx hlam
    (ball_budget_of_good_center ν a hR hlam hfull ha)

/-- If the radial deficit is bounded by a singular envelope plus a
Poisson convolution, every bad direction belongs to one of two
exceptional sets. No measurability of the radial supremum is needed. -/
theorem radial_bad_subset {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (ν : Measure X)
    (J : X → ℝ≥0∞) (D : ℝ → X → ℝ≥0∞)
    {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam)
    (hfull : ∀ a : X, ball a R = univ)
    {C j L : ℝ≥0∞}
    (hmajor : ∀ (a : X) (x : ℝ), 0 < x →
      D x a ≤ J a + C *
        (∫⁻ b, ENNReal.ofReal (HallConvolution.poisson x (dist b a)) ∂ν))
    (hthreshold : j + C * ENNReal.ofReal (8*lam) ≤ L) :
    {a : X | ∃ x : ℝ, 0 < x ∧ L < D x a} ⊆
      {a : X | j ≤ J a} ∪ densityBad ν R lam := by
  intro a ha
  obtain ⟨x, hx, hbad⟩ := ha
  by_contra hout
  have hJ : ¬ j ≤ J a := fun hj => hout (Or.inl hj)
  have hgood : a ∉ densityBad ν R lam := fun hb => hout (Or.inr hb)
  have hP := uniform_poisson_of_good_center ν a hR hlam (hfull a) hgood x hx
  have hmul : C * (∫⁻ b, ENNReal.ofReal (HallConvolution.poisson x (dist b a)) ∂ν) ≤
      C * ENNReal.ofReal (8*lam) := by
    gcongr
  have hle : D x a ≤ L :=
    (hmajor a x hx).trans
      ((add_le_add (le_of_lt (lt_of_not_ge hJ)) hmul).trans hthreshold)
  exact (not_lt_of_ge hle) hbad

/-- Abstract Hall weak-type assembly. The maximal bound is an explicit
input, not a global axiom. The result controls the entire radial bad
set in outer measure using only the singular-envelope integral and
the positive input mass. It applies also when the deficit is infinite
at zeros. -/
theorem radial_bad_measure_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ ν : Measure X)
    (J : X → ℝ≥0∞) (D : ℝ → X → ℝ≥0∞)
    {R lam : ℝ} (hR : 0 < R) (hlam : 0 < lam)
    (hfull : ∀ a : X, ball a R = univ)
    {C j L B W : ℝ≥0∞}
    (hj : j ≠ 0) (hjt : j ≠ ⊤)
    (hJ : AEMeasurable J μ)
    (hbudget : (∫⁻ a, J a ∂μ) ≤ B)
    (hweak : μ (densityBad ν R lam) ≤ W)
    (hmajor : ∀ (a : X) (x : ℝ), 0 < x →
      D x a ≤ J a + C *
        (∫⁻ b, ENNReal.ofReal (HallConvolution.poisson x (dist b a)) ∂ν))
    (hthreshold : j + C * ENNReal.ofReal (8*lam) ≤ L) :
    μ {a : X | ∃ x : ℝ, 0 < x ∧ L < D x a} ≤ B/j + W := by
  have hsing : μ {a : X | j ≤ J a} ≤ B/j := by
    calc
      μ {a : X | j ≤ J a} ≤ (∫⁻ a, J a ∂μ)/j :=
        meas_ge_le_lintegral_div hJ hj hjt
      _ ≤ B/j := by gcongr
  calc
    μ {a : X | ∃ x : ℝ, 0 < x ∧ L < D x a} ≤
        μ ({a : X | j ≤ J a} ∪ densityBad ν R lam) :=
      measure_mono (radial_bad_subset ν J D hR hlam.le hfull hmajor hthreshold)
    _ ≤ μ {a : X | j ≤ J a} + μ (densityBad ν R lam) := measure_union_le _ _
    _ ≤ B/j + W := add_le_add hsing hweak

end Erdos514.HallExceptional
