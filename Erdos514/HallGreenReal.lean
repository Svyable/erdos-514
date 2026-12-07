module

public import Mathlib

/-! Real scalar portion of the Green-kernel estimate. The numerator
and denominator are explicit inputs, so this file does not depend on
the circle parametrization or canonical-factor implementation. -/

@[expose] public section

namespace Erdos514.HallGreenReal

noncomputable def greenLog (n D : ℝ) : ℝ :=
  Real.log (1+n/D)/2

theorem greenLog_le_ratio {n D : ℝ} (hn : 0 ≤ n) (hD : 0 < D) :
    greenLog n D ≤ n/(2*D) := by
  have hp : 0 < 1+n/D := by positivity
  have hl := Real.log_le_sub_one_of_pos hp
  unfold greenLog
  rw [show n/(2*D) = (n/D)/2 by field_simp [ne_of_gt hD] <;> ring]
  linarith

/-- A deliberately rational denominator estimate: the geometric input
is D >= (x-y)^2 + d^2/32. Separation in radius or angle then gives
D >= (x^2+d^2)/160. -/
theorem separated_denominator {x y d D : ℝ}
    (hx : 0 < x) (hd : 0 ≤ d)
    (hD : (x-y)^2+d^2/32 ≤ D)
    (hsep : y ≤ x/2 ∨ 2*x ≤ y ∨ x/2 ≤ d) :
    (x^2+d^2)/160 ≤ D := by
  rcases hsep with h | h | h
  · have hsq : (x/2)^2 ≤ (x-y)^2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    nlinarith [sq_nonneg d]
  · have hsq : x^2 ≤ (y-x)^2 :=
      pow_le_pow_left₀ hx.le (by linarith) 2
    nlinarith [sq_nonneg d]
  · have hsq : (x/2)^2 ≤ d^2 :=
      pow_le_pow_left₀ (by positivity) h 2
    nlinarith [sq_nonneg (x-y)]

/-- Regular outer-zero contribution, in the same Poisson kernel form
as HallConvolution.poisson. -/
theorem green_regular {x y d n D : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hd : 0 ≤ d)
    (hn : 0 ≤ n) (hn' : n ≤ 4*x*y)
    (hD : (x-y)^2+d^2/32 ≤ D)
    (hsep : y ≤ x/2 ∨ 2*x ≤ y ∨ x/2 ≤ d) :
    greenLog n D ≤ 320*y*(x/(x^2+d^2)) := by
  have hlow := separated_denominator hx hd hD hsep
  have hp : 0 < (x^2+d^2)/160 := by positivity
  have hDp := hp.trans_le hlow
  calc
    greenLog n D ≤ n/(2*D) := greenLog_le_ratio hn hDp
    _ ≤ (4*x*y)/(2*D) :=
      div_le_div_of_nonneg_right hn' (by positivity)
    _ ≤ (4*x*y)/(2*((x^2+d^2)/160)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hlow (by norm_num))
    _ = _ := by
      have hne : x^2+d^2 ≠ 0 := ne_of_gt (by positivity)
      field_simp [hne] <;> ring

/-- In the comparable-radius case the logarithmic singularity depends
only on the angular distance and the zero's boundary depth y. -/
theorem green_singular {x y d n D : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hd : 0 < d)
    (hn : 0 ≤ n) (hn' : n ≤ 4*x*y) (hxy : x ≤ 2*y)
    (hD : d^2/32 ≤ D) :
    greenLog n D ≤ greenLog (256*y^2) (d^2) := by
  have hp : 0 < d^2/32 := by positivity
  have hDp := hp.trans_le hD
  have hn8 : n ≤ 8*y^2 := by
    have hmul := mul_le_mul_of_nonneg_right hxy hy
    nlinarith
  have hrat : n/D ≤ 256*y^2/d^2 := by
    calc
      n/D ≤ (8*y^2)/D := div_le_div_of_nonneg_right hn8 hDp.le
      _ ≤ (8*y^2)/(d^2/32) :=
        div_le_div_of_nonneg_left (by positivity) hp hD
      _ = _ := by field_simp [ne_of_gt hd] <;> ring
  unfold greenLog
  have hl := Real.log_le_log (show 0 < 1+n/D by positivity)
    (add_le_add_left hrat 1)
  linarith

/-- Combine the alternatives without assuming the separated case.
The positive angular distance excludes the zero direction; the finite
zero directions will be included in a null exceptional set later. -/
theorem green_outer {x y d n D : ℝ}
    (hx : 0 < x) (hy : 0 ≤ y) (hd : 0 < d)
    (hn : 0 ≤ n) (hn' : n ≤ 4*x*y)
    (hD : (x-y)^2+d^2/32 ≤ D) :
    greenLog n D ≤ 320*y*(x/(x^2+d^2)) + greenLog (256*y^2) (d^2) := by
  have hsing : 0 ≤ greenLog (256*y^2) (d^2) := by
    unfold greenLog
    apply div_nonneg _ (by norm_num)
    apply Real.log_nonneg
    have hq : 0 ≤ 256*y^2/d^2 := by positivity
    linarith
  have hreg : 0 ≤ 320*y*(x/(x^2+d^2)) := by positivity
  by_cases hsep : y ≤ x/2 ∨ 2*x ≤ y ∨ x/2 ≤ d
  · exact (green_regular hx hy hd.le hn hn' hD hsep).trans
      (le_add_of_nonneg_right hsing)
  · have hyx : x ≤ 2*y := by
      have hnot : ¬ y ≤ x/2 := fun h => hsep (Or.inl h)
      linarith
    have hD' : d^2/32 ≤ D := by nlinarith [sq_nonneg (x-y)]
    exact (green_singular hx hy hd hn hn' hyx hD').trans
      (le_add_of_nonneg_left hreg)

/-- The center cost pays for the boundary depth of every outer zero. -/
theorem depth_le_center_cost {q : ℝ} (hq : 0 < q) :
    1-q ≤ Real.log (1/q) := by
  have h := Real.log_le_sub_one_of_pos hq
  rw [one_div, Real.log_inv]
  linarith

end Erdos514.HallGreenReal

#print axioms Erdos514.HallGreenReal.greenLog_le_ratio
#print axioms Erdos514.HallGreenReal.separated_denominator
#print axioms Erdos514.HallGreenReal.green_regular
#print axioms Erdos514.HallGreenReal.green_singular
#print axioms Erdos514.HallGreenReal.green_outer
#print axioms Erdos514.HallGreenReal.depth_le_center_cost
