import Mathlib

/-!
# Formalization of the Hexagon two-regime scalar integral certificate and exact extremal reduction

This module provides a Lean 4 / Mathlib kernel-verified formalization of the scalar integral
estimates and exact extremal reduction documented in:
- `research/HEXAGON-CERTIFICATE-FIRST-ATTACK.md» (written `C = 22»)
- `research/HEXAGON-SCALAR-CONSTANT-ONE.md» (written `C = 1»)
- `research/HEXAGON-SCALAR-EXTREMAL.md» (written `C = 1/2» and exact extremal reduction)

Source inspiration: https://hexagonmath.org/api/v1/works/2612.03328v1/source?path=main.tex

## Main results

1. **Exact tail integral** (`tail_integral_exact»): for every `s > 0»,
   `∫ t in Set.Ioi s, π * t / sinh(π * t)² = s * (cosh(π * s) / sinh(π * s)) - log(2 * sinh(π * s)) / π».
2. **Exact extremal reduction** (`integral_scalarIntegrand_le_extremalEnvelope»,
   `integral_extremalEnvelope_eq_split»): for `K ≥ 0», `v > 0», `R : ℝ», the maximal admissible
   envelope `g*(t) = K * min(v * |t|, v² * t² * exp(v * |t| - R))» is admissible, integrable against
   `π / sinh(π t)²», dominates every admissible nonnegative measurable `g», and at the unique
   switching point `s = w / v» (where `w > 0», `w * exp w = exp R») satisfies the exact split
   formula with closed-form tail.
3. **Sharpened universal scalar bound** (`scalar_integral_le_five_twelfths»,
   `scalar_integral_le_half», `scalar_integral_le_one»): for `v ≥ 1», `R ≥ 2 * v», `K ≥ 0», and
   any nonnegative measurable `g» bounded by `extremalEnvelope K v R»,
   `∫ t, scalarIntegrand g t ≤ (5 / 12) * K * v * exp(-R / (4 * v))»
   (sharpening the written `C = 1/2» bound by integrating `exp(v * t - R)» directly on `[0, T]»).
4. **Load-bearing non-vacuity control** (`integral_extremalEnvelope_pos_at_one_two»): at `K = 1»,
   `v = 1», `R = 2», the extremal integral is strictly positive.

No improvement to Kim's main theorem or resolution of any open Erdős 514 problem is claimed.
-/

open MeasureTheory Filter Topology Set

namespace HexagonScalarCertificate

/-- The scalar kernel integrand `π g(t) / sinh(π t)²», explicitly set to `0» at `t = 0». -/
noncomputable def scalarIntegrand (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t = 0 then 0 else Real.pi * g t / Real.sinh (Real.pi * t) ^ 2

/-- The maximal admissible two-regime envelope `K · min(v |t|, v² t² exp(v |t| - R))». -/
noncomputable def extremalEnvelope (K v R t : ℝ) : ℝ :=
  K * min (v * |t|) (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R))

lemma scalarIntegrand_eq_div (g : ℝ → ℝ) (t : ℝ) :
    scalarIntegrand g t = Real.pi * g t / Real.sinh (Real.pi * t) ^ 2 := by
  unfold scalarIntegrand
  split_ifs with ht
  · subst ht; simp
  · rfl

lemma scalarIntegrand_nonneg {g : ℝ → ℝ} (hg : ∀ t, 0 ≤ g t) (t : ℝ) :
    0 ≤ scalarIntegrand g t := by
  rw [scalarIntegrand_eq_div]
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  have hgt : 0 ≤ g t := hg t
  positivity

lemma extremalEnvelope_nonneg {K v R : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (t : ℝ) :
    0 ≤ extremalEnvelope K v R t := by
  unfold extremalEnvelope
  apply mul_nonneg hK
  apply le_min
  · positivity
  · positivity

lemma extremalEnvelope_even (K v R t : ℝ) :
    extremalEnvelope K v R (-t) = extremalEnvelope K v R t := by
  unfold extremalEnvelope
  simp [abs_neg]

lemma continuous_extremalEnvelope (K v R : ℝ) :
    Continuous (extremalEnvelope K v R) := by
  unfold extremalEnvelope
  fun_prop

lemma measurable_extremalEnvelope (K v R : ℝ) :
    Measurable (extremalEnvelope K v R) :=
  (continuous_extremalEnvelope K v R).measurable

/-! ### Elementary hyperbolic and exponential inequalities -/

/-- For all `x ≥ 0», `x ≤ sinh x». -/
lemma self_le_sinh {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun y => Real.sinh y - y) (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (Real.continuous_sinh.sub continuous_id).continuousOn
    · exact ((Real.differentiable_sinh.sub differentiable_id).differentiableOn)
    · intro y _
      have hd : HasDerivAt (fun y => Real.sinh y - y) (Real.cosh y - 1) y :=
        (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
      rw [hd.deriv]
      linarith [Real.one_le_cosh y]
  have h0 : (fun y => Real.sinh y - y) 0 ≤ (fun y => Real.sinh y - y) x :=
    hmono self_mem_Ici hx hx
  simp only [Real.sinh_zero, sub_zero] at h0
  linarith

/-- For `t > 0», `0 < sinh (π t)». -/
lemma sinh_pi_pos {t : ℝ} (ht : 0 < t) : 0 < Real.sinh (Real.pi * t) :=
  Real.sinh_pos_iff.2 (mul_pos Real.pi_pos ht)

/-- For `t ≥ 1», `(2 / 5) * exp(π t) ≤ sinh(π t)». -/
lemma two_fifths_exp_le_sinh {t : ℝ} (ht : 1 ≤ t) :
    (2 / 5 : ℝ) * Real.exp (Real.pi * t) ≤ Real.sinh (Real.pi * t) := by
  rw [Real.sinh_eq]
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pit : (6 : ℝ) ≤ 2 * Real.pi * t := by nlinarith
  have hexp_ge : (5 : ℝ) ≤ Real.exp (2 * Real.pi * t) := by
    have h1 := Real.add_one_le_exp (2 * Real.pi * t)
    linarith
  have hexp_pos : 0 < Real.exp (Real.pi * t) := Real.exp_pos _
  have hprod : Real.exp (-(Real.pi * t)) * Real.exp (2 * Real.pi * t) = Real.exp (Real.pi * t) := by
    rw [← Real.exp_add]
    congr 1; ring
  have hneg_le : Real.exp (-(Real.pi * t)) ≤ (1 / 5 : ℝ) * Real.exp (Real.pi * t) := by
    have hpos2 : 0 < Real.exp (2 * Real.pi * t) := Real.exp_pos _
    nlinarith
  linarith

/-- Existence and uniqueness of the positive switching point `w» with `w * exp w = exp R». -/
lemma existsUnique_lambertW_exp (R : ℝ) :
    ∃! w : ℝ, 0 < w ∧ w * Real.exp w = Real.exp R := by
  let f : ℝ → ℝ := fun x => x * Real.exp x
  have hf_cont : Continuous f := continuous_id.mul Real.continuous_exp
  have hf_strict : StrictMonoOn f (Ici 0) := by
    intro a ha b hb hab
    have ha0 : 0 ≤ a := ha
    have hb0 : 0 < b := lt_of_le_of_lt ha0 hab
    have hexp : Real.exp a < Real.exp b := Real.exp_lt_exp.2 hab
    have h1 : a * Real.exp a ≤ a * Real.exp b :=
      mul_le_mul_of_nonneg_left (le_of_lt hexp) ha0
    have h2 : a * Real.exp b < b * Real.exp b :=
      mul_lt_mul_of_pos_right hab (Real.exp_pos b)
    exact lt_of_le_of_lt h1 h2
  have h0 : f 0 = 0 := by simp [f]
  have hR_pos : 0 < Real.exp R := Real.exp_pos R
  have hupper : Real.exp R ≤ f (Real.exp R) := by
    dsimp [f]
    have h1 : (1 : ℝ) ≤ Real.exp (Real.exp R) := Real.one_le_exp (le_of_lt hR_pos)
    nlinarith
  have hmem : Real.exp R ∈ Icc (f 0) (f (Real.exp R)) := by
    rw [h0]
    exact ⟨le_of_lt hR_pos, hupper⟩
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc (le_of_lt hR_pos) hf_cont.continuousOn hmem
  have hw_pos : 0 < w := by
    rcases eq_or_lt_of_le hw_mem.1 with rfl | hlt
    · simp [f] at hw_eq; linarith
    · exact hlt
  refine ⟨w, ⟨hw_pos, hw_eq⟩, ?_⟩
  intro y ⟨hy_pos, hy_eq⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hf_strict (le_of_lt hy_pos) (le_of_lt hw_pos) hlt
    linarith
  · have := hf_strict (le_of_lt hw_pos) (le_of_lt hy_pos) hgt
    linarith

/-! ### Exact improper integrals -/

/-- Integrability of `t ↦ t * exp(-a t)» on `(T, ∞)» for `a > 0». -/
lemma integrableOn_Ioi_mul_exp_neg {a : ℝ} (T : ℝ) (ha : 0 < a) :
    IntegrableOn (fun t => t * Real.exp (-(a * t))) (Ioi T) := by
  let G : ℝ → ℝ := fun t => -(t / a + 1 / a ^ 2) * Real.exp (-(a * t))
  have hderiv : ∀ t : ℝ, HasDerivAt G (t * Real.exp (-(a * t))) t := by
    intro t
    have h1 : HasDerivAt (fun x => -(x / a + 1 / a ^ 2)) (-(1 / a)) t :=
      (((hasDerivAt_id t).div_const a).add_const (1 / a ^ 2)).neg
    have h2 : HasDerivAt (fun x => Real.exp (-(a * x))) (Real.exp (-(a * t)) * (-a)) t := by
      simpa using (((hasDerivAt_id t).const_mul a).neg).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hG_eq : ∀ t, G t = -(1 / a ^ 2) * ((a * t) * Real.exp (-(a * t))) -
        (1 / a ^ 2) * Real.exp (-(a * t)) := by
      intro t; dsimp [G]; field_simp [ha.ne']; ring
    change Tendsto (fun t => G t) atTop (𝓝 0)
    simp_rw [hG_eq]
    have h_atTop : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h_te : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h_e : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun t : ℝ => -(1 / a ^ 2) * ((a * t) * Real.exp (-(a * t)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using (h_te.comp h_atTop).const_mul (-(a ^ 2)⁻¹)
    have h2 : Tendsto (fun t : ℝ => (1 / a ^ 2) * Real.exp (-(a * t))) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using (h_e.comp h_atTop).const_mul (a ^ 2)⁻¹
    simpa using h1.sub h2
  have htail : IntegrableOn (fun t => t * Real.exp (-(a * t))) (Ioi (max T 0)) := by
    exact integrableOn_Ioi_deriv_of_nonneg
      (hderiv (max T 0)).continuousAt.continuousWithinAt
      (fun t _ => hderiv t)
      (fun t ht => by
        have ht0 : 0 ≤ t := le_of_lt (lt_of_le_of_lt (le_max_right T 0) ht)
        positivity)
      htend
  have hcomp : IntegrableOn (fun t => t * Real.exp (-(a * t))) (Ioc T (max T 0)) :=
    (continuous_id.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id).neg)).integrableOn_Ioc
  have hunion : Ioi T = Ioc T (max T 0) ∪ Ioi (max T 0) :=
    (Ioc_union_Ioi_eq_Ioi (le_max_left T 0)).symm
  rw [hunion]
  exact hcomp.union htail

/-- Exact tail integral `∫_{t > T} t * exp(-a t) dt = (T / a + 1 / a²) * exp(-a T)» for `a > 0». -/
lemma integral_Ioi_mul_exp_neg {a T : ℝ} (ha : 0 < a) :
    ∫ t in Ioi T, t * Real.exp (-(a * t)) = (T / a + 1 / a ^ 2) * Real.exp (-(a * T)) := by
  let G : ℝ → ℝ := fun t => -(t / a + 1 / a ^ 2) * Real.exp (-(a * t))
  have hderiv : ∀ t ∈ Ici T, HasDerivAt G (t * Real.exp (-(a * t))) t := by
    intro t _
    have h1 : HasDerivAt (fun x => -(x / a + 1 / a ^ 2)) (-(1 / a)) t :=
      (((hasDerivAt_id t).div_const a).add_const (1 / a ^ 2)).neg
    have h2 : HasDerivAt (fun x => Real.exp (-(a * x))) (Real.exp (-(a * t)) * (-a)) t := by
      simpa using (((hasDerivAt_id t).const_mul a).neg).exp
    convert h1.mul h2 using 1
    field_simp [ha.ne']
    ring
  have htend : Tendsto G atTop (𝓝 0) := by
    have hG_eq : ∀ t, G t = -(1 / a ^ 2) * ((a * t) * Real.exp (-(a * t))) -
        (1 / a ^ 2) * Real.exp (-(a * t)) := by
      intro t; dsimp [G]; field_simp [ha.ne']; ring
    change Tendsto (fun t => G t) atTop (𝓝 0)
    simp_rw [hG_eq]
    have h_atTop : Tendsto (fun t : ℝ => a * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop ha tendsto_id
    have h_te : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
    have h_e : Tendsto (fun x : ℝ => Real.exp (-x)) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero
    have h1 : Tendsto (fun t : ℝ => -(1 / a ^ 2) * ((a * t) * Real.exp (-(a * t)))) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using (h_te.comp h_atTop).const_mul (-(a ^ 2)⁻¹)
    have h2 : Tendsto (fun t : ℝ => (1 / a ^ 2) * Real.exp (-(a * t))) atTop (𝓝 0) := by
      simpa [Function.comp_def, one_div] using (h_e.comp h_atTop).const_mul (a ^ 2)⁻¹
    simpa using h1.sub h2
  have hint := integrableOn_Ioi_mul_exp_neg T ha
  have hval := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  dsimp [G] at hval
  linarith

/-- Exact closed-form tail integral from `research/HEXAGON-SCALAR-EXTREMAL.md»:
`∫_{t > s} π t / sinh(π t)² dt = s * coth(π s) - log(2 sinh(π s)) / π» for every `s > 0». -/
theorem tail_integral_exact {s : ℝ} (hs : 0 < s) :
    ∫ t in Ioi s, Real.pi * t / Real.sinh (Real.pi * t) ^ 2 =
      s * (Real.cosh (Real.pi * s) / Real.sinh (Real.pi * s)) -
        Real.log (2 * Real.sinh (Real.pi * s)) / Real.pi := by
  let F : ℝ → ℝ := fun t =>
    -(t * (Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t))) +
      Real.log (2 * Real.sinh (Real.pi * t)) / Real.pi
  have hderiv : ∀ t ∈ Ici s,
      HasDerivAt F (Real.pi * t / Real.sinh (Real.pi * t) ^ 2) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hs ht
    have hsh_pos : 0 < Real.sinh (Real.pi * t) := sinh_pi_pos ht_pos
    have hsh_ne : Real.sinh (Real.pi * t) ≠ 0 := hsh_pos.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hlin : HasDerivAt (fun x => Real.pi * x) Real.pi t := by
      simpa using (hasDerivAt_id t).const_mul Real.pi
    have hch : HasDerivAt (fun x => Real.cosh (Real.pi * x))
        (Real.sinh (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_cosh (Real.pi * t)).comp t hlin
    have hsh : HasDerivAt (fun x => Real.sinh (Real.pi * x))
        (Real.cosh (Real.pi * t) * Real.pi) t :=
      (Real.hasDerivAt_sinh (Real.pi * t)).comp t hlin
    have hcot : HasDerivAt (fun x => Real.cosh (Real.pi * x) / Real.sinh (Real.pi * x))
        (((Real.sinh (Real.pi * t) * Real.pi) * Real.sinh (Real.pi * t) -
          Real.cosh (Real.pi * t) * (Real.cosh (Real.pi * t) * Real.pi)) /
          Real.sinh (Real.pi * t) ^ 2) t :=
      hch.div hsh hsh_ne
    have hterm1 := ((hasDerivAt_id t).mul hcot).neg
    have h2sh : HasDerivAt (fun x => 2 * Real.sinh (Real.pi * x))
        (2 * (Real.cosh (Real.pi * t) * Real.pi)) t :=
      hsh.const_mul 2
    have hlog : HasDerivAt (fun x => Real.log (2 * Real.sinh (Real.pi * x)))
        ((2 * (Real.cosh (Real.pi * t) * Real.pi)) / (2 * Real.sinh (Real.pi * t))) t :=
      h2sh.log (by positivity)
    have hterm2 := hlog.div_const Real.pi
    have hsum := hterm1.add hterm2
    convert hsum using 1
    · ext x; rfl
    · have hcs : Real.sinh (Real.pi * t) ^ 2 = Real.cosh (Real.pi * t) ^ 2 - 1 := by
        linarith [Real.cosh_sq_sub_sinh_sq (Real.pi * t)]
      dsimp only [id_eq]
      field_simp [hsh_ne, hpi_ne]
      rw [hcs]
      ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hF_ev : ∀ᶠ t in atTop,
        F t = -(2 * t * Real.exp (-(2 * Real.pi * t)) /
                (1 - Real.exp (-(2 * Real.pi * t)))) +
              Real.log (1 - Real.exp (-(2 * Real.pi * t))) / Real.pi := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      set u := Real.exp (-(2 * Real.pi * t))
      have hu_lt : u < 1 := by
        dsimp [u]
        rw [Real.exp_lt_one_iff]
        nlinarith [Real.pi_pos]
      have h1m_pos : 0 < 1 - u := by linarith
      have h2sh : 2 * Real.sinh (Real.pi * t) = Real.exp (Real.pi * t) * (1 - u) := by
        rw [Real.sinh_eq]
        have hmul : Real.exp (Real.pi * t) * u = Real.exp (-(Real.pi * t)) := by
          dsimp [u]; rw [← Real.exp_add]; congr 1; ring
        linarith
      have h2ch : 2 * Real.cosh (Real.pi * t) = Real.exp (Real.pi * t) * (1 + u) := by
        rw [Real.cosh_eq]
        have hmul : Real.exp (Real.pi * t) * u = Real.exp (-(Real.pi * t)) := by
          dsimp [u]; rw [← Real.exp_add]; congr 1; ring
        linarith
      have hlog : Real.log (2 * Real.sinh (Real.pi * t)) / Real.pi =
          t + Real.log (1 - u) / Real.pi := by
        rw [h2sh, Real.log_mul (Real.exp_pos _).ne' h1m_pos.ne', Real.log_exp]
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi_ne]
      have hcot : Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) =
          1 + 2 * u / (1 - u) := by
        have hdiv : Real.cosh (Real.pi * t) / Real.sinh (Real.pi * t) =
            (2 * Real.cosh (Real.pi * t)) / (2 * Real.sinh (Real.pi * t)) := by ring
        rw [hdiv, h2ch, h2sh]
        have hexp_ne : Real.exp (Real.pi * t) ≠ 0 := (Real.exp_pos _).ne'
        have h1m_ne : 1 - u ≠ 0 := h1m_pos.ne'
        field_simp [hexp_ne, h1m_ne]
        ring
      dsimp [F]
      rw [hlog, hcot]
      ring
    rw [tendsto_congr' hF_ev]
    have h2pi_pos : 0 < 2 * Real.pi := by positivity
    have h_atTop : Tendsto (fun t : ℝ => 2 * Real.pi * t) atTop atTop :=
      Filter.Tendsto.const_mul_atTop h2pi_pos tendsto_id
    have h_exp : Tendsto (fun t : ℝ => Real.exp (-(2 * Real.pi * t))) atTop (𝓝 0) :=
      Real.tendsto_exp_neg_atTop_nhds_zero.comp h_atTop
    have h_1m : Tendsto (fun t : ℝ => 1 - Real.exp (-(2 * Real.pi * t))) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.sub h_exp
    have h_te : Tendsto (fun t : ℝ => 2 * t * Real.exp (-(2 * Real.pi * t))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun x : ℝ => x * Real.exp (-x)) atTop (𝓝 0) := by
        simpa using (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1)
      have h1 := (h0.comp h_atTop).const_mul (1 / Real.pi)
      dsimp only [Function.comp_def] at h1
      have heq : (fun t : ℝ => (1 / Real.pi) * ((2 * Real.pi * t) * Real.exp (-(2 * Real.pi * t)))) =
          (fun t : ℝ => 2 * t * Real.exp (-(2 * Real.pi * t))) := by
        ext t
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi_ne]
      rw [heq] at h1
      simpa using h1
    have hterm1 : Tendsto
        (fun t : ℝ => -(2 * t * Real.exp (-(2 * Real.pi * t)) /
          (1 - Real.exp (-(2 * Real.pi * t))))) atTop (𝓝 0) := by
      simpa using (h_te.div h_1m one_ne_zero).neg
    have hterm2 : Tendsto
        (fun t : ℝ => Real.log (1 - Real.exp (-(2 * Real.pi * t))) / Real.pi) atTop (𝓝 0) := by
      have hlog1 : Tendsto (fun t : ℝ => Real.log (1 - Real.exp (-(2 * Real.pi * t)))) atTop
          (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp h_1m
      simpa [Real.log_one] using hlog1.div_const Real.pi
    simpa using hterm1.add hterm2
  have hnonneg : ∀ t ∈ Ioi s, 0 ≤ Real.pi * t / Real.sinh (Real.pi * t) ^ 2 := by
    intro t ht
    have ht0 : 0 ≤ t := le_of_lt (lt_trans hs ht)
    have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    positivity
  have hval := integral_Ioi_of_hasDerivAt_of_nonneg
    (hderiv s self_mem_Ici).continuousAt.continuousWithinAt
    (fun t ht => hderiv t (le_of_lt (Set.mem_Ioi.1 ht)))
    hnonneg
    htend
  dsimp [F] at hval
  linarith

/-- Integrability of the tail kernel `π t / sinh(π t)²» on `(s, ∞)» for every `s > 0». -/
lemma integrableOn_Ioi_tail {s : ℝ} (hs : 0 < s) :
    IntegrableOn (fun t => Real.pi * t / Real.sinh (Real.pi * t) ^ 2) (Ioi s) := by
  have htail1 : IntegrableOn (fun t => Real.pi * t / Real.sinh (Real.pi * t) ^ 2) (Ioi (max s 1)) := by
    have hdom : IntegrableOn (fun t => ((25 / 4 : ℝ) * Real.pi) * (t * Real.exp (-(2 * Real.pi * t))))
        (Ioi (max s 1)) :=
      (integrableOn_Ioi_mul_exp_neg (max s 1) (by positivity)).const_mul _
    refine hdom.mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro t ht
      have ht_pos : 0 < t := lt_of_le_of_lt (le_trans zero_le_one (le_max_right s 1)) ht
      have hsh_ne : Real.sinh (Real.pi * t) ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pi_pos ht_pos).ne'
      exact ((continuous_const.mul continuous_id).continuousWithinAt).div
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2).continuousWithinAt
        hsh_ne
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have ht1 : 1 ≤ t := le_of_lt (lt_of_le_of_lt (le_max_right s 1) ht)
      have ht0 : 0 ≤ t := by linarith
      have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
      have hnn : 0 ≤ Real.pi * t / Real.sinh (Real.pi * t) ^ 2 := by positivity
      rw [Real.norm_of_nonneg hnn]
      have hsh := two_fifths_exp_le_sinh ht1
      have hexp_pos : 0 < (2 / 5 : ℝ) * Real.exp (Real.pi * t) := by positivity
      have hsq : ((2 / 5 : ℝ) * Real.exp (Real.pi * t)) ^ 2 ≤ Real.sinh (Real.pi * t) ^ 2 :=
        pow_le_pow_left₀ hexp_pos.le hsh 2
      have hdiv : Real.pi * t / Real.sinh (Real.pi * t) ^ 2 ≤
          Real.pi * t / ((2 / 5 : ℝ) * Real.exp (Real.pi * t)) ^ 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
      refine le_trans hdiv ?_
      have hexp2 : Real.exp (Real.pi * t) ^ 2 = Real.exp (2 * Real.pi * t) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have hinv : (Real.exp (2 * Real.pi * t))⁻¹ = Real.exp (-(2 * Real.pi * t)) :=
        (Real.exp_neg _).symm
      rw [mul_pow, hexp2, div_eq_mul_inv, mul_inv, hinv]
      ring_nf
      exact le_rfl
  have hcomp : IntegrableOn (fun t => Real.pi * t / Real.sinh (Real.pi * t) ^ 2)
      (Ioc s (max s 1)) := by
    have hcont : ContinuousOn (fun t => Real.pi * t / Real.sinh (Real.pi * t) ^ 2)
        (Icc s (max s 1)) := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le hs ht.1
      have hsh_ne : Real.sinh (Real.pi * t) ^ 2 ≠ 0 := pow_ne_zero 2 (sinh_pi_pos ht_pos).ne'
      exact ((continuous_const.mul continuous_id).continuousWithinAt).div
        ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).pow 2).continuousWithinAt
        hsh_ne
    exact hcont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hunion : Ioi s = Ioc s (max s 1) ∪ Ioi (max s 1) :=
    (Ioc_union_Ioi_eq_Ioi (le_max_left s 1)).symm
  rw [hunion]
  exact hcomp.union htail1

/-! ### Pointwise envelope bounds and integrability -/

/-- On `t ≠ 0», the near-regime branch of the envelope gives
`π (K v² t² exp(v |t| - R)) / sinh(π t)² ≤ (K v² / π) exp(v |t| - R)». -/
lemma near_branch_bound {K v R t : ℝ} (hK : 0 ≤ K) (ht : t ≠ 0) :
    Real.pi * (K * (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R))) / Real.sinh (Real.pi * t) ^ 2 ≤
      K * v ^ 2 / Real.pi * Real.exp (v * |t| - R) := by
  have habs_pos : 0 < |t| := abs_pos.2 ht
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi * |t| ≤ Real.sinh (Real.pi * |t|) :=
    self_le_sinh (by positivity)
  have hsinh_abs : |Real.sinh (Real.pi * t)| = Real.sinh (Real.pi * |t|) := by
    rcases lt_or_gt_of_ne ht with hneg | hpos
    · rw [abs_of_neg hneg]
      have hneg' : Real.pi * t < 0 := mul_neg_of_pos_of_neg hpi_pos hneg
      rw [abs_of_neg (Real.sinh_neg_iff.2 hneg'), ← Real.sinh_neg]
      congr 1; ring
    · rw [abs_of_pos hpos, abs_of_pos (sinh_pi_pos hpos)]
  have hsq : (Real.pi * |t|) ^ 2 ≤ Real.sinh (Real.pi * t) ^ 2 := by
    rw [← sq_abs (Real.sinh (Real.pi * t)), hsinh_abs]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have htsq : |t| ^ 2 = t ^ 2 := sq_abs t
  have hpi_tsq : Real.pi ^ 2 * t ^ 2 ≤ Real.sinh (Real.pi * t) ^ 2 := by
    calc Real.pi ^ 2 * t ^ 2 = (Real.pi * |t|) ^ 2 := by rw [mul_pow, htsq]
      _ ≤ Real.sinh (Real.pi * t) ^ 2 := hsq
  have hnum_nn : 0 ≤ Real.pi * (K * (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R))) := by positivity
  have hden_pos : 0 < Real.pi ^ 2 * t ^ 2 := by positivity
  have hdiv := div_le_div_of_nonneg_left hnum_nn hden_pos hpi_tsq
  refine le_trans hdiv ?_
  have hpi_ne : Real.pi ≠ 0 := hpi_pos.ne'
  have ht_ne : t ≠ 0 := ht
  field_simp [hpi_ne, ht_ne]
  exact le_rfl

/-- Pointwise near-regime bound on `scalarIntegrand» for any `g ≤ extremalEnvelope K v R». -/
lemma scalarIntegrand_le_near {K v R : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) (t : ℝ) :
    scalarIntegrand g t ≤ K * v ^ 2 / Real.pi * Real.exp (v * |t| - R) := by
  by_cases ht : t = 0
  · subst ht
    simp only [scalarIntegrand, ↓reduceIte]
    have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
    positivity
  · rw [scalarIntegrand_eq_div]
    have hg1 : g t ≤ K * (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R)) :=
      le_trans (hg_bound t) (mul_le_mul_of_nonneg_left (min_le_right _ _) hK)
    have hstep : Real.pi * g t / Real.sinh (Real.pi * t) ^ 2 ≤
        Real.pi * (K * (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R))) / Real.sinh (Real.pi * t) ^ 2 := by
      gcongr
    exact le_trans hstep (near_branch_bound hK ht)

/-- Pointwise tail-regime bound on `scalarIntegrand» for any `g ≤ extremalEnvelope K v R». -/
lemma scalarIntegrand_le_tail {K v R : ℝ} (hK : 0 ≤ K) {g : ℝ → ℝ}
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) (t : ℝ) :
    scalarIntegrand g t ≤ K * v * (Real.pi * |t| / Real.sinh (Real.pi * t) ^ 2) := by
  by_cases ht : t = 0
  · subst ht; simp [scalarIntegrand]
  · rw [scalarIntegrand_eq_div]
    have hg1 : g t ≤ K * (v * |t|) :=
      le_trans (hg_bound t) (mul_le_mul_of_nonneg_left (min_le_left _ _) hK)
    have hstep : Real.pi * g t / Real.sinh (Real.pi * t) ^ 2 ≤
        Real.pi * (K * (v * |t|)) / Real.sinh (Real.pi * t) ^ 2 := by
      gcongr
    refine le_trans hstep ?_
    ring_nf
    exact le_rfl

/-- Integrability of `scalarIntegrand g» on `Ioi 0» for any nonnegative measurable `g» bounded by
`extremalEnvelope K v R» (with `K ≥ 0»). -/
lemma integrableOn_Ioi_zero_scalarIntegrand {K v R : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    IntegrableOn (scalarIntegrand g) (Ioi 0) := by
  have hmeas : Measurable (scalarIntegrand g) := by
    have heq : scalarIntegrand g = fun t => Real.pi * g t / Real.sinh (Real.pi * t) ^ 2 :=
      funext (scalarIntegrand_eq_div g)
    rw [heq]
    exact (measurable_const.mul hg_meas).div
      ((Real.continuous_sinh.comp (continuous_const.mul continuous_id)).measurable.pow_const 2)
  have hnear : IntegrableOn (scalarIntegrand g) (Ioc 0 1) := by
    have hdom : IntegrableOn (fun t => K * v ^ 2 / Real.pi * Real.exp (v * |t| - R)) (Ioc 0 1) :=
      ((continuous_const.mul (Real.continuous_exp.comp
        ((continuous_const.mul continuous_abs).sub continuous_const)))).integrableOn_Ioc
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _
    rw [Real.norm_of_nonneg (scalarIntegrand_nonneg hg_nonneg t)]
    exact scalarIntegrand_le_near hK hg_bound t
  have htail : IntegrableOn (scalarIntegrand g) (Ioi 1) := by
    have hdom : IntegrableOn (fun t => K * v * (Real.pi * t / Real.sinh (Real.pi * t) ^ 2))
        (Ioi 1) :=
      (integrableOn_Ioi_tail zero_lt_one).const_mul (K * v)
    refine hdom.mono' hmeas.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 < t := lt_trans zero_lt_one ht
    rw [Real.norm_of_nonneg (scalarIntegrand_nonneg hg_nonneg t)]
    simpa [abs_of_pos ht0] using scalarIntegrand_le_tail hK hg_bound t
  have hunion : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  rw [hunion]
  exact hnear.union htail

/-- Global integrability of `scalarIntegrand g» on `ℝ». -/
theorem integrable_scalarIntegrand_of_le_envelope {K v R : ℝ} (hK : 0 ≤ K)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    Integrable (scalarIntegrand g) := by
  have hpos : IntegrableOn (scalarIntegrand g) (Ioi 0) :=
    integrableOn_Ioi_zero_scalarIntegrand hK hg_meas hg_nonneg hg_bound
  have hneg_g : IntegrableOn (scalarIntegrand (fun t => g (-t))) (Ioi 0) := by
    apply integrableOn_Ioi_zero_scalarIntegrand hK (hg_meas.comp measurable_neg)
      (fun t => hg_nonneg (-t))
    intro t
    simpa [extremalEnvelope_even] using hg_bound (-t)
  have hneg : IntegrableOn (scalarIntegrand g) (Iio 0) := by
    have hcomp : IntegrableOn (fun t => scalarIntegrand g (-t)) (Ioi 0) := by
      convert hneg_g using 1
      ext t
      rw [scalarIntegrand_eq_div, scalarIntegrand_eq_div]
      have hsh : Real.sinh (Real.pi * (-t)) ^ 2 = Real.sinh (Real.pi * t) ^ 2 := by
        rw [mul_neg, Real.sinh_neg, neg_sq]
      rw [hsh]
    have hpre : Neg.neg ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by
      ext x; simp
    have := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (MeasurableEquiv.neg ℝ).measurableEmbedding (s := Iio (0 : ℝ)) (f := scalarIntegrand g)
    rw [hpre] at this
    exact this.1 hcomp
  have hunion : IntegrableOn (scalarIntegrand g) (Iio 0 ∪ Ioi 0) := hneg.union hpos
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = ({0} : Set ℝ) := by
      ext x; simp
    rw [ae_eq_univ, hcompl]
    exact measure_singleton 0
  rw [← integrableOn_univ]
  exact hunion.congr_set_ae hae.symm

/-! ### Exact extremal reduction (`HEXAGON-SCALAR-EXTREMAL.md») -/

/-- Pointwise domination by the extremal envelope `extremalEnvelope K v R». -/
theorem integral_scalarIntegrand_le_extremalEnvelope {K v R : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    ∫ t, scalarIntegrand g t ≤ ∫ t, scalarIntegrand (extremalEnvelope K v R) t := by
  have h1 := integrable_scalarIntegrand_of_le_envelope hK hg_meas hg_nonneg hg_bound
  have h2 := integrable_scalarIntegrand_of_le_envelope hK
    (measurable_extremalEnvelope K v R) (extremalEnvelope_nonneg hK hv) (fun _ => le_rfl)
  refine integral_mono h1 h2 ?_
  intro t
  rw [scalarIntegrand_eq_div, scalarIntegrand_eq_div]
  have hpi : 0 ≤ Real.pi := le_of_lt Real.pi_pos
  gcongr
  exact hg_bound t

/-- Helper: splitting `∫ t : ℝ, f t» into `2 * ∫ t in Ioi 0, f t» for an even integrable `f». -/
lemma integral_eq_two_mul_Ioi_of_even {f : ℝ → ℝ} (hf : Integrable f)
    (heven : ∀ t, f (-t) = f t) :
    ∫ t, f t = 2 * ∫ t in Ioi 0, f t := by
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = ({0} : Set ℝ) := by
      ext x; simp
    rw [ae_eq_univ, hcompl]
    exact measure_singleton 0
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.2 fun _ h1 h2 => lt_asymm (Set.mem_Iio.1 h1) (Set.mem_Ioi.1 h2)
  rw [← setIntegral_univ, ← setIntegral_congr_set hae]
  rw [setIntegral_union hdisj measurableSet_Ioi hf.integrableOn hf.integrableOn]
  have hneg : ∫ t in Iio (0 : ℝ), f t = ∫ t in Ioi (0 : ℝ), f t := by
    have hpre : Neg.neg ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding f (Iio (0 : ℝ))
    rw [hpre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    exact heven t
  rw [hneg]; ring

/-- Exact extremal split from `research/HEXAGON-SCALAR-EXTREMAL.md»:
for `K ≥ 0», `v > 0», `R : ℝ», and `w > 0» with `w * exp w = exp R», letting `s = w / v»,
the extremal integral equals
`2 K v [ v ∫_{(0, s]} π t² exp(v t - R) / sinh(π t)² dt + s coth(π s) - log(2 sinh(π s)) / π ]». -/
theorem integral_extremalEnvelope_eq_split {K v R w : ℝ} (hK : 0 ≤ K) (hv : 0 < v)
    (hw_pos : 0 < w) (hw : w * Real.exp w = Real.exp R) :
    let s := w / v
    ∫ t, scalarIntegrand (extremalEnvelope K v R) t =
      2 * K * v *
        (v * (∫ t in Ioc 0 s, Real.pi * t ^ 2 * Real.exp (v * t - R) / Real.sinh (Real.pi * t) ^ 2) +
          (s * (Real.cosh (Real.pi * s) / Real.sinh (Real.pi * s)) -
            Real.log (2 * Real.sinh (Real.pi * s)) / Real.pi)) := by
  intro s
  have hs_pos : 0 < s := div_pos hw_pos hv
  have hint : Integrable (scalarIntegrand (extremalEnvelope K v R)) :=
    integrable_scalarIntegrand_of_le_envelope hK
      (measurable_extremalEnvelope K v R) (extremalEnvelope_nonneg hK hv.le) (fun _ => le_rfl)
  have heven : ∀ t, scalarIntegrand (extremalEnvelope K v R) (-t) =
      scalarIntegrand (extremalEnvelope K v R) t := by
    intro t
    rw [scalarIntegrand_eq_div, scalarIntegrand_eq_div, extremalEnvelope_even]
    rw [mul_neg, Real.sinh_neg, neg_sq]
  rw [integral_eq_two_mul_Ioi_of_even hint heven]
  have hunion : Ioi (0 : ℝ) = Ioc 0 s ∪ Ioi s := (Ioc_union_Ioi_eq_Ioi hs_pos.le).symm
  rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    hint.integrableOn hint.integrableOn]
  have hnear : ∫ t in Ioc 0 s, scalarIntegrand (extremalEnvelope K v R) t =
      (K * v) * (v * ∫ t in Ioc 0 s,
        Real.pi * t ^ 2 * Real.exp (v * t - R) / Real.sinh (Real.pi * t) ^ 2) := by
    rw [← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro t ht
    have ht_pos : 0 < t := ht.1
    have ht_le : t ≤ s := ht.2
    have hvt_le : v * t ≤ w := by
      have := mul_le_mul_of_nonneg_left ht_le hv.le
      simpa [s, mul_div_cancel₀ _ hv.ne'] using this
    have hvt_exp : v * t * Real.exp (v * t) ≤ Real.exp R := by
      calc v * t * Real.exp (v * t)
          ≤ w * Real.exp w := mul_le_mul hvt_le (Real.exp_le_exp.2 hvt_le)
              (Real.exp_pos _).le hw_pos.le
        _ = Real.exp R := hw
    have hmin : min (v * |t|) (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R)) =
        v ^ 2 * t ^ 2 * Real.exp (v * t - R) := by
      rw [abs_of_pos ht_pos]
      apply min_eq_right
      have hsub : Real.exp (v * t - R) = Real.exp (v * t) / Real.exp R := Real.exp_sub _ _
      rw [hsub]
      have hR_pos : 0 < Real.exp R := Real.exp_pos R
      rw [mul_div_assoc', div_le_iff₀ hR_pos]
      nlinarith [mul_pos hv ht_pos]
    rw [scalarIntegrand_eq_div, extremalEnvelope, hmin]
    ring
  have htail : ∫ t in Ioi s, scalarIntegrand (extremalEnvelope K v R) t =
      (K * v) * (s * (Real.cosh (Real.pi * s) / Real.sinh (Real.pi * s)) -
        Real.log (2 * Real.sinh (Real.pi * s)) / Real.pi) := by
    rw [← tail_integral_exact hs_pos, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t ht
    have ht_pos : 0 < t := lt_trans hs_pos ht
    have hvt_ge : w ≤ v * t := by
      have := mul_le_mul_of_nonneg_left (le_of_lt ht) hv.le
      simpa [s, mul_div_cancel₀ _ hv.ne'] using this
    have hvt_exp : Real.exp R ≤ v * t * Real.exp (v * t) := by
      calc Real.exp R = w * Real.exp w := hw.symm
        _ ≤ v * t * Real.exp (v * t) := mul_le_mul hvt_ge (Real.exp_le_exp.2 hvt_ge)
            (Real.exp_pos _).le (mul_pos hv ht_pos).le
    have hmin : min (v * |t|) (v ^ 2 * t ^ 2 * Real.exp (v * |t| - R)) = v * t := by
      rw [abs_of_pos ht_pos]
      apply min_eq_left
      have hsub : Real.exp (v * t - R) = Real.exp (v * t) / Real.exp R := Real.exp_sub _ _
      rw [hsub]
      have hR_pos : 0 < Real.exp R := Real.exp_pos R
      rw [mul_div_assoc', le_div_iff₀ hR_pos]
      nlinarith [mul_pos hv ht_pos]
    rw [scalarIntegrand_eq_div, extremalEnvelope, hmin]
    ring
  rw [hnear, htail]
  ring

/-! ### Sharpened universal constant bound: `C = 5/12» (and corollaries `C = 1/2», `C = 1») -/

/-- Near-regime half-line integral bound: on `(0, T]» with `T = R / (2 v)»,
`∫ t in Ioc 0 T, scalarIntegrand g t ≤ (K * v / π) * exp(-R / 2)». -/
lemma near_halfline_bound {K v R : ℝ} (hK : 0 ≤ K) (hv : 0 < v) (hR : 0 < R)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    ∫ t in Ioc 0 (R / (2 * v)), scalarIntegrand g t ≤
      K * v / Real.pi * Real.exp (-R / 2) := by
  let T := R / (2 * v)
  have hT_pos : 0 < T := div_pos hR (by positivity)
  have hint_g : IntegrableOn (scalarIntegrand g) (Ioc 0 T) :=
    (integrable_scalarIntegrand_of_le_envelope hK hg_meas hg_nonneg hg_bound).integrableOn
  have hdom_cont : Continuous (fun t => K * v ^ 2 / Real.pi * Real.exp (v * t - R)) :=
    continuous_const.mul (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const))
  have hint_dom : IntegrableOn (fun t => K * v ^ 2 / Real.pi * Real.exp (v * t - R)) (Ioc 0 T) :=
    hdom_cont.integrableOn_Ioc
  have hmono : ∫ t in Ioc 0 T, scalarIntegrand g t ≤
      ∫ t in Ioc 0 T, K * v ^ 2 / Real.pi * Real.exp (v * t - R) := by
    refine setIntegral_mono_on hint_g hint_dom measurableSet_Ioc ?_
    intro t ht
    have ht0 : 0 < t := ht.1
    simpa [abs_of_pos ht0] using scalarIntegrand_le_near hK hg_bound t
  have hftc : ∫ t in (0 : ℝ)..T, Real.exp (v * t - R) =
      (Real.exp (v * T - R) - Real.exp (-R)) / v := by
    have hderiv : ∀ t ∈ uIcc (0 : ℝ) T,
        HasDerivAt (fun x => Real.exp (v * x - R) / v) (Real.exp (v * t - R)) t := by
      intro t _
      have h1 : HasDerivAt (fun x => v * x - R) v t := by
        simpa using ((hasDerivAt_id t).const_mul v).sub_const R
      have h2 := (h1.exp).div_const v
      convert h2 using 1
      field_simp [hv.ne']
    have hint_ivl : IntervalIntegrable (fun t => Real.exp (v * t - R)) volume 0 T :=
      (Real.continuous_exp.comp ((continuous_const.mul continuous_id).sub continuous_const)).intervalIntegrable _ _
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_ivl
    simpa [sub_div] using this
  have hIoc : ∫ t in Ioc 0 T, Real.exp (v * t - R) =
      (Real.exp (v * T - R) - Real.exp (-R)) / v := by
    rw [← intervalIntegral.integral_of_le hT_pos.le, hftc]
  have hvT : v * T - R = -R / 2 := by
    dsimp [T]; field_simp [hv.ne']; ring
  calc ∫ t in Ioc 0 T, scalarIntegrand g t
      ≤ ∫ t in Ioc 0 T, K * v ^ 2 / Real.pi * Real.exp (v * t - R) := hmono
    _ = K * v ^ 2 / Real.pi * ∫ t in Ioc 0 T, Real.exp (v * t - R) := integral_const_mul _ _
    _ = K * v ^ 2 / Real.pi * ((Real.exp (-R / 2) - Real.exp (-R)) / v) := by rw [hIoc, hvT]
    _ ≤ K * v ^ 2 / Real.pi * (Real.exp (-R / 2) / v) := by
        have hc : 0 ≤ K * v ^ 2 / Real.pi := by have := Real.pi_pos; positivity
        gcongr
        linarith [Real.exp_pos (-R)]
    _ = K * v / Real.pi * Real.exp (-R / 2) := by
        field_simp [hv.ne', Real.pi_pos.ne']

/-- Tail-regime half-line integral bound: on `(T, ∞)» with `T ≥ 1»,
`∫ t in Ioi T, scalarIntegrand g t ≤ (25 / 8) * K * v * (T + 1 / (2 π)) * exp(-2 π T)». -/
lemma tail_halfline_bound {K v R T : ℝ} (hK : 0 ≤ K) (hv : 0 ≤ v) (hT : 1 ≤ T)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    ∫ t in Ioi T, scalarIntegrand g t ≤
      (25 / 8 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) := by
  have hint_g : IntegrableOn (scalarIntegrand g) (Ioi T) :=
    (integrable_scalarIntegrand_of_le_envelope hK hg_meas hg_nonneg hg_bound).integrableOn
  have ha : 0 < 2 * Real.pi := by positivity
  have hint_dom : IntegrableOn
      (fun t => ((25 / 4 : ℝ) * Real.pi * K * v) * (t * Real.exp (-(2 * Real.pi * t)))) (Ioi T) :=
    (integrableOn_Ioi_mul_exp_neg T ha).const_mul _
  have hmono : ∫ t in Ioi T, scalarIntegrand g t ≤
      ∫ t in Ioi T, ((25 / 4 : ℝ) * Real.pi * K * v) * (t * Real.exp (-(2 * Real.pi * t))) := by
    refine setIntegral_mono_on hint_g hint_dom measurableSet_Ioi ?_
    intro t ht
    have ht1 : 1 ≤ t := le_trans hT (le_of_lt ht)
    have ht0 : 0 < t := by linarith
    have h1 := scalarIntegrand_le_tail hK hg_bound t
    rw [abs_of_pos ht0] at h1
    refine le_trans h1 ?_
    have hsh := two_fifths_exp_le_sinh ht1
    have hsq : ((2 / 5 : ℝ) * Real.exp (Real.pi * t)) ^ 2 ≤ Real.sinh (Real.pi * t) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hsh 2
    have hdiv : Real.pi * t / Real.sinh (Real.pi * t) ^ 2 ≤
        Real.pi * t / ((2 / 5 : ℝ) * Real.exp (Real.pi * t)) ^ 2 :=
      div_le_div_of_nonneg_left (by have := Real.pi_pos; positivity) (by positivity) hsq
    have hmul : K * v * (Real.pi * t / Real.sinh (Real.pi * t) ^ 2) ≤
        K * v * (Real.pi * t / ((2 / 5 : ℝ) * Real.exp (Real.pi * t)) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiv (mul_nonneg hK hv)
    refine le_trans hmul ?_
    have hexp2 : Real.exp (Real.pi * t) ^ 2 = Real.exp (2 * Real.pi * t) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hinv : (Real.exp (2 * Real.pi * t))⁻¹ = Real.exp (-(2 * Real.pi * t)) :=
      (Real.exp_neg _).symm
    rw [mul_pow, hexp2, div_eq_mul_inv, mul_inv, hinv]
    ring_nf
    exact le_rfl
  calc ∫ t in Ioi T, scalarIntegrand g t
      ≤ ∫ t in Ioi T, ((25 / 4 : ℝ) * Real.pi * K * v) * (t * Real.exp (-(2 * Real.pi * t))) := hmono
    _ = ((25 / 4 : ℝ) * Real.pi * K * v) * ∫ t in Ioi T, t * Real.exp (-(2 * Real.pi * t)) :=
        integral_const_mul _ _
    _ = ((25 / 4 : ℝ) * Real.pi * K * v) *
        ((T / (2 * Real.pi) + 1 / (2 * Real.pi) ^ 2) * Real.exp (-(2 * Real.pi * T))) := by
        rw [integral_Ioi_mul_exp_neg ha]
    _ = (25 / 8 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) := by
        have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp [hpi_ne]; ring

/-- Numerical constant inequality:
`(2 / π) * exp(-1 / 2) + (25 / 4) * (1 + 1 / (2 π)) * exp(-(2 π - 1 / 2)) ≤ 5 / 12». -/
lemma constant_five_twelfths_bound :
    (2 / Real.pi) * Real.exp (-(1 / 2 : ℝ)) +
      (25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2)) ≤ 5 / 12 := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have he_half : (1.648 : ℝ) < Real.exp (1 / 2 : ℝ) := by
    have hsq : (1.648 : ℝ) ^ 2 < Real.exp (1 / 2 : ℝ) ^ 2 := by
      have hexp2 : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
        rw [sq, ← Real.exp_add]; norm_num
      rw [hexp2]; linarith
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  have hnear : (2 / Real.pi) * Real.exp (-(1 / 2 : ℝ)) ≤ 2 / (3.14 * 1.648) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, div_div]
    exact div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul hpi.le he_half.le (by norm_num) Real.pi_pos.le)
  have he_tail : (2.71 : ℝ) ^ 5 * 1.78 < Real.exp (2 * Real.pi - 1 / 2) := by
    have h578 : (5.78 : ℝ) < 2 * Real.pi - 1 / 2 := by linarith
    have hlt : Real.exp 5.78 < Real.exp (2 * Real.pi - 1 / 2) := Real.exp_lt_exp.2 h578
    have hsplit : Real.exp (5.78 : ℝ) = Real.exp 1 ^ 5 * Real.exp 0.78 := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
    have hpow : (2.71 : ℝ) ^ 5 < Real.exp 1 ^ 5 :=
      pow_lt_pow_left₀ (by linarith) (by norm_num) (by norm_num)
    have h078 : (1.78 : ℝ) ≤ Real.exp 0.78 := by
      have := Real.add_one_le_exp (0.78 : ℝ); linarith
    have h1 : (2.71 : ℝ) ^ 5 * 1.78 < Real.exp 1 ^ 5 * 1.78 :=
      mul_lt_mul_of_pos_right hpow (by norm_num)
    have h2 : Real.exp 1 ^ 5 * 1.78 ≤ Real.exp 1 ^ 5 * Real.exp 0.78 :=
      mul_le_mul_of_nonneg_left h078 (by positivity)
    linarith
  have h1pi : (1 : ℝ) + 1 / (2 * Real.pi) ≤ 1 + 1 / (2 * 3.14) := by
    gcongr
  have htail : (25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2)) ≤
      (25 / 4 : ℝ) * (1 + 1 / (2 * 3.14)) / ((2.71 : ℝ) ^ 5 * 1.78) := by
    rw [Real.exp_neg, ← div_eq_mul_inv]
    have hnum : (25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) ≤ (25 / 4 : ℝ) * (1 + 1 / (2 * 3.14)) := by
      gcongr
    calc (25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) / Real.exp (2 * Real.pi - 1 / 2)
        ≤ (25 / 4 : ℝ) * (1 + 1 / (2 * 3.14)) / Real.exp (2 * Real.pi - 1 / 2) :=
          div_le_div_of_nonneg_right hnum (Real.exp_pos _).le
      _ ≤ (25 / 4 : ℝ) * (1 + 1 / (2 * 3.14)) / ((2.71 : ℝ) ^ 5 * 1.78) :=
          div_le_div_of_nonneg_left (by norm_num) (by positivity) he_tail.le
  linarith [show (2 : ℝ) / (3.14 * 1.648) +
      (25 / 4 : ℝ) * (1 + 1 / (2 * 3.14)) / ((2.71 : ℝ) ^ 5 * 1.78) ≤ 5 / 12 by norm_num]

/-- **Main Theorem (Sharpened Universal Scalar Bound, `C = 5/12»)**:
For `v ≥ 1», `R ≥ 2 v», `K ≥ 0», and any nonnegative measurable `g» satisfying
`g(t) ≤ K min(v |t|, v² t² exp(v |t| - R))», the integrand `scalarIntegrand g» is integrable on `ℝ»
and satisfies `∫ t, scalarIntegrand g t ≤ (5 / 12) * K * v * exp(-R / (4 v))». -/
theorem scalar_integral_le_five_twelfths
    {K v R : ℝ} (hK : 0 ≤ K) (hv : 1 ≤ v) (hR : 2 * v ≤ R)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    Integrable (scalarIntegrand g) ∧
    ∫ t, scalarIntegrand g t ≤ (5 / 12 : ℝ) * K * v * Real.exp (-R / (4 * v)) := by
  have hv_pos : 0 < v := by linarith
  have hR_pos : 0 < R := by linarith
  have hint : Integrable (scalarIntegrand g) :=
    integrable_scalarIntegrand_of_le_envelope hK hg_meas hg_nonneg hg_bound
  refine ⟨hint, ?_⟩
  let T := R / (2 * v)
  have hT_ge : 1 ≤ T := by
    dsimp [T]; rw [one_le_div (by positivity)]; linarith
  have hT_pos : 0 < T := by linarith
  have hhalf_bound : ∀ (h : ℝ → ℝ), Measurable h → (∀ t, 0 ≤ h t) →
      (∀ t, h t ≤ extremalEnvelope K v R t) →
      ∫ t in Ioi 0, scalarIntegrand h t ≤
        K * v / Real.pi * Real.exp (-R / 2) +
          (25 / 8 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) := by
    intro h hh_meas hh_nn hh_bd
    have hint_h := integrable_scalarIntegrand_of_le_envelope hK hh_meas hh_nn hh_bd
    have hunion : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT_pos.le).symm
    rw [hunion, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
      hint_h.integrableOn hint_h.integrableOn]
    exact add_le_add
      (near_halfline_bound hK hv_pos hR_pos hh_meas hh_nn hh_bd)
      (tail_halfline_bound hK hv_pos.le hT_ge hh_meas hh_nn hh_bd)
  have hpos_bd := hhalf_bound g hg_meas hg_nonneg hg_bound
  have hneg_bd := hhalf_bound (fun t => g (-t)) (hg_meas.comp measurable_neg)
    (fun t => hg_nonneg (-t)) (fun t => by simpa [extremalEnvelope_even] using hg_bound (-t))
  have hae : (Iio (0 : ℝ) ∪ Ioi 0 : Set ℝ) =ᵐ[volume] univ := by
    have hcompl : (Iio (0 : ℝ) ∪ Ioi 0)ᶜ = ({0} : Set ℝ) := by
      ext x; simp
    rw [ae_eq_univ, hcompl]
    exact measure_singleton 0
  have hdisj : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    Set.disjoint_left.2 fun _ h1 h2 => lt_asymm (Set.mem_Iio.1 h1) (Set.mem_Ioi.1 h2)
  have hsplit_R : ∫ t, scalarIntegrand g t =
      (∫ t in Ioi 0, scalarIntegrand (fun x => g (-x)) t) +
      (∫ t in Ioi 0, scalarIntegrand g t) := by
    rw [← setIntegral_univ, ← setIntegral_congr_set hae,
      setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn]
    congr 1
    have hpre : Neg.neg ⁻¹' (Iio (0 : ℝ)) = Ioi (0 : ℝ) := by ext x; simp
    have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
      (MeasurableEquiv.neg ℝ).measurableEmbedding (scalarIntegrand g) (Iio (0 : ℝ))
    rw [hpre] at hmp
    rw [← hmp]
    refine setIntegral_congr_fun measurableSet_Ioi ?_
    intro t _
    dsimp only
    rw [scalarIntegrand_eq_div, scalarIntegrand_eq_div, mul_neg, Real.sinh_neg, neg_sq]
  have hsum_bd : ∫ t, scalarIntegrand g t ≤
      (2 / Real.pi) * K * v * Real.exp (-R / 2) +
        (25 / 4 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) := by
    have h2 : (2 / Real.pi) * K * v * Real.exp (-R / 2) =
        2 * (K * v / Real.pi * Real.exp (-R / 2)) := by ring
    rw [hsplit_R, h2]
    linarith
  have hnear_exp : Real.exp (-R / 2) ≤ Real.exp (-(1 / 2 : ℝ)) * Real.exp (-R / (4 * v)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.2
    have h1 : R / (4 * v) ≤ R / 4 := by
      have : (4 : ℝ) ≤ 4 * v := by linarith
      exact div_le_div_of_nonneg_left hR_pos.le (by norm_num) this
    have hneg_div : -R / (4 * v) = -(R / (4 * v)) := neg_div _ _
    linarith
  have htail_exp : (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) ≤
      (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2)) * Real.exp (-R / (4 * v)) := by
    have hT_half : -R / (4 * v) = -(T / 2) := by
      dsimp [T]; field_simp [hv_pos.ne']; ring
    rw [hT_half, mul_assoc (1 + 1 / (2 * Real.pi)), ← Real.exp_add]
    have hlin : T + 1 / (2 * Real.pi) ≤ T * (1 + 1 / (2 * Real.pi)) := by
      have : 0 ≤ 1 / (2 * Real.pi) := by have := Real.pi_pos; positivity
      nlinarith
    have hT_le_exp : T ≤ Real.exp (T - 1) := by
      have := Real.add_one_le_exp (T - 1); linarith
    have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
    calc (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T))
        ≤ (T * (1 + 1 / (2 * Real.pi))) * Real.exp (-(2 * Real.pi * T)) :=
          mul_le_mul_of_nonneg_right hlin (Real.exp_pos _).le
      _ = (1 + 1 / (2 * Real.pi)) * (T * Real.exp (-(2 * Real.pi * T))) := by ring
      _ ≤ (1 + 1 / (2 * Real.pi)) * (Real.exp (T - 1) * Real.exp (-(2 * Real.pi * T))) := by
          gcongr
      _ = (1 + 1 / (2 * Real.pi)) * Real.exp ((T - 1) + -(2 * Real.pi * T)) := by
          rw [Real.exp_add]
      _ ≤ (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2) + -(T / 2)) := by
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  have hterm1 : (2 / Real.pi) * K * v * Real.exp (-R / 2) ≤
      ((2 / Real.pi) * Real.exp (-(1 / 2 : ℝ))) * (K * v * Real.exp (-R / (4 * v))) := by
    have := mul_le_mul_of_nonneg_left hnear_exp
      (by have := Real.pi_pos; positivity : 0 ≤ (2 / Real.pi) * K * v)
    linarith
  have hterm2 : (25 / 4 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) ≤
      ((25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2))) *
        (K * v * Real.exp (-R / (4 * v))) := by
    have := mul_le_mul_of_nonneg_left htail_exp (by positivity : 0 ≤ (25 / 4 : ℝ) * K * v)
    linarith
  have hconst := constant_five_twelfths_bound
  have hscale : 0 ≤ K * v * Real.exp (-R / (4 * v)) := by positivity
  calc ∫ t, scalarIntegrand g t
      ≤ (2 / Real.pi) * K * v * Real.exp (-R / 2) +
          (25 / 4 : ℝ) * K * v * (T + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi * T)) := hsum_bd
    _ ≤ ((2 / Real.pi) * Real.exp (-(1 / 2 : ℝ)) +
          (25 / 4 : ℝ) * (1 + 1 / (2 * Real.pi)) * Real.exp (-(2 * Real.pi - 1 / 2))) *
          (K * v * Real.exp (-R / (4 * v))) := by linarith
    _ ≤ (5 / 12 : ℝ) * (K * v * Real.exp (-R / (4 * v))) :=
        mul_le_mul_of_nonneg_right hconst hscale
    _ = (5 / 12 : ℝ) * K * v * Real.exp (-R / (4 * v)) := by ring

/-- Corollary certifying the written `C = 1/2» bound in `research/HEXAGON-SCALAR-EXTREMAL.md». -/
theorem scalar_integral_le_half
    {K v R : ℝ} (hK : 0 ≤ K) (hv : 1 ≤ v) (hR : 2 * v ≤ R)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    ∫ t, scalarIntegrand g t ≤ (1 / 2 : ℝ) * K * v * Real.exp (-R / (4 * v)) := by
  have h := (scalar_integral_le_five_twelfths hK hv hR hg_meas hg_nonneg hg_bound).2
  have hnn : 0 ≤ K * v * Real.exp (-R / (4 * v)) := by positivity
  linarith

/-- Corollary certifying the written `C = 1» bound in `research/HEXAGON-SCALAR-CONSTANT-ONE.md». -/
theorem scalar_integral_le_one
    {K v R : ℝ} (hK : 0 ≤ K) (hv : 1 ≤ v) (hR : 2 * v ≤ R)
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nonneg : ∀ t, 0 ≤ g t)
    (hg_bound : ∀ t, g t ≤ extremalEnvelope K v R t) :
    ∫ t, scalarIntegrand g t ≤ K * v * Real.exp (-R / (4 * v)) := by
  have h := scalar_integral_le_half hK hv hR hg_meas hg_nonneg hg_bound
  have hnn : 0 ≤ K * v * Real.exp (-R / (4 * v)) := by positivity
  linarith

/-! ### Load-bearing negative control: non-vacuity at `(K, v, R) = (1, 1, 2)» -/

/-- Non-vacuity control: at `K = 1, v = 1, R = 2», the extremal integral is strictly positive,
confirming the integrand is nontrivial and no `C ≤ 0» can suffice. -/
theorem integral_extremalEnvelope_pos_at_one_two :
    0 < ∫ t, scalarIntegrand (extremalEnvelope 1 1 2) t := by
  have hint : Integrable (scalarIntegrand (extremalEnvelope 1 1 2)) :=
    integrable_scalarIntegrand_of_le_envelope zero_le_one
      (measurable_extremalEnvelope 1 1 2) (extremalEnvelope_nonneg zero_le_one zero_le_one)
      (fun _ => le_rfl)
  have hnn : ∀ t, 0 ≤ scalarIntegrand (extremalEnvelope 1 1 2) t :=
    scalarIntegrand_nonneg (extremalEnvelope_nonneg zero_le_one zero_le_one)
  have hle : ∫ t in Icc (1 : ℝ) 2, scalarIntegrand (extremalEnvelope 1 1 2) t ≤
      ∫ t, scalarIntegrand (extremalEnvelope 1 1 2) t :=
    setIntegral_le_integral hint (Eventually.of_forall hnn)
  have hc_pos : 0 < Real.pi * Real.exp (-1) / Real.sinh (2 * Real.pi) ^ 2 := by
    have hsh : 0 < Real.sinh (2 * Real.pi) := Real.sinh_pos_iff.2 (by positivity)
    have hpi : 0 < Real.pi := Real.pi_pos
    positivity
  have hlower : Real.pi * Real.exp (-1) / Real.sinh (2 * Real.pi) ^ 2 ≤
      ∫ t in Icc (1 : ℝ) 2, scalarIntegrand (extremalEnvelope 1 1 2) t := by
    have hconst_int : ∫ _ in Icc (1 : ℝ) 2,
        Real.pi * Real.exp (-1) / Real.sinh (2 * Real.pi) ^ 2 =
        Real.pi * Real.exp (-1) / Real.sinh (2 * Real.pi) ^ 2 := by
      simp
      norm_num
    rw [← hconst_int]
    refine setIntegral_mono_on (integrableOn_const (hs := measure_Icc_lt_top.ne))
      hint.integrableOn measurableSet_Icc ?_
    intro t ht
    have ht1 : 1 ≤ t := ht.1
    have ht2 : t ≤ 2 := ht.2
    have ht_pos : 0 < t := by linarith
    rw [scalarIntegrand_eq_div]
    have henv : Real.exp (-1) ≤ extremalEnvelope 1 1 2 t := by
      unfold extremalEnvelope
      rw [one_mul, abs_of_pos ht_pos]
      apply le_min
      · have : Real.exp (-1) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
        linarith
      · have h1 : (1 : ℝ) ≤ 1 ^ 2 * t ^ 2 := by nlinarith
        have h2 : Real.exp (-1) ≤ Real.exp (1 * t - 2) := Real.exp_le_exp.2 (by linarith)
        nlinarith [Real.exp_pos (-1)]
    have hsh_le : Real.sinh (Real.pi * t) ≤ Real.sinh (2 * Real.pi) :=
      Real.sinh_le_sinh.2 (by nlinarith [Real.pi_pos])
    have hsh_sq : Real.sinh (Real.pi * t) ^ 2 ≤ Real.sinh (2 * Real.pi) ^ 2 :=
      pow_le_pow_left₀ (sinh_pi_pos ht_pos).le hsh_le 2
    have h1 : Real.pi * Real.exp (-1) / Real.sinh (2 * Real.pi) ^ 2 ≤
        Real.pi * extremalEnvelope 1 1 2 t / Real.sinh (2 * Real.pi) ^ 2 := by
      gcongr
    have h2 : Real.pi * extremalEnvelope 1 1 2 t / Real.sinh (2 * Real.pi) ^ 2 ≤
        Real.pi * extremalEnvelope 1 1 2 t / Real.sinh (Real.pi * t) ^ 2 := by
      refine div_le_div_of_nonneg_left ?_ (pow_pos (sinh_pi_pos ht_pos) 2) hsh_sq
      have := Real.pi_pos
      have := extremalEnvelope_nonneg (R := 2) zero_le_one zero_le_one t
      positivity
    exact le_trans h1 h2
  linarith

end HexagonScalarCertificate

#print axioms HexagonScalarCertificate.existsUnique_lambertW_exp
#print axioms HexagonScalarCertificate.tail_integral_exact
#print axioms HexagonScalarCertificate.integrable_scalarIntegrand_of_le_envelope
#print axioms HexagonScalarCertificate.integral_scalarIntegrand_le_extremalEnvelope
#print axioms HexagonScalarCertificate.integral_extremalEnvelope_eq_split
#print axioms HexagonScalarCertificate.scalar_integral_le_five_twelfths
#print axioms HexagonScalarCertificate.scalar_integral_le_half
#print axioms HexagonScalarCertificate.scalar_integral_le_one
#print axioms HexagonScalarCertificate.integral_extremalEnvelope_pos_at_one_two
