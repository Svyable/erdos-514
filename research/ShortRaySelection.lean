module

public import Erdos514.ArcTimeReparam
public import Erdos514.HallAngularMeasure
public import Erdos514.ShortAscentArea
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Short-ray selection: Koebe quarter + annular-area energy (Erdős 514(ii))

Research-only file. Nothing here is imported by `Solution.lean`,
`CardinalSolution.lean`, or `UpstreamSolution.lean`, and nothing here
changes the Comparator or Palomar metadata.

This file attacks `ShortRaySelection` (`research/HallHandoff.lean`),
the annular-area selection from `research/ShortAscentAnnularArea.md`
§1–3. The chain it serves is:

* Hall estimate (L6–L12, open) → good angles of measure `> π` (L13,
  stated in `HallHandoff.lean` as `HallGoodAngles`);
* good angles + this file's selection → one conformal ray of finite
  length `≤ C * dist (a, ∂D)` ending on `∂D`;
* that ray feeds `finite_ascent_of_handoff` (proved in
  `HallHandoff.lean`, conditional on the open interfaces).

Proved here:
* `koebeQuarter_of_normalized`: the Koebe quarter derivative bound
  (`KoebeQuarter`, the exact statement from `HallHandoff.lean`)
  follows from the normalized quarter theorem
  (`KoebeQuarterNormalized`), by the disk-automorphism reduction.
  The automorphism lemmas (`normSq_one_add_conj_mul`,
  `diskAutomorphism_mem_ball`, `diskAutomorphism_injOn`,
  `diskAutomorphism_hasDerivAt`) are proved from scratch.
* §1 consequences, conditional on `KoebeQuarter`:
  `radial_deriv_bound_of_koebe` (the `|H'| ≤ 6|H - v|` bound on the
  first half-radius), `radial_growth_of_koebe` (the `|H - v| ≤ e^{6r}`
  bound, by Grönwall), `first_half_variation_of_koebe` (the first
  half-radius has variation `≤ 3e³`).
* `shortRaySelection_of_interfaces`: `ShortRaySelection` (duplicated
  here, as research files cannot import each other) follows from
  `KoebeQuarter` + the §2–3 energy interfaces + the endpoint and
  boundary interfaces below. The measure selection (Markov +
  `exists_good_direction`) and the length accounting are proved;
  only the analytic inputs are interfaces.

Open (stated precisely as `Prop` definitions, no `sorry`):
* `KoebeQuarterNormalized` — the quarter theorem for normalized
  injective functions. The classical proof is the area theorem
  (Bieberbach `|a₂| ≤ 2` for `f(z) = z + a₂z² + …` injective on `𝔻`)
  plus the omitted-value trick `g(z) = w·f(z)/(w - f(z))`. What is
  missing from Mathlib is the power-series Parseval / area formula
  on circles (`∫ |f'|²` over a disk in terms of `Σ n|aₙ|²r^{2n}`);
  everything else in the classical proof is one-variable calculus.
* `EnergyEscape` — the §2 escaping-angle estimate (Cauchy–Schwarz +
  injective area change; the area change itself is available as
  `Erdos514.ShortAscent.injective_area_budget`).
* `EnergyLength` — the §3 long-ray estimate (same ingredients).
* `RayEndpoint` — the rectifiable-curve endpoint lemma: a radial
  image of finite length converges to a point of `∂D`, and the
  closed path has the same variation clock bound.
* `BoundaryApprox` — existence of a point outside `D` at distance
  at most twice `dist (a, ∂D)`. This is the `D`-properness input: it
  holds whenever `D ≠ univ` with nonempty frontier (in the real
  application `D` is a proper sublevel component); for a conformal
  image it follows from Liouville via the bounded entire inverse,
  which is not yet formalized here.

No `sorry` in this file.
-/

@[expose] public section

open Filter Set
open scoped Topology ENNReal

namespace Erdos514.ShortRay

/-- Koebe quarter theorem, in exactly the form
`research/ShortAscentAnnularArea.md` §1 uses. Duplicated from
`Erdos514.HallHandoff.KoebeQuarter` (research files cannot import
each other). NOT in Mathlib v4.35.0-rc2 (no `Koebe` identifier
anywhere in the library). -/
def KoebeQuarter : Prop :=
  ∀ (H : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) →
    Set.InjOn H (Metric.ball (0 : ℂ) 1) →
    H 0 = 0 → (∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v) → ‖v‖ = 1 →
    ∀ z ∈ Metric.ball (0 : ℂ) 1,
      ‖deriv H z‖ ≤ 4 * ‖H z - v‖ / (1 - ‖z‖ ^ 2)

/-- The Koebe quarter theorem in normalized form: an injective
holomorphic function on the unit disk with `F 0 = 0`, `F' 0 = 1`
omits no point of modulus `< 1/4`. This is the analytic core of
`KoebeQuarter`; see the file header for the classical proof route
(area theorem + omitted-value trick) and the exact missing Mathlib
API. -/
def KoebeQuarterNormalized : Prop :=
  ∀ (F : ℂ → ℂ), DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) →
    Set.InjOn F (Metric.ball (0 : ℂ) 1) →
    F 0 = 0 → deriv F 0 = 1 →
    ∀ w : ℂ, w ∉ F '' Metric.ball (0 : ℂ) 1 → (1 : ℝ) / 4 ≤ ‖w‖

/-! ## The disk automorphism -/

/-- Norm-square identity (the `+` companion of
`Erdos514.Hall123.normSq_one_sub_conj_mul`):
for all `z w`, `‖1 + conj z * w‖² = ‖w + z‖² + (1 - ‖z‖²)(1 - ‖w‖²)`. -/
theorem normSq_one_add_conj_mul (z w : ℂ) :
    Complex.normSq (1 + (starRingEnd ℂ) z * w)
      = Complex.normSq (w + z)
        + (1 - Complex.normSq z) * (1 - Complex.normSq w) := by
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- The disk automorphism `φ(w) = (w + z) / (1 + conj z * w)` maps
the unit disk to itself. -/
theorem diskAutomorphism_mem_ball {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    (w + z) / (1 + (starRingEnd ℂ) z * w) ∈ Metric.ball (0 : ℂ) 1 := by
  have hnorm : ‖(starRingEnd ℂ) z * w‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [norm_nonneg z, norm_nonneg w, hz, hw]
  have hden : (1 : ℂ) + (starRingEnd ℂ) z * w ≠ 0 := by
    intro hcon
    have h1 : (starRingEnd ℂ) z * w = -1 := by linear_combination hcon
    rw [h1] at hnorm
    simp at hnorm
  have hsq : ‖w + z‖ ^ 2 < ‖(1 : ℂ) + (starRingEnd ℂ) z * w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
      normSq_one_add_conj_mul, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have h1 : (0 : ℝ) < (1 - ‖z‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
      apply mul_pos <;> nlinarith [norm_nonneg z, norm_nonneg w, hz, hw]
    linarith
  rw [Metric.mem_ball, dist_zero_right, norm_div,
    div_lt_one (norm_pos_iff.mpr hden)]
  exact (pow_lt_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp hsq

/-- The disk automorphism is injective on the unit disk. -/
theorem diskAutomorphism_injOn {z : ℂ} (hz : ‖z‖ < 1) :
    Set.InjOn (fun w => (w + z) / (1 + (starRingEnd ℂ) z * w))
      (Metric.ball (0 : ℂ) 1) := by
  have hden : ∀ w : ℂ, ‖w‖ < 1 →
      (1 : ℂ) + (starRingEnd ℂ) z * w ≠ 0 := by
    intro w hw hcon
    have hnorm : ‖(starRingEnd ℂ) z * w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg w, hz, hw]
    have h1 : (starRingEnd ℂ) z * w = -1 := by linear_combination hcon
    rw [h1] at hnorm
    simp at hnorm
  intro w₁ hw₁ w₂ hw₂ heq
  have hw₁' : ‖w₁‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw₁
  have hw₂' : ‖w₂‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hw₂
  have hne₁ := hden w₁ hw₁'
  have hne₂ := hden w₂ hw₂'
  have h1 : (w₁ + z) * (1 + (starRingEnd ℂ) z * w₂)
      = (w₂ + z) * (1 + (starRingEnd ℂ) z * w₁) := by
    rw [div_eq_div_iff hne₁ hne₂] at heq
    exact heq
  have hcz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    Complex.conj_mul' z
  have hkey : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) * (w₁ - w₂) = 0 := by
    rw [show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ)
        = 1 - (starRingEnd ℂ) z * z by rw [hcz]; push_cast; ring]
    linear_combination h1
  rcases mul_eq_zero.mp hkey with h0 | h0
  · exfalso
    have h1z : (1 : ℝ) - ‖z‖ ^ 2 ≠ 0 := by
      have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z, hz]
      linarith
    exact h1z (Complex.ofReal_injective (by simpa using h0))
  · exact sub_eq_zero.mp h0

/-- The disk automorphism is differentiable on the unit disk, with
derivative `(1 - ‖z‖²) / (1 + conj z * w)²`. -/
theorem diskAutomorphism_hasDerivAt {z w : ℂ} (hz : ‖z‖ < 1) (hw : ‖w‖ < 1) :
    HasDerivAt (fun u => (u + z) / (1 + (starRingEnd ℂ) z * u))
      ((1 - ‖z‖ ^ 2 : ℂ) / (1 + (starRingEnd ℂ) z * w) ^ 2) w := by
  have hden : (1 : ℂ) + (starRingEnd ℂ) z * w ≠ 0 := by
    intro hcon
    have hnorm : ‖(starRingEnd ℂ) z * w‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [norm_nonneg z, norm_nonneg w, hz, hw]
    have h1 : (starRingEnd ℂ) z * w = -1 := by linear_combination hcon
    rw [h1] at hnorm
    simp at hnorm
  have hnum : HasDerivAt (fun u : ℂ => u + z) 1 w :=
    (hasDerivAt_id w).add_const z
  have hden' : HasDerivAt (fun u : ℂ => 1 + (starRingEnd ℂ) z * u)
      ((starRingEnd ℂ) z) w := by
    have h := (hasDerivAt_id w).const_mul ((starRingEnd ℂ) z)
    simpa using (hasDerivAt_const w (1 : ℂ)).add h
  have h := hnum.div hden' hden
  convert h using 1
  have hcz : (starRingEnd ℂ) z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) :=
    Complex.conj_mul' z
  rw [show (1 - ‖z‖ ^ 2 : ℂ) = 1 - (starRingEnd ℂ) z * z by
    rw [hcz]; push_cast; ring]
  field_simp
  ring

/-- The derivative of the disk automorphism at `0` is `1 - ‖z‖²`. -/
theorem diskAutomorphism_hasDerivAt_zero {z : ℂ} (hz : ‖z‖ < 1) :
    HasDerivAt (fun w => (w + z) / (1 + (starRingEnd ℂ) z * w))
      (1 - ‖z‖ ^ 2 : ℂ) 0 := by
  have h := diskAutomorphism_hasDerivAt hz (show ‖(0 : ℂ)‖ < 1 by simp)
  simpa using h

/-! ## Koebe quarter from the normalized quarter theorem -/

/-- The Koebe quarter derivative bound follows from the normalized
quarter theorem, by composing with the disk automorphism sending `0`
to `z`. If `deriv H z = 0` the bound is trivial; otherwise the
normalized function `F(w) = (H(φ w) - H z) / c` (with
`c = deriv H z * (1 - ‖z‖²)`) is injective with `F 0 = 0`,
`F' 0 = 1`, and omits `(v - H z) / c`, so the quarter theorem gives
`‖(v - H z) / c‖ ≥ 1/4`, which rearranges to the claimed bound. -/
theorem koebeQuarter_of_normalized (hnorm : KoebeQuarterNormalized) :
    KoebeQuarter := by
  intro H v hHdiff hHinj hH0 hHomit hv1 z hz
  have hz1 : ‖z‖ < 1 := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have h1z : (0 : ℝ) < 1 - ‖z‖ ^ 2 := by
    have h : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z, hz1]
    linarith
  have h1zℂ : (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have h : ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (ne_of_gt h1z)
    rwa [show ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) = (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) by
      push_cast; ring] at h
  by_cases hdz : deriv H z = 0
  · rw [hdz]
    simp only [norm_zero]
    exact div_nonneg (by positivity) h1z.le
  · set φ : ℂ → ℂ := fun w => (w + z) / (1 + (starRingEnd ℂ) z * w) with hφ_def
    have hφball : Set.MapsTo φ (Metric.ball (0 : ℂ) 1) (Metric.ball (0 : ℂ) 1) := by
      intro w hw
      have hw1 : ‖w‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      exact diskAutomorphism_mem_ball hz1 hw1
    have hφ0 : φ 0 = z := by simp [hφ_def]
    have hφdiff : DifferentiableOn ℂ φ (Metric.ball (0 : ℂ) 1) := by
      intro w hw
      have hw1 : ‖w‖ < 1 := by
        simpa [Metric.mem_ball, dist_zero_right] using hw
      exact (diskAutomorphism_hasDerivAt hz1 hw1).differentiableAt
    have hφinj : Set.InjOn φ (Metric.ball (0 : ℂ) 1) := diskAutomorphism_injOn hz1
    have hH₁diff : DifferentiableOn ℂ (H ∘ φ) (Metric.ball (0 : ℂ) 1) :=
      hHdiff.comp hφdiff hφball
    have hH₁inj : Set.InjOn (H ∘ φ) (Metric.ball (0 : ℂ) 1) :=
      hHinj.comp hφinj hφball
    have hHderiv : HasDerivAt H (deriv H z) z :=
      hHdiff.hasDerivAt (Metric.isOpen_ball.mem_nhds hz)
    have hφderiv : HasDerivAt φ (1 - ‖z‖ ^ 2 : ℂ) 0 :=
      diskAutomorphism_hasDerivAt_zero hz1
    have hHderiv0 : HasDerivAt H (deriv H z) (φ 0) := by
      rw [hφ0]
      exact hHderiv
    have hH₁deriv : HasDerivAt (H ∘ φ) (deriv H z * (1 - ‖z‖ ^ 2 : ℂ)) 0 :=
      hHderiv0.comp (0 : ℂ) hφderiv
    set c : ℂ := deriv H z * (1 - ‖z‖ ^ 2 : ℂ) with hc_def
    have hc0 : c ≠ 0 := mul_ne_zero hdz h1zℂ
    have hFdiff : DifferentiableOn ℂ
        (fun w => ((H ∘ φ) w - H z) / c) (Metric.ball (0 : ℂ) 1) :=
      (hH₁diff.sub_const (H z)).div_const c
    have hFinj : Set.InjOn (fun w => ((H ∘ φ) w - H z) / c)
        (Metric.ball (0 : ℂ) 1) := by
      intro w₁ hw₁ w₂ hw₂ heq
      have h1 : (H ∘ φ) w₁ = (H ∘ φ) w₂ := by
        have h2 := (div_eq_div_iff hc0 hc0).mp heq
        have h3 : (H ∘ φ) w₁ - H z = (H ∘ φ) w₂ - H z :=
          mul_right_cancel₀ hc0 h2
        linear_combination h3
      exact hH₁inj h1
    have hF0 : (fun w => ((H ∘ φ) w - H z) / c) 0 = 0 := by
      simp only [Function.comp_apply, hφ0]
      simp
    have hFderiv : deriv (fun w => ((H ∘ φ) w - H z) / c) 0 = 1 := by
      have h3 := (hH₁deriv.sub (hasDerivAt_const (0 : ℂ) (H z))).div_const c
      rw [h3.deriv]
      simp [div_self hc0]
    have hFomit : (v - H z) / c ∉
        (fun w => ((H ∘ φ) w - H z) / c) '' Metric.ball (0 : ℂ) 1 := by
      rintro ⟨w, hw, hwF⟩
      have h1 : (H ∘ φ) w = v := by
        have h2 := (div_eq_div_iff hc0 hc0).mp hwF
        have h3 : (H ∘ φ) w - H z = v - H z := mul_right_cancel₀ hc0 h2
        linear_combination h3
      exact hHomit (φ w) (hφball hw) h1
    have hquarter := hnorm (fun w => ((H ∘ φ) w - H z) / c)
      hFdiff hFinj hF0 hFderiv ((v - H z) / c) hFomit
    have hnormc : ‖c‖ = ‖deriv H z‖ * (1 - ‖z‖ ^ 2) := by
      rw [hc_def, norm_mul]
      congr 1
      rw [show (1 : ℂ) - ((‖z‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖z‖ ^ 2 : ℝ) : ℂ) by
        push_cast; ring, RCLike.norm_ofReal, abs_of_pos h1z]
    have h4 : (1 : ℝ) / 4 ≤ ‖H z - v‖ / (‖deriv H z‖ * (1 - ‖z‖ ^ 2)) := by
      have h5 := hquarter
      rw [norm_div, hnormc] at h5
      rwa [norm_sub_rev] at h5
    have hpos2 : (0 : ℝ) < ‖deriv H z‖ * (1 - ‖z‖ ^ 2) :=
      mul_pos (norm_pos_iff.mpr hdz) h1z
    rw [le_div_iff₀ h1z]
    have h6 : (1 : ℝ) / 4 * (‖deriv H z‖ * (1 - ‖z‖ ^ 2)) ≤ ‖H z - v‖ :=
      (le_div_iff₀ hpos2).mp h4
    linarith

/-! ## §1 consequences of Koebe quarter -/

/-- The derivative of the radial function `r ↦ H (r * e^{iθ})`:
it is `deriv H (r * e^{iθ}) * e^{iθ}`. -/
theorem ray_hasDerivAt {H : ℂ → ℂ} {θ : ℝ} {r : ℝ}
    (hHdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hr : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ < 1) :
    HasDerivAt (fun s : ℝ => H ((s : ℂ) * Complex.exp (θ * Complex.I)))
      (deriv H ((r : ℂ) * Complex.exp (θ * Complex.I)) *
        Complex.exp (θ * Complex.I)) r := by
  have hH : HasDerivAt H (deriv H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      ((r : ℂ) * Complex.exp (θ * Complex.I)) :=
    hHdiff.hasDerivAt (Metric.isOpen_ball.mem_nhds
      (by rwa [Metric.mem_ball, dist_zero_right]))
  have hmul : HasDerivAt (fun z : ℂ => z * Complex.exp (θ * Complex.I))
      (Complex.exp (θ * Complex.I)) (r : ℂ) := by
    have h := (hasDerivAt_id ((r : ℂ))).mul_const (Complex.exp (θ * Complex.I))
    simpa using h
  have hcomp := hH.comp ((r : ℂ)) hmul
  exact hcomp.comp_ofReal

/-- On the first half-radius, the Koebe bound is `‖H'‖ ≤ 6‖H - v‖`:
since `r ≤ 1/2`, `1 - r² ≥ 3/4`, so `4 / (1 - r²) ≤ 16/3 ≤ 6`. -/
theorem radial_deriv_bound_of_koebe (hkoebe : KoebeQuarter)
    {H : ℂ → ℂ} {v : ℂ} {θ r : ℝ}
    (hHdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hHinj : Set.InjOn H (Metric.ball (0 : ℂ) 1))
    (hH0 : H 0 = 0) (hHomit : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v)
    (hv1 : ‖v‖ = 1)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1 / 2) :
    ‖deriv H ((r : ℂ) * Complex.exp (θ * Complex.I))‖
      ≤ 6 * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ := by
  have hz : (r : ℂ) * Complex.exp (θ * Complex.I) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, norm_mul,
      Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_of_nonneg hr0]
    linarith
  have h := hkoebe H v hHdiff hHinj hH0 hHomit hv1 _ hz
  have hnorm : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, RCLike.norm_ofReal,
      Real.norm_eq_abs, abs_of_nonneg hr0]
  rw [hnorm] at h
  have h34 : (3 : ℝ) / 4 ≤ 1 - r ^ 2 := by nlinarith [hr0, hr1]
  have hpos : (0 : ℝ) < 1 - r ^ 2 := by linarith
  calc ‖deriv H ((r : ℂ) * Complex.exp (θ * Complex.I))‖
      ≤ 4 * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ / (1 - r ^ 2) := h
    _ ≤ 6 * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ := by
      rw [div_le_iff₀ hpos]
      have hX : (0 : ℝ) ≤ ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ :=
        norm_nonneg _
      have h2 : (4 : ℝ) ≤ 6 * (1 - r ^ 2) := by linarith
      calc 4 * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖
          ≤ (6 * (1 - r ^ 2)) * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ :=
            mul_le_mul_of_nonneg_right h2 hX
        _ = 6 * ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ * (1 - r ^ 2) := by
            ring

/-- Grönwall growth on the first half-radius: `‖H (r e^{iθ}) - v‖ ≤ e^{6r}`
for `r ∈ [0, 1/2]`, since `|g(0)| = ‖v‖ = 1` and `‖g'‖ ≤ 6‖g‖`. -/
theorem radial_growth_of_koebe (hkoebe : KoebeQuarter)
    {H : ℂ → ℂ} {v : ℂ} {θ : ℝ}
    (hHdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hHinj : Set.InjOn H (Metric.ball (0 : ℂ) 1))
    (hH0 : H 0 = 0) (hHomit : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v)
    (hv1 : ‖v‖ = 1)
    {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    ‖H ((r : ℂ) * Complex.exp (θ * Complex.I)) - v‖ ≤ Real.exp (6 * r) := by
  set w : ℂ := Complex.exp (θ * Complex.I) with hw_def
  set g : ℝ → ℂ := fun s => H ((s : ℂ) * w) - v with hg_def
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hg0 : ‖g 0‖ ≤ 1 := by simp [hg_def, hH0, hv1]
  have hcont : ContinuousOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply ContinuousOn.sub _ continuousOn_const
    apply (hHdiff.continuousOn).comp_continuousOn _ ?_
    · exact (by fun_prop : Continuous fun s : ℝ => (s : ℂ) * w).continuousOn
    · intro s hs
      have hs1 : ‖(s : ℂ) * w‖ < 1 := by
        rw [norm_mul, hw1, mul_one, RCLike.norm_ofReal, Real.norm_eq_abs,
          abs_of_nonneg hs.1]
        linarith [hs.2]
      exact Metric.mem_ball.mpr (by rwa [dist_zero_right])
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      HasDerivWithinAt g (deriv H ((x : ℂ) * w) * w) (Set.Ici x) x := by
    intro x hx
    have hx1 : ‖(x : ℂ) * w‖ < 1 := by
      rw [norm_mul, hw1, mul_one, RCLike.norm_ofReal, Real.norm_eq_abs,
        abs_of_nonneg hx.1]
      exact hx.2
    have h1 : HasDerivWithinAt g (deriv H ((x : ℂ) * w) * w) (Set.Ici x) x := by
      have h2 := (ray_hasDerivAt hHdiff hx1).sub (hasDerivAt_const x v)
      simpa [hg_def] using h2.hasDerivWithinAt
    exact h1
  have hbound : ∀ x ∈ Set.Ico (0 : ℝ) (1 / 2),
      ‖deriv H ((x : ℂ) * w) * w‖ ≤ 6 * ‖g x‖ + 0 := by
    intro x hx
    rw [norm_mul, hw1, mul_one]
    have h := radial_deriv_bound_of_koebe hkoebe hHdiff hHinj hH0 hHomit hv1
      hx.1 (by linarith [hx.2] : x ≤ 1 / 2)
    simpa [hg_def] using h
  have hgr := norm_le_gronwallBound_of_norm_deriv_right_le (f := g)
    (f' := fun x => deriv H ((x : ℂ) * w) * w) (δ := 1) (K := 6) (ε := 0)
    hcont hderiv hg0 hbound r hr
  rw [gronwallBound_ε0] at hgr
  simpa [hg_def] using hgr

/-- The first half-radius has variation at most `3e³`: the radial
function is `6e³`-Lipschitz there (derivative `≤ 6e^{6r} ≤ 6e³`),
and the identity has variation `1/2`. -/
theorem first_half_variation_of_koebe (hkoebe : KoebeQuarter)
    {H : ℂ → ℂ} {v : ℂ} {θ : ℝ}
    (hHdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1))
    (hHinj : Set.InjOn H (Metric.ball (0 : ℂ) 1))
    (hH0 : H 0 = 0) (hHomit : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v)
    (hv1 : ‖v‖ = 1) :
    eVariationOn (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (Set.Icc (0 : ℝ) (1 / 2)) ≤ ENNReal.ofReal (3 * Real.exp 3) := by
  set w : ℂ := Complex.exp (θ * Complex.I) with hw_def
  have hw1 : ‖w‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  have hlip : LipschitzOnWith ⟨6 * Real.exp 3, by positivity⟩
      (fun r : ℝ => H ((r : ℂ) * w)) (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply lipschitzOnWith_of_nnnorm_hasDerivWithin_le (convex_Icc (0 : ℝ) (1 / 2))
    · intro x hx
      have hx1 : ‖(x : ℂ) * w‖ < 1 := by
        rw [norm_mul, hw1, mul_one, RCLike.norm_ofReal, Real.norm_eq_abs,
          abs_of_nonneg hx.1]
        linarith [hx.2]
      exact (ray_hasDerivAt hHdiff hx1).hasDerivWithinAt
    · intro x hx
      have h1 : ‖deriv H ((x : ℂ) * w) * w‖ ≤ 6 * Real.exp 3 := by
        rw [norm_mul, hw1, mul_one]
        have h2 := radial_deriv_bound_of_koebe hkoebe hHdiff hHinj hH0 hHomit hv1
          hx.1 (by linarith [hx.2] : x ≤ 1 / 2)
        have h3 := radial_growth_of_koebe hkoebe hHdiff hHinj hH0 hHomit hv1
          ⟨hx.1, by linarith [hx.2] : x ≤ 1 / 2⟩
        calc ‖deriv H ((x : ℂ) * w)‖
            ≤ 6 * ‖H ((x : ℂ) * w) - v‖ := h2
          _ ≤ 6 * Real.exp (6 * x) :=
              mul_le_mul_of_nonneg_left h3 (by norm_num)
          _ ≤ 6 * Real.exp 3 := by
              apply mul_le_mul_of_nonneg_left _ (by norm_num)
              apply Real.exp_le_exp.mpr
              nlinarith [hx.1, hx.2]
      exact_mod_cast h1
  have hvar := hlip.comp_eVariationOn_le (g := id) (s := Set.Icc (0 : ℝ) (1 / 2))
    (fun x hx => hx)
  rw [Function.comp_id, eVariationOn_id_Icc] at hvar
  have hC : ((⟨6 * Real.exp 3, by positivity⟩ : ℝ≥0) : ℝ≥0∞)
      = ENNReal.ofReal (6 * Real.exp 3) :=
    (ENNReal.ofReal_eq_coe_nnreal (by positivity)).symm
  rw [hC, ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 6 * Real.exp 3)] at hvar
  have h36 : (6 * Real.exp 3) * ((1 : ℝ) / 2 - 0) = 3 * Real.exp 3 := by ring
  rwa [h36] at hvar

/-! ## §2–3 energy interfaces and the assembly -/

/-- The §2 escaping-angle estimate (`research/ShortAscentAnnularArea.md`
§2): for `R` past the first-half radius `R₀ = 2 + e³`, the angles
whose ray reaches modulus `R` have angular measure at most
`2π log 2 / log (R / R₀)`. The proof is Cauchy–Schwarz on the ray
plus the injective area change (`Erdos514.ShortAscent.injective_area_budget`). -/
def EnergyEscape : Prop :=
  ∀ (H : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) →
    Set.InjOn H (Metric.ball (0 : ℂ) 1) →
    H 0 = 0 → (∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v) → ‖v‖ = 1 →
    ∀ R : ℝ, 2 + Real.exp 3 < R →
      Erdos514.HallAngularMeasure.angularVolume
        {θ ∈ Set.Icc 0 (2 * Real.pi) |
          ∃ r ∈ Set.Ico (1 / 2 : ℝ) 1,
            R < ‖H ((r : ℂ) * Complex.exp (θ * Complex.I))‖}
        ≤ ENNReal.ofReal (2 * Real.pi * Real.log 2 / Real.log (R / (2 + Real.exp 3)))

/-- The §3 long-ray estimate (`research/ShortAscentAnnularArea.md`
§3): for `R` past `R₀` and `L > 0`, the nonescaping angles whose
outer half-radius has variation exceeding `L` have angular measure at
most `π R² log 2 / L²`. Same ingredients as `EnergyEscape`. -/
def EnergyLength : Prop :=
  ∀ (H : ℂ → ℂ) (v : ℂ), DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) →
    Set.InjOn H (Metric.ball (0 : ℂ) 1) →
    H 0 = 0 → (∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v) → ‖v‖ = 1 →
    ∀ R L : ℝ, 2 + Real.exp 3 < R → 0 < L →
      Erdos514.HallAngularMeasure.angularVolume
        {θ ∈ Set.Icc 0 (2 * Real.pi) |
          (∀ r ∈ Set.Ico (1 / 2 : ℝ) 1,
            ‖H ((r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ R) ∧
          ENNReal.ofReal L < eVariationOn
            (fun r => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
            (Set.Icc (1 / 2 : ℝ) 1)}
        ≤ ENNReal.ofReal (Real.pi * R ^ 2 * Real.log 2 / L ^ 2)

/-- The boundary-approximation input: some point outside `D` lies at
distance at most twice `dist (a, ∂D)`. This is the `D`-properness
input — it holds whenever `D ≠ univ` with nonempty frontier (in the
real application `D` is a proper sublevel component); for a conformal
image it follows from Liouville via the bounded entire inverse,
which is not yet formalized here. -/
def BoundaryApprox : Prop :=
  ∀ (F : ℂ → ℂ) (D : Set ℂ) (a : ℂ),
    F '' Metric.ball (0 : ℂ) 1 = D → a ∈ D →
    ∃ w ∉ D, ‖a - w‖ ≤ 2 * Metric.infDist a (frontier D)

/-- The ascent path at angle `θ`: the conformal ray on `[0,1)`,
closed by the finite boundary endpoint `z₁` at `u = 1`. Duplicated
from `Erdos514.HallHandoff.ascentPath` (research files cannot import
each other). -/
noncomputable def ascentPath (F : ℂ → ℂ) (θ : ℝ) (z₁ : ℂ) : ℝ → ℂ :=
  fun u => if u < 1 then F (u • Complex.exp (θ * Complex.I)) else z₁

/-- The rectifiable-curve endpoint lemma: a conformal radial image of
finite length converges to a point of `∂D`, and the closed path has
bounded variation with variation clock bounded by the ray's length.
The proof is real analysis (finite variation → Cauchy → limit in the
complete space; the limit cannot lie in `D` since `F⁻¹` is continuous
there; variation of the closed path equals variation of the ray) and
is not attempted here. -/
def RayEndpoint : Prop :=
  ∀ (F : ℂ → ℂ) (D : Set ℂ) (θ : ℝ) (ℓ : ℝ),
    F '' Metric.ball (0 : ℂ) 1 = D →
    Set.InjOn F (Metric.ball (0 : ℂ) 1) →
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) →
    0 ≤ ℓ →
    eVariationOn (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
      (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal ℓ →
    ∃ z₁ ∈ frontier D,
      Tendsto (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
        (nhdsWithin 1 (Iio 1)) (𝓝 z₁) ∧
      BoundedVariationOn (ascentPath F θ z₁) (Set.Icc 0 1) ∧
      Erdos514.ArcTime.variationClock (ascentPath F θ z₁) 1 ≤ ℓ

/-- The annular-area short-ray selection
(`research/ShortAscentAnnularArea.md` §2–3), stated as an explicit
proposition. Duplicated from `Erdos514.HallHandoff.ShortRaySelection`
(research files cannot import each other). -/
def ShortRaySelection : Prop :=
  ∀ (F : ℂ → ℂ) (D : Set ℂ) (a : ℂ) (G : Set ℝ) (m : ℝ≥0∞),
    0 < m →
    F '' Metric.ball (0 : ℂ) 1 = D →
    F 0 = a →
    Set.InjOn F (Metric.ball (0 : ℂ) 1) →
    DifferentiableOn ℂ F (Metric.ball (0 : ℂ) 1) →
    m ≤ Erdos514.HallAngularMeasure.angularVolume G →
    ∃ C : ℝ, 0 ≤ C ∧ ∃ θ ∈ G, ∃ z₁ ∈ frontier D,
      Tendsto (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
        (nhdsWithin 1 (Iio 1)) (𝓝 z₁) ∧
      BoundedVariationOn (ascentPath F θ z₁) (Set.Icc 0 1) ∧
      Erdos514.ArcTime.variationClock (ascentPath F θ z₁) 1 ≤
        C * Metric.infDist a (frontier D)

/-- The short-ray selection from the interfaces: given Koebe quarter,
the §2–3 energy estimates, the endpoint lemma, and the boundary
approximation, some good angle has a short ray to `∂D`. The measure
selection (Markov + `exists_good_direction`) and the length
accounting (first-half variation `≤ 3e³` plus outer variation `≤ L`,
scaled by `d ≤ 2 dist (a, ∂D)`) are proved; only the analytic inputs
are interfaces. -/
theorem shortRaySelection_of_interfaces
    (hkoebe : KoebeQuarter) (hesc : EnergyEscape) (hlen : EnergyLength)
    (hend : RayEndpoint) (hbnd : BoundaryApprox) : ShortRaySelection := by
  intro F D a G m hm hFmaps hF0 hFinj hFdiff hG
  have haD : a ∈ D := by
    rw [← hF0, ← hFmaps]
    exact ⟨0, Metric.mem_ball_self (by norm_num), rfl⟩
  have hm_le : m ≤ ENNReal.ofReal (2 * Real.pi) := by
    calc m ≤ Erdos514.HallAngularMeasure.angularVolume G := hG
      _ ≤ Erdos514.HallAngularMeasure.angularVolume Set.univ :=
          measure_mono (Set.subset_univ _)
      _ = ENNReal.ofReal (2 * Real.pi) := by
          unfold Erdos514.HallAngularMeasure.angularVolume
          rw [MeasureTheory.Measure.restrict_apply_univ]
          simp [Real.volume_Icc]
  have hm_ne_top : m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm_le
  set t : ℝ := m.toReal / 2 with ht_def
  have ht : 0 < t := by
    rw [ht_def]
    exact div_pos (ENNReal.toReal_pos hm.ne' hm_ne_top) (by norm_num)
  have hofReal_t : ENNReal.ofReal t = m / 2 := by
    rw [ht_def, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_toReal hm_ne_top]
    simp
  set R0 : ℝ := 2 + Real.exp 3 with hR0_def
  have hR0 : 0 < R0 := by rw [hR0_def]; positivity
  set R : ℝ := R0 * Real.exp (2 * Real.pi * Real.log 2 / (t / 2)) + 1 with hR_def
  have hR : R0 < R := by
    rw [hR_def]
    have hE : (1 : ℝ) ≤ Real.exp (2 * Real.pi * Real.log 2 / (t / 2)) := by
      rw [← Real.exp_zero]
      apply Real.exp_le_exp.mpr
      apply div_nonneg _ (by positivity : (0 : ℝ) ≤ t / 2)
      exact mul_nonneg (mul_nonneg (by positivity) (by positivity))
        (Real.log_nonneg (by norm_num))
    nlinarith [hR0, hE]
  have hlogR : 2 * Real.pi * Real.log 2 / (t / 2) < Real.log (R / R0) := by
    have hRR : Real.exp (2 * Real.pi * Real.log 2 / (t / 2)) < R / R0 := by
      rw [hR_def, add_div, mul_div_cancel_left₀ _ hR0.ne']
      have h1 : (0 : ℝ) < 1 / R0 := by positivity
      linarith
    calc 2 * Real.pi * Real.log 2 / (t / 2)
        = Real.log (Real.exp (2 * Real.pi * Real.log 2 / (t / 2))) :=
          (Real.log_exp _).symm
      _ < Real.log (R / R0) :=
          Real.log_lt_log (Real.exp_pos _) hRR
  have hxA : 2 * Real.pi * Real.log 2 / Real.log (R / R0) < t / 2 := by
    have hnum : (0 : ℝ) < 2 * Real.pi * Real.log 2 := by
      exact mul_pos (mul_pos (by norm_num) Real.pi_pos) (Real.log_pos (by norm_num))
    have hlogpos : (0 : ℝ) < Real.log (R / R0) := by
      have h2 : (0 : ℝ) < 2 * Real.pi * Real.log 2 / (t / 2) := by positivity
      linarith [hlogR, h2]
    rw [div_lt_iff₀ hlogpos]
    have h3 : (2 * Real.pi * Real.log 2) < (t / 2) * Real.log (R / R0) := by
      have h4 : (t / 2) * (2 * Real.pi * Real.log 2 / (t / 2))
          < (t / 2) * Real.log (R / R0) :=
        mul_lt_mul_of_pos_left hlogR (by positivity : (0 : ℝ) < t / 2)
      rwa [mul_div_cancel₀ _ (ne_of_gt (by positivity : (0 : ℝ) < t / 2))] at h4
    exact h3
  set X : ℝ := Real.pi * R ^ 2 * Real.log 2 / (t / 2) with hX_def
  have hX : 0 ≤ X := by
    rw [hX_def]
    apply div_nonneg _ (by positivity : (0 : ℝ) ≤ t / 2)
    exact mul_nonneg (mul_nonneg Real.pi_pos.le (sq_nonneg R))
      (Real.log_nonneg (by norm_num))
  set L : ℝ := Real.sqrt X + 1 with hL_def
  have hL : 0 < L := by rw [hL_def]; positivity
  have hL2 : X < L ^ 2 := by
    rw [hL_def]
    nlinarith [Real.sq_sqrt hX, Real.sqrt_nonneg X]
  have hxB : Real.pi * R ^ 2 * Real.log 2 / L ^ 2 < t / 2 := by
    have hL2pos : (0 : ℝ) < L ^ 2 := by positivity
    rw [div_lt_iff₀ hL2pos]
    have h3 : Real.pi * R ^ 2 * Real.log 2 < (t / 2) * L ^ 2 := by
      have h4 : (t / 2) * X < (t / 2) * L ^ 2 :=
        mul_lt_mul_of_pos_left hL2 (by positivity : (0 : ℝ) < t / 2)
      have h5 : (t / 2) * X = Real.pi * R ^ 2 * Real.log 2 := by
        rw [hX_def, mul_div_cancel₀ _
          (ne_of_gt (by positivity : (0 : ℝ) < t / 2))]
      linarith [h4, h5]
    exact h3
  obtain ⟨w, hwD, hwd⟩ := hbnd F D a hFmaps haD
  set d : ℝ := ‖a - w‖ with hd_def
  have hd0 : 0 < d := by
    rw [hd_def, norm_pos_iff]
    intro hcon
    apply hwD
    have h : a = w := sub_eq_zero.mp hcon
    exact h ▸ haD
  have hdℂ : ((d : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hd0.ne'
  set H : ℂ → ℂ := fun z => (F z - a) / (d : ℂ) with hH_def
  set v : ℂ := (w - a) / (d : ℂ) with hv_def
  have hH0 : H 0 = 0 := by simp [hH_def, hF0]
  have hHdiff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) :=
    (hFdiff.sub_const a).div_const (d : ℂ)
  have hHinj : Set.InjOn H (Metric.ball (0 : ℂ) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have h1 : F z₁ = F z₂ := by
      simp only [hH_def] at heq
      have h2 := (div_eq_div_iff hdℂ hdℂ).mp heq
      have h3 : F z₁ - a = F z₂ - a := mul_right_cancel₀ hdℂ h2
      linear_combination h3
    exact hFinj h1
  have hHomit : ∀ z ∈ Metric.ball (0 : ℂ) 1, H z ≠ v := by
    intro z hz hcon
    apply hwD
    have h1 : F z = w := by
      simp only [hH_def, hv_def] at hcon
      have h2 := (div_eq_div_iff hdℂ hdℂ).mp hcon
      have h3 : F z - a = w - a := mul_right_cancel₀ hdℂ h2
      linear_combination h3
    rw [← h1, ← hFmaps]
    exact ⟨z, hz, rfl⟩
  have hv1 : ‖v‖ = 1 := by
    have hd' : ‖w - a‖ = d := by rw [norm_sub_rev]; rfl
    rw [hv_def, norm_div, hd', RCLike.norm_ofReal, abs_of_pos hd0,
      div_self hd0.ne']
  have hμA := hesc H v hHdiff hHinj hH0 hHomit hv1 R hR
  have hμB := hlen H v hHdiff hHinj hH0 hHomit hv1 R L hR hL
  set A : Set ℝ := {θ ∈ Set.Icc 0 (2 * Real.pi) |
    ∃ r ∈ Set.Ico (1 / 2 : ℝ) 1, R < ‖H ((r : ℂ) * Complex.exp (θ * Complex.I))‖}
    with hA_def
  set B : Set ℝ := {θ ∈ Set.Icc 0 (2 * Real.pi) |
    (∀ r ∈ Set.Ico (1 / 2 : ℝ) 1, ‖H ((r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ R) ∧
    ENNReal.ofReal L < eVariationOn (fun r => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (Set.Icc (1 / 2 : ℝ) 1)} with hB_def
  have hμA' : Erdos514.HallAngularMeasure.angularVolume A < ENNReal.ofReal (t / 2) := by
    refine lt_of_le_of_lt hμA ?_
    rw [ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨hxA, by linarith [ht]⟩
  have hμB' : Erdos514.HallAngularMeasure.angularVolume B < ENNReal.ofReal (t / 2) := by
    refine lt_of_le_of_lt hμB ?_
    rw [ENNReal.ofReal_lt_ofReal_iff']
    exact ⟨hxB, by linarith [ht]⟩
  have hμGi : Erdos514.HallAngularMeasure.angularVolume (G ∩ Set.Icc 0 (2 * Real.pi))
      = Erdos514.HallAngularMeasure.angularVolume G := by
    have e1 := MeasureTheory.Measure.restrict_apply'
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (s := Set.Icc 0 (2 * Real.pi)) (t := G) measurable_Icc
    have e2 := MeasureTheory.Measure.restrict_apply'
      (μ := (MeasureTheory.volume : MeasureTheory.Measure ℝ))
      (s := Set.Icc 0 (2 * Real.pi)) (t := G ∩ Set.Icc 0 (2 * Real.pi)) measurable_Icc
    unfold Erdos514.HallAngularMeasure.angularVolume
    rw [e2, e1]
    simp [Set.inter_assoc]
  have hsum : Erdos514.HallAngularMeasure.angularVolume A
      + Erdos514.HallAngularMeasure.angularVolume B
      < Erdos514.HallAngularMeasure.angularVolume (G ∩ Set.Icc 0 (2 * Real.pi)) := by
    calc Erdos514.HallAngularMeasure.angularVolume A
        + Erdos514.HallAngularMeasure.angularVolume B
        < ENNReal.ofReal (t / 2) + ENNReal.ofReal (t / 2) := add_lt_add hμA' hμB'
      _ = ENNReal.ofReal t := by
          rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ t / 2)
            (by positivity : (0 : ℝ) ≤ t / 2)]
          congr 1
          linarith [ht]
      _ = m / 2 := hofReal_t
      _ < m := ENNReal.half_lt_self hm.ne' hm_ne_top
      _ ≤ Erdos514.HallAngularMeasure.angularVolume G := hG
      _ = Erdos514.HallAngularMeasure.angularVolume (G ∩ Set.Icc 0 (2 * Real.pi)) :=
          hμGi.symm
  obtain ⟨θ, hθG', hθA, hθB⟩ := Erdos514.ShortAscent.exists_good_direction
    Erdos514.HallAngularMeasure.angularVolume (G ∩ Set.Icc 0 (2 * Real.pi)) A B hsum
  obtain ⟨hθG, hθIcc⟩ := hθG'
  have hnesc : ∀ r ∈ Set.Ico (1 / 2 : ℝ) 1,
      ‖H ((r : ℂ) * Complex.exp (θ * Complex.I))‖ ≤ R := by
    intro r hr hR
    apply hθA
    simp only [hA_def, Set.mem_setOf_eq]
    exact ⟨hθIcc, r, hr, hR⟩
  have hθBvar : eVariationOn (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (Set.Icc (1 / 2 : ℝ) 1) ≤ ENNReal.ofReal L := by
    by_contra hcon
    apply hθB
    simp only [hB_def, Set.mem_setOf_eq]
    exact ⟨hθIcc, hnesc, not_le.mp hcon⟩
  have hHvar : eVariationOn (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (Set.Icc (0 : ℝ) 1) ≤ ENNReal.ofReal (3 * Real.exp 3 + L) := by
    rw [← Erdos514.ArcTime.variation_adjacent
      (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 : ℝ) / 2 ≤ 1)]
    rw [← ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 3 * Real.exp 3)
      (by positivity : (0 : ℝ) ≤ L)]
    apply add_le_add
    · exact first_half_variation_of_koebe hkoebe hHdiff hHinj hH0 hHomit hv1
    · exact hθBvar
  have hHvarIco : eVariationOn (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))
      (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (3 * Real.exp 3 + L) :=
    le_trans (eVariationOn.mono _ Set.Ico_subset_Icc_self) hHvar
  have hFray : (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
      = (fun z : ℂ => a + (d : ℂ) * z) ∘
        (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I))) := by
    funext u
    simp only [Function.comp_apply]
    have hFH : F (u • Complex.exp (θ * Complex.I))
        = a + (d : ℂ) * H ((u : ℂ) * Complex.exp (θ * Complex.I)) := by
      have h1 : (d : ℂ) * H ((u : ℂ) * Complex.exp (θ * Complex.I))
          = F ((u : ℂ) * Complex.exp (θ * Complex.I)) - a := by
        simp only [hH_def]
        field_simp
      rw [RCLike.real_smul_eq_coe_mul]
      linear_combination -h1
    exact hFH
  have hFlip : LipschitzOnWith ⟨d, hd0.le⟩ (fun z : ℂ => a + (d : ℂ) * z) Set.univ := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x _ y _
    calc dist ((fun z : ℂ => a + (d : ℂ) * z) x) ((fun z : ℂ => a + (d : ℂ) * z) y)
        = d * dist x y := by
          simp only [dist_eq_norm]
          have h : (a + (d : ℂ) * x) - (a + (d : ℂ) * y) = (d : ℂ) * (x - y) := by ring
          rw [h, norm_mul, RCLike.norm_ofReal, abs_of_pos hd0]
      _ ≤ (⟨d, hd0.le⟩ : ℝ≥0) * dist x y := by simp
  have hFvar : eVariationOn (fun u : ℝ => F (u • Complex.exp (θ * Complex.I)))
      (Set.Ico (0 : ℝ) 1) ≤ ENNReal.ofReal (d * (3 * Real.exp 3 + L)) := by
    rw [hFray]
    calc eVariationOn ((fun z : ℂ => a + (d : ℂ) * z) ∘
          (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I)))) (Set.Ico (0 : ℝ) 1)
        ≤ (⟨d, hd0.le⟩ : ℝ≥0) * eVariationOn
            (fun r : ℝ => H ((r : ℂ) * Complex.exp (θ * Complex.I))) (Set.Ico (0 : ℝ) 1) :=
          hFlip.comp_eVariationOn_le (mapsTo_univ _ _)
      _ ≤ (⟨d, hd0.le⟩ : ℝ≥0) * ENNReal.ofReal (3 * Real.exp 3 + L) :=
          mul_le_mul_left' hHvarIco _
      _ = ENNReal.ofReal (d * (3 * Real.exp 3 + L)) := by
          rw [← ENNReal.ofReal_eq_coe_nnreal hd0.le,
            ← ENNReal.ofReal_mul hd0.le]
  obtain ⟨z₁, hz₁, hconv, hfin, hlen⟩ := hend F D θ (d * (3 * Real.exp 3 + L))
    hFmaps hFinj hFdiff (by positivity) hFvar
  refine ⟨2 * (3 * Real.exp 3 + L), by positivity, θ, hθG, z₁, hz₁, hconv, hfin, ?_⟩
  calc Erdos514.ArcTime.variationClock (ascentPath F θ z₁) 1
      ≤ d * (3 * Real.exp 3 + L) := hlen
    _ ≤ (2 * Metric.infDist a (frontier D)) * (3 * Real.exp 3 + L) :=
        mul_le_mul_of_nonneg_right hwd (by positivity)
    _ = 2 * (3 * Real.exp 3 + L) * Metric.infDist a (frontier D) := by ring

end Erdos514.ShortRay

#print axioms Erdos514.ShortRay.normSq_one_add_conj_mul
#print axioms Erdos514.ShortRay.diskAutomorphism_mem_ball
#print axioms Erdos514.ShortRay.diskAutomorphism_injOn
#print axioms Erdos514.ShortRay.diskAutomorphism_hasDerivAt
#print axioms Erdos514.ShortRay.diskAutomorphism_hasDerivAt_zero
#print axioms Erdos514.ShortRay.koebeQuarter_of_normalized
#print axioms Erdos514.ShortRay.ray_hasDerivAt
#print axioms Erdos514.ShortRay.radial_deriv_bound_of_koebe
#print axioms Erdos514.ShortRay.radial_growth_of_koebe
#print axioms Erdos514.ShortRay.first_half_variation_of_koebe
#print axioms Erdos514.ShortRay.shortRaySelection_of_interfaces
