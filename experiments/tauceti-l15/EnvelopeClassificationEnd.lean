import LengthBridgeEnd
import Erdos514.PathLength
import Erdos514.LengthBridges
import research.EnvelopeWindows

/-!
# Unconditional length-envelope classification

This file discharges the weighted-escape hypothesis `hW` of
`research/EnvelopeWindows.lean` from the already verified theorem
`Erdos514.TauL15.weighted_escape`. It runs on the isolated
`experiments/tauceti-l15` toolchain (`leanprover/lean4:v4.36.0` + TauCeti).
The root `lean-toolchain` remains `v4.35.0-rc2`. This does not settle
Erdős #514.
-/

open Filter Set Polynomial MeasureTheory Bornology Asymptotics
open scoped ENNReal Topology Asymptotics
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.EnvelopeClassification

open EnvelopeWindows
open TauL15

/-- Little-o full-disk form of weighted escape, obtained from
`weighted_escape : PathLength.WeightedEscapeExistence` by the existing
reduction `PathLength.length_variant_little_o`. -/
theorem weightedPath_littleO :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, PathLength.IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          PathLength.lengthInDisc γ r ≤
            ENNReal.ofReal (δ * maxModulus f r ^ ε) :=
  PathLength.length_variant_little_o weighted_escape

/-- Definitional bridge from the root names `IsArcLengthParam`,
`IsPathToInfinity`, `lengthInDisc`, `maxModulus` and `Transcendental ℂ[X]`
to the unfolded `hW` type used by `research/EnvelopeWindows.lean`.
The two circle-maximum presentations agree: `maxModulus f r` is
`⨆ z : {z : ℂ // ‖z‖ = r}, ‖f z‖`. -/
theorem weightedPath_hW :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
      ∃ γ : ℝ → ℂ,
        (∀ a b : ℝ, 0 ≤ a → a ≤ b →
            eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
        (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
            ENNReal.ofReal (δ * (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖) ^ ε) :=
  weightedPath_littleO

/-- Universal O-envelope: every transcendental entire function has an
arc-length superpolynomial escape path whose full-disk length is
`O(H(M_f(r)))`. -/
def UniversalLengthEnvelope (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
    ∃ γ : ℝ → ℂ,
      (∀ a b : ℝ, 0 ≤ a → a ≤ b →
          eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
      (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∃ C : ℝ, ∀ᶠ r : ℝ in atTop,
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
          ENNReal.ofReal (C * H (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖))

/-- Universal little-o envelope on superpolynomial escape paths. -/
def LittleOUniversalLengthEnvelope (H : ℝ → ℝ) : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
    ∃ γ : ℝ → ℂ,
      (∀ a b : ℝ, 0 ≤ a → a ≤ b →
          eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
      (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
          ENNReal.ofReal (δ * H (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖))

/-- Eventual positive-power lower bound. -/
def PowerLowerBound (H : ℝ → ℝ) : Prop :=
  ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H x

/-- Positive liminf of `log (H x) / log x`. -/
def PositiveLiminfLogRatio (H : ℝ → ℝ) : Prop :=
  0 < liminf (fun x : ℝ => ((Real.log (H x) / Real.log x : ℝ) : EReal)) atTop

theorem eventually_pos_of_pos {H : ℝ → ℝ} (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) :
    ∀ᶠ x : ℝ in atTop, 0 < H x :=
  (eventually_gt_atTop (0 : ℝ)).mono hHpos

theorem real_coe_cobounded :
    Tendsto (fun x : ℝ => (x : ℂ)) atTop (cobounded ℂ) := by
  apply tendsto_norm_atTop_iff_cobounded.mp
  simpa [Complex.norm_real, Real.norm_eq_abs] using
    (tendsto_abs_atTop_atTop : Tendsto (fun x : ℝ => |x|) atTop atTop)

/-- Polynomial evaluation on the positive real axis is `O(|x|^deg)`. -/
theorem polynomial_eval_isBigO_pow (p : ℂ[X]) :
    (fun x : ℝ => p.eval (x : ℂ)) =O[atTop] fun x : ℝ => (x : ℂ) ^ p.natDegree :=
  (Polynomial.isBigO_cobounded_pow_natDegree p).comp_tendsto real_coe_cobounded

/-- The window maximum modulus grows faster than every real power of `x`. -/
theorem pow_isLittleO_series {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (n : ℕ) :
    (fun x : ℝ => (x : ℂ) ^ n) =o[atTop] fun x : ℝ => (series R x : ℂ) := by
  refine IsLittleO.of_bound fun c hc => ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ),
      (tendsto_series_div_pow_atTop hR n).eventually_ge_atTop (1 / c)] with x hx hdiv
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hs : 0 < series R x := series_pos_of_pos hR hx0
  have hmul : (1 / c) * x ^ n ≤ series R x :=
    (le_div_iff₀ (pow_pos hx0 n)).1 hdiv
  have hle : x ^ n ≤ c * series R x := by
    have := mul_le_mul_of_nonneg_left hmul hc.le
    rwa [← mul_assoc, mul_one_div_cancel hc.ne', one_mul] at this
  simpa [norm_pow, Complex.norm_real, Real.norm_of_nonneg hx0.le,
    Real.norm_of_nonneg hs.le] using hle

/-- Every complex polynomial is negligible compared with `entire R` on the
positive real axis. -/
theorem polynomial_littleO_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) (p : ℂ[X]) :
    (fun x : ℝ => p.eval (x : ℂ)) =o[atTop]
      (fun x : ℝ => entire R (x : ℂ)) := by
  have hpow := (polynomial_eval_isBigO_pow p).trans_isLittleO
    (pow_isLittleO_series hR p.natDegree)
  refine hpow.congr_right ?_
  intro x
  exact (entire_ofReal R x).symm

/-- A nonzero complex polynomial is bounded away from zero at infinity
along the positive real axis, in the `IsBigO` sense. -/
theorem one_isBigO_polynomial {p : ℂ[X]} (hp : p ≠ 0) :
    (fun _ : ℝ => (1 : ℂ)) =O[atTop] (fun x : ℝ => p.eval (x : ℂ)) := by
  have hdeg : (1 : ℂ[X]).degree ≤ p.degree := by
    rw [Polynomial.degree_one, Polynomial.degree_eq_natDegree hp]
    exact_mod_cast Nat.zero_le p.natDegree
  have h := (Polynomial.isBigO_cobounded_of_degree_le hdeg).comp_tendsto real_coe_cobounded
  simpa only [Function.comp_def, Polynomial.eval_one] using h

theorem norm_entire_real_eventually_ge_one {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ ‖entire R (x : ℂ)‖ := by
  filter_upwards [(tendsto_series_atTop hR).eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with x hx hx0
  simpa [norm_entire_ofReal hR hx0] using hx

/-- The window entire function is transcendental over `ℂ[X]`. The argument
is the same leading-term comparison as `Erdos514.DirectConstruction.transcendental_counterexample`,
using superpolynomial growth of `series R`. -/
theorem transcendental_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) :
    Transcendental ℂ[X] (entire R) := by
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := one_isBigO_polynomial hlc
  have hrel (x : ℝ) :
      (∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * entire R (x : ℂ) ^ i) +
      p.leadingCoeff.eval (x : ℂ) * entire R (x : ℂ) ^ p.natDegree = 0 := by
    have h := congrFun hp (x : ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℝ => ∑ i ∈ Finset.range p.natDegree,
        (p.coeff i).eval (x : ℂ) * entire R (x : ℂ) ^ i) =o[atTop]
      (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
        entire R (x : ℂ) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℝ => entire R (x : ℂ) ^ (i + 1)) =O[atTop]
        (fun x : ℝ => entire R (x : ℂ) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [norm_entire_real_eventually_ge_one hR] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℝ => (p.coeff i).eval (x : ℂ) *
        entire R (x : ℂ) ^ i) =o[atTop]
        (fun x : ℝ => entire R (x : ℂ) ^ (i + 1)) := by
      simpa only [pow_succ'] using (polynomial_littleO_entire hR (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℝ => entire R (x : ℂ) ^ i) atTop)
    have h₂ : (fun x : ℝ => entire R (x : ℂ) ^ p.natDegree) =O[atTop]
        (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) *
          entire R (x : ℂ) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℝ => entire R (x : ℂ) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℝ in atTop,
      0 < ‖p.leadingCoeff.eval (x : ℂ) * entire R (x : ℂ) ^ p.natDegree‖ := by
    filter_upwards [hC, norm_entire_real_eventually_ge_one hR] with x hx hf
    have hpne : p.leadingCoeff.eval (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : entire R (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact (lt_irrefl _ hx)

/-- On the window entire functions, the EnvelopeWindows circle maximum is
the positive-ray series. -/
theorem circleMax_entire {R : ℕ → ℝ} (hR : ∀ j, 0 < R j) {r : ℝ} (hr : 0 ≤ r) :
    circleMax (entire R) r = series R r := by
  have hG := isGreatest_norm_entire_sphere hR hr
  have hmem (w : {w : ℂ // ‖w‖ = r}) : (w : ℂ) ∈ Metric.sphere (0 : ℂ) r := by
    simpa [Metric.mem_sphere, dist_zero_right] using w.property
  have hbdd : BddAbove (range fun w : {w : ℂ // ‖w‖ = r} => ‖entire R w‖) := by
    refine ⟨series R r, ?_⟩
    rintro _ ⟨w, rfl⟩
    exact hG.2 ⟨w, hmem w, rfl⟩
  have hne : Nonempty {w : ℂ // ‖w‖ = r} :=
    ⟨⟨(r : ℂ), by simp [Complex.norm_real, abs_of_nonneg hr]⟩⟩
  refine le_antisymm (@ciSup_le _ _ _ hne _ _ fun w => ?_) ?_
  · exact hG.2 ⟨w, hmem w, rfl⟩
  · have hrw : ‖(r : ℂ)‖ = r := by simp [abs_of_nonneg hr]
    have hnorm : ‖entire R (r : ℂ)‖ = series R r := norm_entire_ofReal hR hr
    rw [← hnorm]
    exact le_ciSup hbdd ⟨(r : ℂ), hrw⟩

theorem theoremA_three_imp_two_unconditional (H : ℝ → ℝ) (h3 : PowerLowerBound H) :
    LittleOUniversalLengthEnvelope H :=
  theoremA_three_imp_two_of_weightedPath H h3 weightedPath_hW

theorem theoremA_three_imp_one_unconditional (H : ℝ → ℝ) (h3 : PowerLowerBound H) :
    UniversalLengthEnvelope H :=
  theoremA_three_imp_one_of_weightedPath H h3 weightedPath_hW

theorem theoremA_two_imp_one {H : ℝ → ℝ} (h2 : LittleOUniversalLengthEnvelope H) :
    UniversalLengthEnvelope H := by
  intro f hf ht
  obtain ⟨γ, harc, hesc, hpoly, hlen⟩ := h2 f hf ht
  exact ⟨γ, harc, hesc, hpoly, 1, hlen 1 one_pos⟩

/-- Failure of the power lower bound produces a transcendental entire
counterexample to O-universality. -/
theorem theoremA_one_imp_three {H : ℝ → ℝ} (hHpos : ∀ x : ℝ, 0 < x → 0 < H x)
    (h1 : UniversalLengthEnvelope H) : PowerLowerBound H := by
  by_contra hnot3
  have h4 : liminf (fun x : ℝ => ((Real.log (H x) / Real.log x : ℝ) : EReal)) atTop ≤ 0 :=
    (weak_iff_liminf_nonpos (eventually_pos_of_pos hHpos)).1 hnot3
  obtain ⟨R, hR, hdiff, -, -, -, s, hspos, hstendsto, hfail⟩ :=
    theoremA_converse_of_liminf_nonpos H hHpos h4
  obtain ⟨γ, harc, -, -, C, hC⟩ := h1 (entire R) hdiff (transcendental_entire hR)
  have hCs : ∀ᶠ n : ℕ in atTop,
      MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ≤
        ENNReal.ofReal (C * H (series R (s n))) := by
    have hCr : ∀ᶠ r : ℝ in atTop,
        MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
          ENNReal.ofReal (C * H (series R r)) := by
      filter_upwards [hC, eventually_ge_atTop (0 : ℝ)] with r hr hr0
      have hM : (⨆ w : {w : ℂ // ‖w‖ = r}, ‖entire R w‖) = series R r :=
        circleMax_entire hR hr0
      rwa [hM] at hr
    exact hstendsto.eventually hCr
  obtain ⟨n, hnO, hnfail⟩ := (hCs.and (hfail γ harc C)).exists
  exact (not_lt.2 hnO) hnfail.1

theorem theoremA_three_iff_four_pos {H : ℝ → ℝ} (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) :
    PowerLowerBound H ↔ PositiveLiminfLogRatio H :=
  theoremA_three_iff_four (eventually_pos_of_pos hHpos)

/-- **Theorem A, unconditional.** For a positive envelope `H`, the four
standard formulations are equivalent: O-universality, little-o
universality on superpolynomial escape paths, an eventual positive-power
lower bound, and a positive liminf of `log (H x) / log x`. -/
theorem theoremA_unconditional (H : ℝ → ℝ) (hHpos : ∀ x : ℝ, 0 < x → 0 < H x) :
    (UniversalLengthEnvelope H ↔ LittleOUniversalLengthEnvelope H) ∧
      (LittleOUniversalLengthEnvelope H ↔ PowerLowerBound H) ∧
      (PowerLowerBound H ↔ PositiveLiminfLogRatio H) := by
  refine ⟨⟨fun h1 => theoremA_three_imp_two_unconditional H (theoremA_one_imp_three hHpos h1),
      theoremA_two_imp_one⟩,
    ⟨fun h2 => theoremA_one_imp_three hHpos (theoremA_two_imp_one h2),
      theoremA_three_imp_two_unconditional H⟩,
    theoremA_three_iff_four_pos hHpos⟩

/-- **Theorem B upper bound, unconditional.** There is a menu of cardinality
`dominatingNumber` whose members are nondecreasing, divergent, subpower
and eventually positive, and the menu is little-o universal. -/
theorem theoremB_upper_unconditional :
    ∃ H : dominatingNumber.out → ℝ → ℝ,
      Cardinal.mk dominatingNumber.out = dominatingNumber ∧
      (∀ i, Monotone (H i) ∧ Tendsto (H i) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H i x ≤ x ^ ε) ∧
        ∀ᶠ x in atTop, 0 < H i x) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
        ∃ i : dominatingNumber.out, ∃ γ : ℝ → ℂ,
          (∀ a b : ℝ, 0 ≤ a → a ≤ b →
              eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
          (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
          ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
            MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
              ENNReal.ofReal (δ * H i (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖)) :=
  theoremB_upper_of_weightedPath weightedPath_hW

/-- **Theorem B, exact cardinal threshold, unconditional.** Combined with
the already unconditional lower bound, `dominatingNumber` is the exact
least cardinality of a universal weak/subpower length-envelope menu. -/
theorem theoremB_cardinal_threshold_unconditional :
    (∃ H : dominatingNumber.out → ℝ → ℝ,
      Cardinal.mk dominatingNumber.out = dominatingNumber ∧
      (∀ i, Monotone (H i) ∧ Tendsto (H i) atTop atTop ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ x in atTop, H i x ≤ x ^ ε) ∧
        (∀ᶠ x in atTop, 0 < H i x) ∧
        ¬ ∃ c α : ℝ, 0 < c ∧ 0 < α ∧ ∀ᶠ x : ℝ in atTop, c * x ^ α ≤ H i x) ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental (Polynomial ℂ) f →
        ∃ i : dominatingNumber.out, ∃ γ : ℝ → ℂ,
          (∀ a b : ℝ, 0 ≤ a → a ≤ b →
              eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) ∧
          (Continuous γ ∧ Tendsto (fun t => ‖γ t‖) atTop atTop) ∧
          (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
          ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
            MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r} ≤
              ENNReal.ofReal (δ * H i (⨆ w : {w : ℂ // ‖w‖ = r}, ‖f w‖))) ∧
    ∀ {ι : Type} (F : ι → ℝ → ℝ),
      (∀ i : ι, ∀ x : ℝ, 0 < x → 0 < F i x) →
      (∀ i : ι,
        liminf (fun x : ℝ => ((Real.log (F i x) / Real.log x : ℝ) : EReal)) atTop ≤ 0) →
      Cardinal.mk ι < dominatingNumber →
      ∃ R : ℕ → ℝ, (∀ j, 0 < R j) ∧
        Differentiable ℂ (entire R) ∧
        (¬ ∃ p : Polynomial ℂ, ∀ z, entire R z = p.eval z) ∧
        (∀ r : ℝ, 0 ≤ r →
          IsGreatest ((fun z => ‖entire R z‖) '' Metric.sphere (0 : ℂ) r) (series R r)) ∧
        (∀ r : ℝ, 1 ≤ r → series R r ≤ Real.exp (Real.log r ^ 2 / 4)) ∧
        ∀ i : ι, ∃ s : ℕ → ℝ, (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
          (∀ c M : ℝ, ∃ᶠ n : ℕ in atTop, M < (s n - c) / F i (series R (s n))) ∧
          ∀ γ : ℝ → ℂ, (∀ a b : ℝ, 0 ≤ a → a ≤ b →
              eVariationOn γ (Set.Icc a b) = ENNReal.ofReal (b - a)) →
            ∀ C : ℝ, ∃ᶠ n : ℕ in atTop,
              ENNReal.ofReal (C * F i (series R (s n))) <
                  MeasureTheory.volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < s n} ∧
                ∀ t : ℝ, 0 ≤ t → s n ≤ ‖γ t‖ → C * F i (series R (s n)) < t :=
  theoremB_cardinal_threshold_of_weightedPath weightedPath_hW

#print axioms weightedPath_littleO
#print axioms weightedPath_hW
#print axioms transcendental_entire
#print axioms circleMax_entire
#print axioms theoremA_three_imp_two_unconditional
#print axioms theoremA_three_imp_one_unconditional
#print axioms theoremA_unconditional
#print axioms theoremB_upper_unconditional
#print axioms theoremB_cardinal_threshold_unconditional

end Erdos514.EnvelopeClassification
