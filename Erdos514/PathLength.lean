module

public import Erdos514.LocalizedEnvelope
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-! Shared quantitative path-length reductions for Erdős 514(ii) and 1115.
The classical existence inputs are explicit hypotheses, not axioms. -/

@[expose] public section

open Filter Set MeasureTheory Polynomial
open scoped Topology ENNReal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.PathLength

/-- The same length convention as Formal Conjectures Problem 1115. -/
def IsArcLengthParam (γ : ℝ → ℂ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a ≤ b → eVariationOn γ (Icc a b) = ENNReal.ofReal (b - a)

noncomputable def lengthInDisc (γ : ℝ → ℂ) (r : ℝ) : ℝ≥0∞ :=
  volume {t : ℝ | 0 ≤ t ∧ ‖γ t‖ < r}

/-- Clipping the modulus at one avoids singularities at zeros. -/
noncomputable def weightedLength (f : ℝ → ℂ) (ε : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal (1 / (max 1 ‖f t‖) ^ ε)

/-- The maximum modulus controls the entire closed disk. -/
theorem norm_le_maxModulus_disk {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {z : ℂ} {r : ℝ} (hr : 0 < r) (hz : ‖z‖ ≤ r) : ‖f z‖ ≤ maxModulus f r := by
  let U : Set ℂ := Metric.ball (0 : ℂ) r
  have hb : Bornology.IsBounded U := Metric.isBounded_ball
  have hne : U.Nonempty := Metric.nonempty_ball.mpr hr
  have hd : DiffContOnCl ℂ f U := hf.diffContOnCl
  obtain ⟨w, hw, hmax⟩ := Complex.exists_mem_frontier_isMaxOn_norm hb hne hd
  have hwr : ‖w‖ = r := by
    simpa [U, frontier_ball (0 : ℂ) hr.ne', Metric.mem_sphere, dist_zero_right] using hw
  have hzcl : z ∈ closure U := by
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  have hbound : BddAbove (Set.range (fun v : {v : ℂ // ‖v‖ = r} => ‖f v‖)) := by
    refine ⟨‖f w‖, ?_⟩
    rintro _ ⟨v, rfl⟩
    apply hmax
    rw [show U = Metric.ball (0 : ℂ) r from rfl, closure_ball (0 : ℂ) hr.ne']
    simp [Metric.mem_closedBall, dist_zero_right, v.property]
  exact (hmax hzcl).trans (le_ciSup hbound ⟨w, hwr⟩)

/-- Weighted length on the whole path bounds all visits to a disk,
not only the initial segment. The constant may depend on epsilon. -/
theorem length_le_weighted {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hγ : Continuous γ) {ε r : ℝ}
    (hε : 0 < ε) (hr : 0 < r) (hM : 1 ≤ maxModulus f r) :
    lengthInDisc γ r ≤ ENNReal.ofReal (maxModulus f r ^ ε) *
      weightedLength (fun t => f (γ t)) ε := by
  let s : Set ℝ := {t | 0 ≤ t ∧ ‖γ t‖ < r}
  let W : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (1 / (max 1 ‖f (γ t)‖) ^ ε)
  let B : ℝ := maxModulus f r ^ ε
  have hs : MeasurableSet s := measurableSet_Ici.inter
    ((isOpen_lt hγ.norm continuous_const).measurableSet)
  have hsub : s ⊆ Ici (0 : ℝ) := fun _ ht => ht.1
  have hB : 0 ≤ B := Real.rpow_nonneg (zero_le_one.trans hM) _
  have hp (t : ℝ) (ht : t ∈ s) : (1 : ℝ≥0∞) ≤ ENNReal.ofReal B * W t := by
    have ha : max 1 ‖f (γ t)‖ ≤ maxModulus f r :=
      max_le hM (norm_le_maxModulus_disk hf hr ht.2.le)
    have hp0 : 0 < (max 1 ‖f (γ t)‖) ^ ε :=
      Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _
    have hb : (max 1 ‖f (γ t)‖) ^ ε ≤ B :=
      Real.rpow_le_rpow (by positivity) ha hε.le
    have hreal : 1 ≤ B * (1 / (max 1 ‖f (γ t)‖) ^ ε) := by
      rw [mul_one_div]
      exact (one_le_div hp0).2 hb
    change 1 ≤ ENNReal.ofReal B * ENNReal.ofReal _
    rw [← ENNReal.ofReal_mul hB, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hreal
  change volume s ≤ ENNReal.ofReal B * (∫⁻ t in Ici (0 : ℝ), W t)
  calc
    _ = ∫⁻ t in s, (1 : ℝ≥0∞) := by rw [setLIntegral_const, one_mul]
    _ ≤ ∫⁻ t in s, ENNReal.ofReal B * W t :=
      lintegral_mono_ae ((ae_restrict_iff' hs).2 (Eventually.of_forall hp))
    _ ≤ ∫⁻ t in Ici (0 : ℝ), ENNReal.ofReal B * W t := lintegral_mono_set hsub
    _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

/-- The entire-function specialization of LRW Theorem 1, with
arc length parametrization. This is a target for formalization,
not a theorem assumed globally. -/
def WeightedEscapeExistence : Prop :=
  ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
    ∃ γ : ℝ → ℂ, Continuous γ ∧ IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
      (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
      ∀ ε : ℝ, 0 < ε → weightedLength (fun t => f (γ t)) ε < ⊤

/-- A precise full-disk interpretation of 514(ii), conditional only
on the explicitly stated classical weighted escape theorem. -/
theorem length_variant_of_weighted (h : WeightedEscapeExistence) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε : ℝ, 0 < ε → ∃ C : ℝ≥0∞, C < ⊤ ∧
          ∀ᶠ r : ℝ in atTop, lengthInDisc γ r ≤ C * ENNReal.ofReal (maxModulus f r ^ ε) := by
  intro f hf ht
  obtain ⟨γ, hc, hparam, hpath, hgrowth, hw⟩ := h f hf ht
  refine ⟨γ, hparam, hpath, hgrowth, ?_⟩
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hgrowth 0
  obtain ⟨t, ht⟩ := (hval.eventually_ge_atTop 1).exists
  intro ε hε
  refine ⟨weightedLength (fun t => f (γ t)) ε, hw ε hε, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 ‖γ t‖)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  have hM := ht.trans (norm_le_maxModulus_disk hf hr0 ((le_max_right _ _).trans hr))
  simpa only [mul_comm] using length_le_weighted hf hc hε hr0 hM

/-- The real-positive-constant formulation used in the upstream
length-bound proposal follows from the finite extended-real one. -/
theorem length_variant_real_constant (h : WeightedEscapeExistence) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          lengthInDisc γ r ≤ ENNReal.ofReal (C * maxModulus f r ^ ε) := by
  intro f hf ht
  obtain ⟨γ, hparam, hpath, hgrowth, hlen⟩ := length_variant_of_weighted h f hf ht
  refine ⟨γ, hparam, hpath, hgrowth, ?_⟩
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := hlen ε hε
  refine ⟨C.toReal + 1, by positivity, ?_⟩
  filter_upwards [hbound] with r hr
  have hC' : C ≤ ENNReal.ofReal (C.toReal + 1) := by
    calc
      C = ENNReal.ofReal C.toReal := (ENNReal.ofReal_toReal hC.ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  calc
    _ ≤ C * ENNReal.ofReal (maxModulus f r ^ ε) := hr
    _ ≤ ENNReal.ofReal (C.toReal + 1) * ENNReal.ofReal (maxModulus f r ^ ε) :=
      by gcongr
    _ = _ := (ENNReal.ofReal_mul (by positivity)).symm

/-- All positive-power big-O bounds on the same length function imply
arbitrarily small positive constants at each exponent. The extended-real
formulation avoids the junk value of `toReal ⊤` and needs no division by length. -/
theorem subpower_of_power_bounds {L : ℝ → ℝ≥0∞} {M : ℝ → ℝ}
    (hM : Tendsto M atTop atTop)
    (hbound : ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      L r ≤ ENNReal.ofReal (C * M r ^ ε)) :
    ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
      L r ≤ ENNReal.ofReal (δ * M r ^ ε) := by
  intro ε hε δ hδ
  have hh : 0 < ε / 2 := by positivity
  obtain ⟨C, hC, hCbound⟩ := hbound (ε / 2) hh
  have hpow : Tendsto (fun r : ℝ => M r ^ (ε / 2)) atTop atTop :=
    (tendsto_rpow_atTop hh).comp hM
  filter_upwards [hCbound, hM.eventually_ge_atTop 1,
    hpow.eventually_ge_atTop (C / δ)] with r hr hMr hp
  have hpos : 0 < M r := zero_lt_one.trans_le hMr
  have hmul : C ≤ δ * M r ^ (ε / 2) := by
    have h := (div_le_iff₀ hδ).mp hp
    simpa only [mul_comm] using h
  refine hr.trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    C * M r ^ (ε / 2) ≤ (δ * M r ^ (ε / 2)) * M r ^ (ε / 2) :=
      mul_le_mul_of_nonneg_right hmul (Real.rpow_nonneg hpos.le _)
    _ = δ * M r ^ ε := by
      rw [mul_assoc, ← Real.rpow_add hpos]
      rw [show ε / 2 + ε / 2 = ε by ring]

/-- A path along which the modulus diverges forces the circle maximum
to diverge as well, by the disk maximum-modulus bound. -/
theorem maxModulus_tendsto_of_escape {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {γ : ℝ → ℂ} (hg : Tendsto (fun t => ‖f (γ t)‖) atTop atTop) :
    Tendsto (maxModulus f) atTop atTop := by
  refine tendsto_atTop.2 ?_
  intro b
  obtain ⟨t, ht⟩ := (hg.eventually_ge_atTop b).exists
  filter_upwards [eventually_ge_atTop (max 1 ‖γ t‖)] with r hr
  have hr0 : 0 < r := zero_lt_one.trans_le ((le_max_left _ _).trans hr)
  exact ht.trans (norm_le_maxModulus_disk hf hr0 ((le_max_right _ _).trans hr))

/-- Full-disc little-o variant of 514(ii): one and the same
superpolynomial path works for every exponent and every positive
error constant. The sole unproved existence input is explicit. -/
theorem length_variant_little_o (h : WeightedEscapeExistence) :
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f →
      ∃ γ : ℝ → ℂ, IsArcLengthParam γ ∧ IsPathToInfinity γ ∧
        (∀ n : ℕ, Tendsto (fun t => ‖f (γ t) / γ t ^ n‖) atTop atTop) ∧
        ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ᶠ r : ℝ in atTop,
          lengthInDisc γ r ≤ ENNReal.ofReal (δ * maxModulus f r ^ ε) := by
  intro f hf ht
  obtain ⟨γ, hparam, hpath, hgrowth, hlen⟩ := length_variant_real_constant h f hf ht
  have hval : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa only [pow_zero, div_one] using hgrowth 0
  exact ⟨γ, hparam, hpath, hgrowth,
    subpower_of_power_bounds (maxModulus_tendsto_of_escape hf hval) hlen⟩

/-- Arc length parametrization gives the elementary endpoint bound. -/
theorem dist_le_duration {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) : dist (γ a) (γ b) ≤ b - a := by
  have hh := eVariationOn.edist_le γ (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab)
  rw [hγ a b ha hab, edist_dist] at hh
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
  simpa [ENNReal.toReal_ofReal, dist_nonneg, sub_nonneg.mpr hab] using h

/-- An interval of parameter times in the disk contributes its full
duration, including repeated visits. -/
theorem duration_le_lengthInDisc {γ : ℝ → ℂ} {a b r : ℝ}
    (ha : 0 ≤ a) (hinside : ∀ t ∈ Icc a b, ‖γ t‖ < r) :
    ENNReal.ofReal (b - a) ≤ lengthInDisc γ r := by
  rw [← Real.volume_Icc]
  exact measure_mono (fun t ht => ⟨ha.trans ht.1, hinside t ht⟩)

/-- Many ordered, separated crossings force a long parameter segment.
This is the geometric step in the alternating-gate version of the
Gol'dberg--Eremenko barrier method. -/
theorem duration_ge_of_crossings {γ : ℝ → ℂ} (hγ : IsArcLengthParam γ)
    (t : ℕ → ℝ) (D : ℝ) (k : ℕ) (ht : ∀ i, 0 ≤ t i)
    (horder : ∀ i < k, t i ≤ t (i + 1))
    (hsep : ∀ i < k, D ≤ dist (γ (t i)) (γ (t (i + 1)))) :
    (k : ℝ) * D ≤ t k - t 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hprev := ih (fun i hi => horder i (Nat.lt_succ_of_lt hi))
        (fun i hi => hsep i (Nat.lt_succ_of_lt hi))
      have hnext := (hsep k (Nat.lt_succ_self k)).trans
        (dist_le_duration hγ (ht k) (horder k (Nat.lt_succ_self k)))
      push_cast
      linarith

end Erdos514.PathLength
