module

public import Erdos514.RelativeThreshold

/-! # The finite-order-on-paths hypothesis is necessary

`relUniversal_eq_relDominating` assumes that every member of the class has
finite order along each path on which it tends to infinity. This file shows
that the hypothesis cannot be dropped.

The class `positiveAxisClass` consists of the transcendental entire
functions whose maximum modulus on each circle is attained on the positive
real axis; every entire function with nonnegative Taylor coefficients is in
it. Along the positive axis `|f(t)| = M(f, t)`, so the single comparison
`√` succeeds for every member (`relUniversal_le_one`). On the other hand the
class realizes every growth rate: for each `g : ℕ → ℕ` the series
`∑ₖ exp (λₖ (z - k))` with fast enough positive rates `λₖ` (nonnegative
Taylor coefficients) has growth code at least `g` (`cover_dominating`), so
its growth codes have dominating number exactly `𝔡`
(`relDominating_eq_dominatingNumber`). Hence
`relUniversal < relDominating` on this class (`hypothesis_necessary`).

Read together with the exact relative threshold, this locates the source of
`u₅₁₄ = 𝔡`: fast growth alone does not force large menus; what forces them
is growth combined with smallness along every escaping path, as in the
Hayman-type spike functions. -/

@[expose] public section

open Filter Set Polynomial Asymptotics Bornology
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.PositiveAxis

open DominatingThreshold RelativeThreshold

/-- Transcendental entire functions whose maximum modulus on each circle
is attained on the positive real axis. -/
def positiveAxisClass : Set (ℂ → ℂ) :=
  {f | IsTranscendentalEntire f ∧ ∀ r : ℝ, 0 ≤ r → maxModulus f r ≤ ‖f r‖}

/-- The single comparison `√` succeeds for every member, along the
positive real axis. -/
theorem sqrt_menu : MenuFor positiveAxisClass (fun (_ : Unit) => Real.sqrt) := by
  refine ⟨fun _ => Real.tendsto_sqrt_atTop, ?_⟩
  rintro f ⟨⟨hd, ht⟩, hax⟩
  have hM : Tendsto (maxModulus f) atTop atTop := by
    obtain ⟨γ', -, hpoly, -⟩ := Erdos514.adaptive_comparison f hd ht
    exact PathLength.maxModulus_tendsto_of_escape hd (by simpa using hpoly 0)
  have hγ : IsPathToInfinity (fun t : ℝ => (t : ℂ)) := by
    refine ⟨Complex.continuous_ofReal, ?_⟩
    simpa [Complex.norm_real, Real.norm_eq_abs] using tendsto_abs_atTop_atTop
  refine ⟨(), _, hγ, ?_⟩
  have hMt : Tendsto (fun t : ℝ => maxModulus f ‖(t : ℂ)‖) atTop atTop := hM.comp hγ.2
  refine tendsto_atTop_mono' atTop ?_ (Real.tendsto_sqrt_atTop.comp hMt)
  filter_upwards [hMt.eventually_ge_atTop 1, eventually_ge_atTop (0 : ℝ)] with t h1 ht0
  have hnorm : ‖(t : ℂ)‖ = t := by rw [Complex.norm_real, Real.norm_of_nonneg ht0]
  simp only [Function.comp_apply]
  rw [hnorm] at h1 ⊢
  have hs : 0 < Real.sqrt (maxModulus f t) := Real.sqrt_pos.mpr (by linarith)
  rw [le_div_iff₀ hs, Real.mul_self_sqrt (by linarith)]
  exact hax t ht0

/-! ### Witnesses of prescribed growth -/

/-- Positive rates; the logarithmic part forces the prescribed growth. -/
noncomputable def rate (g : ℕ → ℕ) (k : ℕ) : ℝ := k + 4 + Real.log (g (k + 1) + 1)

theorem log_nonneg_code (g : ℕ → ℕ) (k : ℕ) : 0 ≤ Real.log ((g (k + 1) : ℝ) + 1) :=
  Real.log_nonneg (by have := (g (k + 1)).cast_nonneg (α := ℝ); linarith)

theorem rate_ge (g : ℕ → ℕ) (k : ℕ) : (k : ℝ) + 4 ≤ rate g k := by
  unfold rate
  have := log_nonneg_code g k
  linarith

noncomputable def term (g : ℕ → ℕ) (k : ℕ) (z : ℂ) : ℂ :=
  Complex.exp ((rate g k : ℂ) * (z - k))

noncomputable def majorant (g : ℕ → ℕ) (R : ℝ) (k : ℕ) : ℝ :=
  Real.exp (rate g k * (R - k))

/-- `∑ₖ exp (λₖ (z - k))`, an entire function with nonnegative Taylor
coefficients. -/
theorem majorant_nonneg (g : ℕ → ℕ) (R : ℝ) (k : ℕ) : 0 ≤ majorant g R k :=
  (Real.exp_pos _).le

noncomputable def witness (g : ℕ → ℕ) (z : ℂ) : ℂ := ∑' k : ℕ, term g k z

theorem norm_term (g : ℕ → ℕ) (k : ℕ) (z : ℂ) :
    ‖term g k z‖ = Real.exp (rate g k * (z.re - k)) := by
  unfold term
  rw [Complex.norm_exp]
  simp

theorem norm_term_le (g : ℕ → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) (k : ℕ) :
    ‖term g k z‖ ≤ majorant g R k := by
  rw [norm_term]
  unfold majorant
  apply Real.exp_le_exp.mpr
  have hre : z.re ≤ R := (Complex.re_le_norm z).trans hz
  have hr : 0 ≤ rate g k := by have := rate_ge g k; linarith
  nlinarith

theorem summable_majorant (g : ℕ → ℕ) (R : ℝ) : Summable (majorant g R) := by
  apply Summable.of_norm_bounded_eventually_nat Real.summable_exp_neg_nat
  filter_upwards [eventually_ge_atTop (⌈R⌉₊ + 1)] with k hk
  have hkR : R + 1 ≤ k := by
    have h1 : R ≤ ⌈R⌉₊ := Nat.le_ceil R
    have h2 : ((⌈R⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
    push_cast at h2
    linarith
  have hr := rate_ge g k
  unfold majorant
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_left (show R - k ≤ -1 by linarith)
    (show 0 ≤ rate g k by linarith)]

theorem differentiable_term (g : ℕ → ℕ) (k : ℕ) : Differentiable ℂ (term g k) := by
  unfold term
  fun_prop

theorem differentiable_witness (g : ℕ → ℕ) : Differentiable ℂ (witness g) := by
  intro z
  let R : ℝ := ‖z‖ + 1
  have hz : z ∈ Metric.ball (0 : ℂ) R := by
    simp [Metric.mem_ball, dist_zero_right, R]
  have hd : DifferentiableOn ℂ (witness g) (Metric.ball (0 : ℂ) R) := by
    unfold witness
    apply Complex.differentiableOn_tsum_of_summable_norm (summable_majorant g R)
      (fun i => (differentiable_term g i).differentiableOn) Metric.isOpen_ball
    intro i w hw
    have hw' : ‖w‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hw
    exact norm_term_le g hw'.le i
  exact hd.differentiableAt (Metric.isOpen_ball.mem_nhds hz)

theorem term_real (g : ℕ → ℕ) (k : ℕ) (x : ℝ) : term g k x = (majorant g x k : ℂ) := by
  unfold term majorant
  push_cast
  rfl

theorem norm_witness_real (g : ℕ → ℕ) (x : ℝ) :
    ‖witness g x‖ = ∑' k : ℕ, majorant g x k := by
  have h : witness g x = ((∑' k : ℕ, majorant g x k : ℝ) : ℂ) := by
    unfold witness
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun k => term_real g k x
  rw [h, Complex.norm_real,
    Real.norm_of_nonneg (tsum_nonneg fun k => majorant_nonneg g x k)]

theorem norm_witness_le (g : ℕ → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖witness g z‖ ≤ ∑' k : ℕ, majorant g R k := by
  unfold witness
  have hs : Summable (fun k => ‖term g k z‖) :=
    (summable_majorant g R).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_term_le g hz)
  exact (norm_tsum_le_tsum_norm hs).trans
    (hs.tsum_le_tsum (norm_term_le g hz) (summable_majorant g R))

/-- The maximum modulus is attained on the positive axis. -/
theorem maxModulus_eq (g : ℕ → ℕ) {r : ℝ} (hr : 0 ≤ r) :
    maxModulus (witness g) r = ‖witness g r‖ := by
  have hpt : ‖(r : ℂ)‖ = r := by rw [Complex.norm_real, Real.norm_of_nonneg hr]
  have : Nonempty {z : ℂ // ‖z‖ = r} := ⟨⟨(r : ℂ), hpt⟩⟩
  apply le_antisymm
  · rw [norm_witness_real]
    exact ciSup_le fun z => norm_witness_le g z.2.le
  · have hb : BddAbove (Set.range fun z : {z : ℂ // ‖z‖ = r} => ‖witness g z‖) := by
      refine ⟨∑' k : ℕ, majorant g r k, ?_⟩
      rintro _ ⟨z, rfl⟩
      exact norm_witness_le g z.2.le
    exact le_ciSup hb ⟨(r : ℂ), hpt⟩

theorem majorant_le_norm (g : ℕ → ℕ) (x : ℝ) (k : ℕ) :
    majorant g x k ≤ ‖witness g x‖ := by
  rw [norm_witness_real]
  exact (summable_majorant g x).le_tsum k (fun _ _ => (Real.exp_pos _).le)

/-- A transcendence criterion: exponential growth on the positive axis. -/
theorem transcendental_of_real_growth {f : ℂ → ℂ}
    (hgrow : ∀ᶠ x : ℝ in atTop, Real.exp (4 * x) ≤ ‖f x‖) : Transcendental ℂ[X] f := by
  have hone : ∀ᶠ x : ℝ in atTop, 1 ≤ ‖f (x : ℂ)‖ := by
    filter_upwards [hgrow, eventually_ge_atTop (0 : ℝ)] with x hx hx0
    exact (Real.one_le_exp (by linarith)).trans hx
  have hlittle (p : ℂ[X]) :
      (fun x : ℝ => p.eval (x : ℂ)) =o[atTop] (fun x : ℝ => f (x : ℂ)) := by
    have hmono : (fun z : ℂ => p.leadingCoeff * z ^ p.natDegree) =O[cobounded ℂ]
        (fun z : ℂ => z ^ p.natDegree) := by
      apply IsBigO.of_bound ‖p.leadingCoeff‖
      exact Eventually.of_forall (fun z => by rw [norm_mul])
    have hp : (fun x : ℝ => p.eval (x : ℂ)) =O[atTop]
        (fun x : ℝ => (x : ℂ) ^ p.natDegree) :=
      ((Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).isBigO.trans
        hmono).comp_tendsto DirectConstruction.real_coe_cobounded
    have hpow : (fun x : ℝ => (x : ℂ) ^ p.natDegree) =o[atTop]
        (fun x : ℝ => Real.exp (4 * x)) := by
      refine IsLittleO.of_bound fun c hc => ?_
      filter_upwards [(isLittleO_pow_exp_pos_mul_atTop p.natDegree
        (by norm_num : (0 : ℝ) < 4)).bound hc] with x hx
      change ‖x ^ p.natDegree‖ ≤ c * ‖Real.exp (4 * x)‖ at hx
      simpa only [norm_pow, Complex.norm_real] using hx
    have hexp : (fun x : ℝ => Real.exp (4 * x)) =O[atTop] (fun x : ℝ => f (x : ℂ)) := by
      apply IsBigO.of_bound 1
      filter_upwards [hgrow] with x hx
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, one_mul]
      exact hx
    exact (hp.trans_isLittleO hpow).trans_isBigO hexp
  rw [transcendental_iff]
  intro p hp
  by_contra hne
  have hlc : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hne
  have hleading := DirectConstruction.one_bigO_polynomial hlc
  have hrel (x : ℝ) :
      (∑ i ∈ Finset.range p.natDegree, (p.coeff i).eval (x : ℂ) * f (x : ℂ) ^ i) +
      p.leadingCoeff.eval (x : ℂ) * f (x : ℂ) ^ p.natDegree = 0 := by
    have h := congrFun hp (x : ℂ)
    rw [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] at h
    simpa only [Finset.sum_range_succ, Finset.sum_apply, Pi.add_apply,
      Pi.mul_apply, Pi.pow_apply, Pi.zero_apply, Polynomial.algebraMap_pi_self_eq_eval,
      Polynomial.coeff_natDegree] using h
  have hlower :
      (fun x : ℝ => ∑ i ∈ Finset.range p.natDegree, (p.coeff i).eval (x : ℂ) * f (x : ℂ) ^ i)
        =o[atTop] (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) * f (x : ℂ) ^ p.natDegree) := by
    apply IsLittleO.fun_sum
    intro i hi
    have hpow : (fun x : ℝ => f (x : ℂ) ^ (i + 1)) =O[atTop]
        (fun x : ℝ => f (x : ℂ) ^ p.natDegree) := by
      apply IsBigO.of_bound'
      filter_upwards [hone] with x hx
      simp only [norm_pow]
      exact pow_le_pow_right₀ hx (Finset.mem_range.mp hi)
    have h₁ : (fun x : ℝ => (p.coeff i).eval (x : ℂ) * f (x : ℂ) ^ i) =o[atTop]
        (fun x : ℝ => f (x : ℂ) ^ (i + 1)) := by
      simpa only [pow_succ'] using (hlittle (p.coeff i)).mul_isBigO
        (isBigO_refl (fun x : ℝ => f (x : ℂ) ^ i) atTop)
    have h₂ : (fun x : ℝ => f (x : ℂ) ^ p.natDegree) =O[atTop]
        (fun x : ℝ => p.leadingCoeff.eval (x : ℂ) * f (x : ℂ) ^ p.natDegree) := by
      simpa only [one_mul] using hleading.mul
        (isBigO_refl (fun x : ℝ => f (x : ℂ) ^ p.natDegree) atTop)
    exact (h₁.trans_isBigO hpow).trans_isBigO h₂
  obtain ⟨C, hC⟩ := hleading.bound
  have hpos : ∀ᶠ x : ℝ in atTop,
      0 < ‖p.leadingCoeff.eval (x : ℂ) * f (x : ℂ) ^ p.natDegree‖ := by
    filter_upwards [hC, hone] with x hx hf
    have hpne : p.leadingCoeff.eval (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hx
    have hfne : f (x : ℂ) ≠ 0 := by
      intro h
      norm_num [h] at hf
    exact norm_pos_iff.mpr (mul_ne_zero hpne (pow_ne_zero _ hfne))
  obtain ⟨x, hx⟩ := (hlower.eventuallyLT_norm_of_eventually_pos hpos).exists
  have heq := eq_neg_of_add_eq_zero_left (hrel x)
  rw [heq, norm_neg] at hx
  exact lt_irrefl _ hx

theorem transcendental_witness (g : ℕ → ℕ) : Transcendental ℂ[X] (witness g) := by
  apply transcendental_of_real_growth
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  refine le_trans ?_ (majorant_le_norm g x 0)
  unfold majorant
  apply Real.exp_le_exp.mpr
  have := rate_ge g 0
  push_cast at this ⊢
  nlinarith

theorem witness_mem (g : ℕ → ℕ) : witness g ∈ positiveAxisClass :=
  ⟨⟨differentiable_witness g, transcendental_witness g⟩,
    fun _ hr => (maxModulus_eq g hr).le⟩

/-- The witness has growth code at least `g` at every positive integer. -/
theorem growth (g : ℕ → ℕ) (k : ℕ) : g (k + 1) ≤ growthCode (witness g) (k + 1) := by
  unfold growthCode
  apply Nat.le_floor
  have hx : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [maxModulus_eq g hx]
  refine le_trans ?_ (majorant_le_norm g _ k)
  unfold majorant
  have hlog : Real.log ((g (k + 1) : ℝ) + 1) ≤ rate g k * (((k + 1 : ℕ) : ℝ) - k) := by
    push_cast
    unfold rate
    nlinarith [log_nonneg_code g k, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  calc (g (k + 1) : ℝ) ≤ (g (k + 1) : ℝ) + 1 := by linarith
    _ = Real.exp (Real.log ((g (k + 1) : ℝ) + 1)) :=
        (Real.exp_log (by have := (g (k + 1)).cast_nonneg (α := ℝ); linarith)).symm
    _ ≤ _ := Real.exp_le_exp.mpr hlog

/-- Every growth cover of the class is a dominating family. -/
theorem cover_dominating {ι : Type} (H : ι → ℕ → ℕ)
    (hH : GrowthCover positiveAxisClass H) : Dominating H := by
  intro g
  obtain ⟨i, hi⟩ := hH _ (witness_mem g)
  refine ⟨i, ?_⟩
  filter_upwards [hi, eventually_ge_atTop 1] with n hn hn1
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  exact (growth g k).trans hn

theorem relDominating_eq_dominatingNumber :
    relDominating positiveAxisClass = dominatingNumber := by
  apply le_antisymm
  · apply csInf_le_csInf' dominatingSizes_nonempty
    rintro _ ⟨H, hH⟩
    exact ⟨H, fun f _ => hH (growthCode f)⟩
  · apply csInf_le_csInf' (coverSizes_nonempty _)
    rintro _ ⟨H, hH⟩
    exact ⟨H, cover_dominating H hH⟩

theorem relUniversal_le_one : relUniversal positiveAxisClass ≤ 1 := by
  have : Nonempty (1 : Cardinal.{0}).out :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact one_ne_zero)
  apply csInf_le'
  refine ⟨fun _ => Real.sqrt, fun _ => Real.tendsto_sqrt_atTop, fun f hf => ?_⟩
  obtain ⟨_, γ, hγ, hq⟩ := sqrt_menu.2 f hf
  exact ⟨Classical.arbitrary _, γ, hγ, hq⟩

/-- Without finite order along asymptotic paths the relative threshold can
fall strictly below the dominating number of the growth codes: here it is at
most one while the growth codes need `𝔡 > ℵ₀`. -/
theorem hypothesis_necessary :
    relUniversal positiveAxisClass < relDominating positiveAxisClass :=
  calc relUniversal positiveAxisClass ≤ 1 := relUniversal_le_one
    _ < ℵ₀ := Cardinal.one_lt_aleph0
    _ < dominatingNumber := SmallMenu.aleph0_lt_dominatingNumber
    _ = relDominating positiveAxisClass := relDominating_eq_dominatingNumber.symm

end Erdos514.PositiveAxis
