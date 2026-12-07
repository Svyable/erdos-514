module

public import Mathlib
public import TauCeti.Analysis.Complex.Conformal.BlaschkeProduct

/-! Hall L2/L4 interface. Reuse Tau Ceti's audited canonical decomposition
rather than constructing removable quotients and multiplicities from scratch.
All real logarithms at possible zeros are restricted to nonzero factors;
zero multiplicities do not require a nonzero parameter. -/

public section

open Set Metric Complex Filter
open scoped BigOperators Topology

namespace Erdos514.HallFactorization

/-- Exact finite log identity, including redundant zero multiplicities. -/
theorem log_norm_product {ι : Type*} [Fintype ι] (a : ι → ℂ)
    (n : ι → ℕ) (z : ℂ) (hz : TauCeti.blaschkeProduct a n z ≠ 0) :
    Real.log ‖TauCeti.blaschkeProduct a n z‖ =
      ∑ i, (n i : ℝ) * Real.log ‖TauCeti.blaschkeFactor (a i) z‖ := by
  classical
  rw [TauCeti.blaschkeProduct_apply, norm_prod, Real.log_prod]
  · apply Finset.sum_congr rfl
    intro i hi
    rw [norm_pow, Real.log_pow]
  · intro i hi
    apply norm_ne_zero_iff.mpr
    intro he
    apply hz
    rw [TauCeti.blaschkeProduct_apply]
    exact Finset.prod_eq_zero hi he

/-- A product factor cannot vanish at a point where the product is nonzero,
unless its multiplicity is zero. This is also needed at the center. -/
theorem active_factor_ne_zero {ι : Type*} [Fintype ι] {a : ι → ℂ}
    {n : ι → ℕ} {z : ℂ} (hz : TauCeti.blaschkeProduct a n z ≠ 0)
    {i : ι} (hi : n i ≠ 0) : TauCeti.blaschkeFactor (a i) z ≠ 0 := by
  intro he
  apply hz
  rw [TauCeti.blaschkeProduct_apply]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [he, zero_pow hi])

/-- The finite product contributes the sum of its weighted logarithmic
deficits. Do not apply this real equality at zeros of the original g. -/
theorem deficit_split {ι : Type*} [Fintype ι] {g G : ℂ → ℂ}
    {a : ι → ℂ} {n : ι → ℕ} {B : ℝ} (hB : 0 < B) {z : ℂ}
    (hfac : g z = TauCeti.blaschkeProduct a n z * G z)
    (hg : g z ≠ 0) :
    Real.log (B / ‖g z‖) = Real.log (B / ‖G z‖) -
      ∑ i, (n i : ℝ) * Real.log ‖TauCeti.blaschkeFactor (a i) z‖ := by
  have hp : TauCeti.blaschkeProduct a n z ≠ 0 := by
    intro he
    apply hg
    simp [hfac, he]
  have hG : G z ≠ 0 := by
    intro he
    apply hg
    simp [hfac, he]
  rw [Real.log_div hB.ne' (norm_ne_zero_iff.mpr hg),
    Real.log_div hB.ne' (norm_ne_zero_iff.mpr hG)]
  rw [hfac, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hp)
    (norm_ne_zero_iff.mpr hG), log_norm_product a n z hp]
  ring

/-- The weighted center identity. Inactive parameters of norm zero are
harmless: their multiplicity is zero, so their contribution is zero.
Active parameters have strictly positive norm when g(0) is nonzero. -/
theorem center_deficit_split {ι : Type*} [Fintype ι] {g G : ℂ → ℂ}
    {a : ι → ℂ} {n : ι → ℕ} {B : ℝ} (hB : 0 < B)
    (ha : ∀ i, ‖a i‖ < 1)
    (hfac : g 0 = TauCeti.blaschkeProduct a n 0 * G 0)
    (hg : g 0 ≠ 0) :
    Real.log (B / ‖g 0‖) = Real.log (B / ‖G 0‖) -
      ∑ i, (n i : ℝ) * Real.log ‖a i‖ := by
  rw [deficit_split hB hfac hg]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  simp [TauCeti.blaschkeFactor_of_norm_lt_one (ha i)]

/-- L2, with exact unit-disk normalization. The factorization is supplied
by the pinned Tau Ceti theorem. The residual is bounded by B on the
whole closed disk, by boundary norm transfer and maximum modulus. -/
theorem exists_bounded_factorization {g : ℂ → ℂ} {B : ℝ}
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1))
    (hs : ∀ z ∈ sphere 0 1, g z ≠ 0)
    (hbound : ∀ z ∈ sphere 0 1, ‖g z‖ ≤ B) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → ℂ) (n : ι → ℕ) (G : ℂ → ℂ),
      (∀ i, ‖a i‖ < 1) ∧ AnalyticOnNhd ℂ G (closedBall 0 1) ∧
      (∀ z ∈ closedBall 0 1, G z ≠ 0) ∧
      (∀ z ∈ closedBall 0 1, ‖G z‖ ≤ B) ∧
      ∀ z ∈ closedBall 0 1, g z = TauCeti.blaschkeProduct a n z * G z := by
  obtain ⟨ι, hι, a, n, G, ha, hG, hne, hfac⟩ :=
    hg.exists_blaschkeProduct_div_mul_eq hs
  letI := hι
  have hfac' (z : ℂ) (hz : z ∈ closedBall 0 1) :
      g z = TauCeti.blaschkeProduct a n z * G z := by
    simpa only [Complex.ofReal_one, div_one] using hfac z hz
  have hboundary (z : ℂ) (hz : z ∈ sphere 0 1) : ‖G z‖ ≤ B := by
    have hz' : ‖z‖ = 1 := mem_sphere_zero_iff_norm.mp hz
    have he := hfac' z (sphere_subset_closedBall hz)
    have hh := hbound z hz
    rw [he, norm_mul, TauCeti.norm_blaschkeProduct_eq_one (fun i => (ha i).le) hz',
      one_mul] at hh
    exact hh
  have hdiff : DiffContOnCl ℂ G (ball 0 1) :=
    hG.differentiableOn.diffContOnCl_ball Subset.rfl
  obtain ⟨w, hw, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    (Metric.isBounded_ball : Bornology.IsBounded (ball (0 : ℂ) 1))
    (Metric.nonempty_ball.mpr (by norm_num : (0 : ℝ) < 1)) hdiff
  have hw' : w ∈ sphere 0 1 := by
    simpa only [frontier_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hw
  refine ⟨ι, hι, a, n, G, ha, hG, hne, ?_, hfac'⟩
  intro z hz
  have hz' : z ∈ closure (ball (0 : ℂ) 1) := by
    rwa [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
  exact (hm hz').trans (hboundary w hw')

/-- L3 interface, stated directly on a closed disk (analytic on a
neighborhood is already encoded pointwise). -/
theorem harmonic_deficit {G : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B) (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (hne : ∀ z ∈ closedBall 0 1, G z ≠ 0) :
    InnerProductSpace.HarmonicOnNhd (fun z => Real.log (B / ‖G z‖))
      (closedBall 0 1) := by
  intro z hz
  have hcont : ContinuousAt G z := (hG z hz).continuousAt
  have hne' : ∀ᶠ x in 𝓝 z, G x ≠ 0 := hcont.eventually_ne (hne z hz)
  have heq : (fun z => Real.log (B / ‖G z‖)) =ᶠ[𝓝 z]
      ((fun _ => Real.log B) - fun z => Real.log ‖G z‖) := by
    filter_upwards [hne'] with x hx
    simp only [Pi.sub_apply]
    rw [Real.log_div hB.ne' (norm_ne_zero_iff.mpr hx)]
  apply (InnerProductSpace.harmonicAt_congr_nhds heq).mpr
  exact (InnerProductSpace.harmonicAt_const (Real.log B)).sub
    ((hG z hz).harmonicAt_log_norm (hne z hz))

/-- Direct Poisson representation of the residual deficit. -/
theorem poisson_deficit {G : ℂ → ℂ} {B : ℝ}
    (hB : 0 < B) (hG : AnalyticOnNhd ℂ G (closedBall 0 1))
    (hne : ∀ z ∈ closedBall 0 1, G z ≠ 0)
    {w : ℂ} (hw : w ∈ ball 0 1) :
    Real.circleAverage (poissonKernel 0 w • (fun z => Real.log (B / ‖G z‖))) 0 1 =
      Real.log (B / ‖G w‖) :=
  InnerProductSpace.HarmonicOnNhd.circleAverage_poissonKernel_smul
    (harmonic_deficit hB hG hne) hw

end Erdos514.HallFactorization
