module

public import Erdos514.TukeyThreshold
public import Erdos514.PathLength
public import Solution

/-! # Class-relative comparison thresholds

For a class `𝒞` of transcendental entire functions, `relUniversal 𝒞` is the
least size of a menu of divergent comparisons from which, for every `f ∈ 𝒞`,
some comparison `Φ` and some path `γ` to infinity give
`‖f (γ t)‖ / Φ (M(f, ‖γ t‖)) → ∞`. `relDominating 𝒞` is the least size of a
family of integer sequences eventually bounding the growth codes
`n ↦ ⌊M(f, n)⌋₊` of the members of `𝒞`.

* `relUniversal_le_relDominating`: for every class, the menu threshold is at
  most the dominating number of its growth codes. The proof uses only the
  superpolynomial path of part (i) and an inverse-growth step comparison.
* `relUniversal_eq_relDominating`: when every member also has finite order
  along each path on which it tends to infinity, the two cardinals coincide.
* `single_comparison_finite_order`: one fixed divergent comparison succeeds
  for every transcendental entire function of finite order, so the threshold
  collapses from `𝔡` (all entire functions, `exact_threshold_unconditional`)
  to at most one on the finite-order class.

In words: the size of the smallest working menu is governed exactly by the
eventual-domination structure of the maximum-modulus growth rates in the
class. The small-menu theorem is the case of the full class. -/

@[expose] public section

open Filter Set Polynomial
open scoped Topology Cardinal
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.RelativeThreshold

open DominatingThreshold GrowthThreshold

/-- Integer growth code of the maximum modulus at the integers. -/
noncomputable def growthCode (f : ℂ → ℂ) (n : ℕ) : ℕ := ⌊maxModulus f n⌋₊

/-- Entire and transcendental over the polynomial functions. -/
def IsTranscendentalEntire (f : ℂ → ℂ) : Prop :=
  Differentiable ℂ f ∧ Transcendental ℂ[X] f

/-- A menu of divergent comparisons that works for every member of `𝒞`. -/
def MenuFor (𝒞 : Set (ℂ → ℂ)) {ι : Type} (F : ι → ℝ → ℝ) : Prop :=
  (∀ i, Tendsto (F i) atTop atTop) ∧
  ∀ f ∈ 𝒞, ∃ i : ι, ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
    Tendsto (fun t => ‖f (γ t)‖ / F i (maxModulus f ‖γ t‖)) atTop atTop

/-- A family of integer sequences eventually bounding every growth code
in `𝒞`. -/
def GrowthCover (𝒞 : Set (ℂ → ℂ)) {ι : Type} (H : ι → ℕ → ℕ) : Prop :=
  ∀ f ∈ 𝒞, ∃ i : ι, ∀ᶠ n in atTop, growthCode f n ≤ H i n

def menuSizes (𝒞 : Set (ℂ → ℂ)) : Set Cardinal.{0} :=
  {c | ∃ F : c.out → ℝ → ℝ, MenuFor 𝒞 F}

def coverSizes (𝒞 : Set (ℂ → ℂ)) : Set Cardinal.{0} :=
  {c | ∃ H : c.out → ℕ → ℕ, GrowthCover 𝒞 H}

/-- Least size of a menu that works for the class. -/
noncomputable def relUniversal (𝒞 : Set (ℂ → ℂ)) : Cardinal.{0} :=
  sInf (menuSizes 𝒞)

/-- Dominating number of the growth codes of the class. -/
noncomputable def relDominating (𝒞 : Set (ℂ → ℂ)) : Cardinal.{0} :=
  sInf (coverSizes 𝒞)

/-- The maximum modulus is monotone in the radius. -/
theorem maxModulus_le_of_le {f : ℂ → ℂ} (hf : Differentiable ℂ f) {r s : ℝ}
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : 0 < s) : maxModulus f r ≤ maxModulus f s := by
  have : Nonempty {z : ℂ // ‖z‖ = r} :=
    ⟨⟨(r : ℂ), by rw [Complex.norm_real, Real.norm_of_nonneg hr]⟩⟩
  exact ciSup_le fun z => PathLength.norm_le_maxModulus_disk hf hs (z.2.le.trans hrs)

/-- Upper bound: a growth cover yields a menu of the same size. Each
comparison is the inverse-growth step comparison of one cover member. -/
theorem menu_of_cover (𝒞 : Set (ℂ → ℂ)) (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f)
    {ι : Type} (H : ι → ℕ → ℕ) (hH : GrowthCover 𝒞 H) :
    MenuFor 𝒞 (fun i => stepComparison (hull (fun n => H i n + 1))) := by
  refine ⟨fun i => stepComparison_tendsto _, ?_⟩
  intro f hf
  obtain ⟨hd, ht⟩ := h𝒞 f hf
  obtain ⟨i, hi⟩ := hH f hf
  obtain ⟨γ, hγ, hpoly, -⟩ := Erdos514.adaptive_comparison f hd ht
  refine ⟨i, γ, hγ, ?_⟩
  set P : ℝ → ℝ := stepComparison (hull (fun n => H i n + 1)) with hPdef
  have hlow : ∀ᶠ t in atTop, (1 / 2 : ℝ) * ‖f (γ t) / γ t ^ 2‖ ≤
      ‖f (γ t)‖ / P (maxModulus f ‖γ t‖) := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 hi
    filter_upwards [hγ.2.eventually_ge_atTop (max 1 (N : ℝ))] with t ht
    have hr1 : 1 ≤ ‖γ t‖ := (le_max_left _ _).trans ht
    have hrn : ‖γ t‖ ≤ (⌈‖γ t‖⌉₊ : ℝ) := Nat.le_ceil _
    have hn1 : 1 ≤ ⌈‖γ t‖⌉₊ := by
      have : (1 : ℝ) ≤ (⌈‖γ t‖⌉₊ : ℝ) := hr1.trans hrn
      exact_mod_cast this
    have hNn : N ≤ ⌈‖γ t‖⌉₊ := by
      have : (N : ℝ) ≤ (⌈‖γ t‖⌉₊ : ℝ) := ((le_max_right _ _).trans ht).trans hrn
      exact_mod_cast this
    have hMle : maxModulus f ‖γ t‖ ≤ maxModulus f (⌈‖γ t‖⌉₊ : ℝ) :=
      maxModulus_le_of_le hd (norm_nonneg _) hrn (by linarith)
    have hcode : maxModulus f (⌈‖γ t‖⌉₊ : ℝ) <
        (((fun n => H i n + 1) ⌈‖γ t‖⌉₊ : ℕ) : ℝ) := by
      have h1 := Nat.lt_floor_add_one (maxModulus f (⌈‖γ t‖⌉₊ : ℝ))
      have h2 : (growthCode f ⌈‖γ t‖⌉₊ : ℝ) ≤ (H i ⌈‖γ t‖⌉₊ : ℝ) := by
        exact_mod_cast hN _ hNn
      unfold growthCode at h2
      push_cast
      linarith
    have hstep : P (maxModulus f ‖γ t‖) ≤ (⌈‖γ t‖⌉₊ : ℝ) :=
      step_hull_le (h := fun n => H i n + 1) hn1 (hMle.trans_lt hcode)
    have hceil : (⌈‖γ t‖⌉₊ : ℝ) < ‖γ t‖ + 1 := Nat.ceil_lt_add_one (norm_nonneg _)
    have hP1 : 1 ≤ P (maxModulus f ‖γ t‖) := stepComparison_one_le _ _
    have hPpos : 0 < P (maxModulus f ‖γ t‖) := zero_lt_one.trans_le hP1
    have hP2 : P (maxModulus f ‖γ t‖) ≤ 2 * ‖γ t‖ ^ 2 := by nlinarith
    have hr0 : 0 < ‖γ t‖ := zero_lt_one.trans_le hr1
    rw [norm_div, norm_pow]
    calc (1 / 2 : ℝ) * (‖f (γ t)‖ / ‖γ t‖ ^ 2) = ‖f (γ t)‖ / (2 * ‖γ t‖ ^ 2) := by
          field_simp
      _ ≤ ‖f (γ t)‖ / P (maxModulus f ‖γ t‖) :=
          div_le_div_of_nonneg_left (norm_nonneg _) hPpos hP2
  exact tendsto_atTop_mono' atTop hlow ((hpoly 2).const_mul_atTop (by norm_num))

/-- Lower bound: on a class with finite order along asymptotic paths, a
menu yields a growth cover of the same size. -/
theorem cover_of_menu (𝒞 : Set (ℂ → ℂ))
    (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f ∧ HasFiniteOrderOnAsymptoticPaths f)
    {ι : Type} (F : ι → ℝ → ℝ) (hF : MenuFor 𝒞 F) :
    GrowthCover 𝒞 (fun i n => threshold (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ)))) := by
  intro f hf
  obtain ⟨⟨hd, ht⟩, hfin⟩ := h𝒞 f hf
  obtain ⟨i, γ, hγ, hratio⟩ := hF.2 f hf
  have hM : Tendsto (maxModulus f) atTop atTop := by
    obtain ⟨γ', -, hpoly, -⟩ := Erdos514.adaptive_comparison f hd ht
    exact PathLength.maxModulus_tendsto_of_escape hd (by simpa using hpoly 0)
  refine ⟨i, ?_⟩
  have hden : Tendsto (fun t => F i (maxModulus f ‖γ t‖)) atTop atTop :=
    (hF.1 i).comp (hM.comp hγ.2)
  have hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    refine (hratio.atTop_mul_atTop₀ hden).congr' ?_
    filter_upwards [hden.eventually_gt_atTop 0] with t ht'
    exact div_mul_cancel₀ _ ht'.ne'
  obtain ⟨C, hC⟩ := hfin γ hγ hescape
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hC.and (hratio.eventually_ge_atTop 2))
  obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (max C ‖γ T‖))
  filter_upwards [eventually_ge_atTop N] with n hnN
  by_contra hnot
  have hlt := lt_of_not_ge hnot
  have hpos' : 0 < growthCode f n := (Nat.zero_le _).trans_lt hlt
  have hM1 : 1 ≤ maxModulus f n := Nat.floor_pos.mp hpos'
  have hcodeM : (growthCode f n : ℝ) ≤ maxModulus f n := Nat.floor_le (by linarith)
  have hncast : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
  have hnall := hN.trans hncast
  have hn1 : (1 : ℝ) ≤ n := (le_max_left _ _).trans hnall
  have hnC : C ≤ (n : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hnall)
  have hnT : ‖γ T‖ ≤ (n : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hnall)
  have hgth : (threshold (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ))) : ℝ) ≤
      (growthCode f n : ℝ) := by exact_mod_cast hlt.le
  have hFbig := threshold_spec (F i) (hF.1 i) (Real.exp ((n : ℝ) ^ (n : ℝ)))
    (maxModulus f (n : ℝ)) (hgth.trans hcodeM)
  obtain ⟨t, htT, htr⟩ := intermediate_value_Ici hγ.1.norm.continuousOn hγ.2 hnT
  obtain ⟨hnum, htwo⟩ := hT t htT
  simp only at htr
  rw [htr] at hnum htwo
  have hpos : 0 < F i (maxModulus f (n : ℝ)) :=
    (Real.exp_pos _).trans_le hFbig
  have hnum' : ‖f (γ t)‖ ≤ F i (maxModulus f (n : ℝ)) :=
    hnum.trans ((Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hn1 hnC)).trans hFbig)
  have htwo' := (le_div_iff₀ hpos).mp htwo
  linarith

theorem coverSizes_subset_menuSizes (𝒞 : Set (ℂ → ℂ))
    (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f) : coverSizes 𝒞 ⊆ menuSizes 𝒞 := by
  rintro c ⟨H, hH⟩
  exact ⟨_, menu_of_cover 𝒞 h𝒞 H hH⟩

/-- Every class has a growth cover, indexed by all integer sequences. -/
theorem coverSizes_nonempty (𝒞 : Set (ℂ → ℂ)) : (coverSizes 𝒞).Nonempty := by
  refine ⟨#(ℕ → ℕ), fun i => Cardinal.outMkEquiv i, ?_⟩
  intro f _
  refine ⟨Cardinal.outMkEquiv.symm (growthCode f), Eventually.of_forall fun n => ?_⟩
  simp

/-- For every class of transcendental entire functions, the menu threshold
is at most the dominating number of the growth codes. -/
theorem relUniversal_le_relDominating (𝒞 : Set (ℂ → ℂ))
    (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f) : relUniversal 𝒞 ≤ relDominating 𝒞 :=
  csInf_le_csInf' (coverSizes_nonempty 𝒞) (coverSizes_subset_menuSizes 𝒞 h𝒞)

theorem menuSizes_eq_coverSizes (𝒞 : Set (ℂ → ℂ))
    (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f ∧ HasFiniteOrderOnAsymptoticPaths f) :
    menuSizes 𝒞 = coverSizes 𝒞 :=
  Set.Subset.antisymm (fun _ ⟨F, hF⟩ => ⟨_, cover_of_menu 𝒞 h𝒞 F hF⟩)
    (coverSizes_subset_menuSizes 𝒞 fun f hf => (h𝒞 f hf).1)

/-- Exact relative threshold: on a class with finite order along
asymptotic paths, the least working menu has exactly the dominating
number of the class's growth codes. -/
theorem relUniversal_eq_relDominating (𝒞 : Set (ℂ → ℂ))
    (h𝒞 : ∀ f ∈ 𝒞, IsTranscendentalEntire f ∧ HasFiniteOrderOnAsymptoticPaths f) :
    relUniversal 𝒞 = relDominating 𝒞 := by
  unfold relUniversal relDominating
  rw [menuSizes_eq_coverSizes 𝒞 h𝒞]

/-- Finite order in maximum-modulus form. -/
def IsOfFiniteOrder (f : ℂ → ℂ) : Prop :=
  ∃ C : ℝ, ∀ᶠ r in atTop, maxModulus f r ≤ Real.exp (r ^ C)

/-- Transcendental entire functions of finite order. -/
def finiteOrderClass : Set (ℂ → ℂ) :=
  {f | IsTranscendentalEntire f ∧ IsOfFiniteOrder f}

/-- The single sequence `⌊exp (exp n)⌋₊` bounds every finite-order growth code. -/
theorem finiteOrder_cover :
    GrowthCover finiteOrderClass (fun (_ : Unit) (n : ℕ) => ⌊Real.exp (Real.exp n)⌋₊) := by
  rintro f ⟨-, C, hC⟩
  refine ⟨(), ?_⟩
  have hexp : ∀ᶠ x : ℝ in atTop, x ^ C ≤ Real.exp x := by
    filter_upwards [(tendsto_exp_div_rpow_atTop C).eventually_ge_atTop 1,
      eventually_gt_atTop 0] with x hx hx0
    have hxC : 0 < x ^ C := Real.rpow_pos_of_pos hx0 C
    simpa using (le_div_iff₀ hxC).mp hx
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hC,
    tendsto_natCast_atTop_atTop.eventually hexp] with n hn hn'
  exact Nat.floor_le_floor (hn.trans (Real.exp_le_exp.mpr hn'))

/-- Finite order everywhere implies finite order along asymptotic paths. -/
theorem finiteOrder_hayman {f : ℂ → ℂ} (hf : f ∈ finiteOrderClass) :
    HasFiniteOrderOnAsymptoticPaths f := by
  obtain ⟨⟨hd, -⟩, C, hC⟩ := hf
  intro γ hγ _
  refine ⟨C, ?_⟩
  filter_upwards [hγ.2.eventually hC, hγ.2.eventually_gt_atTop 0] with t ht ht0
  exact (PathLength.norm_le_maxModulus_disk hd ht0 le_rfl).trans ht

/-- One fixed divergent comparison succeeds for every transcendental entire
function of finite order: the comparison threshold, which is `𝔡` for all
entire functions, collapses to one on the finite-order class. -/
theorem single_comparison_finite_order :
    ∃ Φ : ℝ → ℝ, Monotone Φ ∧ Tendsto Φ atTop atTop ∧
      ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f → IsOfFiniteOrder f →
        ∃ γ : ℝ → ℂ, IsPathToInfinity γ ∧
          Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop := by
  have hmenu := menu_of_cover finiteOrderClass (fun f hf => hf.1) _ finiteOrder_cover
  refine ⟨_, stepComparison_mono _, hmenu.1 (), fun f hd ht hfo => ?_⟩
  obtain ⟨_, γ, hγ, hq⟩ := hmenu.2 f ⟨⟨hd, ht⟩, hfo⟩
  exact ⟨γ, hγ, hq⟩

theorem relDominating_finiteOrder_le_one : relDominating finiteOrderClass ≤ 1 := by
  have : Nonempty (1 : Cardinal.{0}).out :=
    Cardinal.mk_ne_zero_iff.mp (by rw [Cardinal.mk_out]; exact one_ne_zero)
  apply csInf_le' (s := coverSizes finiteOrderClass)
  refine ⟨fun _ n => ⌊Real.exp (Real.exp n)⌋₊, fun f hf => ?_⟩
  obtain ⟨_, h⟩ := finiteOrder_cover f hf
  exact ⟨Classical.arbitrary _, h⟩

/-- On the finite-order class the exact relative threshold is at most one. -/
theorem relUniversal_finiteOrder_le_one : relUniversal finiteOrderClass ≤ 1 := by
  rw [relUniversal_eq_relDominating finiteOrderClass
    (fun f hf => ⟨hf.1, finiteOrder_hayman hf⟩)]
  exact relDominating_finiteOrder_le_one

end Erdos514.RelativeThreshold
