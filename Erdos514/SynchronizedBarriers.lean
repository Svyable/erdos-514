module

public import Erdos514.GrowthJumps
public import Erdos514.SynchronizedRadialDecay
public import Erdos514.ArcTimeRadius
public import Erdos514.TukeyThreshold
public import Erdos514.GrowthThreshold

/-!
# Synchronized geometric growth barriers

Cardinal thresholds for spatial comparison barriers. A barrier is a compact
separator of the origin: the connected component of `0` in its complement is
bounded. For a comparison menu smaller than the dominating number, one
transcendental entire function admits remote barriers on which every member
of each finite submenu is uniformly small. Below the bounding number the
same witness admits one sequence of barriers, independent of the comparison,
on which every quotient tends to zero. Both thresholds are sharp.

The spike catalog is the verified dyadic-sector construction. The jump
selection is the adaptive lemma in `GrowthJumps`, with an eventual form
below the bounding number. No Jordan-curve theorem is used: enclosure is
the bounded complementary component, and the explicit separators are shown
to enclose the origin by a radial crossing argument.
-/

@[expose] public section

open Filter Set Polynomial Bornology
open scoped Topology Cardinal BigOperators
attribute [local instance] Polynomial.algebraPi

namespace Erdos514.SynchronizedBarriers

open DominatingThreshold GrowthThreshold SimultaneousTukey
open SectorSpikes LocalizedEnvelope ArcRotation ArcTime GrowthJumps

/-! ## Barriers -/

/-- Compact separator of the origin. The bounded complementary component
is the enclosure condition; piecewise smoothness is not required for the
quotient bounds. -/
def EnclosingBarrier (Γ : Set ℂ) : Prop :=
  IsCompact Γ ∧ (0 : ℂ) ∉ Γ ∧ IsBounded (connectedComponentIn Γᶜ 0)

noncomputable def innerRadius (Γ : Set ℂ) : ℝ :=
  sInf ((fun z : ℂ => ‖z‖) '' Γ)

theorem innerRadius_le_norm {Γ : Set ℂ} (_hΓ : IsCompact Γ) (_hne : Γ.Nonempty)
    {z : ℂ} (hz : z ∈ Γ) : innerRadius Γ ≤ ‖z‖ := by
  have hb : BddBelow ((fun z : ℂ => ‖z‖) '' Γ) :=
    ⟨0, fun _ ⟨w, _, hw⟩ => hw ▸ norm_nonneg w⟩
  exact csInf_le hb ⟨z, hz, rfl⟩

theorem exists_norm_eq_innerRadius {Γ : Set ℂ} (hΓ : IsCompact Γ) (hne : Γ.Nonempty) :
    ∃ z ∈ Γ, ‖z‖ = innerRadius Γ := by
  obtain ⟨z, hz, hmin⟩ := hΓ.exists_isMinOn hne continuous_norm.continuousOn
  refine ⟨z, hz, le_antisymm ?_ (innerRadius_le_norm hΓ hne hz)⟩
  refine le_csInf (hne.image _) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hmin hw

theorem innerRadius_pos {Γ : Set ℂ} (hΓ : EnclosingBarrier Γ) : 0 < innerRadius Γ := by
  have hne : Γ.Nonempty := by
    by_contra h
    have hempty : Γ = ∅ := not_nonempty_iff_eq_empty.mp h
    have : connectedComponentIn Γᶜ 0 = univ := by
      simp [hempty, connectedComponentIn_univ]
    exact (NormedSpace.unbounded_univ ℝ ℂ) (this ▸ hΓ.2.2)
  obtain ⟨z, hz, hnorm⟩ := exists_norm_eq_innerRadius hΓ.1 hne
  have hz0 : z ≠ 0 := fun h => hΓ.2.1 (h ▸ hz)
  simpa [hnorm] using norm_pos_iff.mpr hz0

theorem disk_subset_compl {Γ : Set ℂ} (hΓ : EnclosingBarrier Γ) {z : ℂ}
    (hz : ‖z‖ < innerRadius Γ) : z ∈ Γᶜ := by
  intro hzΓ
  have hne : Γ.Nonempty := ⟨z, hzΓ⟩
  exact (not_le_of_gt hz) (innerRadius_le_norm hΓ.1 hne hzΓ)

theorem mem_component_of_norm_lt {Γ : Set ℂ} (hΓ : EnclosingBarrier Γ) {z : ℂ}
    (hz : ‖z‖ < innerRadius Γ) :
    z ∈ connectedComponentIn Γᶜ 0 := by
  have h0 : (0 : ℂ) ∈ Γᶜ := hΓ.2.1
  have hball : Metric.ball (0 : ℂ) (innerRadius Γ) ⊆ Γᶜ := fun w hw =>
    disk_subset_compl hΓ (by simpa [Metric.mem_ball, dist_zero_right] using hw)
  have hzball : z ∈ Metric.ball (0 : ℂ) (innerRadius Γ) := by
    simpa [Metric.mem_ball, dist_zero_right] using hz
  have h0ball : (0 : ℂ) ∈ Metric.ball (0 : ℂ) (innerRadius Γ) :=
    Metric.mem_ball_self (innerRadius_pos hΓ)
  have hpre : IsPreconnected (Metric.ball (0 : ℂ) (innerRadius Γ)) :=
    (convex_ball (0 : ℂ) (innerRadius Γ)).isPreconnected
  have hsub := hpre.subset_connectedComponentIn h0ball hball
  have : connectedComponentIn Γᶜ 0 = connectedComponentIn Γᶜ z :=
    connectedComponentIn_eq (hsub hzball)
  exact this ▸ hsub hzball

/-- An escaping path that starts inside a remote barrier meets the barrier. -/
theorem escape_hits_barrier {Γ : Set ℂ} (hΓ : EnclosingBarrier Γ)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) (hin : ‖γ 0‖ < innerRadius Γ) :
    ∃ t : ℝ, 0 ≤ t ∧ γ t ∈ Γ := by
  by_contra hmiss
  push Not at hmiss
  have hsub : γ '' Ici (0 : ℝ) ⊆ Γᶜ := by
    rintro _ ⟨t, ht, rfl⟩
    exact hmiss t ht
  have hpre : IsPreconnected (γ '' Ici (0 : ℝ)) :=
    isPreconnected_Ici.image γ hγ.1.continuousOn
  have h0 : γ 0 ∈ γ '' Ici (0 : ℝ) := ⟨0, le_rfl, rfl⟩
  have hcomp := hpre.subset_connectedComponentIn h0 hsub
  have hγ0 : γ 0 ∈ connectedComponentIn Γᶜ 0 := mem_component_of_norm_lt hΓ hin
  have heq : connectedComponentIn Γᶜ (γ 0) = connectedComponentIn Γᶜ 0 :=
    (connectedComponentIn_eq hγ0).symm
  have hb : IsBounded (γ '' Ici (0 : ℝ)) :=
    hΓ.2.2.subset (heq ▸ hcomp)
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℂ)).1 hb
  obtain ⟨T, hT⟩ := eventually_atTop.1 (hγ.2.eventually_gt_atTop R)
  have ht : (0 : ℝ) ≤ max T 0 := le_max_right _ _
  have hmem : γ (max T 0) ∈ γ '' Ici (0 : ℝ) := ⟨max T 0, ht, rfl⟩
  have hle : ‖γ (max T 0)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  exact (not_le_of_gt (hT _ (le_max_left _ _))) hle

/-! ## Spike catalog and budgets -/

noncomputable def catalogSpike (n ℓ : ℕ) :
    LocalSpike (region n) n
      ((ℓ : ℝ) + Real.exp ((n : ℝ) + 2) + error) :=
  Classical.choice (local_spike n _)

noncomputable def catalogFamily (g : ℕ → ℕ) : SpikeFamily g where
  U := region
  open_U := region_open
  disjoint_U := region_disjoint
  spike n := catalogSpike n (g (n + 2))

noncomputable def spikeBound (j ℓ : ℕ) (R : ℝ) : ℝ :=
  sSup ((fun z : ℂ => ‖(catalogSpike j ℓ).term z‖) '' Metric.closedBall 0 R)

theorem spikeBound_bdd (j ℓ : ℕ) (R : ℝ) :
    BddAbove ((fun z : ℂ => ‖(catalogSpike j ℓ).term z‖) '' Metric.closedBall 0 R) :=
  ((isCompact_closedBall (0 : ℂ) R).image
    (catalogSpike j ℓ).entire.continuous.norm).bddAbove

theorem norm_catalog_le_spikeBound {j ℓ : ℕ} {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖(catalogSpike j ℓ).term z‖ ≤ spikeBound j ℓ R :=
  le_csSup (spikeBound_bdd j ℓ R)
    ⟨z, by simpa [Metric.mem_closedBall, dist_zero_right] using hz, rfl⟩

theorem spikeBound_nonneg (j ℓ : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ spikeBound j ℓ R :=
  (norm_nonneg _).trans (norm_catalog_le_spikeBound (j := j) (ℓ := ℓ) (z := 0) (by simpa using hR))

noncomputable def heightMax (j k : ℕ) (R : ℝ) : ℝ :=
  (Finset.range (k + 1)).sup' (by simp) fun ℓ => spikeBound j ℓ R

theorem spikeBound_le_heightMax {j ℓ k : ℕ} (hℓ : ℓ ≤ k) (R : ℝ) :
    spikeBound j ℓ R ≤ heightMax j k R :=
  Finset.le_sup' (fun ℓ => spikeBound j ℓ R) (Finset.mem_range.2 (Nat.lt_succ_of_le hℓ))

theorem heightMax_nonneg (j k : ℕ) {R : ℝ} (hR : 0 ≤ R) : 0 ≤ heightMax j k R :=
  (spikeBound_nonneg j 0 hR).trans (spikeBound_le_heightMax (Nat.zero_le k) R)

theorem heightMax_mono {j k k' : ℕ} (hk : k ≤ k') (R : ℝ) :
    heightMax j k R ≤ heightMax j k' R := by
  unfold heightMax
  exact Finset.sup'_mono (f := fun ℓ => spikeBound j ℓ R)
    (Finset.range_mono (Nat.succ_le_succ hk)) ⟨0, by simp⟩

noncomputable def pastBound (n k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, heightMax j k ((n : ℝ) + 3)

theorem pastBound_nonneg (n k : ℕ) : 0 ≤ pastBound n k :=
  Finset.sum_nonneg fun _ _ => heightMax_nonneg _ _ (by positivity)

theorem pastBound_mono {n k k' : ℕ} (hk : k ≤ k') : pastBound n k ≤ pastBound n k' :=
  Finset.sum_le_sum fun _ _ => heightMax_mono hk _

/-- Spatial budget controlling every catalog sum whose earlier heights are at most `k`. -/
noncomputable def budget (n k : ℕ) : ℝ :=
  pastBound n k + error + 1

theorem budget_pos (n k : ℕ) : 0 < budget n k := by
  unfold budget
  have : 0 ≤ error := tsum_nonneg weight_nonneg
  linarith [pastBound_nonneg n k]

theorem budget_mono {n k k' : ℕ} (hk : k ≤ k') : budget n k ≤ budget n k' := by
  unfold budget
  linarith [pastBound_mono (n := n) hk]

noncomputable def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem rate_pos (n : ℕ) : 0 < rate n := by unfold rate; positivity

theorem rate_le_one (n : ℕ) : rate n ≤ 1 := by
  unfold rate
  exact (div_le_one (by positivity)).2 (by linarith [show (0 : ℝ) ≤ n by positivity])

/-! ## Thresholds -/

noncomputable def level (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (A : ℝ) : ℕ :=
  threshold Φ hΦ A

theorem level_spec (Φ : ℝ → ℝ) (hΦ : Tendsto Φ atTop atTop) (A u : ℝ)
    (hu : (level Φ hΦ A : ℝ) ≤ u) : A ≤ Φ u :=
  threshold_spec Φ hΦ A u hu

noncomputable def submenuLevel {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (s : Finset ι) (n k : ℕ) : ℕ :=
  s.sup fun i => level (F i) (hF i) (budget n k / rate n)

theorem level_le_submenuLevel {ι : Type} {F : ι → ℝ → ℝ}
    {hF : ∀ i, Tendsto (F i) atTop atTop} {s : Finset ι} {i : ι} (hi : i ∈ s)
    (n k : ℕ) :
    level (F i) (hF i) (budget n k / rate n) ≤ submenuLevel F hF s n k :=
  Finset.le_sup (f := fun i => level (F i) (hF i) (budget n k / rate n)) hi

/-- A raw jump map need not be monotone, because `threshold` is only some
working level. The running sum is monotone, expansive, and dominates it. -/
noncomputable def jumpMap (raw : ℕ → ℕ) (k : ℕ) : ℕ :=
  k + 1 + ∑ i ∈ Finset.range (k + 1), raw i

theorem jumpMap_ge_raw (raw : ℕ → ℕ) (k : ℕ) : raw k ≤ jumpMap raw k := by
  unfold jumpMap
  have : raw k ≤ ∑ i ∈ Finset.range (k + 1), raw i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self k))
  omega

theorem jumpMap_expansive (raw : ℕ → ℕ) (k : ℕ) : k ≤ jumpMap raw k := by
  unfold jumpMap; omega

theorem jumpMap_mono (raw : ℕ → ℕ) : Monotone (jumpMap raw) := by
  intro a b hab
  unfold jumpMap
  have hsum : ∑ i ∈ Finset.range (a + 1), raw i ≤ ∑ i ∈ Finset.range (b + 1), raw i :=
    Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hab))
  omega

noncomputable def rawJump {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (s : Finset ι) (k : ℕ) : ℕ :=
  (Finset.range (k + 2)).sup fun n => submenuLevel F hF s n k

noncomputable def submenuJump {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (s : Finset ι) : ℕ → ℕ :=
  jumpMap (rawJump F hF s)

theorem submenuJump_mono {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (s : Finset ι) :
    Monotone (submenuJump F hF s) :=
  jumpMap_mono _

theorem submenuJump_expansive {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop) (s : Finset ι) (k : ℕ) :
    k ≤ submenuJump F hF s k :=
  jumpMap_expansive _ _

theorem submenuLevel_le_jump {ι : Type} {F : ι → ℝ → ℝ}
    {hF : ∀ i, Tendsto (F i) atTop atTop} {s : Finset ι} {n k : ℕ}
    (hn : n ≤ k + 1) :
    submenuLevel F hF s n k ≤ submenuJump F hF s k := by
  have hraw : submenuLevel F hF s n k ≤ rawJump F hF s k :=
    Finset.le_sup (f := fun n => submenuLevel F hF s n k)
      (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  exact hraw.trans (jumpMap_ge_raw _ _)

/-! ## Sector geometry -/

noncomputable def sectorLo (n : ℕ) : ℝ := center n - width n
noncomputable def sectorHi (n : ℕ) : ℝ := center n + width n

theorem width_pos (n : ℕ) : 0 < width n :=
  div_pos (center_pos n) (by norm_num)

theorem sectorLo_pos (n : ℕ) : 0 < sectorLo n := by
  unfold sectorLo width
  nlinarith [center_pos n]

theorem sectorHi_lt (n : ℕ) : sectorHi n < Real.pi / 2 := by
  unfold sectorHi width
  nlinarith [center_le_half n, Real.pi_gt_three, center_pos n]

theorem sectorLo_lt_hi (n : ℕ) : sectorLo n < sectorHi n := by
  unfold sectorLo sectorHi
  nlinarith [width_pos n]

theorem later_sector_below {n j : ℕ} (h : n < j) : sectorHi j < sectorLo n := by
  have hc := center_separated h
  unfold sectorHi sectorLo width
  nlinarith [center_pos n, center_pos j, hc]

theorem earlier_sector_above {n j : ℕ} (h : j < n) : sectorHi n < sectorLo j := by
  have hc := center_separated h
  unfold sectorHi sectorLo width
  nlinarith [center_pos n, center_pos j, hc]

theorem closed_sector_avoids {n j : ℕ} (hj : j ≠ n) {θ : ℝ}
    (hθ : sectorLo n ≤ θ ∧ θ ≤ sectorHi n) :
    ¬ (sectorLo j < θ ∧ θ < sectorHi j) := by
  intro hjθ
  rcases lt_or_gt_of_ne hj with h | h
  · exact (not_lt_of_ge (hθ.2.trans (earlier_sector_above h).le)) hjθ.1
  · exact (not_lt_of_ge ((later_sector_below h).le.trans hθ.1)) hjθ.2

noncomputable def polar (r θ : ℝ) : ℂ := (r : ℂ) * phase θ

theorem continuous_polar_angle (r : ℝ) : Continuous (polar r) := by
  unfold polar phase
  fun_prop

theorem continuous_polar_radius (θ : ℝ) : Continuous fun r : ℝ => polar r θ := by
  unfold polar
  fun_prop

theorem norm_polar {r θ : ℝ} (hr : 0 ≤ r) : ‖polar r θ‖ = r := by
  unfold polar
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr, norm_phase, mul_one]

theorem arg_polar {r θ : ℝ} (hr : 0 < r) (hθ : θ ∈ Ioc (-Real.pi) Real.pi) :
    (polar r θ).arg = θ := by
  unfold polar
  rw [Complex.arg_real_mul _ hr]
  exact arg_phase hθ

theorem polar_angle_mem_Ioc {n : ℕ} {θ : ℝ}
    (hθ : sectorLo n ≤ θ ∧ θ ≤ sectorHi n) :
    θ ∈ Ioc (-Real.pi) Real.pi := by
  constructor
  · linarith [sectorLo_pos n, Real.pi_pos, hθ.1]
  · linarith [sectorHi_lt n, hθ.2, Real.pi_gt_three]

theorem not_mem_region_of_closed_sector {n j : ℕ} {z : ℂ}
    (hz : z ≠ 0) (harg : sectorLo n ≤ z.arg ∧ z.arg ≤ sectorHi n)
    (hj : j ≠ n ∨ z.arg = sectorLo n ∨ z.arg = sectorHi n) :
    z ∉ region j := by
  intro hzj
  have hopen : sectorLo j < z.arg ∧ z.arg < sectorHi j := hzj.2
  rcases hj with hj | hlo | hhi
  · exact closed_sector_avoids hj harg hopen
  · have : sectorLo n < sectorHi j := hlo ▸ hopen.2
    by_cases hjn : j = n
    · subst hjn; linarith [hopen.1, hlo]
    · exact closed_sector_avoids hjn harg hopen
  · have : sectorLo j < sectorHi n := hhi ▸ hopen.1
    by_cases hjn : j = n
    · subst hjn; linarith [hopen.2, hhi]
    · exact closed_sector_avoids hjn harg hopen

/-! ## Explicit separators -/

noncomputable def radius (n : ℕ) : ℝ := (n : ℝ) + 2

theorem radius_pos (n : ℕ) : 0 < radius n := by unfold radius; positivity

theorem radius_lt_succ (n : ℕ) : radius n < radius (n + 1) := by
  unfold radius; push_cast; linarith

/-- The separator at indices `n < m`: inner circle outside the open sector,
outer arc across the closed sector, and the two radial sides. -/
def barrierCurve (n m : ℕ) : Set ℂ :=
  polar (radius n) '' Icc (sectorHi n) (sectorLo n + 2 * Real.pi) ∪
  polar (radius m) '' Icc (sectorLo n) (sectorHi n) ∪
  (fun r => polar r (sectorLo n)) '' Icc (radius n) (radius m) ∪
  (fun r => polar r (sectorHi n)) '' Icc (radius n) (radius m)

theorem isCompact_barrierCurve (n m : ℕ) : IsCompact (barrierCurve n m) := by
  unfold barrierCurve
  refine (((isCompact_Icc.image (continuous_polar_angle _)).union
    (isCompact_Icc.image (continuous_polar_angle _))).union
    (isCompact_Icc.image (continuous_polar_radius _))).union
    (isCompact_Icc.image (continuous_polar_radius _))

theorem norm_mem_barrierCurve {n m : ℕ} (hnm : n < m) {z : ℂ}
    (hz : z ∈ barrierCurve n m) :
    radius n ≤ ‖z‖ ∧ ‖z‖ ≤ radius m := by
  have hnm' : radius n ≤ radius m := by
    unfold radius
    exact_mod_cast (show n + 2 ≤ m + 2 by omega)
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨θ, _, rfl⟩ := hz
    simp [norm_polar (radius_pos n).le, hnm']
  · obtain ⟨θ, _, rfl⟩ := hz
    simp [norm_polar (radius_pos m).le, hnm']
  · obtain ⟨r, hr, rfl⟩ := hz
    have hr0 : 0 ≤ r := (radius_pos n).le.trans hr.1
    simp [norm_polar hr0, hr.1, hr.2]
  · obtain ⟨r, hr, rfl⟩ := hz
    have hr0 : 0 ≤ r := (radius_pos n).le.trans hr.1
    simp [norm_polar hr0, hr.1, hr.2]

theorem zero_not_mem_barrierCurve {n m : ℕ} (hnm : n < m) :
    (0 : ℂ) ∉ barrierCurve n m := by
  intro hz
  have := (norm_mem_barrierCurve hnm hz).1
  have hn : 0 < radius n := radius_pos n
  simp at this
  linarith

theorem inner_point_mem (n m : ℕ) :
    polar (radius n) Real.pi ∈ barrierCurve n m := by
  left; left; left
  refine ⟨Real.pi, ?_, rfl⟩
  constructor
  · linarith [sectorHi_lt n, Real.pi_gt_three]
  · linarith [sectorLo_pos n, Real.pi_pos]

theorem innerRadius_barrierCurve {n m : ℕ} (hnm : n < m) :
    innerRadius (barrierCurve n m) = radius n := by
  have hne : (barrierCurve n m).Nonempty := ⟨_, inner_point_mem n m⟩
  apply le_antisymm
  · have := innerRadius_le_norm (isCompact_barrierCurve n m) hne (inner_point_mem n m)
    simpa [norm_polar (radius_pos n).le] using this
  · have hb : BddBelow ((fun z : ℂ => ‖z‖) '' barrierCurve n m) :=
      ⟨0, fun _ ⟨w, _, hw⟩ => hw ▸ norm_nonneg w⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_mem_barrierCurve hnm hz).1

/-- Open region enclosed by the separator: the inner disk, together with the
open sector between the inner and outer radii. The inner sector arc is an
entrance, not part of the separator. -/
def bump (n m : ℕ) : Set ℂ :=
  Metric.ball (0 : ℂ) (radius n) ∪
    {z | ‖z‖ < radius m ∧ sectorLo n < z.arg ∧ z.arg < sectorHi n}

theorem sector_subset_slit {n : ℕ} {z : ℂ}
    (hz : sectorLo n < z.arg ∧ z.arg < sectorHi n) : z ∈ Complex.slitPlane := by
  have hz0 : z ≠ 0 := by
    intro h; subst h
    have : (0 : ℂ).arg = 0 := Complex.arg_zero
    linarith [sectorLo_pos n, hz.1, this]
  exact Complex.mem_slitPlane_iff_arg.mpr ⟨by linarith [hz.2, sectorHi_lt n, Real.pi_gt_three], hz0⟩

theorem isOpen_openSector (n : ℕ) :
    IsOpen {z : ℂ | sectorLo n < z.arg ∧ z.arg < sectorHi n} := by
  refine isOpen_iff_mem_nhds.mpr ?_
  intro z hz
  have harg := Complex.continuousAt_arg (sector_subset_slit hz)
  exact Filter.inter_mem (harg (Ioi_mem_nhds hz.1)) (harg (Iio_mem_nhds hz.2))

theorem isOpen_bump (n m : ℕ) : IsOpen (bump n m) :=
  Metric.isOpen_ball.union
    ((isOpen_lt continuous_norm continuous_const).inter (isOpen_openSector n))

theorem zero_mem_bump (n m : ℕ) : (0 : ℂ) ∈ bump n m :=
  Or.inl (Metric.mem_ball_self (radius_pos n))

theorem bump_subset_ball {n m : ℕ} (hnm : n < m) : bump n m ⊆ Metric.ball (0 : ℂ) (radius m) := by
  intro z hz
  have hnm' : radius n < radius m := by
    unfold radius; exact_mod_cast (show n + 2 < m + 2 by omega)
  rcases hz with hz | hz
  · exact Metric.ball_subset_ball hnm'.le hz
  · simpa [Metric.mem_ball, dist_zero_right] using hz.1

theorem polar_add_two_pi (r θ : ℝ) : polar r (θ + 2 * Real.pi) = polar r θ := by
  unfold polar phase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]
  have : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    simp [Complex.exp_mul_I, Real.cos_two_pi, Real.sin_two_pi]
  rw [this, mul_one]

/-- A circle point outside the open sector lies on the complementary closed arc. -/
theorem innerArc_of_norm {n : ℕ} {z : ℂ} (hz : ‖z‖ = radius n)
    (hsec : ¬ (sectorLo n < z.arg ∧ z.arg < sectorHi n)) :
    z ∈ polar (radius n) '' Icc (sectorHi n) (sectorLo n + 2 * Real.pi) := by
  have hz0 : z ≠ 0 := by
    intro h
    have : (0 : ℝ) = radius n := by simpa [h] using hz
    linarith [radius_pos n]
  let θ := if sectorHi n ≤ z.arg then z.arg else z.arg + 2 * Real.pi
  have hθ : θ ∈ Icc (sectorHi n) (sectorLo n + 2 * Real.pi) := by
    unfold θ
    split_ifs with hhi
    · constructor
      · exact hhi
      · linarith [Complex.arg_le_pi z, sectorLo_pos n, Real.pi_pos]
    · have hlo : z.arg ≤ sectorLo n := by
        by_contra hlt
        push Not at hlt
        exact hsec ⟨hlt, lt_of_not_ge hhi⟩
      constructor
      · linarith [Complex.neg_pi_lt_arg z, sectorHi_lt n, Real.pi_gt_three]
      · linarith
  refine ⟨θ, hθ, ?_⟩
  have hrepr : z = polar (radius n) z.arg := by
    unfold polar phase
    rw [← hz]
    exact (Complex.norm_mul_exp_arg_mul_I z).symm
  unfold θ
  split_ifs with hhi
  · exact hrepr.symm
  · rw [polar_add_two_pi, ← hrepr]


theorem re_pos_of_openSector {n : ℕ} {z : ℂ}
    (hz : sectorLo n < z.arg ∧ z.arg < sectorHi n) : 0 < z.re := by
  have hz0 : z ≠ 0 := by
    intro h; subst h
    have harg : (0 : ℂ).arg = 0 := Complex.arg_zero
    linarith [sectorLo_pos n, hz.1]
  have hcos : 0 < Real.cos z.arg :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [sectorLo_pos n, hz.1, Real.pi_pos],
      by linarith [hz.2, sectorHi_lt n]⟩
  have hre : z.re = ‖z‖ * Real.cos z.arg := by
    have := Complex.cos_arg hz0
    field_simp [norm_ne_zero_iff.mpr hz0] at this
    linarith
  rw [hre]
  exact mul_pos (norm_pos_iff.mpr hz0) hcos

theorem closure_openSector_arg {n : ℕ} {z : ℂ} (hz0 : z ≠ 0)
    (hz : z ∈ closure {w : ℂ | sectorLo n < w.arg ∧ w.arg < sectorHi n}) :
    sectorLo n ≤ z.arg ∧ z.arg ≤ sectorHi n := by
  have hslit : z ∈ Complex.slitPlane := by
    by_contra hns
    have hre : z.re ≤ 0 := by
      rw [Complex.mem_slitPlane_iff] at hns
      exact le_of_not_gt (fun h => hns (Or.inl h))
    have him : z.im = 0 := by
      rw [Complex.mem_slitPlane_iff] at hns
      by_contra him
      exact hns (Or.inr him)
    have hneg : z.re < 0 := lt_of_le_of_ne hre (fun h => hz0 (Complex.ext h him))
    have hrad : 0 < -z.re := neg_pos.mpr hneg
    have hsep : ∀ w ∈ Metric.ball z (-z.re),
        w ∉ {w : ℂ | sectorLo n < w.arg ∧ w.arg < sectorHi n} := by
      intro w hw hwsec
      have hwr : 0 < w.re := re_pos_of_openSector hwsec
      have hdist : dist w z < -z.re := hw
      have hle : -z.re ≤ dist w z := by
        have hre' : (w - z).re = w.re - z.re := by simp
        have habs : -z.re ≤ |(w - z).re| := by
          rw [hre', abs_of_nonneg (by linarith)]
          linarith
        exact habs.trans (by simpa [dist_eq_norm] using Complex.abs_re_le_norm (w - z))
      linarith
    obtain ⟨w, hwball, hwsec⟩ :=
      (mem_closure_iff.mp hz) (Metric.ball z (-z.re)) Metric.isOpen_ball
        (Metric.mem_ball_self hrad)
    exact hsep w hwball hwsec
  have hcont := Complex.continuousAt_arg hslit
  have hlow : sectorLo n ≤ z.arg := by
    by_contra hlt
    push Not at hlt
    have hnhds : {w : ℂ | w.arg < sectorLo n} ∈ 𝓝 z :=
      hcont (Iio_mem_nhds hlt)
    obtain ⟨w, hwlt, hwsec⟩ := (mem_closure_iff_nhds.mp hz) _ hnhds
    exact (not_lt_of_ge hwsec.1.le) hwlt
  have hhigh : z.arg ≤ sectorHi n := by
    by_contra hlt
    push Not at hlt
    have hnhds : {w : ℂ | sectorHi n < w.arg} ∈ 𝓝 z :=
      hcont (Ioi_mem_nhds hlt)
    obtain ⟨w, hwgt, hwsec⟩ := (mem_closure_iff_nhds.mp hz) _ hnhds
    exact (not_lt_of_ge hwsec.2.le) hwgt
  exact ⟨hlow, hhigh⟩

theorem frontier_bump_subset {n m : ℕ} (hnm : n < m) :
    frontier (bump n m) ⊆ barrierCurve n m := by
  intro z hz
  have hz' : z ∈ closure (bump n m) \ bump n m := by
    rwa [(isOpen_bump n m).frontier_eq] at hz
  have hcl : z ∈ closure (bump n m) := hz'.1
  have hnb : z ∉ bump n m := hz'.2
  have hnorm_le : ‖z‖ ≤ radius m := by
    have hsub : closure (bump n m) ⊆ Metric.closedBall (0 : ℂ) (radius m) :=
      closure_minimal ((bump_subset_ball hnm).trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall
    simpa [Metric.mem_closedBall, dist_zero_right] using hsub hcl
  have hnorm_ge : radius n ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    exact hnb (Or.inl (by simpa [Metric.mem_ball, dist_zero_right] using hlt))
  have hz0 : z ≠ 0 := by
    intro h
    have : ‖(0 : ℂ)‖ = 0 := by simp
    rw [h] at hnorm_ge
    linarith [radius_pos n]
  by_cases hsec : sectorLo n < z.arg ∧ z.arg < sectorHi n
  · have hnorm_eq : ‖z‖ = radius m := by
      apply le_antisymm hnorm_le
      by_contra hlt
      push Not at hlt
      exact hnb (Or.inr ⟨hlt, hsec⟩)
    refine Or.inl (Or.inl (Or.inr ?_))
    refine ⟨z.arg, ⟨hsec.1.le, hsec.2.le⟩, ?_⟩
    unfold polar phase
    rw [← hnorm_eq]
    exact Complex.norm_mul_exp_arg_mul_I z
  · by_cases hinner : ‖z‖ = radius n
    · exact Or.inl (Or.inl (Or.inl (innerArc_of_norm hinner hsec)))
    · have hgap : 0 < ‖z‖ - radius n :=
        sub_pos.mpr (lt_of_le_of_ne hnorm_ge (Ne.symm hinner))
      have hsecClose : z ∈ closure {w : ℂ | sectorLo n < w.arg ∧ w.arg < sectorHi n} := by
        refine mem_closure_iff.mpr ?_
        intro o ho hzo
        obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hzo)
        let δ := min ε ((‖z‖ - radius n) / 2)
        have hδ : 0 < δ := lt_min hε (half_pos hgap)
        obtain ⟨w, hw, hwd⟩ := Metric.mem_closure_iff.mp hcl δ hδ
        refine ⟨w, hball ?_, ?_⟩
        · exact Metric.mem_ball.mpr ((dist_comm z w).symm ▸ hwd.trans_le (min_le_left _ _))
        · rcases hw with hw | hw
          · have hwlt : ‖w‖ < radius n := by
              simpa [Metric.mem_ball, dist_zero_right] using hw
            have hdist : ‖z‖ - ‖w‖ ≤ dist z w := by
              have := abs_norm_sub_norm_le z w
              have hle : ‖z‖ - ‖w‖ ≤ |‖z‖ - ‖w‖| := le_abs_self _
              exact hle.trans (by simpa [dist_eq_norm] using this)
            have hsmall : dist z w < (‖z‖ - radius n) / 2 :=
              hwd.trans_le (min_le_right _ _)
            linarith
          · exact hw.2
      have harg := closure_openSector_arg hz0 hsecClose
      have hend : z.arg = sectorLo n ∨ z.arg = sectorHi n := by
        rw [not_and_or] at hsec
        rcases hsec with h | h
        · exact Or.inl (le_antisymm (le_of_not_gt h) harg.1)
        · exact Or.inr (le_antisymm harg.2 (le_of_not_gt h))
      rcases hend with hlo | hhi
      · refine Or.inl (Or.inr ?_)
        refine ⟨‖z‖, ⟨hnorm_ge, hnorm_le⟩, ?_⟩
        unfold polar phase
        rw [← hlo]
        exact Complex.norm_mul_exp_arg_mul_I z
      · refine Or.inr ?_
        refine ⟨‖z‖, ⟨hnorm_ge, hnorm_le⟩, ?_⟩
        unfold polar phase
        rw [← hhi]
        exact Complex.norm_mul_exp_arg_mul_I z

theorem path_hits_barrierCurve {n m : ℕ} (hnm : n < m)
    {γ : ℝ → ℂ} (hγ : Continuous γ) (h0 : γ 0 = 0)
    (hfar : radius m < ‖γ 1‖) :
    ∃ t ∈ Icc (0 : ℝ) 1, γ t ∈ barrierCurve n m := by
  let S : Set ℝ := {t | t ∈ Icc (0 : ℝ) 1 ∧ γ t ∉ bump n m}
  have hSclosed : IsClosed S :=
    isClosed_Icc.inter ((isOpen_bump n m).isClosed_compl.preimage hγ)
  have h1 : γ 1 ∉ bump n m := by
    intro h
    have hball := bump_subset_ball hnm h
    have : ‖γ 1‖ < radius m := by simpa [Metric.mem_ball, dist_zero_right] using hball
    linarith
  have hSne : S.Nonempty := ⟨1, ⟨⟨zero_le_one, le_rfl⟩, h1⟩⟩
  have hScompact : IsCompact S :=
    isCompact_Icc.of_isClosed_subset hSclosed fun _ ht => ht.1
  obtain ⟨t, ht, htmin⟩ := hScompact.exists_isMinOn hSne continuous_id.continuousOn
  have ht0 : 0 < t := by
    have htne : t ≠ 0 := by
      intro h
      subst h
      exact ht.2 (by simpa [h0] using zero_mem_bump n m)
    exact lt_of_le_of_ne ht.1.1 htne.symm
  have hfront : γ t ∈ frontier (bump n m) := by
    rw [(isOpen_bump n m).frontier_eq]
    refine ⟨?_, ht.2⟩
    refine mem_closure_iff.mpr ?_
    intro o ho hγt
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hγt)
    have hcont := hγ.continuousAt (x := t)
    obtain ⟨δ, hδ, hδball⟩ :=
      Metric.eventually_nhds_iff.1 (hcont (Metric.ball_mem_nhds (γ t) hε))
    let s := max 0 (t - δ / 2)
    have hslt : s < t := max_lt ht0 (by linarith)
    have hsI : s ∈ Icc (0 : ℝ) 1 :=
      ⟨le_max_left _ _, max_le zero_le_one (by linarith [ht.1.2, hδ])⟩
    have hsdist : dist s t < δ := by
      have hsle : s ≤ t := hslt.le
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.2 hsle)]
      have hdiff : t - s ≤ δ / 2 := by
        have hsge : t - δ / 2 ≤ s := le_max_right _ _
        linarith
      linarith
    have hsball : γ s ∈ Metric.ball (γ t) ε := hδball hsdist
    have hsbump : γ s ∈ bump n m := by
      by_contra hsnot
      have hsS : s ∈ S := ⟨hsI, hsnot⟩
      exact (not_le_of_gt hslt) (htmin hsS)
    exact ⟨γ s, hball hsball, hsbump⟩
  exact ⟨t, ht.1, frontier_bump_subset hnm hfront⟩

theorem enclosing_barrierCurve {n m : ℕ} (hnm : n < m) :
    EnclosingBarrier (barrierCurve n m) := by
  refine ⟨isCompact_barrierCurve n m, zero_not_mem_barrierCurve hnm, ?_⟩
  have hclosed : IsClosed (barrierCurve n m) := (isCompact_barrierCurve n m).isClosed
  have hopen : IsOpen (barrierCurve n m)ᶜ := hclosed.isOpen_compl
  have h0 : (0 : ℂ) ∈ (barrierCurve n m)ᶜ := zero_not_mem_barrierCurve hnm
  have hcompOpen : IsOpen (connectedComponentIn (barrierCurve n m)ᶜ 0) :=
    hopen.connectedComponentIn
  have hcompConn : IsConnected (connectedComponentIn (barrierCurve n m)ᶜ 0) :=
    isConnected_connectedComponentIn_iff.mpr h0
  have hpath : IsPathConnected (connectedComponentIn (barrierCurve n m)ᶜ 0) :=
    (IsOpen.isConnected_iff_isPathConnected hcompOpen).mp hcompConn
  refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := radius m)).subset ?_
  intro z hz
  by_contra hfar
  have hfar' : radius m < ‖z‖ := by
    have : ¬ ‖z‖ ≤ radius m := by
      simpa [Metric.mem_closedBall, dist_zero_right] using hfar
    exact lt_of_not_ge this
  have hjoin : JoinedIn (connectedComponentIn (barrierCurve n m)ᶜ 0) 0 z :=
    hpath.joinedIn 0 (mem_connectedComponentIn h0) z hz
  let γ := hjoin.somePath
  have hp : Continuous γ.extend := γ.extend.continuous
  have hp0 : γ.extend 0 = 0 := Path.extend_zero γ
  have hp1 : radius m < ‖γ.extend 1‖ := by
    simpa [Path.extend_one] using hfar'
  obtain ⟨t, ht, hhit⟩ := path_hits_barrierCurve hnm hp hp0 hp1
  have hmem : γ.extend t ∈ connectedComponentIn (barrierCurve n m)ᶜ 0 := by
    rw [Path.extend_extends' γ ⟨t, ht⟩]
    exact hjoin.somePath_mem ⟨t, ht⟩
  exact (connectedComponentIn_subset _ _ hmem) hhit

/-! ## Barrier points avoid the controlled sectors -/

theorem radius_le_radius {n m : ℕ} (h : n ≤ m) : radius n ≤ radius m := by
  unfold radius
  exact_mod_cast (show n + 2 ≤ m + 2 by omega)

theorem sectorHi_pos (n : ℕ) : 0 < sectorHi n := by
  unfold sectorHi
  linarith [center_pos n, width_pos n]

theorem arg_polar_add_two_pi {r θ : ℝ} (hr : 0 < r)
    (hθ : θ - 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi) :
    (polar r θ).arg = θ - 2 * Real.pi := by
  have hangle : θ - 2 * Real.pi + 2 * Real.pi = θ := by ring
  have hper : polar r θ = polar r (θ - 2 * Real.pi) := by
    conv_lhs => rw [← hangle]
    exact polar_add_two_pi r (θ - 2 * Real.pi)
  rw [hper]
  exact arg_polar hr hθ

theorem innerArc_avoids {n : ℕ} {θ : ℝ}
    (hθ : θ ∈ Icc (sectorHi n) (sectorLo n + 2 * Real.pi)) :
    polar (radius n) θ ∉ region n := by
  intro hz
  have hr : 0 < radius n := radius_pos n
  have hopen : sectorLo n < (polar (radius n) θ).arg ∧
      (polar (radius n) θ).arg < sectorHi n := hz.2
  by_cases hpi : θ ≤ Real.pi
  · have hmem : θ ∈ Ioc (-Real.pi) Real.pi := by
      constructor
      · linarith [hθ.1, sectorHi_pos n, Real.pi_pos]
      · exact hpi
    have harg := arg_polar hr hmem
    linarith [hopen.2, hθ.1, harg]
  · have hshift : θ - 2 * Real.pi ∈ Ioc (-Real.pi) Real.pi := by
      constructor
      · linarith [hpi, Real.pi_pos]
      · linarith [hθ.2, sectorLo_pos n, sectorHi_lt n, Real.pi_gt_three]
    have harg := arg_polar_add_two_pi hr hshift
    have hle : (polar (radius n) θ).arg ≤ sectorLo n := by
      rw [harg]
      linarith [hθ.2]
    linarith [hopen.1]

theorem outerArc_avoids {n m : ℕ} (hnm : n < m) {θ : ℝ}
    (hθ : θ ∈ Icc (sectorLo n) (sectorHi n)) :
    polar (radius m) θ ∉ region m := by
  intro hz
  have hr : 0 < radius m := radius_pos m
  have hmem : θ ∈ Ioc (-Real.pi) Real.pi := polar_angle_mem_Ioc hθ
  have harg : (polar (radius m) θ).arg = θ := arg_polar hr hmem
  have hopen : sectorLo m < θ ∧ θ < sectorHi m := by
    simpa [harg, sectorLo, sectorHi] using hz.2
  exact closed_sector_avoids (Nat.ne_of_gt hnm) hθ hopen

theorem radial_avoids {n : ℕ} {r θ : ℝ} (hr : 0 < r)
    (hθ : θ = sectorLo n ∨ θ = sectorHi n) (j : ℕ) :
    polar r θ ∉ region j := by
  have hθI : θ ∈ Ioc (-Real.pi) Real.pi := by
    rcases hθ with h | h <;> subst h
    · constructor <;> linarith [sectorLo_pos n, sectorHi_lt n, sectorLo_lt_hi n, Real.pi_pos]
    · constructor <;> linarith [sectorLo_pos n, sectorHi_lt n, sectorLo_lt_hi n, Real.pi_pos]
  have harg : (polar r θ).arg = θ := arg_polar hr hθI
  have hclosed : sectorLo n ≤ (polar r θ).arg ∧ (polar r θ).arg ≤ sectorHi n := by
    rw [harg]
    rcases hθ with h | h <;> subst h
    · exact ⟨le_rfl, (sectorLo_lt_hi n).le⟩
    · exact ⟨(sectorLo_lt_hi n).le, le_rfl⟩
  have hz0 : polar r θ ≠ 0 := by
    intro h
    have := norm_polar hr.le (θ := θ)
    simp [h] at this
    linarith
  refine not_mem_region_of_closed_sector hz0 hclosed ?_
  rcases hθ with h | h
  · exact Or.inr (Or.inl (harg.trans h))
  · exact Or.inr (Or.inr (harg.trans h))

theorem barrier_point_cases {n m : ℕ} {z : ℂ} (hz : z ∈ barrierCurve n m) :
    (∃ θ ∈ Icc (sectorHi n) (sectorLo n + 2 * Real.pi), z = polar (radius n) θ) ∨
    (∃ θ ∈ Icc (sectorLo n) (sectorHi n), z = polar (radius m) θ) ∨
    (∃ r ∈ Icc (radius n) (radius m), z = polar r (sectorLo n)) ∨
    (∃ r ∈ Icc (radius n) (radius m), z = polar r (sectorHi n)) := by
  rcases hz with ((hz | hz) | hz) | hz
  · obtain ⟨θ, hθ, rfl⟩ := hz; exact Or.inl ⟨θ, hθ, rfl⟩
  · obtain ⟨θ, hθ, rfl⟩ := hz; exact Or.inr (Or.inl ⟨θ, hθ, rfl⟩)
  · obtain ⟨r, hr, rfl⟩ := hz; exact Or.inr (Or.inr (Or.inl ⟨r, hr, rfl⟩))
  · obtain ⟨r, hr, rfl⟩ := hz; exact Or.inr (Or.inr (Or.inr ⟨r, hr, rfl⟩))

/-! ## Spatial bounds for one catalog sum -/

theorem norm_catalog_sum_le_budget {g : ℕ → ℕ} (hg : StrictMono g) {n : ℕ} {z : ℂ}
    (hz : ‖z‖ ≤ radius n) (hout : z ∉ region n) :
    ‖(catalogFamily g).sum z‖ ≤ budget n (g (n + 1)) := by
  let S := catalogFamily g
  let b : ℕ → ℝ := fun j =>
    if j < n then heightMax j (g (n + 1)) ((n : ℝ) + 3) else weight j
  have hb : Summable b := by
    refine (summable_nat_add_iff n).1 ?_
    refine summable_weight.comp_injective (add_left_injective n) |>.congr ?_
    intro j
    have : ¬ j + n < n := by omega
    simp [b, this]
  have hterm : ∀ j, ‖S.term j z‖ ≤ b j := by
    intro j
    by_cases hj : j < n
    · have hheight : g (j + 2) ≤ g (n + 1) := hg.monotone (by omega)
      have hR : ‖z‖ ≤ (n : ℝ) + 3 := hz.trans (by unfold radius; linarith)
      have := (norm_catalog_le_spikeBound (j := j) (ℓ := g (j + 2)) hR).trans
        (spikeBound_le_heightMax hheight _)
      simpa [b, hj, S, catalogFamily, SpikeFamily.term] using this
    · have hjn : n ≤ j := le_of_not_gt hj
      simp only [b, hj, ↓reduceIte]
      by_cases heq : j = n
      · subst heq
        simpa [S, catalogFamily, SpikeFamily.term] using
          (catalogSpike j (g (j + 2))).small_off z hout
      · have hjgt : n < j := lt_of_le_of_ne hjn (Ne.symm heq)
        have hdisk : ‖z‖ ≤ (j : ℝ) + 1 := by
          have : radius n ≤ (j : ℝ) + 1 := by
            unfold radius
            exact_mod_cast (show n + 2 ≤ j + 1 by omega)
          exact hz.trans this
        simpa [S, catalogFamily, SpikeFamily.term] using
          (catalogSpike j (g (j + 2))).small_disk z hdisk
  have hnorm : ‖S.sum z‖ ≤ ∑' j, b j := by
    have hs : Summable fun j => ‖S.term j z‖ :=
      (S.summable_majorant ‖z‖).of_norm_bounded fun j => by
        simpa using S.norm_term_le_majorant (le_refl ‖z‖) j
    exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hterm hb)
  have hsplit : ∑' j, b j =
      (∑ j ∈ Finset.range n, heightMax j (g (n + 1)) ((n : ℝ) + 3)) +
        ∑' j, weight (j + n) := by
    have hfin : ∑ j ∈ Finset.range n, b j =
        ∑ j ∈ Finset.range n, heightMax j (g (n + 1)) ((n : ℝ) + 3) := by
      refine Finset.sum_congr rfl ?_
      intro j hj
      simp [b, Finset.mem_range.mp hj]
    have htail : ∑' j, b (j + n) = ∑' j, weight (j + n) := by
      refine tsum_congr ?_
      intro j
      have : ¬ j + n < n := by omega
      simp [b, this]
    rw [← hb.sum_add_tsum_nat_add n, hfin, htail]
  have htail_le : ∑' j, weight (j + n) ≤ error := by
    have := summable_weight.sum_add_tsum_nat_add n
    have hnonneg : 0 ≤ ∑ j ∈ Finset.range n, weight j :=
      Finset.sum_nonneg fun _ _ => weight_nonneg _
    unfold error
    linarith
  have : ∑' j, b j ≤ pastBound n (g (n + 1)) + error := by
    rw [hsplit]
    unfold pastBound
    linarith
  unfold budget
  linarith

theorem maxModulus_radius_ge {g : ℕ → ℕ} (n : ℕ) :
    (g (n + 2) : ℝ) ≤ maxModulus (catalogFamily g).sum (radius n) := by
  have hp : ‖(catalogFamily g).point n‖ ≤ radius n := by
    simp [SpikeFamily.point_norm, radius]
  have hpeak := (catalogFamily g).peak_lower n
  have hM := (catalogFamily g).le_maxModulus_of_norm_le (radius_pos n) hp
  have hexp : 0 < Real.exp ((n : ℝ) + 2) := Real.exp_pos _
  have hrad : radius n = (n : ℝ) + 2 := rfl
  rw [hrad] at hM ⊢
  linarith

theorem quotient_le_rate {ι : Type} {F : ι → ℝ → ℝ}
    {hF : ∀ i, Tendsto (F i) atTop atTop} {s : Finset ι} {i : ι} (hi : i ∈ s)
    {g : ℕ → ℕ} {n : ℕ} {z : ℂ}
    (hn : n ≤ g (n + 1))
    (hgood : submenuJump F hF s (g (n + 1)) < g (n + 2))
    (hzn : radius n ≤ ‖z‖)
    (hbound : ‖(catalogFamily g).sum z‖ ≤ budget n (g (n + 1))) :
    0 < F i (maxModulus (catalogFamily g).sum ‖z‖) ∧
      ‖(catalogFamily g).sum z‖ / F i (maxModulus (catalogFamily g).sum ‖z‖) ≤
        rate n := by
  let M := maxModulus (catalogFamily g).sum ‖z‖
  have hM : (g (n + 2) : ℝ) ≤ M :=
    (maxModulus_radius_ge (g := g) n).trans
      (maxModulus_mono_pos (catalogFamily g).differentiable_sum (radius_pos n) hzn)
  have hlevel : level (F i) (hF i) (budget n (g (n + 1)) / rate n) ≤
      submenuJump F hF s (g (n + 1)) :=
    (level_le_submenuLevel hi n (g (n + 1))).trans
      (submenuLevel_le_jump (Nat.le_succ_of_le hn))
  have hlevelM : (level (F i) (hF i) (budget n (g (n + 1)) / rate n) : ℝ) ≤ M := by
    have : level (F i) (hF i) (budget n (g (n + 1)) / rate n) < g (n + 2) :=
      hlevel.trans_lt hgood
    exact (Nat.cast_le.mpr this.le).trans hM
  have hΦ : budget n (g (n + 1)) / rate n ≤
      F i M :=
    level_spec _ _ _ _ hlevelM
  have hΦpos : 0 < F i M :=
    (div_pos (budget_pos _ _) (rate_pos n)).trans_le hΦ
  refine ⟨hΦpos, ?_⟩
  have hrate := rate_pos n
  have hbud := budget_pos n (g (n + 1))
  rw [div_le_iff₀ hΦpos]
  have : budget n (g (n + 1)) ≤ rate n * F i M := by
    have := (div_le_iff₀ hrate).mp hΦ
    linarith
  exact hbound.trans this

theorem rate_anti {n m : ℕ} (h : n ≤ m) : rate m ≤ rate n := by
  unfold rate
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : 0 < (m : ℝ) + 1 := by positivity
  exact div_le_div_of_nonneg_left (by positivity) hn (by exact_mod_cast (Nat.succ_le_succ h))

/-! ## Good indices control one barrier -/

def GoodIndex {ι : Type} (F : ι → ℝ → ℝ) (hF : ∀ i, Tendsto (F i) atTop atTop)
    (s : Finset ι) (g : ℕ → ℕ) (n : ℕ) : Prop :=
  submenuJump F hF s (g (n + 1)) < g (n + 2)

theorem barrier_quotient_le {ι : Type} {F : ι → ℝ → ℝ}
    {hF : ∀ i, Tendsto (F i) atTop atTop} {s : Finset ι}
    {g : ℕ → ℕ} (hg : StrictMono g) (hgrow : ∀ n, n + 2 ≤ g n)
    {n m : ℕ} (hnm : n < m) (hn : GoodIndex F hF s g n) (hm : GoodIndex F hF s g m)
    {i : ι} (hi : i ∈ s) {z : ℂ} (hz : z ∈ barrierCurve n m) :
    0 < F i (maxModulus (catalogFamily g).sum ‖z‖) ∧
      ‖(catalogFamily g).sum z‖ / F i (maxModulus (catalogFamily g).sum ‖z‖) ≤
        rate n := by
  have hnn : n ≤ g (n + 1) := by
    have := hgrow (n + 1)
    omega
  have hmm : m ≤ g (m + 1) := by
    have := hgrow (m + 1)
    omega
  have hnorm := norm_mem_barrierCurve hnm hz
  rcases barrier_point_cases hz with h | h | h | h
  · obtain ⟨θ, hθ, rfl⟩ := h
    have hzR : ‖polar (radius n) θ‖ = radius n := norm_polar (radius_pos n).le
    have hbound := norm_catalog_sum_le_budget hg (z := polar (radius n) θ)
      (by simp [hzR]) (innerArc_avoids hθ)
    exact quotient_le_rate hi hnn hn (by simp [hzR]) hbound
  · obtain ⟨θ, hθ, rfl⟩ := h
    have hzR : ‖polar (radius m) θ‖ = radius m := norm_polar (radius_pos m).le
    have hbound := norm_catalog_sum_le_budget hg (n := m) (z := polar (radius m) θ)
      (by simp [hzR]) (outerArc_avoids hnm hθ)
    have hq := quotient_le_rate hi hmm hm (n := m) (by simp [hzR]) hbound
    exact ⟨hq.1, hq.2.trans (rate_anti hnm.le)⟩
  · obtain ⟨r, hr, rfl⟩ := h
    have hrpos : 0 < r := (radius_pos n).trans_le hr.1
    have hzR : ‖polar r (sectorLo n)‖ = r := norm_polar hrpos.le
    have hout : ∀ j, polar r (sectorLo n) ∉ region j :=
      fun j => radial_avoids hrpos (Or.inl rfl) j
    have hsmall : ‖(catalogFamily g).sum (polar r (sectorLo n))‖ ≤ error :=
      (catalogFamily g).norm_sum_outside hout
    have hbound : ‖(catalogFamily g).sum (polar r (sectorLo n))‖ ≤
        budget n (g (n + 1)) := by
      have : error ≤ budget n (g (n + 1)) := by
        unfold budget
        linarith [pastBound_nonneg n (g (n + 1))]
      exact hsmall.trans this
    exact quotient_le_rate hi hnn hn (by simpa [hzR] using hr.1) hbound
  · obtain ⟨r, hr, rfl⟩ := h
    have hrpos : 0 < r := (radius_pos n).trans_le hr.1
    have hzR : ‖polar r (sectorHi n)‖ = r := norm_polar hrpos.le
    have hout : ∀ j, polar r (sectorHi n) ∉ region j :=
      fun j => radial_avoids hrpos (Or.inr rfl) j
    have hsmall : ‖(catalogFamily g).sum (polar r (sectorHi n))‖ ≤ error :=
      (catalogFamily g).norm_sum_outside hout
    have hbound : ‖(catalogFamily g).sum (polar r (sectorHi n))‖ ≤
        budget n (g (n + 1)) := by
      have : error ≤ budget n (g (n + 1)) := by
        unfold budget
        linarith [pastBound_nonneg n (g (n + 1))]
      exact hsmall.trans this
    exact quotient_le_rate hi hnn hn (by simpa [hzR] using hr.1) hbound

/-! ## Jump selection -/

theorem finset_mk_lt_b {ι : Type} (hsmall : Cardinal.mk ι < boundingNumber) :
    Cardinal.mk (Finset ι) < boundingNumber := by
  rcases finite_or_infinite ι with h | h
  · letI : Finite ι := h
    exact (Cardinal.mk_lt_aleph0_iff.mpr (inferInstance : Finite (Finset ι))).trans
      aleph0_lt_boundingNumber
  · letI : Infinite ι := h
    simpa only [Cardinal.mk_finset_of_infinite] using hsmall

theorem exists_bound_of_mk_lt_b {ι : Type} (H : ι → ℕ → ℕ)
    (hsmall : Cardinal.mk ι < boundingNumber) :
    ∃ G : ℕ → ℕ, ∀ i, ∀ᶠ n in atTop, H i n ≤ G n := by
  let κ := Cardinal.mk ι
  let e : κ.out ≃ ι := Cardinal.outMkEquiv
  let H' : κ.out → ℕ → ℕ := fun j => H (e j)
  have hnot : ¬ UnboundedFamily H' := by
    intro hu
    exact (not_le_of_gt hsmall) (boundingNumber_isLeast.2 ⟨H', hu⟩)
  simp only [UnboundedFamily, not_forall] at hnot
  obtain ⟨G, hG⟩ := hnot
  refine ⟨G, fun i => ?_⟩
  have hi : ¬ ∃ᶠ n in atTop, G n < H' (e.symm i) n := by
    intro hf
    exact hG ⟨e.symm i, hf⟩
  refine (not_frequently.mp hi).mono ?_
  intro n hn
  simpa [H'] using le_of_not_gt hn

noncomputable def climb (H e : ℕ → ℕ) : ℕ → ℕ
  | 0 => e 0
  | n + 1 => max (climb H e n + 1) (max (H (climb H e n) + 1) (e (n + 1)))

theorem climb_strict (H e : ℕ → ℕ) (n : ℕ) : climb H e n < climb H e (n + 1) := by
  simp only [climb]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

theorem climb_ge (H e : ℕ → ℕ) (n : ℕ) : e n ≤ climb H e n := by
  cases n with
  | zero => exact le_rfl
  | succ n =>
    simp only [climb]
    exact (le_max_right _ _).trans (le_max_right _ _)

theorem climb_jump (H e : ℕ → ℕ) (n : ℕ) : H (climb H e n) < climb H e (n + 1) := by
  simp only [climb]
  exact lt_of_lt_of_le (Nat.lt_succ_self _) ((le_max_left _ _).trans (le_max_right _ _))

theorem exists_frequent_envelope {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, n + 2 ≤ g n) ∧
      ∀ s : Finset ι, ∃ᶠ n in atTop, GoodIndex F hF s g n := by
  obtain ⟨g, hstep, hge, hfreq⟩ :=
    frequently_exceed_adaptive (fun s : Finset ι => submenuJump F hF s)
      (fun s => submenuJump_mono F hF s) (fun s k => submenuJump_expansive F hF s k)
      (SynchronizedRadialDecay.finset_mk_lt_d hsmall) (fun n => n + 2)
  refine ⟨g, strictMono_nat_of_lt_succ hstep, hge, fun s => ?_⟩
  have hs := hfreq s
  rw [frequently_atTop] at hs ⊢
  intro N
  obtain ⟨k, hk, hjump⟩ := hs (N + 1)
  refine ⟨k - 1, ?_, ?_⟩
  · omega
  · have hk1 : 1 ≤ k := by omega
    have hnk : k - 1 + 1 = k := Nat.sub_add_cancel hk1
    have hnk2 : k - 1 + 2 = k + 1 := by omega
    simpa [GoodIndex, hnk, hnk2] using hjump

theorem exists_eventual_envelope {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < boundingNumber) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ (∀ n, n + 2 ≤ g n) ∧
      ∀ s : Finset ι, ∀ᶠ k in atTop, submenuJump F hF s (g k) < g (k + 1) := by
  obtain ⟨G, hG⟩ := exists_bound_of_mk_lt_b (fun s : Finset ι => submenuJump F hF s)
    (finset_mk_lt_b hsmall)
  let e : ℕ → ℕ := fun n => n + 2
  let g := climb G e
  refine ⟨g, strictMono_nat_of_lt_succ (climb_strict G e), climb_ge G e, fun s => ?_⟩
  have hgt : Tendsto g atTop atTop :=
    (strictMono_nat_of_lt_succ (climb_strict G e)).tendsto_atTop
  filter_upwards [hgt.eventually (hG s)] with k hk
  exact hk.trans_lt (climb_jump G e k)

/-! ## Positive synchronization -/

def FiniteSync {ι : Type} (F : ι → ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∀ s : Finset ι, ∀ R ε : ℝ, 0 < ε →
    ∃ Γ : Set ℂ, EnclosingBarrier Γ ∧ R ≤ innerRadius Γ ∧
      ∀ i ∈ s, ∀ z ∈ Γ,
        0 < F i (maxModulus f ‖z‖) ∧
          ‖f z‖ / F i (maxModulus f ‖z‖) ≤ ε

def CommonSeq {ι : Type} (F : ι → ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ Γ : ℕ → Set ℂ,
    (∀ n, EnclosingBarrier (Γ n)) ∧
    Tendsto (fun n => innerRadius (Γ n)) atTop atTop ∧
    ∀ i, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ z ∈ Γ n,
      0 < F i (maxModulus f ‖z‖) ∧
        ‖f z‖ / F i (maxModulus f ‖z‖) ≤ ε

theorem catalog_witness (g : ℕ → ℕ) :
    Differentiable ℂ (catalogFamily g).sum ∧
      Transcendental ℂ[X] (catalogFamily g).sum ∧
      Tendsto (maxModulus (catalogFamily g).sum) atTop atTop :=
  ⟨(catalogFamily g).differentiable_sum, (catalogFamily g).transcendental_sum,
    (catalogFamily g).maxModulus_tendsto⟩

theorem exists_large_index {ε R : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, R ≤ radius N ∧ rate N ≤ ε := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max R (1 / ε))
  refine ⟨N, ?_, ?_⟩
  · unfold radius
    have : R ≤ (N : ℝ) := (le_max_left _ _).trans hN
    linarith
  · have hNε : 1 / ε ≤ (N : ℝ) := (le_max_right _ _).trans hN
    have hpos : 0 < (N : ℝ) + 1 := by positivity
    unfold rate
    rw [div_le_iff₀ hpos]
    have : 1 ≤ ε * ((N : ℝ) + 1) := by
      have : 1 / ε ≤ (N : ℝ) + 1 := hNε.trans (by linarith)
      have := (div_le_iff₀ hε).mp this
      linarith
    linarith

theorem finiteSync_of_lt_d {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < dominatingNumber) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧ FiniteSync F f := by
  obtain ⟨g, hg, hgrow, hfreq⟩ := exists_frequent_envelope F hF hsmall
  refine ⟨(catalogFamily g).sum, (catalog_witness g).1, (catalog_witness g).2.1, ?_⟩
  intro s R ε hε
  obtain ⟨N, hNR, hNε⟩ := exists_large_index (R := R) hε
  have hfreqN : ∃ᶠ n in atTop, GoodIndex F hF s g n := hfreq s
  obtain ⟨n, hngood, hnN⟩ := (hfreqN.and_eventually (eventually_ge_atTop N)).exists
  obtain ⟨m, hmgood, hmn⟩ := (hfreqN.and_eventually (eventually_gt_atTop n)).exists
  refine ⟨barrierCurve n m, enclosing_barrierCurve hmn, ?_, ?_⟩
  · rw [innerRadius_barrierCurve hmn]
    exact hNR.trans (radius_le_radius hnN)
  · intro i hi z hz
    have hq := barrier_quotient_le hg hgrow hmn hngood hmgood hi hz
    refine ⟨hq.1, hq.2.trans ?_⟩
    exact (rate_anti hnN).trans hNε

theorem rate_tendsto : Tendsto rate atTop (𝓝 0) := by
  unfold rate
  exact tendsto_const_nhds.div_atTop
    (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

theorem commonSeq_of_lt_b {ι : Type} (F : ι → ℝ → ℝ)
    (hF : ∀ i, Tendsto (F i) atTop atTop)
    (hsmall : Cardinal.mk ι < boundingNumber) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ Transcendental ℂ[X] f ∧ CommonSeq F f := by
  obtain ⟨g, hg, hgrow, hev⟩ := exists_eventual_envelope F hF hsmall
  refine ⟨(catalogFamily g).sum, (catalog_witness g).1, (catalog_witness g).2.1, ?_⟩
  let Γ : ℕ → Set ℂ := fun n => barrierCurve n (n + 1)
  refine ⟨Γ, fun n => enclosing_barrierCurve (Nat.lt_succ_self n), ?_, ?_⟩
  · have : (fun n => innerRadius (Γ n)) = radius := by
      funext n
      exact innerRadius_barrierCurve (Nat.lt_succ_self n)
    rw [this]
    unfold radius
    exact tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
  · intro i ε hε
    have hsing : ∀ᶠ n in atTop, GoodIndex F hF {i} g n := by
      have h := hev {i}
      rw [eventually_atTop] at h ⊢
      obtain ⟨K, hK⟩ := h
      refine ⟨K, fun n hn => ?_⟩
      exact hK (n + 1) (by omega)
    have hsing' : ∀ᶠ n in atTop, GoodIndex F hF {i} g (n + 1) :=
      (tendsto_add_atTop_nat 1).eventually hsing
    have hrate : ∀ᶠ n in atTop, rate n ≤ ε :=
      rate_tendsto.eventually (ge_mem_nhds hε)
    filter_upwards [hsing, hsing', hrate] with n hn hn1 hρε z hz
    have hq := barrier_quotient_le hg hgrow (Nat.lt_succ_self n) hn hn1
      (Finset.mem_singleton_self i) hz
    exact ⟨hq.1, hq.2.trans hρε⟩

/-! ## Sharpness -/

theorem exists_late_hit {Γ : Set ℂ} (hΓ : EnclosingBarrier Γ)
    {γ : ℝ → ℂ} (hγ : IsPathToInfinity γ) {T M : ℝ}
    (hM : ∀ t ∈ Icc (0 : ℝ) (max T 0), ‖γ t‖ ≤ M)
    (hR : M < innerRadius Γ) :
    ∃ t : ℝ, T ≤ t ∧ γ t ∈ Γ := by
  have hin : ‖γ 0‖ < innerRadius Γ :=
    (hM 0 ⟨le_rfl, le_max_right _ _⟩).trans_lt hR
  obtain ⟨t, ht, hhit⟩ := escape_hits_barrier hΓ hγ hin
  refine ⟨t, ?_, hhit⟩
  by_contra hlt
  push Not at hlt
  have hle : ‖γ t‖ ≤ M := hM t ⟨ht, hlt.le.trans (le_max_left _ _)⟩
  have hnorm := innerRadius_le_norm hΓ.1 ⟨_, hhit⟩ hhit
  linarith

theorem not_finiteSync_of_ratio {f : ℂ → ℂ} {Φ : ℝ → ℝ} {γ : ℝ → ℂ}
    (hγ : IsPathToInfinity γ)
    (hratio : Tendsto (fun t => ‖f (γ t)‖ / Φ (maxModulus f ‖γ t‖)) atTop atTop)
    (hsync : FiniteSync (fun _ : Unit => Φ) f) : False := by
  obtain ⟨T, hT⟩ := eventually_atTop.1
    ((hratio.eventually_gt_atTop 1).and (hγ.2.eventually_gt_atTop (‖γ 0‖)))
  obtain ⟨M, hM⟩ := (isCompact_Icc.image hγ.1).isBounded.exists_norm_le
  obtain ⟨Γ, hΓ, hR, hbound⟩ := hsync {()} (max (M + 1) (‖γ 0‖ + 1)) 1 zero_lt_one
  have hK : M < innerRadius Γ := by
    have : M + 1 ≤ innerRadius Γ := (le_max_left _ _).trans hR
    linarith
  obtain ⟨t, ht, hhit⟩ := exists_late_hit hΓ hγ (T := T)
    (fun s hs => hM _ ⟨s, hs, rfl⟩) hK
  have hlate : T ≤ t := ht
  have hq := (hbound () (Finset.mem_singleton_self _) (γ t) hhit).2
  have hgt := (hT t hlate).1
  linarith

theorem not_finiteSync_of_universal {ι : Type} {F : ι → ℝ → ℝ}
    (hF : UniversalMenu F) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) : ¬ FiniteSync F f := by
  intro hsync
  obtain ⟨i, γ, hγ, hratio⟩ := hF.2 f hf ht
  refine not_finiteSync_of_ratio hγ hratio ?_
  intro s R ε hε
  obtain ⟨Γ, hΓ, hRΓ, hb⟩ := hsync {i} R ε hε
  refine ⟨Γ, hΓ, hRΓ, ?_⟩
  intro _ _ z hz
  exact hb i (Finset.mem_singleton_self i) z hz

theorem not_commonSeq_of_unbounded {ι : Type} (H : ι → ℕ → ℕ)
    (hH : UnboundedFamily H) {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    (ht : Transcendental ℂ[X] f) :
    ¬ CommonSeq (fun i => stepComparison (hull (H i))) f := by
  intro hseq
  obtain ⟨γ, hγ, hpoly, _⟩ := adaptive_comparison f hf ht
  have hescape : Tendsto (fun t => ‖f (γ t)‖) atTop atTop := by
    simpa using hpoly 0
  obtain ⟨Γ, hΓ, hinner, hsmall⟩ := hseq
  have hhit (n : ℕ) : ∃ t : ℝ, 0 ≤ t ∧
      (‖γ 0‖ < innerRadius (Γ n) → γ t ∈ Γ n) := by
    by_cases hin : ‖γ 0‖ < innerRadius (Γ n)
    · obtain ⟨t, ht, hmem⟩ := escape_hits_barrier (hΓ n) hγ hin
      exact ⟨t, ht, fun _ => hmem⟩
    · exact ⟨0, le_rfl, fun h => (hin h).elim⟩
  choose t ht hmem using hhit
  have htn : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro T
    have hcompact : IsCompact (γ '' Icc (0 : ℝ) (max T 0)) :=
      isCompact_Icc.image hγ.1
    obtain ⟨M, hM⟩ := hcompact.isBounded.exists_norm_le
    filter_upwards [hinner.eventually_gt_atTop (max M ‖γ 0‖),
      eventually_ge_atTop 0] with n hn _
    have hin : ‖γ 0‖ < innerRadius (Γ n) :=
      (le_max_right _ _).trans_lt hn
    have hmemn : γ (t n) ∈ Γ n := hmem n hin
    have hnorm : innerRadius (Γ n) ≤ ‖γ (t n)‖ :=
      innerRadius_le_norm (hΓ n).1 ⟨_, hmemn⟩ hmemn
    by_contra hlt
    push Not at hlt
    have hle : ‖γ (t n)‖ ≤ M :=
      hM _ ⟨t n, ⟨ht n, hlt.le.trans (le_max_left _ _)⟩, rfl⟩
    have hMlt : M < innerRadius (Γ n) := (le_max_left _ _).trans_lt hn
    linarith
  have hval : Tendsto (fun n => ‖f (γ (t n))‖) atTop atTop :=
    hescape.comp htn
  have hpick (j : ℕ) : ∃ n : ℕ, j ≤ n ∧ (j : ℝ) ^ 2 ≤ ‖f (γ (t n))‖ ∧
      ‖γ 0‖ < innerRadius (Γ n) := by
    have h1 := hval.eventually_ge_atTop ((j : ℝ) ^ 2)
    have h2 := hinner.eventually_gt_atTop ‖γ 0‖
    obtain ⟨n, hn, hge, hin⟩ := ((eventually_ge_atTop j).and (h1.and h2)).exists
    exact ⟨n, hn, hge, hin⟩
  choose N hN hbig hinN using hpick
  choose G hG using fun j => exists_nat_ge (maxModulus f ‖γ (t (N j))‖)
  obtain ⟨i, hi⟩ := hH G
  have hfreq : ∃ᶠ j : ℕ in atTop, (j : ℝ) ≤
      ‖f (γ (t (N j)))‖ /
        stepComparison (hull (H i)) (maxModulus f ‖γ (t (N j))‖) := by
    refine (hi.and_eventually (eventually_ge_atTop 1)).mono ?_
    intro j hj
    have hj1 : 1 ≤ j := hj.2
    have hlt : (G j : ℝ) < (H i j : ℝ) := by exact_mod_cast hj.1
    have hM : maxModulus f ‖γ (t (N j))‖ < (H i j : ℝ) :=
      (hG j).trans_lt hlt
    have hstep := step_hull_le (h := H i) hj1 hM
    have hpos : 0 < stepComparison (hull (H i)) (maxModulus f ‖γ (t (N j))‖) :=
      zero_lt_one.trans_le (stepComparison_one_le (hull (H i)) _)
    have hnum : (j : ℝ) * stepComparison (hull (H i))
        (maxModulus f ‖γ (t (N j))‖) ≤ ‖f (γ (t (N j)))‖ := by
      have : (j : ℝ) * stepComparison (hull (H i))
          (maxModulus f ‖γ (t (N j))‖) ≤ (j : ℝ) * j :=
        mul_le_mul_of_nonneg_left hstep (by positivity)
      have hj2 : (j : ℝ) * j ≤ ‖f (γ (t (N j)))‖ := by
        simpa [pow_two] using hbig j
      exact this.trans hj2
    exact (le_div_iff₀ hpos).2 hnum
  have hcurve : ∀ᶠ n in atTop, ∀ z ∈ Γ n,
      ‖f z‖ / stepComparison (hull (H i)) (maxModulus f ‖z‖) ≤ 1 := by
    filter_upwards [hsmall i 1 zero_lt_one] with n hn z hz
    exact (hn z hz).2
  have hNtend : Tendsto N atTop atTop :=
    tendsto_atTop_mono hN tendsto_id
  obtain ⟨j, hjge, hj2, hNj⟩ :=
    (hfreq.and_eventually
      ((eventually_ge_atTop (2 : ℕ)).and (hNtend.eventually hcurve))).exists
  have hmemj : γ (t (N j)) ∈ Γ (N j) := hmem (N j) (hinN j)
  have hle := hNj _ hmemj
  have hj2' : (2 : ℝ) ≤ j := by exact_mod_cast hj2
  linarith

/-! ## Cardinal thresholds -/

def SeqObstructs (c : Cardinal.{0}) : Prop :=
  ∃ F : c.out → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f → ¬ CommonSeq F f

def FinObstructs (c : Cardinal.{0}) : Prop :=
  ∃ F : c.out → ℝ → ℝ, (∀ i, Tendsto (F i) atTop atTop) ∧
    ∀ f : ℂ → ℂ, Differentiable ℂ f → Transcendental ℂ[X] f → ¬ FiniteSync F f

noncomputable def seqBarrierNumber : Cardinal.{0} := sInf {c | SeqObstructs c}
noncomputable def finBarrierNumber : Cardinal.{0} := sInf {c | FinObstructs c}

theorem not_seqObstructs_of_lt {c : Cardinal.{0}} (hc : c < boundingNumber) :
    ¬ SeqObstructs c := by
  rintro ⟨F, hF, hobs⟩
  have hmk : Cardinal.mk c.out < boundingNumber := by
    simpa [Cardinal.mk_out] using hc
  obtain ⟨f, hf, ht, hseq⟩ := commonSeq_of_lt_b F hF hmk
  exact hobs f hf ht hseq

theorem not_finObstructs_of_lt {c : Cardinal.{0}} (hc : c < dominatingNumber) :
    ¬ FinObstructs c := by
  rintro ⟨F, hF, hobs⟩
  have hmk : Cardinal.mk c.out < dominatingNumber := by
    simpa [Cardinal.mk_out] using hc
  obtain ⟨f, hf, ht, hsync⟩ := finiteSync_of_lt_d F hF hmk
  exact hobs f hf ht hsync

theorem seqObstructs_boundingNumber : SeqObstructs boundingNumber := by
  obtain ⟨H, hH⟩ := boundingNumber_isLeast.1
  refine ⟨fun i => stepComparison (hull (H i)), fun i => stepComparison_tendsto _, ?_⟩
  intro f hf ht
  exact not_commonSeq_of_unbounded H hH hf ht

theorem finObstructs_dominatingNumber : FinObstructs dominatingNumber := by
  obtain ⟨H, hH⟩ := dominatingNumber_isLeast.1
  refine ⟨fun i => stepComparison (H i), (universal_of_dominating H hH).1, ?_⟩
  intro f hf ht
  exact not_finiteSync_of_universal (universal_of_dominating H hH) hf ht

theorem seqBarrierNumber_eq : seqBarrierNumber = boundingNumber := by
  apply le_antisymm
  · exact csInf_le' seqObstructs_boundingNumber
  · refine le_csInf ⟨boundingNumber, seqObstructs_boundingNumber⟩ ?_
    intro c hc
    exact le_of_not_gt fun hlt => not_seqObstructs_of_lt hlt hc

theorem finBarrierNumber_eq : finBarrierNumber = dominatingNumber := by
  apply le_antisymm
  · exact csInf_le' finObstructs_dominatingNumber
  · refine le_csInf ⟨dominatingNumber, finObstructs_dominatingNumber⟩ ?_
    intro c hc
    exact le_of_not_gt fun hlt => not_finObstructs_of_lt hlt hc

/-- Sharp thresholds for synchronized geometric growth barriers. -/
theorem synchronized_barrier_thresholds :
    seqBarrierNumber = boundingNumber ∧ finBarrierNumber = dominatingNumber :=
  ⟨seqBarrierNumber_eq, finBarrierNumber_eq⟩

end Erdos514.SynchronizedBarriers
