module

public import Erdos514.SynchronizedBarrierGeometry
public import Erdos514.SynchronizedBarrierClass

/-! # A continuous simple piecewise-smooth loop for the actual barrier -/

@[expose] public section

open Set Filter
open scoped Topology Cardinal

namespace Erdos514.SynchronizedBarriers

open DominatingThreshold GrowthThreshold

/-- Affine interpolation between two real endpoints. -/
def barrierLerp (a b t : ℝ) : ℝ := a + t * (b - a)

@[simp] private theorem lerp_zero (a b : ℝ) : barrierLerp a b 0 = a := by simp [barrierLerp]
@[simp] private theorem lerp_one (a b : ℝ) : barrierLerp a b 1 = b := by unfold barrierLerp; ring

private theorem lerp_mem {a b t : ℝ} (hab : a ≤ b) (ht : t ∈ Icc (0 : ℝ) 1) :
    barrierLerp a b t ∈ Icc a b := by
  unfold barrierLerp
  exact ⟨by linarith [mul_nonneg ht.1 (sub_nonneg.mpr hab)],
    by linarith [mul_le_mul_of_nonneg_right ht.2 (sub_nonneg.mpr hab)]⟩

private theorem lerp_inj {a b : ℝ} (hab : a < b) : Function.Injective (barrierLerp a b) := by
  intro t s h
  exact mul_right_cancel₀ (sub_ne_zero.mpr (ne_of_gt hab)) (add_left_cancel h)

private theorem lerp_surj {a b x : ℝ} (hab : a < b) (hx : x ∈ Icc a b) :
    ∃ t ∈ Icc (0 : ℝ) 1, barrierLerp a b t = x := by
  refine ⟨(x - a) / (b - a), ⟨div_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).2 (by linarith [hx.2])⟩, ?_⟩
  unfold barrierLerp
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr (ne_of_gt hab))]
  ring

private theorem inner_span (n : ℕ) : sectorHi n < sectorLo n + 2 * Real.pi := by
  linarith [sectorLo_pos n, sectorHi_lt n, Real.pi_pos]

/-- Traverse the inner arc, low radial edge, outer arc, and high radial edge in turn. -/
noncomputable def barrierLoop (n m : ℕ) (t : ℝ) : ℂ :=
  if t < 1 then polar (radius n) (barrierLerp (sectorHi n) (sectorLo n + 2 * Real.pi) t)
  else if t < 2 then polar (barrierLerp (radius n) (radius m) (t - 1)) (sectorLo n)
  else if t < 3 then polar (radius m) (barrierLerp (sectorLo n) (sectorHi n) (t - 2))
  else polar (barrierLerp (radius n) (radius m) (4 - t)) (sectorHi n)

private theorem loop_inner {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    barrierLoop n m t = polar (radius n) (barrierLerp (sectorHi n) (sectorLo n + 2 * Real.pi) t) := by
  by_cases h : t < 1
  · simp [barrierLoop, h]
  · have h1 : t = 1 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    norm_num [barrierLoop, polar_add_two_pi]

private theorem loop_low {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    barrierLoop n m t = polar (barrierLerp (radius n) (radius m) (t - 1)) (sectorLo n) := by
  by_cases h : t < 2
  · simp [barrierLoop, not_lt_of_ge ht.1, h]
  · have h2 : t = 2 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    norm_num [barrierLoop]

private theorem loop_outer {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    barrierLoop n m t = polar (radius m) (barrierLerp (sectorLo n) (sectorHi n) (t - 2)) := by
  by_cases h : t < 3
  · simp [barrierLoop, not_lt_of_ge (show 1 ≤ t by linarith [ht.1]),
      not_lt_of_ge ht.1, h]
  · have h3 : t = 3 := le_antisymm ht.2 (le_of_not_gt h)
    subst t
    norm_num [barrierLoop]

private theorem loop_high {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    barrierLoop n m t = polar (barrierLerp (radius n) (radius m) (4 - t)) (sectorHi n) := by
  simp [barrierLoop, not_lt_of_ge (show 1 ≤ t by linarith [ht.1]),
    not_lt_of_ge (show 2 ≤ t by linarith [ht.1]), not_lt_of_ge ht.1]

@[simp] theorem barrierLoop_zero (n m : ℕ) :
    barrierLoop n m 0 = polar (radius n) (sectorHi n) := by norm_num [barrierLoop]
@[simp] theorem barrierLoop_one (n m : ℕ) :
    barrierLoop n m 1 = polar (radius n) (sectorLo n) := by norm_num [barrierLoop]
@[simp] theorem barrierLoop_two (n m : ℕ) :
    barrierLoop n m 2 = polar (radius m) (sectorLo n) := by norm_num [barrierLoop]
@[simp] theorem barrierLoop_three (n m : ℕ) :
    barrierLoop n m 3 = polar (radius m) (sectorHi n) := by norm_num [barrierLoop]
@[simp] theorem barrierLoop_four (n m : ℕ) :
    barrierLoop n m 4 = polar (radius n) (sectorHi n) := by norm_num [barrierLoop]

private theorem inner_mem_loop {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    barrierLoop n m t ∈ innerPiece n := by
  rw [loop_inner ht]
  exact ⟨_, lerp_mem (inner_span n).le ht, rfl⟩

private theorem low_mem_loop {n m : ℕ} (hnm : n < m) {t : ℝ} (ht : t ∈ Icc (1 : ℝ) 2) :
    barrierLoop n m t ∈ lowPiece n m := by
  rw [loop_low ht]
  exact ⟨_, lerp_mem (radius_lt_radius hnm).le ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

private theorem outer_mem_loop {n m : ℕ} {t : ℝ} (ht : t ∈ Icc (2 : ℝ) 3) :
    barrierLoop n m t ∈ outerPiece n m := by
  rw [loop_outer ht]
  exact ⟨_, lerp_mem (sectorLo_lt_hi n).le ⟨by linarith [ht.1], by linarith [ht.2]⟩, rfl⟩

private theorem high_mem_loop {n m : ℕ} (hnm : n < m) {t : ℝ} (ht : t ∈ Icc (3 : ℝ) 4) :
    barrierLoop n m t ∈ highPiece n m := by
  rw [loop_high ht]
  exact ⟨_, lerp_mem (radius_lt_radius hnm).le ⟨by linarith [ht.2], by linarith [ht.1]⟩, rfl⟩

private theorem loop_inner_inj (n m : ℕ) : (Icc (0 : ℝ) 1).InjOn (barrierLoop n m) := by
  intro t ht s hs he
  rw [loop_inner ht, loop_inner hs] at he
  exact lerp_inj (inner_span n) (innerPiece_injOn n
    (lerp_mem (inner_span n).le ht) (lerp_mem (inner_span n).le hs) he)

private theorem loop_low_inj {n m : ℕ} (hnm : n < m) :
    (Icc (1 : ℝ) 2).InjOn (barrierLoop n m) := by
  intro t ht s hs he
  rw [loop_low ht, loop_low hs] at he
  have he' := lerp_inj (radius_lt_radius hnm) (radiusPiece_injOn n m (sectorLo n)
    (lerp_mem (radius_lt_radius hnm).le ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (lerp_mem (radius_lt_radius hnm).le ⟨by linarith [hs.1], by linarith [hs.2]⟩) he)
  linarith

private theorem loop_outer_inj (n m : ℕ) : (Icc (2 : ℝ) 3).InjOn (barrierLoop n m) := by
  intro t ht s hs he
  rw [loop_outer ht, loop_outer hs] at he
  have he' := lerp_inj (sectorLo_lt_hi n) (outerPiece_injOn n m
    (lerp_mem (sectorLo_lt_hi n).le ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    (lerp_mem (sectorLo_lt_hi n).le ⟨by linarith [hs.1], by linarith [hs.2]⟩) he)
  linarith

private theorem loop_high_inj {n m : ℕ} (hnm : n < m) :
    (Icc (3 : ℝ) 4).InjOn (barrierLoop n m) := by
  intro t ht s hs he
  rw [loop_high ht, loop_high hs] at he
  have he' := lerp_inj (radius_lt_radius hnm) (radiusPiece_injOn n m (sectorHi n)
    (lerp_mem (radius_lt_radius hnm).le ⟨by linarith [ht.2], by linarith [ht.1]⟩)
    (lerp_mem (radius_lt_radius hnm).le ⟨by linarith [hs.2], by linarith [hs.1]⟩) he)
  linarith

/-- The loop is injective except for the intentional identification of 0 and 4. -/
theorem barrierLoop_injOn {n m : ℕ} (hnm : n < m) :
    (Ico (0 : ℝ) 4).InjOn (barrierLoop n m) := by
  suffices ordered : ∀ t ∈ Ico (0 : ℝ) 4, ∀ s ∈ Ico (0 : ℝ) 4, t ≤ s →
      barrierLoop n m t = barrierLoop n m s → t = s by
    intro t ht s hs he
    rcases le_total t s with h | h
    · exact ordered t ht s hs h he
    · exact (ordered s hs t ht h he.symm).symm
  intro t ht s hs hts he
  by_cases ht1 : t < 1
  · have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht1.le⟩
    have htM := inner_mem_loop (n := n) (m := m) htI
    by_cases hs1 : s < 1
    · exact loop_inner_inj n m htI ⟨hs.1, hs1.le⟩ he
    · by_cases hs2 : s < 2
      · have hsM := low_mem_loop hnm (t := s) ⟨le_of_not_gt hs1, hs2.le⟩
        have h := show barrierLoop n m t ∈ innerPiece n ∩ lowPiece n m from
          ⟨htM, he.symm ▸ hsM⟩
        rw [inner_low_inter hnm, Set.mem_singleton_iff] at h
        have e := loop_inner_inj n m htI (show 1 ∈ Icc (0 : ℝ) 1 by norm_num)
          (by simpa only [barrierLoop_one] using h)
        linarith
      · by_cases hs3 : s < 3
        · have hsM := outer_mem_loop (n := n) (m := m) (t := s) ⟨le_of_not_gt hs2, hs3.le⟩
          exact ((Set.disjoint_left.mp (inner_outer_disjoint hnm)) htM (he.symm ▸ hsM)).elim
        · have hsI : s ∈ Icc (3 : ℝ) 4 := ⟨le_of_not_gt hs3, hs.2.le⟩
          have h := show barrierLoop n m t ∈ innerPiece n ∩ highPiece n m from
            ⟨htM, he.symm ▸ high_mem_loop hnm hsI⟩
          rw [inner_high_inter hnm, Set.mem_singleton_iff] at h
          have e := loop_high_inj hnm hsI (show 4 ∈ Icc (3 : ℝ) 4 by norm_num)
            (by simpa only [barrierLoop_four] using he.symm.trans h)
          linarith [hs.2]
  · by_cases ht2 : t < 2
    · have htI : t ∈ Icc (1 : ℝ) 2 := ⟨le_of_not_gt ht1, ht2.le⟩
      have htM := low_mem_loop hnm htI
      by_cases hs2 : s < 2
      · exact loop_low_inj hnm htI ⟨htI.1.trans hts, hs2.le⟩ he
      · by_cases hs3 : s < 3
        · have hsM := outer_mem_loop (n := n) (m := m) (t := s) ⟨le_of_not_gt hs2, hs3.le⟩
          have h := show barrierLoop n m t ∈ outerPiece n m ∩ lowPiece n m from
            ⟨he.symm ▸ hsM, htM⟩
          rw [outer_low_inter hnm, Set.mem_singleton_iff] at h
          have e := loop_low_inj hnm htI (show 2 ∈ Icc (1 : ℝ) 2 by norm_num)
            (by simpa only [barrierLoop_two] using h)
          linarith
        · have hsM := high_mem_loop hnm (t := s) ⟨le_of_not_gt hs3, hs.2.le⟩
          exact ((Set.disjoint_left.mp (low_high_disjoint n m)) htM (he.symm ▸ hsM)).elim
    · by_cases ht3 : t < 3
      · have htI : t ∈ Icc (2 : ℝ) 3 := ⟨le_of_not_gt ht2, ht3.le⟩
        by_cases hs3 : s < 3
        · exact loop_outer_inj n m htI ⟨htI.1.trans hts, hs3.le⟩ he
        · have h := show barrierLoop n m t ∈ outerPiece n m ∩ highPiece n m from
            ⟨outer_mem_loop htI, he.symm ▸ high_mem_loop hnm ⟨le_of_not_gt hs3, hs.2.le⟩⟩
          rw [outer_high_inter hnm, Set.mem_singleton_iff] at h
          have e := loop_outer_inj n m htI (show 3 ∈ Icc (2 : ℝ) 3 by norm_num)
            (by simpa only [barrierLoop_three] using h)
          linarith
      · exact loop_high_inj hnm ⟨le_of_not_gt ht3, ht.2.le⟩
          ⟨(le_of_not_gt ht3).trans hts, hs.2.le⟩ he

/-- The parametrized loop covers exactly the existing barrier set. -/
theorem barrierLoop_image {n m : ℕ} (hnm : n < m) :
    barrierLoop n m '' Icc (0 : ℝ) 4 = barrierCurve n m := by
  rw [barrierCurve_eq_pieces]
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    by_cases h1 : t ≤ 1
    · exact Or.inl (Or.inl (Or.inl (inner_mem_loop ⟨ht.1, h1⟩)))
    · by_cases h2 : t ≤ 2
      · exact Or.inl (Or.inr (low_mem_loop hnm ⟨(lt_of_not_ge h1).le, h2⟩))
      · by_cases h3 : t ≤ 3
        · exact Or.inl (Or.inl (Or.inr (outer_mem_loop ⟨(lt_of_not_ge h2).le, h3⟩)))
        · exact Or.inr (high_mem_loop hnm ⟨(lt_of_not_ge h3).le, ht.2⟩)
  · rintro (((hz | hz) | hz) | hz)
    · obtain ⟨θ, hθ, rfl⟩ := hz
      obtain ⟨u, hu, he⟩ := lerp_surj (inner_span n) hθ
      exact ⟨u, ⟨hu.1, by linarith [hu.2]⟩, by rw [loop_inner hu, he]⟩
    · obtain ⟨θ, hθ, rfl⟩ := hz
      obtain ⟨u, hu, he⟩ := lerp_surj (sectorLo_lt_hi n) hθ
      refine ⟨u + 2, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [loop_outer (show u + 2 ∈ Icc (2 : ℝ) 3 from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩), add_sub_cancel_right, he]
    · obtain ⟨r, hr, rfl⟩ := hz
      obtain ⟨u, hu, he⟩ := lerp_surj (radius_lt_radius hnm) hr
      refine ⟨u + 1, ⟨by linarith [hu.1], by linarith [hu.2]⟩, ?_⟩
      rw [loop_low (show u + 1 ∈ Icc (1 : ℝ) 2 from
        ⟨by linarith [hu.1], by linarith [hu.2]⟩), add_sub_cancel_right, he]
    · obtain ⟨r, hr, rfl⟩ := hz
      obtain ⟨u, hu, he⟩ := lerp_surj (radius_lt_radius hnm) hr
      refine ⟨4 - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
      rw [loop_high (show 4 - u ∈ Icc (3 : ℝ) 4 from
        ⟨by linarith [hu.2], by linarith [hu.1]⟩),
        show 4 - (4 - u) = u by ring, he]

theorem barrierLoop_smooth_inner (n m : ℕ) :
    ContDiffOn ℝ ⊤ (barrierLoop n m) (Icc (0 : ℝ) 1) := by
  have h : ContDiff ℝ ⊤ (barrierLerp (sectorHi n) (sectorLo n + 2 * Real.pi)) := by
    unfold barrierLerp
    fun_prop
  exact ((contDiff_polar_angle (radius n)).comp h).contDiffOn.congr fun _ ht => loop_inner ht

theorem barrierLoop_smooth_low (n m : ℕ) :
    ContDiffOn ℝ ⊤ (barrierLoop n m) (Icc (1 : ℝ) 2) := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => barrierLerp (radius n) (radius m) (t - 1)) := by
    unfold barrierLerp
    fun_prop
  exact ((contDiff_polar_radius (sectorLo n)).comp h).contDiffOn.congr fun _ ht => loop_low ht

theorem barrierLoop_smooth_outer (n m : ℕ) :
    ContDiffOn ℝ ⊤ (barrierLoop n m) (Icc (2 : ℝ) 3) := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => barrierLerp (sectorLo n) (sectorHi n) (t - 2)) := by
    unfold barrierLerp
    fun_prop
  exact ((contDiff_polar_angle (radius m)).comp h).contDiffOn.congr fun _ ht => loop_outer ht

theorem barrierLoop_smooth_high (n m : ℕ) :
    ContDiffOn ℝ ⊤ (barrierLoop n m) (Icc (3 : ℝ) 4) := by
  have h : ContDiff ℝ ⊤ (fun t : ℝ => barrierLerp (radius n) (radius m) (4 - t)) := by
    unfold barrierLerp
    fun_prop
  exact ((contDiff_polar_radius (sectorHi n)).comp h).contDiffOn.congr fun _ ht => loop_high ht

theorem barrierLoop_continuousOn (n m : ℕ) :
    ContinuousOn (barrierLoop n m) (Icc (0 : ℝ) 4) := by
  have h02 := (barrierLoop_smooth_inner n m).continuousOn.union_of_isClosed
    (barrierLoop_smooth_low n m).continuousOn isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) ≤ 2 by norm_num)] at h02
  have h03 := h02.union_of_isClosed (barrierLoop_smooth_outer n m).continuousOn
    isClosed_Icc isClosed_Icc
  rw [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 2 by norm_num) (show (2 : ℝ) ≤ 3 by norm_num)] at h03
  have h04 := h03.union_of_isClosed (barrierLoop_smooth_high n m).continuousOn
    isClosed_Icc isClosed_Icc
  rwa [Icc_union_Icc_eq_Icc (show (0 : ℝ) ≤ 3 by norm_num) (show (3 : ℝ) ≤ 4 by norm_num)] at h04

/-- With equal inner and outer radii the four-stage parametrization is not simple. -/
theorem barrierLoop_equal_radii_not_injOn (n : ℕ) :
    ¬ (Ico (0 : ℝ) 4).InjOn (barrierLoop n n) := by
  intro h
  have he : barrierLoop n n 1 = barrierLoop n n (3 / 2) := by
    rw [barrierLoop_one, loop_low (show (3 / 2 : ℝ) ∈ Icc 1 2 by norm_num)]
    simp [barrierLerp]
  have bad := h (show (1 : ℝ) ∈ Ico 0 4 by norm_num)
    (show (3 / 2 : ℝ) ∈ Ico 0 4 by norm_num) he
  norm_num at bad

/-- A piecewise C1 simple closed loop with finitely many unit parameter pieces,
whose image has the existing compact-enclosure property. Each smooth piece
is checked on its closed parameter interval. -/
def PiecewiseSmoothJordanBarrier (Γ : Set ℂ) : Prop :=
  EnclosingBarrier Γ ∧ ∃ N : ℕ, 0 < N ∧ ∃ γ : ℝ → ℂ,
    ContinuousOn γ (Icc 0 (N : ℝ)) ∧ γ 0 = γ (N : ℝ) ∧
    (Ico 0 (N : ℝ)).InjOn γ ∧ γ '' Icc 0 (N : ℝ) = Γ ∧
    ∀ i : ℕ, i < N → ContDiffOn ℝ 1 γ (Icc (i : ℝ) ((i : ℝ) + 1))

theorem barrierCurve_piecewiseSmoothJordan {n m : ℕ} (hnm : n < m) :
    PiecewiseSmoothJordanBarrier (barrierCurve n m) := by
  refine ⟨enclosing_barrierCurve hnm, 4, by decide, barrierLoop n m,
    ?_, ?_, ?_, ?_, ?_⟩
  · simpa using barrierLoop_continuousOn n m
  · norm_num
  · simpa using barrierLoop_injOn hnm
  · simpa using barrierLoop_image hnm
  · intro i hi
    interval_cases i
    · norm_num
      exact (barrierLoop_smooth_inner n m).of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
    · norm_num
      exact (barrierLoop_smooth_low n m).of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
    · norm_num
      exact (barrierLoop_smooth_outer n m).of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)
    · norm_num
      exact (barrierLoop_smooth_high n m).of_le (show (1 : WithTop ℕ∞) ≤ ⊤ from le_top)

/-- Exact thresholds with genuine simple piecewise-smooth enclosing loop witnesses. -/
theorem synchronized_jordan_barrier_thresholds :
    seqBarrierNumberIn PiecewiseSmoothJordanBarrier = boundingNumber ∧
    finBarrierNumberIn PiecewiseSmoothJordanBarrier = dominatingNumber :=
  barrier_class_thresholds (fun _ _ h => barrierCurve_piecewiseSmoothJordan h) (fun _ h => h.1)

end Erdos514.SynchronizedBarriers
