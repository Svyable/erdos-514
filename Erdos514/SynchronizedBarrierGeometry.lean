module

public import Erdos514.SynchronizedBarriers
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleMap
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Complex.RealDeriv

/-!
# The four simple pieces of the explicit synchronized barrier

The existing barrier is a compact enclosing separator. This module proves
the precise incidence of its two circular arcs and two radial segments,
including injective smooth parametrizations. The incidence certificate does
not assert that an arbitrary compact enclosing separator is a Jordan curve.
-/

@[expose] public section

open Set
open scoped Topology

namespace Erdos514.SynchronizedBarriers

noncomputable def innerPiece (n : ℕ) : Set ℂ :=
  polar (radius n) '' Icc (sectorHi n) (sectorLo n + 2 * Real.pi)

noncomputable def outerPiece (n m : ℕ) : Set ℂ :=
  polar (radius m) '' Icc (sectorLo n) (sectorHi n)

noncomputable def lowPiece (n m : ℕ) : Set ℂ :=
  (fun r => polar r (sectorLo n)) '' Icc (radius n) (radius m)

noncomputable def highPiece (n m : ℕ) : Set ℂ :=
  (fun r => polar r (sectorHi n)) '' Icc (radius n) (radius m)

theorem barrierCurve_eq_pieces (n m : ℕ) :
    barrierCurve n m = innerPiece n ∪ outerPiece n m ∪ lowPiece n m ∪ highPiece n m := rfl

theorem radius_lt_radius {n m : ℕ} (hnm : n < m) : radius n < radius m := by
  unfold radius
  exact_mod_cast (show n + 2 < m + 2 by omega)

theorem polar_angle_eq_of_abs_sub_lt {r θ φ : ℝ} (hr : 0 < r)
    (hd : |θ - φ| < 2 * Real.pi) (he : polar r θ = polar r φ) : θ = φ := by
  apply eq_of_circleMap_eq (c := (0 : ℂ)) (ne_of_gt hr) hd
  simpa only [circleMap_zero, polar, ArcRotation.phase] using he

theorem innerPiece_injOn (n : ℕ) :
    (Icc (sectorHi n) (sectorLo n + 2 * Real.pi)).InjOn (polar (radius n)) := by
  intro θ hθ φ hφ he
  apply polar_angle_eq_of_abs_sub_lt (radius_pos n) ?_ he
  rw [abs_lt]
  constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2, sectorLo_lt_hi n]

theorem outerPiece_injOn (n m : ℕ) :
    (Icc (sectorLo n) (sectorHi n)).InjOn (polar (radius m)) := by
  intro θ hθ φ hφ he
  apply polar_angle_eq_of_abs_sub_lt (radius_pos m) ?_ he
  rw [abs_lt]
  constructor <;> linarith [hθ.1, hθ.2, hφ.1, hφ.2, sectorLo_pos n,
    sectorHi_lt n, Real.pi_pos]

theorem radiusPiece_injOn (n m : ℕ) (θ : ℝ) :
    (Icc (radius n) (radius m)).InjOn (fun r => polar r θ) := by
  intro r hr s hs he
  have he' := congrArg (fun z : ℂ => ‖z‖) he
  simpa only [norm_polar ((radius_pos n).le.trans hr.1),
    norm_polar ((radius_pos n).le.trans hs.1)] using he'

/-- The two circular parametrizations are globally smooth. -/
theorem contDiff_polar_angle (r : ℝ) : ContDiff ℝ ⊤ (polar r) := by
  unfold polar ArcRotation.phase
  have h : ContDiff ℝ ⊤ (fun θ : ℝ => (θ : ℂ)) := Complex.ofRealCLM.contDiff
  exact contDiff_const.mul ((h.mul contDiff_const).cexp)

/-- The radial parametrizations are globally smooth. -/
theorem contDiff_polar_radius (θ : ℝ) : ContDiff ℝ ⊤ (fun r : ℝ => polar r θ) := by
  unfold polar
  have h : ContDiff ℝ ⊤ (fun r : ℝ => (r : ℂ)) := Complex.ofRealCLM.contDiff
  exact h.mul contDiff_const

theorem inner_outer_disjoint {n m : ℕ} (hnm : n < m) :
    Disjoint (innerPiece n) (outerPiece n m) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨θ, _, rfl⟩ ⟨φ, _, he⟩
  have hn := congrArg (fun w : ℂ => ‖w‖) he
  rw [norm_polar (radius_pos m).le, norm_polar (radius_pos n).le] at hn
  exact (ne_of_gt (radius_lt_radius hnm)) hn

theorem low_high_disjoint (n m : ℕ) :
    Disjoint (lowPiece n m) (highPiece n m) := by
  refine Set.disjoint_left.2 ?_
  rintro z ⟨r, hr, rfl⟩ ⟨s, hs, he⟩
  have ha := congrArg Complex.arg he
  rw [arg_polar ((radius_pos n).trans_le hs.1)
      (polar_angle_mem_Ioc (n := n) ⟨(sectorLo_lt_hi n).le, le_rfl⟩),
    arg_polar ((radius_pos n).trans_le hr.1)
      (polar_angle_mem_Ioc (n := n) ⟨le_rfl, (sectorLo_lt_hi n).le⟩)] at ha
  exact (ne_of_gt (sectorLo_lt_hi n)) ha

theorem inner_low_inter {n m : ℕ} (hnm : n < m) :
    innerPiece n ∩ lowPiece n m = {polar (radius n) (sectorLo n)} := by
  ext z
  constructor
  · rintro ⟨⟨θ, _, rfl⟩, ⟨r, hr, he⟩⟩
    have he' := congrArg (fun w : ℂ => ‖w‖) he
    rw [norm_polar ((radius_pos n).le.trans hr.1), norm_polar (radius_pos n).le] at he'
    subst r
    simpa only [Set.mem_singleton_iff] using he.symm
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    refine ⟨⟨sectorLo n + 2 * Real.pi, ⟨?_, le_rfl⟩,
      polar_add_two_pi _ _⟩, ⟨radius n, ⟨le_rfl, (radius_lt_radius hnm).le⟩, rfl⟩⟩
    linarith [sectorLo_pos n, sectorHi_lt n, Real.pi_pos]

theorem inner_high_inter {n m : ℕ} (hnm : n < m) :
    innerPiece n ∩ highPiece n m = {polar (radius n) (sectorHi n)} := by
  ext z
  constructor
  · rintro ⟨⟨θ, _, rfl⟩, ⟨r, hr, he⟩⟩
    have he' := congrArg (fun w : ℂ => ‖w‖) he
    rw [norm_polar ((radius_pos n).le.trans hr.1), norm_polar (radius_pos n).le] at he'
    subst r
    simpa only [Set.mem_singleton_iff] using he.symm
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    refine ⟨⟨sectorHi n, ⟨le_rfl, ?_⟩, rfl⟩,
      ⟨radius n, ⟨le_rfl, (radius_lt_radius hnm).le⟩, rfl⟩⟩
    linarith [sectorLo_pos n, sectorHi_lt n, Real.pi_pos]

theorem outer_low_inter {n m : ℕ} (hnm : n < m) :
    outerPiece n m ∩ lowPiece n m = {polar (radius m) (sectorLo n)} := by
  ext z
  constructor
  · rintro ⟨⟨θ, _, rfl⟩, ⟨r, hr, he⟩⟩
    have he' := congrArg (fun w : ℂ => ‖w‖) he
    rw [norm_polar ((radius_pos n).le.trans hr.1), norm_polar (radius_pos m).le] at he'
    subst r
    simpa only [Set.mem_singleton_iff] using he.symm
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨sectorLo n, ⟨le_rfl, (sectorLo_lt_hi n).le⟩, rfl⟩,
      ⟨radius m, ⟨(radius_lt_radius hnm).le, le_rfl⟩, rfl⟩⟩

theorem outer_high_inter {n m : ℕ} (hnm : n < m) :
    outerPiece n m ∩ highPiece n m = {polar (radius m) (sectorHi n)} := by
  ext z
  constructor
  · rintro ⟨⟨θ, _, rfl⟩, ⟨r, hr, he⟩⟩
    have he' := congrArg (fun w : ℂ => ‖w‖) he
    rw [norm_polar ((radius_pos n).le.trans hr.1), norm_polar (radius_pos m).le] at he'
    subst r
    simpa only [Set.mem_singleton_iff] using he.symm
  · intro hz
    rw [Set.mem_singleton_iff] at hz
    subst z
    exact ⟨⟨sectorHi n, ⟨(sectorLo_lt_hi n).le, le_rfl⟩, rfl⟩,
      ⟨radius m, ⟨(radius_lt_radius hnm).le, le_rfl⟩, rfl⟩⟩

end Erdos514.SynchronizedBarriers
