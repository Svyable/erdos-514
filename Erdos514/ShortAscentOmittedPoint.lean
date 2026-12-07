module

public import Erdos514.ShortAscentEnergy
import TauCeti.Analysis.Complex.Conformal.ImageSimplyConnected
import Mathlib.Analysis.Normed.Module.Convex

/-! An omitted point gives a near point on EVERY concentric image circle.
This topological observation is the first step of an alternative to
Koebe quarter: apply the truncated circle length-area estimate over a
fixed, sufficiently long logarithmic interval of radii. -/

public section

open Set Metric Complex

namespace Erdos514.ShortAscent

/-- Every concentric image circle meets the segment from the center image
to an omitted point. The image of the smaller open disk is open, and its
closure is contained in the compact image of the smaller closed disk. -/
theorem exists_circle_image_mem_segment {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) {w : ℂ}
    (hw : w ∉ F '' ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ z ∈ sphere (0 : ℂ) r, F z ∈ segment ℝ (F 0) w := by
  let V : Set ℂ := F '' ball 0 r
  let S : Set ℂ := segment ℝ (F 0) w
  have hsmall : ball (0 : ℂ) r ⊆ ball 0 1 := ball_subset_ball hr1.le
  have hclosed : closedBall (0 : ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr1
  have hVo : IsOpen V :=
    TauCeti.isOpen_image_of_differentiableOn_of_injOn isOpen_ball
      (hd.mono hsmall) (hi.mono hsmall)
  have hS : IsPreconnected S := (show Convex ℝ S from convex_segment (F 0) w).isPreconnected
  have h0S : F 0 ∈ S := left_mem_segment ℝ _ _
  have h0V : F 0 ∈ V := mem_image_of_mem F (mem_ball_self hr)
  have hwS : w ∈ S := right_mem_segment ℝ _ _
  have hwV : w ∉ V := fun h => hw (image_mono hsmall h)
  have hx : ∃ x ∈ S, x ∈ closure V ∧ x ∉ V := by
    by_contra hh
    have hinc : closure V ∩ S ⊆ V := by
      intro x hx
      by_contra hn
      exact hh ⟨x, hx.2, hx.1, hn⟩
    have hSV := hS.subset_of_closure_inter_subset hVo ⟨F 0, h0S, h0V⟩ hinc
    exact hwV (hSV hwS)
  obtain ⟨x, hxS, hxcl, hxV⟩ := hx
  have hK : IsCompact (F '' closedBall (0 : ℂ) r) :=
    (isCompact_closedBall (0 : ℂ) r).image_of_continuousOn (hd.continuousOn.mono hclosed)
  have hcl : closure V ⊆ F '' closedBall (0 : ℂ) r :=
    closure_minimal (image_mono ball_subset_closedBall) hK.isClosed
  obtain ⟨z, hz, he⟩ := hcl hxcl
  have hnot : z ∉ ball (0 : ℂ) r := fun hz' => hxV ⟨z, hz', he⟩
  have hdist : dist z (0 : ℂ) = r :=
    le_antisymm (mem_closedBall.mp hz) (le_of_not_gt fun h => hnot (mem_ball.mpr h))
  exact ⟨z, mem_sphere.mpr hdist, he.symm ▸ hxS⟩

/-- In particular the circle meets the closed ball whose radius is the
distance from the center image to the omitted point. -/
theorem exists_circle_image_near_omitted {F : ℂ → ℂ}
    (hd : DifferentiableOn ℂ F (ball 0 1))
    (hi : InjOn F (ball 0 1)) {w : ℂ}
    (hw : w ∉ F '' ball 0 1) {r : ℝ} (hr : 0 < r) (hr1 : r < 1) :
    ∃ z ∈ sphere (0 : ℂ) r, dist (F z) (F 0) ≤ dist (F 0) w := by
  obtain ⟨z, hz, hseg⟩ := exists_circle_image_mem_segment hd hi hw hr hr1
  exact ⟨z, hz, mem_closedBall.mp (segment_subset_closedBall_left _ _ hseg)⟩

end Erdos514.ShortAscent
