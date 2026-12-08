import Erdos514.ImportedRiemannMapping
import Erdos514.ShortAscentEndpoint
import TauCeti.Analysis.Complex.Conformal.Biholomorph

/-! Adapter from the Tau Ceti pointed disk map to the open partial
homeomorphism consumed by short ascent. -/

open Set Metric

namespace Erdos514.ShortAscent

theorem exists_centered_disk_map {D : Set ℂ} (ho : IsOpen D)
    (hs : IsSimplyConnected D) (hp : D ≠ univ) {a : ℂ} (ha : a ∈ D) :
    ∃ e : OpenPartialHomeomorph ℂ ℂ,
      e.source = ball 0 1 ∧ e.target = D ∧ e 0 = a ∧
      DifferentiableOn ℂ e (ball 0 1) := by
  obtain ⟨g, hbij, hd, hzero⟩ := Erdos514.exists_pointed_disk_map ho hs hp ha
  let e := hd.toOpenPartialHomeomorph isOpen_ball hbij.injOn
  refine ⟨e, ?_, ?_, ?_, ?_⟩
  · exact DifferentiableOn.toOpenPartialHomeomorph_source hd isOpen_ball hbij.injOn
  · exact (DifferentiableOn.toOpenPartialHomeomorph_target hd isOpen_ball hbij.injOn).trans
      hbij.image_eq
  · exact (DifferentiableOn.toOpenPartialHomeomorph_apply hd isOpen_ball hbij.injOn 0).trans hzero
  · rw [show (e : ℂ → ℂ) = g from
      DifferentiableOn.toOpenPartialHomeomorph_coe hd isOpen_ball hbij.injOn]
    exact hd

end Erdos514.ShortAscent
