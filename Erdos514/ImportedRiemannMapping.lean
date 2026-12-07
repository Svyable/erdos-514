/-
Riemann mapping adapter for Erdős 514(ii).
The mathematical dependencies are provided by Tau Ceti (Apache-2.0),
tag v4.37.0-rc1, commit e0e414ce57522ba17560057ad0d7f2edab91bf0c.
No copied proof or new axiom is needed.
-/
module

public import TauCeti.Analysis.Complex.Conformal.RiemannMapping.Existence
public import TauCeti.Analysis.Complex.Conformal.Inverse.Function

public section

namespace Erdos514

open Set Metric Complex

/-- Pointed form of the Riemann mapping theorem needed for radial short-ascent
paths. The choice of base point is essential: the inverse starts at that point,
rather than at an arbitrary point of the domain. Both maps are holomorphic. -/
theorem exists_pointed_riemann_map {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (hne : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ f : ℂ → ℂ, BijOn f U (ball 0 1) ∧ DifferentiableOn ℂ f U ∧
      (∀ z ∈ U, deriv f z ≠ 0) ∧ f a = 0 ∧
      DifferentiableOn ℂ (Function.invFunOn f U) (ball 0 1) ∧
      LeftInvOn (Function.invFunOn f U) f U ∧
      RightInvOn (Function.invFunOn f U) f (ball 0 1) := by
  have hsq := hs.hasHolomorphicSquareRoots ho
  obtain ⟨f, hf, hmax⟩ :=
    TauCeti.exists_isMaxOn_norm_deriv_of_hasHolomorphicSquareRoots hsq ho
      hs.isPathConnected.isConnected.isPreconnected hne ha
  have hbij : BijOn f U (ball 0 1) :=
    ⟨hf.mapsTo, hf.injOn, TauCeti.surjOn_ball_of_isMaxOn ho hsq ha hf hmax⟩
  have hinv := DifferentiableOn.invFunOn hf.differentiableOn ho hf.injOn
  rw [hbij.image_eq] at hinv
  exact ⟨f, hbij, hf.differentiableOn, fun z hz => hf.deriv_ne_zero ho hz,
    hf.map_base, hinv, hbij.injOn.leftInvOn_invFunOn, hbij.surjOn.rightInvOn_invFunOn⟩

/-- Disk-to-domain form, with the centre sent to the specified start point.
This is the orientation used by the short-ascent radial construction. -/
theorem exists_pointed_disk_map {U : Set ℂ} (ho : IsOpen U)
    (hs : IsSimplyConnected U) (hne : U ≠ univ) {a : ℂ} (ha : a ∈ U) :
    ∃ g : ℂ → ℂ, BijOn g (ball 0 1) U ∧ DifferentiableOn ℂ g (ball 0 1) ∧
      g 0 = a := by
  obtain ⟨f, hbij, _, _, hbase, hd, hl, hr⟩ :=
    exists_pointed_riemann_map ho hs hne ha
  refine ⟨Function.invFunOn f U, ⟨?_, ?_, ?_⟩, hd, ?_⟩
  · intro w hw
    obtain ⟨z, hz, rfl⟩ := hbij.surjOn hw
    rw [hl hz]
    exact hz
  · intro w hw v hv heq
    calc
      w = f (Function.invFunOn f U w) := (hr hw).symm
      _ = f (Function.invFunOn f U v) := congrArg f heq
      _ = v := hr hv
  · intro z hz
    exact ⟨f z, hbij.mapsTo hz, hl hz⟩
  · simpa only [hbase] using hl ha

end Erdos514
