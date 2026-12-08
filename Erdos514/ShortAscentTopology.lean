module

public import Mathlib
public import Erdos514.ImportedRiemannMapping
public import TauCeti.Analysis.Complex.Conformal.SimplyConnected
import TauCeti.Topology.ConnectedComponents

/-!
# Sublevel domains for short ascent

A bounded complementary component would admit a bounded open separator
whose frontier lies in the sublevel component. The maximum modulus
principle on the separator's connected component forces its closure
back into the sublevel, contradicting maximality of the original
component. This uses no boundary regularity or noncritical-level
assumption. The planar no-holes criterion is supplied by Tau Ceti.
-/

public section

open Set Metric Bornology

namespace Erdos514.ShortAscent

/-- Every nonempty component of a strict modulus sublevel of an entire
function is simply connected, including at critical levels. -/
theorem isSimplyConnected_sublevel_component {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {r : ℝ} {a : ℂ} (ha : ‖f a‖ < r) :
    IsSimplyConnected (connectedComponentIn {z : ℂ | ‖f z‖ < r} a) := by
  let S : Set ℂ := {z : ℂ | ‖f z‖ < r}
  let U : Set ℂ := connectedComponentIn S a
  have haS : a ∈ S := ha
  have hSo : IsOpen S := isOpen_lt (continuous_norm.comp hf.continuous) continuous_const
  have hUo : IsOpen U := hSo.connectedComponentIn
  have hUc : IsConnected U := isConnected_connectedComponentIn_iff.mpr haS
  have hUS : U ⊆ S := connectedComponentIn_subset S a
  apply TauCeti.isSimplyConnected_of_filledHull_subset hUo hUc
  intro x hx
  by_contra hxU
  have hb : IsBounded (connectedComponentIn Uᶜ x) :=
    TauCeti.mem_filledHull_iff.mp hx
  have hc : IsCompact (connectedComponentIn Uᶜ x) :=
    Metric.isCompact_of_isClosed_isBounded hUo.isClosed_compl.connectedComponentIn hb
  obtain ⟨V, hVo, hCV, hVc, hVfr⟩ :=
    hUo.isClosed_compl.exists_isOpen_isCompact_closure_disjoint_frontier hc
  have hxV : x ∈ V := hCV (mem_connectedComponentIn hxU)
  have hfrU : frontier V ⊆ U := by
    intro y hy
    by_contra hyU
    exact Set.disjoint_left.mp hVfr hy hyU
  let W : Set ℂ := connectedComponentIn V x
  have hxW : x ∈ W := mem_connectedComponentIn hxV
  have hWV : W ⊆ V := connectedComponentIn_subset V x
  have hWb : IsBounded W := hVc.isBounded.subset (hWV.trans subset_closure)
  have hWfr : frontier W ⊆ frontier V := by
    intro y hy
    rw [frontier, hVo.interior_eq]
    exact ⟨closure_mono hWV (frontier_subset_closure hy),
      TauCeti.frontier_connectedComponentIn_subset_compl hVo x hy⟩
  obtain ⟨y, hy, hmax⟩ :=
    Complex.exists_mem_frontier_isMaxOn_norm hWb ⟨x, hxW⟩ hf.diffContOnCl
  have hyU : y ∈ U := hfrU (hWfr hy)
  have hyS : y ∈ S := hUS hyU
  have hclS : closure W ⊆ S := by
    intro z hz
    exact lt_of_le_of_lt (hmax hz) hyS
  have hclp : IsPreconnected (closure W) := isPreconnected_connectedComponentIn.closure
  have hclU : closure W ⊆ U := by
    have hh := hclp.subset_connectedComponentIn (frontier_subset_closure hy) hclS
    rw [← connectedComponentIn_eq hyU] at hh
    exact hh
  exact hxU (hclU (subset_closure hxW))

/-- A centered holomorphic disk parametrization of the actual sublevel
component, not an arbitrary simply connected domain. The witness outside
the sublevel is the only properness input; no simple-connectivity
hypothesis remains. -/
theorem exists_sublevel_disk_map {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {r : ℝ} {a b : ℂ} (ha : ‖f a‖ < r) (hb : r ≤ ‖f b‖) :
    ∃ g : ℂ → ℂ,
      BijOn g (ball 0 1) (connectedComponentIn {z : ℂ | ‖f z‖ < r} a) ∧
      DifferentiableOn ℂ g (ball 0 1) ∧ g 0 = a := by
  have ho : IsOpen {z : ℂ | ‖f z‖ < r} :=
    isOpen_lt (continuous_norm.comp hf.continuous) continuous_const
  have hproper : connectedComponentIn {z : ℂ | ‖f z‖ < r} a ≠ univ := by
    intro h
    have hmem : b ∈ connectedComponentIn {z : ℂ | ‖f z‖ < r} a := h.symm ▸ mem_univ b
    exact (not_lt_of_ge hb) (connectedComponentIn_subset _ _ hmem)
  exact Erdos514.exists_pointed_disk_map ho.connectedComponentIn
    (isSimplyConnected_sublevel_component hf ha) hproper (mem_connectedComponentIn ha)

end Erdos514.ShortAscent
