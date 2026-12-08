import Mathlib

/-! # Compact frontier filling for entire-function sublevel components

The analytic step needs no square geometry. A compact set with frontier
inside a single strict sublevel component is entirely in that component.
-/

open Set Filter
open scoped Topology

namespace Erdos514.GridFill

/-- Strict maximum-modulus filling, without any regularity of the boundary. -/
theorem compact_subset_sublevel_of_frontier {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {K : Set ℂ} (hK : IsCompact K)
    {B : ℝ} (hfront : ∀ z ∈ frontier K, ‖f z‖ < B) :
    K ⊆ {z | ‖f z‖ < B} := by
  intro x hx
  obtain ⟨z, hz, hm⟩ := Complex.exists_mem_frontier_isMaxOn_norm
    hK.isBounded (show K.Nonempty from ⟨x, hx⟩) hf.diffContOnCl
  have hle : ‖f x‖ ≤ ‖f z‖ := (hm (subset_closure hx)).out
  exact hle.trans_lt (hfront z hz)

/-- The complement of one component inside an open set is open. -/
theorem open_diff_component {U : Set ℂ} (hU : IsOpen U) (a : ℂ) :
    IsOpen (U \ connectedComponentIn U a) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  have hxo : IsOpen (connectedComponentIn U x) := hU.connectedComponentIn
  apply Filter.mem_of_superset (hxo.mem_nhds (mem_connectedComponentIn hx.1))
  intro y hy
  refine ⟨connectedComponentIn_subset U x hy, ?_⟩
  intro hyD
  have heq : connectedComponentIn U a = connectedComponentIn U x :=
    (connectedComponentIn_eq hyD).trans (connectedComponentIn_eq hy).symm
  exact hx.2 (heq.symm ▸ mem_connectedComponentIn hx.1)

/-- Abstract component filling: there cannot be a compact piece of K
outside D, because that piece would be both open and closed in the plane.
No connectedness assumption on K and no regular-boundary assumption. -/
theorem compact_subset_component_of_frontier {U K : Set ℂ}
    (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U) (a : ℂ)
    (hfront : frontier K ⊆ connectedComponentIn U a) :
    K ⊆ connectedComponentIn U a := by
  let D := connectedComponentIn U a
  have hDo : IsOpen D := hU.connectedComponentIn
  have hclosed : IsClosed (K \ D) := hK.isClosed.sdiff hDo
  have heq : K \ D = interior K ∩ (U \ D) := by
    ext x
    constructor
    · intro hx
      have hi : x ∈ interior K := by
        by_contra hn
        exact hx.2 (hfront (show x ∈ frontier K from ⟨subset_closure hx.1, hn⟩))
      exact ⟨hi, hKU hx.1, hx.2⟩
    · intro hx
      exact ⟨interior_subset hx.1, hx.2.2⟩
  have hopen : IsOpen (K \ D) := by
    rw [heq]
    exact isOpen_interior.inter (open_diff_component hU a)
  intro x hx
  by_contra hn
  have hall : K \ D = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨x, hx, hn⟩
  apply hK.ne_univ
  apply subset_antisymm (subset_univ K)
  intro y hy
  have hy' : y ∈ K \ D := by rw [hall]; exact hy
  exact hy'.1

/-- The analytic/topological interface consumed by the grid proof. -/
theorem compact_subset_entire_sublevel_component {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {B : ℝ} {K : Set ℂ} (hK : IsCompact K)
    (a : ℂ) (hfront : frontier K ⊆ connectedComponentIn {z | ‖f z‖ < B} a) :
    K ⊆ connectedComponentIn {z | ‖f z‖ < B} a := by
  have hU : IsOpen {z : ℂ | ‖f z‖ < B} :=
    isOpen_lt hf.continuous.norm continuous_const
  apply compact_subset_component_of_frontier hU hK _ a hfront
  exact compact_subset_sublevel_of_frontier hf hK
    (fun z hz => show z ∈ {w : ℂ | ‖f w‖ < B} from
      connectedComponentIn_subset {w : ℂ | ‖f w‖ < B} a (hfront hz))

end Erdos514.GridFill
