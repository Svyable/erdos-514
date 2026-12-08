import Mathlib

/-!
# Finite grid filling by rowPrefix sums

The orientation convention is padded: H 0 j = 0 and V i 0 = 0;
H (i+1) j is the horizontal edge starting at (i,j), and
V i (j+1) is the vertical edge starting there.
The vertex law is the signed zero-boundary condition. In ZMod 2 all
signs disappear. P (i+1) (j+1) is the coefficient of cell (i,j).

No geometry, winding numbers, finite search, or analytic assumptions.
-/

namespace Erdos514.GridParity

variable {A : Type*} [AddCommGroup A]

/-- Row-wise discrete primitive, with zero left padding. -/
def rowPrefix (V : ℕ → ℕ → A) : ℕ → ℕ → A
  | 0, _ => 0
  | i + 1, j => rowPrefix V i j + V i j

@[simp] theorem prefix_zero (V : ℕ → ℕ → A) (j : ℕ) :
    rowPrefix V 0 j = 0 := rfl

theorem prefix_succ (V : ℕ → ℕ → A) (i j : ℕ) :
    rowPrefix V (i + 1) j = rowPrefix V i j + V i j := rfl

/-- The vertical edge is the difference of adjacent cell coefficients. -/
theorem prefix_vertical (V : ℕ → ℕ → A) (i j : ℕ) :
    rowPrefix V (i + 1) j - rowPrefix V i j = V i j := by
  rw [prefix_succ]
  abel

/-- The vertex relation propagates the horizontal boundary from the left edge. -/
theorem prefix_horizontal (H V : ℕ → ℕ → A)
    (hleft : ∀ j, H 0 j = 0)
    (hvertex : ∀ i j, H (i + 1) j = H i j + (V i (j + 1) - V i j))
    (i j : ℕ) :
    H i j = rowPrefix V i (j + 1) - rowPrefix V i j := by
  induction i with
  | zero => simp [hleft]
  | succ i ih =>
      rw [hvertex, ih, prefix_succ V i (j + 1), prefix_succ V i j]
      abel

/-- Every row on which the vertical coefficients vanish has zero fill. -/
theorem prefix_zero_row (V : ℕ → ℕ → A) (j : ℕ)
    (hv : ∀ i, V i j = 0) (i : ℕ) : rowPrefix V i j = 0 := by
  induction i with
  | zero => rfl
  | succ i ih => rw [prefix_succ, ih, hv, add_zero]

/-- Zero right boundary follows from zero horizontal padding and bottom row,
rather than being assumed as a separate strip-crossing identity. -/
theorem prefix_right_zero (H V : ℕ → ℕ → A)
    (hleft : ∀ j, H 0 j = 0)
    (hvertex : ∀ i j, H (i + 1) j = H i j + (V i (j + 1) - V i j))
    (hbottom : ∀ i, V i 0 = 0)
    (w : ℕ) (hright : ∀ j, H w j = 0) (j : ℕ) :
    rowPrefix V w j = 0 := by
  induction j with
  | zero => exact prefix_zero_row V 0 hbottom w
  | succ j ih =>
      have hz : rowPrefix V w (j + 1) - rowPrefix V w j = 0 :=
        (prefix_horizontal H V hleft hvertex w j).symm.trans (hright j)
      exact (sub_eq_zero.mp hz).trans ih

/-- The left-padded primitive is unique, independently of the vertex law. -/
theorem prefix_unique (V P : ℕ → ℕ → A)
    (hleft : ∀ j, P 0 j = 0)
    (hvert : ∀ i j, P (i + 1) j - P i j = V i j) :
    P = rowPrefix V := by
  funext i j
  induction i with
  | zero => exact hleft j
  | succ i ih =>
      have h := hvert i j
      have h' : P (i + 1) j = P i j + V i j := by
        calc
          P (i + 1) j = (P (i + 1) j - P i j) + P i j := by abel
          _ = V i j + P i j := by rw [h]
          _ = P i j + V i j := add_comm _ _
      rw [h', ih, prefix_succ]

/-- Rectangularly supported oriented closed chains have a cell fill supported
strictly inside the padded rectangle. Specialize A to ZMod 2 for parity. -/
theorem rectangular_grid_fill (H V : ℕ → ℕ → A) (w h : ℕ)
    (hleft : ∀ j, H 0 j = 0)
    (hvertex : ∀ i j, H (i + 1) j = H i j + (V i (j + 1) - V i j))
    (hbottom : ∀ i, V i 0 = 0)
    (hright : ∀ i j, w ≤ i → H i j = 0)
    (htop : ∀ i j, h ≤ j → V i j = 0) :
    ∃ P : ℕ → ℕ → A,
      (∀ i j, P (i + 1) j - P i j = V i j) ∧
      (∀ i j, P i (j + 1) - P i j = H i j) ∧
      (∀ j, P 0 j = 0) ∧ (∀ i, P i 0 = 0) ∧
      (∀ i j, w ≤ i ∨ h ≤ j → P i j = 0) := by
  refine ⟨rowPrefix V, prefix_vertical V, ?_, prefix_zero V, ?_, ?_⟩
  · intro i j
    exact (prefix_horizontal H V hleft hvertex i j).symm
  · exact prefix_zero_row V 0 hbottom
  · intro i j hij
    rcases hij with hi | hj
    · exact prefix_right_zero H V hleft hvertex hbottom i
        (fun k => hright i k hi) j
    · exact prefix_zero_row V j (fun k => htop k j hj) i

end Erdos514.GridParity
