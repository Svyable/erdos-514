module

public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.MeasureTheory.Integral.CircleIntegral

/-!
# Hall L1/L2/L3 — DRAFT

Companion to `research/HallL1L2L3.lean`, which is sorry-free. This file
states the one remaining unproved piece:

* L2: existence of the finite Blaschke factorization `g = h * B`
  with `h` zero-free holomorphic. What is missing: for each of the
  finitely many zeros of `g` in the closed disk (finite by
  `Erdos514.Hall123.finite_zeros_closedBall`, applied at radius `1`
  after rescaling by the L1 good radii), divide out the Blaschke
  factor to the correct multiplicity and extend across the zero by
  the removable-singularity theorem. Mathlib has removable-singularity
  API (`Complex.differentiableOn_update_lim` and friends) but the
  multiplicity bookkeeping plus the extension across *all* zeros at
  once has not been packaged here.

Once this lands, the norm transfer is immediate from the main file:
`Erdos514.Hall123.blaschkeProd_norm_eq_one` (each factor, hence each
power of a factor, has modulus 1 on the unit circle) plus
`Erdos514.Hall123.norm_eq_on_circle_of_blaschke_factorization`.

L1 and L3 are fully proved in `research/HallL1L2L3.lean` — including
L3b (harmonicity of `log (B / ‖h z‖)`, via Mathlib's
`AnalyticAt.harmonicAt_log_norm`), so nothing about L3 lives here.

⚠️ DRAFT: this file contains `sorry`. Never import it from
`Solution.lean`, `CardinalSolution.lean`, or `UpstreamSolution.lean`,
and never use it as evidence for the Palomar submission.
-/

@[expose] public section

namespace Erdos514.Hall123Draft

open Complex MeasureTheory Set Topology

/-- L2 (DRAFT): finite Blaschke factorization. The zeros on the unit
circle are excluded by the L1 good-radii choice, so every `a ∈ s`
satisfies `‖a‖ < 1` and every factor is defined on the closed disk. -/
theorem exists_blaschke_factorization {g : ℂ → ℂ} {ε : ℝ} (hε : 0 < ε)
    (hg : AnalyticOnNhd ℂ g (Metric.ball (0 : ℂ) (1 + ε)))
    (hne : ∃ w ∈ Metric.ball (0 : ℂ) (1 + ε), g w ≠ 0) :
    ∃ (s : Finset ℂ) (m : ℂ → ℕ),
      (∀ a ∈ s, ‖a‖ < 1) ∧
      ∃ h : ℂ → ℂ, AnalyticOnNhd ℂ h (Metric.ball (0 : ℂ) (1 + ε)) ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) 1, h z ≠ 0) ∧
        ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
          g z = h z * ∏ a ∈ s,
            ((z - a) / (1 - (starRingEnd ℂ) a * z)) ^ (m a) := by
  sorry

end Erdos514.Hall123Draft

#print axioms Erdos514.Hall123Draft.exists_blaschke_factorization
