# Erdős 514(ii): critical path to an unconditional Lean theorem

2026-12-07 (America/Chicago). Status map, not a solution claim. Labels:
**main** = merged and CI-checked; **PR #n** = open, exact-head CI as noted;
**this branch** = `proof/hall-l11-assembly`, locally built on
v4.35.0-rc2 with only propext / Classical.choice / Quot.sound, exact-head
CI pending; **missing** = no Lean proof anywhere.

## Final statement and how the chain ends

The 514(ii) statement in this repository is the conclusion of
`Erdos514.PathLength.length_variant_of_time_power` (main):
for every transcendental entire `f` there is an arc-length parametrized
escaping `γ` with `‖f(γ t)/γ t^n‖ → ∞` for all `n` and, for all `ε, δ > 0`,
eventually `lengthInDisc γ r ≤ δ · M_f(r)^ε`. Its only hypothesis is the
proposition `TimePowerEscapeExistence`, and on main

    LocalToGlobalAscent.time_power_escape_of_short_ascent :
      UniformShortAscent → TimePowerEscapeExistence.

So **the whole of 514(ii) reduces to the single proposition
`ArcTime.UniformShortAscent`** (LocalToGlobalAscent.lean). No other
hypothesis remains on that route; the Challenge/Comparator files do not yet
contain a 514(ii) target (adding one is a later, separate step).

`UniformShortAscent`: ∃ b > 1, C ≥ 0, ∀ entire f, a, z, s, t with
0 < s < t ≤ b s, ‖f a‖ = e^s, e^t ≤ ‖f z‖, there is a `FiniteAscent f a s t`
(continuous, bounded variation on [0,1], starts at a, ends where ‖f‖ = e^t,
‖f‖ ≥ e^{s/2} throughout) with variation clock ≤ C(‖a‖+‖z‖).

Written proof (HolomorphicHall.md §6, ShortAscentAnnularArea.md): take the
component D of {‖f‖ < e^t} through a; D is open, simply connected and
proper (z ∉ D); F : 𝔻 → D conformal with F 0 = a; apply Hall to f∘F with
B = e^t, L = t − s/2; v₀ = t − s; select a good ray of finite length by the
annular-area argument; its endpoint is on ∂D where ‖f‖ = e^t.

## Step table

| Step | Lean target | Status | Depends on |
|---|---|---|---|
| L0 bad set / measurability | `HallL5L0` | main | – |
| L1 good truncation radii | `Hall123.exists_good_truncation_radii` (∃ t ↑ 1, no zeros on circles) | PR #42 (research/HallL1L2L3.lean, builds locally, standard axioms); ported to library module `Erdos514/HallGoodRadii.lean` on this branch | Mathlib isolated zeros |
| L2 finite factorization | Mathlib `ECanonicalDecomp` via `HallCanonical.exists_disk_canonical_factor` | main | – |
| L2 (alt) Blaschke factorization | `exists_blaschke_factorization` | PR #42 (research/, builds locally, no axiom prints in file); PR #66 Tau Ceti version stacked on #44 (Lean 4.37) | – |
| L3 Poisson representation | `HallDeficit.deficit_poisson` (Mathlib `HarmonicOnNhd.circleAverage_poissonKernel_smul`) | main | L2 |
| L4 decomposition + centre budget | `HallDeficit.exists_hall_center_budget`; all-zeros variant `HallFiniteDisk.exists_hall_budget_all_zeros` | main / this branch | L2 |
| L5 Green identity | `HallGreenReal` | main | – |
| L6 inner zeros | `HallInnerGreen.inner_canonical_green_bound` | main | L5 |
| L7 outer zeros | `HallGreenReal.outer_canonical_green_bound`, `HallZeroBudget.canonical_le_envelopes` | main / PR #65 (repaired here) | L5 |
| L8 Poisson kernel bound | `HallZeroBudget.polar_poisson_bound` | PR #65 | L3 |
| singular integrals | `HallSingularScale` (#59), `HallZeroBudget.finite_singular_budget` | PR #59 green; PR #65 (repaired here) | L6, L7 |
| L9 dyadic bound | `HallConvolution.poisson_lintegral_le` | main | – |
| L10 weak maximal | `HallMaximal.real_weak_maximal_bound` | PR #48 broken; repaired in PR #64 | – |
| L9+L10 wrapped transport | `HallPeriodicLift.wrapped_radial_bad_measure_le` (#65); `HallPoissonMaximal` (#64) | PR #65 / PR #64 | L9, L10 |
| **L11 finite-disk Hall** | `HallFiniteDisk.finite_disk_hall` | **this branch** | L2–L10 |
| **L12 remove truncation** | `HallFiniteDisk.disk_hall` (open disk, no boundary hypothesis) | **this branch** | L1, L11, `HallTruncation` (main) |
| **L13 good ray** | `HallFiniteDisk.exists_hall_good_ray` | **this branch** | L12 |
| L14a Riemann map | `ImportedRiemannMapping.exists_disk_biholomorphism` (needs `IsSimplyConnected U`) | main | – |
| L14b `UnivalentRadialLength` (univalent F omitting z: every angular set of mass π has a ray of variation ≤ C·|z−F 0|) | pieces: #54 (builds at a786d97), #61, #63, #69; written proof research/AreaOnlyCentralNormalization.md (#69) | **missing as a Lean theorem**; f-free | – |
| L14c bounded variation from speed | #63 | PR, CI pending | – |
| L14d endpoint on ∂D, exact level | #62 `finiteAscent_of_good_ray` | PR #62 had 3 elaboration errors; repaired on `proof/short-ascent-lead` | L14a |
| L14e normalized length → FiniteAscent | #67 | PR **stacked on #44 (Lean 4.37)**, not on main toolchain | L14b–d |
| L14 assembly → `UniformShortAscent` | `ShortAscent.uniformShortAscent_of : SublevelSimplyConnected → UnivalentRadialLength → UniformShortAscent`, and `erdos514_ii_of` (full 514(ii) statement) | **`proof/short-ascent-lead`**, local build OK, standard axioms | L13, L14a, L14d (#62, repaired), L15, L14b |
| **L15 sublevel component simply connected** | `IsSimplyConnected D` for a component of {‖f‖<B} | **missing; nobody has started** | planar topology |
| global assembly | `time_power_escape_of_short_ascent`, `length_variant_of_time_power` | main | L14 |

Critical path: L1, L2–L4, L5–L10 → **L11 → L12 → L13** (closed on this branch)
→ **L15** → L14 assembly → `UniformShortAscent` → main's reductions.

## Notes on the #42 corrections and the user's ‖h 0‖ shortcut

* Boundary nonvanishing (needed by L2 in #42 and by `finite_disk_hall`)
  is **discharged** at #42's good radii: `disk_hall` takes g holomorphic on
  the open disk with no boundary hypothesis, rescales to g(t_n z) at the
  L1 radii, and applies `HallTruncation.full_disk_bad_le`. Not an obstruction.
* L4 and everything downstream consume only the **centre budget**
  `deficit B h 0 ≥ 0` and `deficit B h 0 + Σ m_a log(1/|a|) = deficit B g 0`,
  never an identity ‖h 0‖ = ‖h' 0‖ between two factorizations. On main
  this is exactly the user's shortcut: log(B/‖h‖) is harmonic
  (`AnalyticAt.harmonicAt_log_norm`), ≥ 0 on the circle, so by the
  mean-value property (`InnerProductSpace.HarmonicOnNhd.circleAverage_eq`,
  used in `HallDeficit.deficit_center_average` / `deficit_center_nonneg`)
  its centre value is ≥ 0. Hence the h/h' identification is **off the
  critical path**; #42's Blaschke file is not needed by L11–L13.
* #42's research files build locally with standard axioms only, but no
  workflow builds `research/HallL1L2L3.lean` or
  `research/HallBlaschkeFactorization.lean` (the `lean` job builds only the
  default targets). Its CI therefore says nothing about those files.

## Obstruction: L15 (library gap, not a false statement)

`exists_disk_biholomorphism` and Mathlib's `RiemannMapping` /
`BranchLogRoot` need `IsSimplyConnected D` (homotopy definition). The
written argument (HolomorphicHall.md §8) uses the classical "every Jordan
curve in D bounds a Jordan interior in D" characterisation, or "no bounded
complementary component". Neither the Jordan curve theorem nor a
complement-connectivity criterion for simple connectivity, nor a general
Cauchy theorem for arbitrary loops, exists in Mathlib v4.35.0-rc2 (grep
of Mathlib for `SimplyConnected` shows only fundamental-groupoid basics,
lifting, BranchLogRoot and RiemannMapping). This is a substantial planar
topology formalization, and the roadmap's §8 hides its size. Candidate
routes: (i) refactor the imported Riemann proof to require only
"every zero-free holomorphic function on D has a holomorphic square root"
and prove that for sublevel components via the maximum principle plus a
winding-number/argument-principle argument; (ii) prove simple connectivity
of sublevel components directly by a homotopy built from the maximum
principle. Both need new planar-topology Lean. Until then
`UniformShortAscent` is not unconditional.

Secondary risk: #66/#67 are stacked on #44 (Lean 4.37, breaks three
Comparator checks); their content must be re-based on v4.35.0-rc2 before it
can feed main.

## Update (proof/short-ascent-lead)

514(ii) in Lean now reduces, with standard axioms only, to exactly two
explicit propositions (`Erdos514/ShortAscentAssembly.lean`):

1. `SublevelSimplyConnected` (L15, planar topology);
2. `UnivalentRadialLength` (L14b, classical univalent-function estimate,
   independent of f; area-only proof plan in #69).

Hall (L11–L13), the Riemann map, the boundary endpoint and the global
reductions are all used as proved Lean theorems. Parameters: b = 1 + π/(2 C_H),
L = t − s/2, Hall bad mass ≤ π, length constant C = C(π).

## Update (proof/univalent-radial-length, #72)

L14b is proved: `ShortAscent.univalentRadialLength : UnivalentRadialLength`
(`Erdos514/UnivalentRadialLength.lean`, area-only route of #69, no Koebe or
distortion theorem). Hence, with standard axioms only,

    erdos514_ii_of_sublevel : SublevelSimplyConnected → (514(ii) length variant)

The **only** remaining input is L15.

### What L15 is actually consumed for

`uniformShortAscent_of` uses `SublevelSimplyConnected` only to call
`exists_centered_disk_map` (#62), i.e. the imported Riemann map
`OAI.StrictHotSpots.Riemann.exists_normalized_bijective`. Inside that port,
`IsSimplyConnected U` is used only for

1. preconnectedness of `U` (`hs.isPathConnected...`), and
2. `Complex.exists_continuousOn_pow_eq hs ho … two_ne_zero` (Mathlib
   `BranchLogRoot`), applied to two *holomorphic* zero-free functions
   (`z ↦ z` after translating an omitted point to 0, and `mobius c ∘ f`).

So the weakest sufficient property is the holomorphic square-root property

    IsPreconnected D ∧ ∀ g, DifferentiableOn ℂ g D → (∀ z ∈ D, g z ≠ 0) →
      ∃ h, ContinuousOn h D ∧ ∀ z ∈ D, h z ^ 2 = g z

for components `D` of `{‖f‖ < B}`. Refactoring the port to this hypothesis
is mechanical. Proving it is not cheaper than simple connectivity: the
classical route is "no bounded complementary component (maximum principle)
⇒ ∮ g'/g = 0 on every cycle (homology Cauchy, e.g. Dixon) ⇒ branches exist".
Mathlib v4.35.0-rc2 has curve integrals for paths and C²-homotopy invariance
(`MeasureTheory/Integral/CurveIntegral/Poincare.lean`), but no winding
number for general loops, no homology form of Cauchy's theorem, no Jordan
curve theorem and no complement criterion for `IsSimplyConnected`. This is
the remaining library gap; it is a planar-topology formalization, not a
mathematical obstruction (the statement is classically true).

## Toolchain + consolidation decision (2026-12-08, burner 1R7)

Decision: the root package STAYS on Lean v4.35.0-rc2, mathlib-only. The
514(ii) length variant is consolidated through the isolated experiment
package `experiments/tauceti-l15/` (PR #74), not through the 4.37
integration branch. No root toolchain bump, no TauCeti root dependency.

Evidence, all verified firsthand 2026-12-08:

- (b) 4.37 REJECTED. The 4.37 migration (PR #44) was archived by the
  maintainer 2026-12-08: "Archived alternative root-toolchain migration.
  The active proof lane retains the root pin and uses the isolated Tau Ceti
  package in #74"; its latest Imported Riemann mapping audit fails. The
  earlier note in this file records 4.37 breaking three Comparator checks:
  the three jobs that run `scripts/verify-comparator.sh` (`lake comparator`
  with the nanoda/con-ron external kernels from the toolchain prefix) —
  `cardinal-comparator`, `upstream-comparator`, and the `comparator` job in
  `ci.yml`. Bumping the root to 4.37 would break the submission's own
  verification. Do not bump.
- (a) rc2 + experiment package ADOPTED. PR #74's isolated package pins
  Lean v4.36.0 + TauCeti v4.36.0 in its own lakefile/manifest and reads the
  root sources in place; the closed-chain audit (run 47960664087) succeeded
  there, and the package's CI asserts the root toolchain is still rc2
  (`test "$(cat ../../lean-toolchain)" = "leanprover/lean4:v4.35.0-rc2"`).
  The root Comparator jobs are untouched by this layout.
- (c) Porting TauCeti lemmas into the root NOT NEEDED. The L15 argument's
  actual TauCeti surface is three items only — `TauCeti.filledHull`,
  `TauCeti.mem_filledHull_iff`, `TauCeti.isSimplyConnected_of_filledHull_subset`
  (Rudin Thm 13.11) — plus Mathlib; the ~50-line `filledHull_subset` proof
  in `experiments/tauceti-l15/TauL15.lean` is the whole L15 input. Porting
  the filled-hull criterion itself (a large planar-topology formalization)
  into the root would be the slowest option and buys nothing, since the
  experiment package already carries it with a pinned manifest.
- TauCeti v4.35.0 DOES contain the filled-hull API (verified firsthand:
  `isSimplyConnected_of_filledHull_subset`,
  `hasHolomorphicSquareRoots_of_filledHull_subset`,
  `frontier_connectedComponentIn_subset_compl`,
  `riemannMapping_openPartialHomeomorph`), but rebasing the 4.37 integration
  branch onto rc2 would still require resolving its mathlib@master
  requirement against the root's pinned mathlib 0653561 and its
  Lean-final-vs-rc2 drift — an unproven configuration, and the integration
  branch's own audit already fails. The experiment architecture avoids all
  of it.

Stack (all based on main 3222565; merge in order, each green/mergeable first):

- #72 L14b univalent radial length (root, rc2, purely additive, no toolchain change)
- #74 isolated TauCeti L15 experiment package (`erdos514_ii` closed there)
- #75 exact statement fidelity + independent kernel replay gate
  (LengthStatement/Challenge/Solution, comparator-length.json, experiment formalization.yaml)
- #81 self-contained publication candidate (export script module-ports the
  proof closure into a standalone project; preflight workflow builds it and
  asserts standard axioms + root toolchain still rc2)

The 4.37 integration branch (`proof/514ii-tauceti-integration`) is
SUPERSEDED as a merge target: its root-package `ShortAscentUnconditional`
duplicates the experiment's `TauL15End.erdos514_ii`, and its TauCeti-based
`ImportedRiemannMapping` replacement is unnecessary — the experiment uses
the root's existing Riemann mapping port, fed by the proved
`sublevelSimplyConnected`. Do not merge it. (KoebeQuarter/ShortRaySelection
is likewise off the critical path: the assembly consumes only L15 + L14b;
verified by burner 1R6.)

Submission shape (per `experiments/tauceti-l15/PALOMAR-PREFLIGHT.md`):
project path `experiments/tauceti-l15` (or the contained replacement),
comparator `experiments/tauceti-l15/comparator-length.json`, metadata
`experiments/tauceti-l15/formalization.yaml`, theorem
`Erdos514.LengthPublication.length_variant`. The root formalization.yaml /
comparator.json need NO 514(ii) target — the follow-up is a separate
project, and the Dec 8 first submission pins its own commit (merging this
chain does not change it).
