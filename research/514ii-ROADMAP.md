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

## Update (proof/l15-tauceti): L15 via Tau Ceti v4.36.0 — chain closes in an isolated package

Routes for L15 were taken in the requested order; route 1 closed it, so
routes 2 and 3 were not needed.

**Route 1 (Tau Ceti v4.36.0, commit d91980bd).** The release contains, in
`TauCeti/Analysis/Contour/*` and `TauCeti/Analysis/Complex/Conformal/*`,
winding numbers for cycles, null-homologous cycles and the homology form of
Cauchy's theorem, Jordan-curve material, and
`TauCeti/Analysis/Complex/Conformal/SimplyConnected.lean` with

    TauCeti.isSimplyConnected_of_filledHull_subset
      (hUo : IsOpen U) (hUc : IsConnected U) (hUf : filledHull U ⊆ U) :
      IsSimplyConnected U

("a plane domain without holes is simply connected", Rudin RCA Thm 13.11 as
formalised there), where `filledHull U = {x | IsBounded (connectedComponentIn Uᶜ x)}`.
The same file exists at tag v4.35.0 (Lean v4.35.0), but
`IsClosed.exists_isOpen_isCompact_closure_disjoint_frontier`, used below, is
only in v4.36.0. No Tau Ceti tag pins Lean/Mathlib v4.35.0-rc2.

**L15 proof** (`experiments/tauceti-l15/TauL15.lean`, ~80 lines): for a
component `U` of `S = {‖f‖ < B}` and `x` in a bounded component of `Uᶜ`,
take `V` open with compact closure, containing that component, with
`frontier V ⊆ U`. Maximum modulus on `V` (frontier nonempty, compact, inside
`S`) gives `closure V ⊆ S`. If `x ∉ U`, the component `T` of `x` in `S`
misses `U`, so lies in the component of `x` in `Uᶜ`, hence in `V`; then
`closure T ⊆ S` forces `T` closed, so `T` is clopen, nonempty and bounded in
`ℂ` — impossible. Hence `filledHull U ⊆ U`, and Tau Ceti gives
`IsSimplyConnected U`.

**End-to-end** (`experiments/tauceti-l15/TauL15End.lean`):
`Erdos514.TauL15.erdos514_ii` has exactly the conclusion of
`ShortAscent.erdos514_ii_of_sublevel` and no hypotheses. The root chain's
64-module import closure is compiled in the sub-package under Lean v4.36.0
and Tau Ceti's Mathlib `fc4f59e5`; `sublevelSimplyConnected_root` checks
that the copied definition is definitionally the root
`ShortAscent.SublevelSimplyConnected`. Axioms of all three declarations:
`propext, Classical.choice, Quot.sound`.

Four version-neutral edits to root files were needed for the root sources to
compile under v4.36.0 (each intended to compile unchanged under v4.35.0-rc2):
an explicit binder type in `ImportedRiemannMapping.exists_extremal`, an
explicit `(0:ℝ) < 1/4` in `UnivalentRadialLength`, `noncomputable` on
`ImportedPartI.Defs.tract`, and a `first | … | …` in
`ShortAscentEndpoint` covering both `simp` normal forms.

**Status / caveats.** This is a Lean proof of the 514(ii) length variant as
stated in this repository (`PathLength.length_variant_of_time_power`'s
conclusion), in an isolated package on a newer toolchain that depends on
Tau Ceti; it is not yet a theorem of the root package on v4.35.0-rc2. It
formalises the Lewis–Rossi–Weitsman (1984) route; no novelty claim. The
erdosproblems.com question is open-ended in wording, so whether this
answers "the" problem is a judgement for the owner, not a claim made here.
Not marked ready; no CI workflow yet for the sub-package.

**Remaining to land it in the root package** (if wanted): either move the
root to a toolchain Tau Ceti supports, or backport to Mathlib v4.35.0-rc2 the
Tau Ceti closure behind `isSimplyConnected_of_filledHull_subset` (filled
hull, cycles/winding numbers, homology Cauchy, square roots ⇒ Koebe ⇒
simply connected) — a large port, not attempted here.

## Consolidation decision (2026-12-08)

The root package remains on Lean v4.35.0-rc2 and Mathlib, with no root
Tau Ceti dependency. The L14b theorem is present in the root source;
PRs #74 and #75 have merged the isolated Lean v4.36.0/Tau Ceti L15 package
and exact statement replay harness. The earlier proposal to migrate the
root to Lean 4.37 is superseded: the isolated package avoids breaking the
root Comparator toolchain and avoids backporting the filled-hull criterion.
The root and isolated package must retain their separate dependency pins.

The remaining publication work is #81 (contained module-port export) and
#82 (exact upstream big-O declaration alongside the little-o result).
The initial contained preflight failed in the ported TauL15 module;
explicit Mathlib imports were added on both branches. Fresh CI and
independent replay of the eventual public SHA-1 snapshot remain mandatory.
A source-chain proof or an earlier replay does not establish acceptance of
that final exported snapshot. The existing cardinal and upstream replay
configurations remain separate; neither is evidence for registration of (ii).
