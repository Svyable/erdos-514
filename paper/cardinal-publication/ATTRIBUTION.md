# Attributed cardinal theorem: release and independent-review dossier

**Candidate author:** Sven Hardy Benson. AI-assisted mathematical research and formalization with Claude and ChatGPT, as disclosed in the source repository. No independent originality verdict, eponym, publisher acceptance, institutional endorsement or DOI is asserted. This is a public citation and review packet for the existing manuscript, not a new proof.

## Exact scope

Let M_f(r) be the maximum modulus on the circle of radius r. A universal family F consists of functions Phi: R -> R tending to +infinity at +infinity such that, for every transcendental entire f, some Phi in F and continuous gamma: R -> C escaping to infinity satisfy |f(gamma(t))|/Phi(M_f(|gamma(t)|)) -> +infinity as t -> +infinity.

**Theorem (candidate research contribution).** The least cardinality of such a family is the dominating number d, the minimum size of an eventually dominating subset of N^N. In particular it is strictly larger than aleph_0 and at most the continuum.

**Companion obstruction.** For any family of size strictly below d there is one transcendental entire f for which, for every comparison in the family and every escaping path, the quotient has arbitrarily late values below every positive threshold. The same witness works simultaneously for every positive power comparison. Eventual positivity of the denominators makes this the ordinary nonnegative lower-limit-zero assertion.

The original fixed-comparison negative answer is a consequence of Hayman's classical result; the adaptive positive endpoint uses the attributed Boas path theorem. Neither is a novelty claim. The proposed contribution is the exact cardinal classification and its simultaneous obstruction. This packet excludes subsequent intermittent thresholds and the separate 514(ii) length question.

## Cite the pinned version

Sven Hardy Benson (2026), *The dominating number and universal growth comparisons for entire functions*, research manuscript dated December 7, 2026; AI-assisted. [Pinned manuscript source](https://github.com/Svyable/erdos-514/blob/70be1b1b8cb745c57471e1e78812472a6500c15e5c452d4c5d331a84c33c3b3d/paper/dominating-number-menu.tex). Proof snapshot [933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93](https://github.com/Svyable/erdos-514/tree/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93). These are distinct immutable revisions, not a claim that the manuscript itself was checked by Lean.

BibTeX (source citation, no invented identifier):

```bibtex
@misc{benson2026universalcomparisons,
  author = {Benson, Sven Hardy},
  title = {The dominating number and universal growth comparisons for entire functions},
  year = {2026},
  month = dec,
  note = {AI-assisted research manuscript; formal proof snapshot 933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93},
  url = {https://github.com/Svyable/erdos-514/blob/70be1b1b8cb745c57471e1e78812472a6500c15e5c452d4c5d331a84c33c3b3d/paper/dominating-number-menu.tex}
}
```

## Verified evidence, checked December 8, 2026

Both runs report completed/success at the exact proof snapshot above.

| Evidence | Run / job | Observed receipt |
| --- | --- | --- |
| [Cardinal independent replay](https://github.com/Svyable/erdos-514/actions/runs/47951397538/job/147090119526) | 47951397538 / 147090119526 | con-ron accepted 50,717 declarations (--verified); both con-ron and NanoDa accepted the solution |
| [Cardinal minimum audit](https://github.com/Svyable/erdos-514/actions/runs/47951398145/job/147090122320) | 47951398145 / 147090122320 | attained minima and exact classification audit passed; logged standard axioms propext, Classical.choice, Quot.sound |

Toolchain: Lean v4.35.0-rc2. Mathlib revision: 065356127b1dc0016f66b7283ce0ce2c4055aa55. Statement definitions: [CardinalStatement.lean](https://github.com/Svyable/erdos-514/blob/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93/Erdos514/CardinalStatement.lean). Proof wrappers: [CardinalSolution.lean](https://github.com/Svyable/erdos-514/blob/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93/CardinalSolution.lean).

Exact wrapper names under Erdos514.CardinalPublication:
- radial_envelope
- exact_cardinal_threshold
- small_menu_exact_liminf
- cardinal_bounds
- small_menu_and_all_powers

The wrapper for small menus deliberately uses frequent smallness rather than the potentially vacuous real-valued Filter.liminf equality. The attained-minimum audit is necessary to avoid a junk infimum. The published workflow results were inspected, not rerun in this session. Independent kernel implementations are distinct from independent expert review.

## Prior art and attribution

Credit W. K. Hayman, *On the growth of integral functions on asymptotic paths*, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264; [Hayman and Lingham, Research problems in function theory](https://arxiv.org/abs/1809.07200), Problem 2.6; the path theorem attributed to Boas; [Yuta Oriike's note](https://github.com/yuta0x89/ErdosProblems/blob/main/notes/514/erdos_514_third_question_forum_note.tex); HongJin He for the imported part-(i) formalization; and the Formal Conjectures and Mathlib contributors. See the manuscript bibliography for the set-theory reference to Blass and the detailed repository provenance. Targeted public searches for "dominating number" with "entire functions", "growth comparisons", and "asymptotic paths" returned no identified earlier statement of the exact classification; this is not exhaustive evidence of priority. Reviewers should examine equivalent formulations as well as identical wording.

## Independent recognition gate

Public review docket: [issue #83](https://github.com/Svyable/erdos-514/issues/83). A reviewer independent of the author and development agents should record a public attributable verdict on the radial envelope, the translation to eventual domination, and the novelty of the exact classification (or provide counterevidence). A separate formalizer may replay the pinned revision. No affirmative review is recorded as of this dossier.

For persistent attribution, archive the pinned paper and proof source, dependency pins, receipt links/logs, this file and the citation metadata in an author-authorized Zenodo deposit; record the actual version DOI after issuance. Confirm manuscript licensing and author metadata before deposit. Repository links establish dated public evidence but are not an archival guarantee. The source repository is Apache-2.0; see the imported-source notices.

Submit the narrow five-wrapper package to [Palomar](https://submit.palomar-registry.org/) under a responsible maintainer's authenticated account, with exact statement fidelity and prior-art disclosures. Use the [snapshot export work](https://github.com/Svyable/erdos-514/pull/35) to address SHA-1 intake requirements if still applicable. The formalization's actual eligibility and submission status must be verified on the current form; registration is not proof of originality. An independent referee report and a public archival identifier are separate milestones; do not represent this dossier as either.
