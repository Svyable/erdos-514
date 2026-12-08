# First Formal Papers contribution: the cardinality theorem

**Provisional paper title:** *The dominating number and universal growth comparisons for entire functions*.

Given a transcendental entire function, a divergent comparison chosen for that function can be slow enough to give a divergent quotient along an escaping path. A universal menu fixes the whole family of comparisons in advance. This work identifies its least possible size as the dominating number of the continuum. It also constructs one entire witness that defeats every comparison in any smaller family on every escaping path, while defeating every positive power of the maximum modulus. This is a research extension of Erdős 514(iii), not an original question of Erdős, and no historical priority is claimed.

## Route

- Source of record: [Svyable/erdos-514 exact proof revision](https://github.com/Svyable/erdos-514/commit/933ebaeddb436b0de91165406ddf3f0a7464c3312d80d55c8142f0208788ed93); [standalone manuscript draft, PR #76](https://github.com/Svyable/erdos-514/pull/76). The manuscript is not claimed published or refereed.
- [Formal Papers contribution rules](https://github.com/google-deepmind/formal-papers/blob/main/CONTRIBUTING.md) route a work to [formal-papers-2026](https://github.com/google-deepmind/formal-papers-2026), not to the PaperLib hub. Use `other/benson-dominating-number-growth-comparisons/` only if retaining a stable non-arXiv release URL; if an arXiv version appears, use its `arxiv/<id>/` directory instead. Do not submit twice.
- This is a staging branch in the source repository, not a fork of the year shard or an upstream PR. No upload or outreach has been made. Publish a stable version of the authored paper under a supported license and confirm the intended submission route before opening the downstream PR.

## Statement and proof map

| Source statement | Existing Lean evidence |
| --- | --- |
| Least universal-menu cardinality equals the dominating number; strictly above countable and at most continuum | `CardinalPublication.exact_cardinal_threshold`, `CardinalPublication.cardinal_bounds` |
| An optimal menu can be chosen positive and nondecreasing, of step comparisons | `DominatingThreshold.stepComparison_one_le`, `stepComparison_mono`, `stepComparison_tendsto`, `universal_of_dominating`; give this clause an explicit public statement in the port |
| One witness defeats every comparison of a smaller menu **and every positive power**, in literal real filter lower-limit form | `CardinalPublication.small_menu_and_all_powers` |
| Discrete radial envelope used for the lower bound | `CardinalPublication.radial_envelope`; preserve its discrete scope, not the full two-sided Hayman theorem |

[Machine-readable inventory](formal-papers-cardinal-manifest.json) is the 42-module transitive closure of `CardinalSolution` among the locked repository sources, not a copied theorem list. Use the exact original sources and [their independent cardinal replay](https://github.com/Svyable/erdos-514/actions/runs/47707232354) as evidence for the baseline only. The year-shard port would need its own Lean and linter results. The proof imports the attributed Boas/part-(i) work of HongJin HE; retain its notice, the source credit in the manuscript, and the Apache-2.0 code license. Report AI assistance honestly. Formal Conjectures PR #8514 and the separate Palomar snapshot are not prerequisites for preparing the port, and the part (ii) work is out of scope.

## Port and review order

1. Fork the year shard and use its scaffold with a stable source URL. Prefer its pinned toolchain and prebuilt caches; do not retarget the original project.
2. Move only the necessary proof modules into the work namespace, keeping source-specific glue out of PaperLib. Replace the umbrella dependency with concrete imports where possible. Preserve the original proofs/attribution and avoid placeholders, new axioms, and unnecessary alternate variants.
3. Place the paper's theorem statements in a short top-level work module, including the monotone-step clause. Check the draft's prose and positivity/eventual quantifiers against the actual statements.
4. Run scoped `lake build`, `runLinter`, `module-system`, `axioms`, `formalization.yaml` validation and the contribution preflight. Keep raw manuscript assets untracked in `.source/`; no PR until this separate package is green.
