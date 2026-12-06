# Formal Conjectures / Palomar submission packet

Updated 2026-12-06. The exact upstream five-declaration package is the recommended scope. No registration or acceptance is claimed.

## Intake settings

- Repository: a public SHA-1 export of Svyable/erdos-514 unless Palomar adds SHA-256 intake (see below).
- Commit: full 40-character SHA of the checked, published SHA-1 snapshot.
- Project directory: repository root (leave blank).
- Comparator configuration: `comparator-upstream.json`.
- Metadata: `palomar/upstream/formalization.yaml` (the basename must be exactly `formalization.yaml` under current Palomar policy; the older `formalization-upstream.yaml` is not an acceptable explicit metadata path).
- Registry ID: leave blank for a new entry.
- Authorization: the responsible human maintainer must declare their actual relationship and authenticate, then retain the private status-page link and decide whether to register after review.

[Submit](https://submit.palomar-registry.org/) · [Submission instructions](https://palomar-registry.org/how-to-submit) · [Policy](https://github.com/PalomarRegistry/PalomarPolicy/blob/main/CONTRIBUTING.md)

## Exact proof coverage

Upstream [PR #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514), source revision [a125f689](https://github.com/Svyable/formal-conjectures/blob/a125f689b28de198351ef92c3b3926dd98f3dfb3/FormalConjectures/ErdosProblems/514.lean).

The Mathlib-only `UpstreamChallenge.lean` states and defines the following targets; `UpstreamSolution.lean` proves them, with the original definitions compared by Comparator.

| Declaration | Proof |
| --- | --- |
| Erdos514.erdos_514.parts.i | Boas, via attributed HongJin HE development and algebraic-transcendence bridge |
| Erdos514.erdos_514.variants.hayman | Explicit localized radial envelope, giving the infinite-order variant |
| Erdos514.erdos_514.parts.iii | Unconditional alternating-exponential counterexample |
| Erdos514.erdos_514.variants.fixed_comparison | Counterexample for each fixed divergent comparison |
| Erdos514.erdos_514.variants.cardinal_threshold | Exact dominating-number classification; extension, not an original Erdős question |

All five exact-name wrappers and six definitions were replayed on the author-side CI: [main run 47664029541](https://github.com/Svyable/erdos-514/actions/runs/47664029541). All eleven reported workflows for that main revision passed. The new submission snapshot must pass the same gates. No independent human referee or Palomar acceptance is claimed.

The length variant of part (ii) is NOT one of the five targets. The [nine-declaration audit](https://github.com/Svyable/erdos-514/actions/runs/47664029642) includes the conditional full-disc big-O and little-o reductions; unconditional LRW weighted escape existence remains a formalization obligation. The new modulus-only length-envelope classifications are research arguments, not certified theorems, and excluded from this submission. The full original Hayman theorem is stronger than the exact radial-envelope consequence proved here.

## Replay

    lake exe cache get
    lake build UpstreamSolution
    lake env lean research/UpstreamAudit.lean
    bash scripts/verify-comparator.sh comparator-upstream.json

The toolchain is v4.35.0-rc2 and the committed manifest pins Mathlib and dependencies. The root Apache-2.0 LICENSE applies to the repository; the imported proof notices and provenance must be retained. The approved axiom list is propext, Quot.sound and Classical.choice only. Challenge proof holes are intentional and cannot enter the solution export.

## Before updating the upstream attribute

The [maintainer review](https://github.com/google-deepmind/formal-conjectures/pull/8514#pullrequestreview-6200843973) explicitly requests keeping the Palomar linter enabled and deferring formal_proof until registration if necessary. The currently inspected upstream source already contains no override and no formal_proof attribute. Keep it that way until a registered entry covers the exact declaration. After registration, use the registry's actual `https://palomar-registry.org/entry.html?id=…` URL only on declarations named in that entry, never on the part (ii) length variant. Run `lake --wfail build 'FormalConjectures.ErdosProblems.«514»'` with the upstream toolchain. Check the current [GitHub checks](https://github.com/google-deepmind/formal-conjectures/pull/8514/checks) for the separate Google CLA requirement; do not rely on an older check run. The original PR may be split if maintainers prefer keeping the cardinal extension separate.

## SHA-256 repository / SHA-1 intake

The source repository uses Git SHA-256 (`git rev-parse --show-object-format`).
Palomar's [intake](https://palomar-registry.org/how-to-submit) requires a public
40-character commit SHA. Do not truncate a SHA-256 object ID or paste it into the
current intake. If the registry does not accept SHA-256, export one immutable
snapshot to a separate SHA-1 Git repository:

    bash scripts/export-palomar-sha1.sh <source-commit> <new-output-directory>

The command copies committed files and records the source revision without
changing it. It does not publish anything. Review the bytes, credits, and target
names, repeat the checks above in the exported checkout, and use the 40-character
commit from the SHA-1 repository if the responsible maintainer publishes and
submits it. Confirm the actual authorization for the attributed part-(i) proof;
license compliance alone does not establish submission authorization.
