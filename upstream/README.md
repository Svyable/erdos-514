# Erdős 514: upstream statement status (prepare-only)

Status: **duplicate found; no new statement file was prepared.** Nothing has been submitted,
commented on, forked or opened on google-deepmind/formal-conjectures from this work.

## Duplicate check (read-only, 2026-12-07)

- `google-deepmind/formal-conjectures` main (`599cfdf`) has no `ErdosProblems/514.lean`.
- **Open upstream PR [#8514](https://github.com/google-deepmind/formal-conjectures/pull/8514)**
  ("feat(ErdosProblems/514): growth of entire functions along paths"), author `Svyable`, opened
  2026-11-28, labels `erdos-problems`, `awaiting-author`, `formal-proof`, head
  `a6dd96d3554a3d28b305f294e700744e52c20030` at the time of this check, already adds
  `FormalConjectures/ErdosProblems/514.lean`. A competing file would only duplicate it.

## What the existing PR states, against the problem page

Problem page wording (erdosproblems.com/514, read 2026-12-07): "Let $f(z)$ be an entire
transcendental function. Does there exist a path $L$ so that, for every $n$,
$|f(z)/z^n| \to \infty$ as $z \to \infty$ along $L$? Can the length of this path be estimated in
terms of $M(r)=\max_{|z|=r}|f(z)|$? Does there exist a path along which $|f(z)|$ tends to $\infty$
faster than a fixed function of $M(r)$ (such that $M(r)^\epsilon$)?" The page notes that Boas
(unpublished) proved the first part.

| Page question | PR #8514 declaration | Tag | Notes |
| --- | --- | --- | --- |
| first part | `erdos_514.parts.i` (`∀ f` differentiable and transcendental, `∃ γ` path to infinity, `∀ n`, quotient tends to infinity) | `research solved, question` | matches the page; `parts.i_of_not_polynomial` links to the external proof's hypothesis form |
| length estimate | `erdos_514.variants.length_bound` | `research solved` | the page's question is not a precise claim; the PR states one concrete reading (full length in the disc `≤ C·M(r)^ε`, via Wu 1985 Theorem B), flagged as a variant |
| faster than $M(r)^\epsilon$ | `erdos_514.parts.iii` (negated, `∃ ε > 0`) and `erdos_514.variants.fixed_comparison` (no single divergent $\Phi$) | `research solved, question` | two quantifier orders for "a fixed function of $M(r)$" are stated separately and documented |
| Hayman's examples | `erdos_514.variants.hayman` | `research solved` | the underlying result is Hayman 1960 |

## Local compile and axiom check (done on the box)

The PR's `514.lean` at head `a6dd96d3554a3d28b305f294e700744e52c20030` was extracted read-only and
compiled against the local `fc-repo` checkout at `e1528c8` (Lean `v4.33.1`; the toolchain, manifest
and lakefile are identical to upstream main `599cfdf`), after building upstream's
`FormalConjectures.ErdosProblems.«1115»`, which it imports. Result: it elaborates with only the
four expected `declaration uses sorry` warnings (the `parts.i`, `hayman`, `fixed_comparison` and
`length_bound` statements). `#print axioms` on its nine proved declarations prints only
`propext`, `Classical.choice`, `Quot.sound`, except `erdos_514.parts.iii`, which also lists
`sorryAx` because it is deduced from the `sorry`'d `erdos_514.variants.hayman`; that is the
intended structure. Not run: upstream's linters and the `--wfail` scoped build.

## Reference checks

The PR links (HTTP status from this box): Chojecki note (`ulam.ai/research/erdos514.pdf`, 200),
HongJin He's Lean proof at `b932841f…` (200), Oriike's note (200), and our repository at the
64-hex SHA-256 commit `b59c5840…fa72` (200; this repository uses the SHA-256 object format, so the
40-hex short form 404s). The two DOIs (`10.1007/BF02384375`, `10.1112/jlms/s2-32.3.497`) returned
HTTP 500 from `doi.org` in this check, so they are not verified here. The bibliographic entries
for Hayman 1960, Hayman–Lingham 2018 Problem 2.6, Lewis–Rossi–Weitsman 1984 and Wu 1985 were not
re-verified against the publications.

## Items for the human owner of #8514

1. The PR is marked `awaiting-author`; check what it is waiting for.
2. `erdos_514.variants.length_bound` rests on a reading of "estimated in terms of $M(r)$" that the
   page does not make precise; keep it labelled as a variant.
3. Confirm the DOIs and the Hayman and Wu citations before the PR leaves review.
4. This PR's `[Be26]` links to our repository at the SHA-256 commit; that repo's later PRs
   (#44, #55 and others) are unrelated to the statements.

Nothing here claims a solution of any open part of Erdős 514.
