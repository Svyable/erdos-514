# Erdős Problem 514(iii)

An unconditional classical counterexample for the maximum-modulus comparison question, with a Lean 4 formalization of the earlier Hayman-based reduction and an explicit direct-construction formalization target.

## Results and verification status

| Result | Status |
| --- | --- |
| No fast path under Hayman's growth hypotheses | Lean proof imported from the supplied Palomar project; previously reported kernel/Comparator checked |
| Negative answer conditional on existence of a Hayman function | Lean proof imported |
| One explicit entire function defeating every positive power of the maximum modulus | Classical proof in the manuscript; full Lean proof outstanding |
| Counterexample for each prescribed divergent comparison function | Classical proof in the manuscript; Lean proof outstanding |

The classical result asserts that there is a single entire function \(f\), algebraically transcendental over \(\mathbb C[z]\), such that for every \(\varepsilon>0\) and every continuous path \(\gamma\) with \(|\gamma(t)|\to\infty\),

$$
\liminf_{t\to\infty}\frac{|f(\gamma(t))|}{M_f(|\gamma(t)|)^\varepsilon}=0,\qquad
M_f(r)=\max_{|z|=r}|f(z)|.
$$

The proof constructs \(f(z)=\sum_{n\ge1}\exp(\lambda_n((-1)^{n+1}z-n-1/2))\), where \(\lambda_0=0\) and \(\lambda_n=2n(n+1)(\lambda_{n-1}+n)\). Alternating semicircle bounds and a bounded imaginary axis obstruct every escaping path. For arbitrary prescribed \(\Phi\to+\infty\), choose the coefficients recursively to also defeat \(\Phi(M_f)\). The function may depend on \(\Phi\).

## Repository

- [Manuscript (LaTeX)](paper/erdos514.tex): self-contained proof, precise quantifiers, provenance and limitations.
- [Defs](Erdos514/Defs.lean): definitions ported from Formal Conjectures.
- [FastPath](Erdos514/FastPath.lean): original Hayman-based proofs.
- [Challenge](Challenge.lean) and [Solution](Solution.lean): matching Comparator statements and proofs. Challenge is intentionally a statement-only harness; it is not a proof artifact.
- [DirectConstruction](research/DirectConstruction.lean): explicit series, counterexample predicate and reduction from the predicate to the negative answer. This is a candidate module, not a verified existence proof.
- [Formalization roadmap](research/ROADMAP.md): remaining proof obligations and acceptance criteria.
- [Comparator configuration](comparator.json): checks the original reduction only.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and use the pinned toolchain and Mathlib manifest. From the repository root:

    lake exe cache get
    lake build
    lake env lean research/DirectConstruction.lean
    lake env lean research/Audit.lean
    lake comparator --config comparator.json

Comparator requires its bundled executables and bubblewrap on a supported system. Compile the paper with a standard TeX Live installation:

    cd paper
    pdflatex -halt-on-error -interaction=nonstopmode erdos514.tex
    pdflatex -halt-on-error -interaction=nonstopmode erdos514.tex

The present import has not been rechecked with the pinned Lean toolchain in the authoring runtime. CI results, when available, are evidence for the exact commit tested, not proof of the outstanding existence theorem.

## Provenance and scope

- [Erdős Problem 514](https://www.erdosproblems.com/514) and its [discussion](https://www.erdosproblems.com/forum/thread/514).
- W. K. Hayman, *On the growth of integral functions on asymptotic paths*, J. Indian Math. Soc. (N.S.) 24 (1960), 251–264.
- Hayman and Lingham, [Research problems in function theory](https://arxiv.org/abs/1809.07200), Problem 2.6.
- [April 28, 2026 alternating-exponential note](https://github.com/yuta0x89/ErdosProblems/blob/main/notes/514/erdos_514_third_question_forum_note.tex). The manuscript adapts this idea with fixed radii, an explicit integer recurrence, and a proof of algebraic transcendence.
- [Formal Conjectures PR #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514), from which the original formalization was ported via the supplied Palomar bundle.

No novelty, external endorsement, or registry acceptance is claimed. Parts (i) and (ii) and the quantifier variant in which a comparison function may be chosen after \(f\) are outside the scope of this work. The direct construction does not prove Hayman's exact existence statement.

Maintainer: Sven Hardy Benson. Research and formalization developed with AI assistance (Claude and ChatGPT). Apache-2.0; original definitions and ported proof credit the Formal Conjectures authors. Independent project, not affiliated with Google DeepMind or the Lean FRO.
