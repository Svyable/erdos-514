# Universal maximum-modulus length envelopes: power and cardinal thresholds

2026-12-06. New research deductions from the classical weighted escape theorem. Proofs below are mathematical arguments, not yet Lean-certified; historical novelty remains unestablished.

## Definitions and prior art

For a locally rectifiable escaping path parametrized by arclength on [0,∞), let Lγ(r) be the Lebesgue measure of {t≥0: |γ(t)|<r}, including returns. Let M_f(r) be the circle maximum modulus. A superpolynomial path additionally has |f(γ(t))|/|γ(t)|^n→∞ for every integer n≥0.

The classical Lewis–Rossi–Weitsman theorem (1984), Theorem 1, as quoted in Wu (1985), Theorem B, yields for every transcendental entire f one superpolynomial escape path with finite weighted arclength for every positive exponent. As in research/PathLength5141115.md, this yields Lγ(r)=o(M_f(r)^ε) for all ε>0, on the same path. Chojecki (2026), Theorem 1, explicitly gives the first-hit big-O bound. Sources:

- https://doi.org/10.1007/BF02384375
- https://doi.org/10.1112/jlms/s2-32.3.497
- https://www.ulam.ai/research/erdos514.pdf
- https://www.erdosproblems.com/514
- https://www.erdosproblems.com/1115
- https://doi.org/10.1070/SM1980v037n04ABEH001989

The fixed-comparison and dominating-number results in the existing repository concern LOWER bounds on |f(γ)| in 514(iii), not UPPER bounds on path length in 514(ii). We address the latter. A targeted search found the antecedent weighted estimates, but not the following exact classifications; this is not an exhaustive priority search.

Throughout, envelopes H:[1,∞)→(0,∞) are finite-valued, with no regularity assumed. Call H weak if it does not eventually dominate any positive power up to a positive constant. Equivalently liminf log H(x)/log x ≤0. Call H subpower if H(x)=o(x^ε) for every ε>0. Every subpower envelope is weak. Define an envelope menu to be universal if for each transcendental entire f some H in the menu and a superpolynomial escape path satisfy Lγ(r)=O(H(M_f(r))). Little-o universality is defined analogously.

## Lemma 1: radial lower bound

For any escaping arclength path and r>|γ(0)|, the first hit τ of the circle of radius r exists by continuity and escape. All t∈[0,τ) contribute to Lγ(r), and the endpoint distance is at least r-|γ(0)|. Therefore Lγ(r)≥τ≥r-|γ(0)|. The identical lower bound holds for the length to the first hit. No assumption about f is used.

## Lemma 2: arbitrarily long polynomial-growth windows inside the log-square class

Given ANY sequence R_n≥1 (n≥1), construct
    a_k = 2^(-k) exp(-k²) min({1} ∪ {R_j^(-k): 1≤j<k}),
    f(z) = Σ_{k≥1} a_k z^k.
All a_k are strictly positive; the coefficient bound implies locally uniform absolute convergence by the root test. Hence f is entire and transcendental. For r≥0, positivity implies M_f(r)=f(r). This is continuous, strictly increasing from zero to infinity, so has an inverse s(x) on positive x. The positive real ray is arclength-parametrized and superpolynomial: f(r)/r^n≥a_{n+1}r→∞.

For 1≤r≤R_n, k≤n implies a_k r^k≤2^(-k)r^n; k>n implies a_k r^k≤2^(-k) because R_n occurs in its coefficient minimum. Summing gives
    M_f(r) ≤ r^n.
For every r≥1, completing the square gives
    a_k r^k ≤ 2^(-k) exp((log r)²/4).
Summing yields log M_f(r)≤(log r)²/4. In particular f has order zero and belongs to the classical Hayman log-square class. (The ray here is explicit, so no ray theorem is needed.)
For 1≤x≤R_n^n, apply M_f(x^(1/n))≤x to obtain s(x)≥x^(1/n).

## Theorem A: exact single-envelope classification

For any H as above the following are equivalent:
1. H is universal for full-disc path length (even if the path need only escape spatially in the negative direction).
2. H is little-o universal on superpolynomial escape paths.
3. There exist c,α>0 with H(x)≥c x^α eventually.
4. liminf_{x→∞} log H(x)/log x>0.

(3) implies (2) by the classical weighted escape path and its simultaneous little-o power bounds; (2) implies (1). The equivalence of (3) and (4) follows by taking logarithms and, if necessary, reducing the exponent. For the converse suppose H is weak. For each n≥1 choose x_n≥exp(2n²) with H(x_n)≤x_n^(1/(2n)). This is possible by weakness (failure of eventual lower bound with c=1). Take R_n=x_n^(1/n) in Lemma 2. At s_n=M_f^{-1}(x_n), one has s_n≥x_n^(1/n)≥exp(2n). For every escaping arclength path, Lemma 1 gives for all sufficiently large n:
    Lγ(s_n)/H(M_f(s_n)) ≥ (s_n-|γ(0)|)/H(x_n)
                           ≥ (1/2) x_n^(1/(2n))
                           ≥ (1/2) exp(n) →∞.
The same sequence works for every path (the initial cutoff can depend on the path). This proves the stronger failure of any O bound, even for first-hit length, on a function WITH a straight superpolynomial escape ray and with log M_f(r)≤(log r)²/4. The obstruction is radial, not a detour obstruction.

Lean status (2026-12-15, draft PR #104): `research/EnvelopeWindows.lean` checks the radial part of this converse. `theoremA_radial_divergence` builds x_n and R_n=x_n^(1/n) from a weak H positive on (0,∞), takes s=M_f^{-1} for the resulting f, and proves (s(x_n)-c)/H(x_n)→∞ for every constant c. Lemma 1 is now checked too, for arc-length paths γ:ℝ→ℂ on [0,∞) in the `Erdos514.PathLength` convention: `radial_length_lower_bound` gives |{t≥0: |γ(t)|<r}| ≥ r-|γ(0)| and `sub_norm_le_of_le_norm` gives the first-hit form. `theoremA_not_length_bound` combines them: for every such γ and every real C, eventually C·H(M_f(s_n)) < |{t≥0: |γ(t)|<s_n}|, with M_f(s_n) the positive-ray series, which `isGreatest_norm_entire_sphere` identifies as the circle maximum. `theoremA_not_firstHit_bound` is the first-hit version. Still open in Lean: the forward direction (3)⇒(2), which needs the classical weighted escape path; the equivalence (3)⇔(4); a single packaged statement of the equivalence; and all of Theorem B. Theorem A remains partial in Lean. The six new declarations were axiom-audited locally (propext, Classical.choice, Quot.sound only). CI elaborates them and greps for placeholders, but their `#print axioms` lines wait on a workflow edit (43 to 49 audit groups) that the push token cannot make.

Lean status update (2026-12-16, draft PR #104): (3)⇔(4) is now checked. `theoremA_three_iff_eventually_log_ratio` proves, for H eventually positive, (3) ⇔ ∃β>0 with log H(x)/log x ≥ β eventually. `theoremA_three_iff_four` states (4) as a genuine liminf in `EReal` (a complete lattice, so no junk values) and proves (3) ⇔ liminf_{x→∞} log H(x)/log x > 0. `weak_iff_liminf_nonpos` records that weakness is exactly liminf ≤ 0. `theoremA_converse_of_liminf_nonpos` packages the converse as one statement: from H positive on (0,∞) with liminf ≤ 0 it produces positive radii R such that f = `entire R` is entire and not a polynomial, `series R` is the circle maximum with log M_f(r) ≤ (log r)²/4, and radii s_n → ∞ at which, for every arc-length path and every constant C, both the full-disc and the first-hit length eventually exceed C·H(M_f(s_n)). The earlier workflow-scope remark above is obsolete: CI now audits all 53 declaration groups. Still open in Lean: the forward direction (3)⇒(2), which needs the classical weighted escape path; hence a full packaged equivalence of (1)–(4); and all of Theorem B. Theorem A remains partial in Lean.

Lean status update (2026-12-16, draft PR #104, second): (3)⇒(2)⇒(1) is now checked relative to the weighted escape path, which enters as an explicit hypothesis. `littleO_of_power_bounds` is the analytic core: if M→∞, H(x)≥c·x^α eventually, and L(r)≤δ·M(r)^ε eventually for every ε,δ>0, then L(r)≤δ·H(M(r)) eventually for every δ>0. `norm_le_circleMax_disk` and `tendsto_circleMax_of_escape` are ports of `Erdos514.PathLength.norm_le_maxModulus_disk` and `maxModulus_tendsto_of_escape` to the inline circle maximum ⨆_{|z|=r}|f z|. `theoremA_three_imp_two_of_weightedPath` takes H with (3) and a hypothesis hW, the weighted escape path for every transcendental entire f, and proves (2): every such f has an arc-length superpolynomial escape path with |{t≥0: |γ(t)|<r}| ≤ δ·H(M_f(r)) eventually, for every δ>0. `theoremA_three_imp_one_of_weightedPath` gives (1), the O-bound with constant 1. hW is stated with the root definitions unfolded. It has exactly the type of the conclusion of `Erdos514.ShortAscent.erdos514_ii_of_sublevel` (root, Lean v4.35, conditional on roadmap L15 `SublevelSimplyConnected`) and of `Erdos514.TauL15.erdos514_ii` (the Lean v4.36 package `experiments/tauceti-l15`, which discharges L15 with Tau Ceti). Why a hypothesis and not a port: the only non-root input of the Tau Ceti route is `TauCeti.isSimplyConnected_of_filledHull_subset` (Rudin, Thm 13.11, as formalised in Tau Ceti). Porting it is L15 work, which another worker owns, and it is not a small copy. Still open in Lean: an unconditional (3)⇒(2) inside the v4.35 root, which needs L15 (or the weighted escape path) there. In the v4.36 package it would amount to applying `theoremA_three_imp_two_of_weightedPath` to `Erdos514.TauL15.erdos514_ii`, but that composition is not built or checked yet. Also open: hence a full unconditional packaged equivalence of (1)–(4), and all of Theorem B. The five new declarations were axiom-audited locally (58 groups, all propext, Classical.choice and Quot.sound). CI elaborates them and runs the placeholder grep, but their `#print axioms` lines wait on a workflow edit (53 to 58 audit groups) that the push token cannot make. A local check (not committed) built the root chain to `Erdos514.ShortAscentAssembly` with Lean v4.35.0-rc2 and confirmed that `theoremA_three_imp_two_of_weightedPath H h3 (Erdos514.ShortAscent.erdos514_ii_of_sublevel hL15)` typechecks against the root definitions `IsArcLengthParam`, `IsPathToInfinity`, `lengthInDisc` and `maxModulus`.

The conclusion also holds for a fixed-start path and the first-hit length convention: the upper bound follows from full-disc length, and the lower proof already uses first-hit length.

## Theorem B: exact dominating-number threshold for weak menus

Let 𝔡 be the least size of a family D⊆ℕ^ℕ such that every g:ℕ→ℕ is eventually bounded by some h∈D. The minimum cardinality of a universal menu consisting solely of weak envelopes is exactly 𝔡. Moreover the upper bound can be realized by nondecreasing divergent subpower envelopes, with little-o rather than O universality. The lower bound holds even for arbitrary oscillatory weak envelopes, and one order-zero entire f with a straight superpolynomial ray defeats the entire smaller menu.

### Lower bound

Let F be a family of weak envelopes with |F|<𝔡. For every H∈F and n≥1 choose a witness x_{H,n}≥exp(2n²) with H(x_{H,n})≤x_{H,n}^(1/(2n)), and define h_H(n)=ceil(x_{H,n}). Since {h_H:H∈F} is not dominating, there exists g:ℕ→ℕ such that for every H∈F, g(n)>h_H(n) for infinitely many n. (Indexing ℕ from 1 makes no difference.) Set
    R_n = max(g(n), ceil(exp(2n²)))^(1/n).
Use Lemma 2 for this one sequence R_n. Whenever g(n)>h_H(n), x_{H,n}≤R_n^n, so s_{H,n}=M_f^{-1}(x_{H,n})≥x_{H,n}^(1/n). The preceding proof gives, for every escaping path, on this infinite subsequence
    Lγ(s_{H,n})/H(M_f(s_{H,n}))≥exp(n)/2.
Consequently the limsup is +∞ for every H and every path, simultaneously for the same f. No monotonicity of H is necessary. This proves the lower bound for weak menus, including every countable menu.

### Upper bound

Take a dominating family D of size 𝔡. Replace each h by an integer-valued strictly increasing majorant b_h with b_h(n)≥ceil(exp(n²)) and b_h(n)≥h(n). For x≥1 let
    k_h(x)=max({1}∪{n≥1:b_h(n)≤x}),
    P_h(x)=x^(1/k_h(x)),
    H_h(x)=sup_{1≤y≤x} P_h(y).
These are finite: 1≤P_h(y)≤y. H_h is nondecreasing. Since k_h(x)→∞, P_h is subpower, and its nondecreasing envelope H_h is also subpower: for any ε>0, eventually P_h(y)≤y^(ε/2), so H_h(x)≤max(C,x^(ε/2)) for some finite C. For x≥b_h(1), k_h(x)≤sqrt(log x), thus P_h(x)≥exp(sqrt(log x))→∞. Hence H_h diverges.

Given transcendental entire f, take a classical weighted escape path with all little-o power bounds. The maximum modulus M_f is continuous, strictly increasing on r≥0 and unbounded (maximum principle and Liouville), with an inverse for x≥max(1,M_f(0)). Define A(x)=Lγ(M_f^{-1}(x)) on that tail, extended by zero elsewhere on [1,∞). It is finite by spatial escape. For every n choose an integer threshold q(n)≥1 such that
    A(x)≤x^(1/n)/n for x≥q(n).
This follows from A=o(x^(1/n)). Choose h∈D eventually dominating q, so b_h(n)≥q(n) for all sufficiently large n. For x large put k=k_h(x); then k→∞ and x≥b_h(k)≥q(k). Hence
    A(x)/H_h(x)≤ A(x)/P_h(x)≤1/k_h(x)→0.
Substitute x=M_f(r) to obtain little-o universality for a menu of size at most 𝔡; the lower bound makes its cardinality exactly 𝔡. This also establishes the threshold for any class of menus between nondecreasing divergent subpower envelopes and all weak envelopes.

## Relation to 1115 and 514(iii)

Theorems A and B show that the radial and detour obstructions are distinct. Gol'dberg–Eremenko's 1115 example needs detours to obstruct O(r) and can be very slowly growing. Our examples already have Lγ(r)=r on the positive ray, but defeat all prescribed weak maximum-modulus envelopes in a smaller-than-𝔡 menu. In fact on these examples the ray attains the universal radial lower bound; no more efficient choice of path can repair the failed modulus-only estimate. For comparison, 514(iii) concerns a lower bound on the value of f along a path. Its existing cardinal theorem is logically independent of the upper length-envelope theorem B, even though eventual domination appears in both.

Important boundary: this does not classify bounds of the form r H(M_f(r)), or bounds jointly depending on r and M_f(r), and does not construct the Gol'dberg–Eremenko counterexample. It does not settle optimal length for any particular function beyond the constructed radial examples. The exact maximum-modulus-only threshold is a different question from Hayman's log-square growth threshold for guaranteeing linear paths.

## Formalization and falsification

1. Implement first-hit radius lower bound, using existing 1115 geometry and PathLength endpoint/measure lemmas.
2. Build positive-coefficient power series with bounds in Lemma 2 using finite minima and summability. Prove exact circle maximum on positive ray, strict increase, continuity and unboundedness; prove inverse witness existence by IVT.
3. Prove weak-envelope witnesses with explicit frequent/eventual quantifiers instead of real liminf junk values.
4. Formalize the lower bounds A/B unconditionally. Use the existing dominating-number API for the menu argument, with arbitrary weak envelopes (no hidden monotonicity).
5. Formalize upper bounds conditional on WeightedEscapeExistence, using the independently CI-audited little-o reduction, then discharge that existence theorem separately.
6. Check every quantifier, indexing and positivity; require standard-axiom audit and independent replay before labeling machine verified. Run broader literature search and obtain specialist review before claiming priority.

No new historical priority, proof of the LRW theorem, or independent kernel certification is asserted here.

Lean status update (2026-12-16, draft PR #104, third): the comparison step of the Theorem B upper bound is checked in `research/EnvelopeWindows.lean`, for one strictly increasing b : ℕ → ℕ (a single member of the menu). `menuIndex b x` is k_b(x) = max({1} ∪ {n ≥ 1 : b(n) ≤ x}), computed with `Nat.findGreatest` over ⌊x⌋₊, and `menuPower b x` is P_b(x) = x^(1/k_b(x)). `le_menuIndex` proves that b(m) ≤ x implies m ≤ k_b(x). `menuIndex_spec` proves b(k_b(x)) ≤ x once x ≥ b(1). `tendsto_menuIndex` proves k_b → ∞. `menuPower_le_rpow` proves that P_b is subpower: for every ε > 0, eventually P_b(x) ≤ x^ε. `tendsto_div_menuPower` takes A ≥ 0 with A(x) ≤ x^(1/n)/n for x ≥ q(n), n ≥ 1, and q(n) ≤ b(n) eventually, and proves A(x)/P_b(x) → 0. Not yet in Lean: the nondecreasing hull H_b(x) = sup_{1≤y≤x} P_b(y) and its divergence (this needs b(n) ≥ exp(n²)); extracting the thresholds q from A = o(x^(1/n)); the substitution A = Lγ ∘ M_f^{-1}, which needs the weighted escape path; the dominating-family/𝔡 cardinal packaging; and the whole Theorem B lower bound. Theorem B remains open in Lean. The five new declarations were axiom-audited locally (63 groups, all propext, Classical.choice and Quot.sound). CI elaborates them and runs the placeholder grep, but their `#print axioms` lines are commented out until someone with `workflow` scope changes the count in `envelope-windows.yml` from 58 to 63.

Lean status update (2026-12-17, draft stacked on #104): the elementary core of the Theorem B upper bound is checked in `research/EnvelopeWindows.lean`, with the length function abstracted as A. `menuHull b x` is H_b(x) = sup_{1≤y≤x} P_b(y) (`sSup` of the image of [1,x]; 0 for x < 1). `monotone_menuHull` proves H_b nondecreasing on ℝ. `menuHull_le_rpow` proves H_b subpower (for every ε > 0, eventually H_b(x) ≤ x^ε), via `menuPower_le_self` (P_b(y) ≤ y on y ≥ 1). `exp_menuIndex_le_menuPower` proves P_b(x) ≥ exp(k_b(x)) once x ≥ b(1), assuming b(n) ≥ exp(n²); hence `tendsto_menuPower_atTop` and `tendsto_menuHull_atTop` (H_b → ∞). `tendsto_div_menuHull` upgrades the comparison step to A = o(H_b). `exists_menuThreshold` extracts integer thresholds q(n) with A(x) ≤ x^(1/n)/n for x ≥ q(n) from A = o(x^(1/n)) for every n ≥ 1 (Mathlib `IsLittleO`). `menuMajorant h` is b_h(n) = ∑_{i≤n}(h(i) + ⌈exp(i²)⌉ + 1): strictly increasing, ≥ h, ≥ exp(n²). `theoremB_upper_core` packages these: for any dominating family D : ι → ℕ → ℕ (every g : ℕ → ℕ is eventually bounded by some D i), the menu i ↦ H_{b_{D i}}, indexed by the same ι (so of size at most #ι), consists of nondecreasing, divergent, subpower envelopes, and every nonnegative A with A = o(x^(1/n)) for all n ≥ 1 has A/H → 0 for some member H. Not yet in Lean: the substitution A = Lγ ∘ M_f⁻¹ (needs the weighted escape path, the same hypothesis hW as in Theorem A's (3)⇒(2), plus the inverse of the true maximum modulus); the cardinal statement with `dominatingNumber`; and the whole Theorem B lower bound. Theorem B remains open in Lean. The eight new `#print axioms` lines were checked locally with Lean v4.35.0-rc2 and the pinned Mathlib: 71 groups, all propext, Classical.choice and Quot.sound, no sorry.

Lean status update (2026-12-21): the unconditional Theorem B lower bound is now checked in `research/EnvelopeWindows.lean`. The file already contained the cardinal restatement `theoremB_upper_cardinal` of the abstracted upper-bound core (menu of size `dominatingNumber` for nonnegative `A = o(x^(1/n))`). For the lower bound: `mk_mem_dominatingSizes` and `not_dominating_of_mk_lt` show that a family of integer sequences indexed by a type of cardinality strictly less than `dominatingNumber` is not dominating; `exists_frequently_lt_of_not_dominating` extracts `g` that frequently strictly exceeds every member. Witness sizes are `familySize F hweak i n = ⌈x_{i,n}⌉₊`. Simultaneous radii are `familyRadius g` (`R_n = max(g n, exp(2 n²))^(1/n)` for `n ≥ 1`, and `R_0 = 1`). On a frequent window index, `weakPoint_le_familyRadius_pow` puts `x_{i,n}` in the window, and `familyInverseRadius_window` reuses the Theorem A inequalities `s ≥ x^(1/n) ≥ exp(2n)`. `tendsto_familyInverseRadius_atTop` gives `s_{i,n} → ∞` from the Gaussian inverse, independently of the window. `theoremB_lower_ratio_frequently` records that the radial ratio is frequently arbitrarily large. `theoremB_lower_not_length_bound`, `theoremB_lower_not_firstHit_bound` and `theoremB_lower_path_frequently` give the full-disc and first-hit failures on those indices, for every arc-length path and every constant `C`. `theoremB_lower_of_not_dominating` packages the construction from a frequently escaping `g`. `theoremB_lower_core` takes positive weak envelopes and `Cardinal.mk ι < dominatingNumber`. `theoremB_lower_cardinal` is the `liminf ≤ 0` form, via `weak_iff_liminf_nonpos`. No monotonicity of the envelopes is assumed. Still open in Lean: the substitution `A = Lγ ∘ M_f⁻¹` in the Theorem B upper bound (needs the weighted escape path, the same remaining wall as unconditional `(3)⇒(2)` inside the v4.35 root); hence the exact identification that the least size of a universal weak menu is `dominatingNumber`. This does not settle Erdős #514. The twenty new `#print axioms` lines were checked locally with Lean v4.35.0-rc2 and the pinned Mathlib: 93 groups, all propext, Classical.choice and Quot.sound, no sorry.
