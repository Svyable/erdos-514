# One comparison for a batch of entire functions

Working note by Sven Hardy Benson, AI-assisted. “Benson bridge” is a project nickname for the proof move, not a claim of naming priority. This is a follow-up to [Palomar #000076](https://palomar-registry.org/entry?id=PALOMAR-2026-12-08-000076&version=1), not part of that registration.

## Exact problem

A comparison Φ:ℝ→ℝ diverges to +∞. It *serves* a transcendental entire function with intermittent success if there exists an escaping continuous path along which |f| tends to infinity and |f|/Φ(M_f) is unbounded at arbitrarily late times. Sustained success instead means that the quotient tends to infinity. A batch menu must choose **one** Φ after seeing the whole batch; the path can be chosen separately for each function. Quantifiers: ∃ menu, ∀ batch, ∃ Φ in the menu, ∀ f in the batch, ∃ path. Allow repetitions, and take a nonzero batch-size cap λ.

Write x ≤* y for eventual coordinatewise inequality on ω^ω. For h∈ω^ω and a batch W⊆ω^ω, “h avoids W” means h ≰* w for every w∈W. Let K_λ be the class of subsets of ω^ω coverable by at most λ sets bounded under ≤*. A union of λ such sets is contained in the union of λ principal cones {h:h≤*w}; the converse holds using the very same cones.

**Theorem (intermittent batches).** A fixed menu of size ≤μ can serve every batch of size ≤λ exactly when there is a set H⊆ω^ω of size ≤μ outside K_λ. In particular, writing u_λ for the least possible menu size where it exists,
- 1≤λ<𝔟: u_λ=𝔟.
- 𝔟≤λ<𝔡: λ⁺≤u_λ≤𝔡; the value is exactly 𝔡 if λ⁺=𝔡.
- λ≥𝔡: no universal menu exists, regardless of its cardinality.

The formula in the middle interval is exact as a reduction to the bounded-set covering question; the displayed bounds do not resolve all values of u_λ there.

## Proof of the bridge

At source revision cf5ab5929564083cd456ed911a1d8f297a1ba91d002bdb632abea6ace6b68e10, [TukeyThreshold.lean](https://github.com/Svyable/erdos-514/blob/cf5ab5929564083cd456ed911a1d8f297a1ba91d002bdb632abea6ace6b68e10/Erdos514/TukeyThreshold.lean) has the two directed maps used here.

1. For each transcendental entire f, choose an integer code θ_f with the property of `weak_success_of_frequently`: if h ≰* θ_f, then the single comparison stepComparison(hull h) serves f intermittently. To serve a batch F using a given H∉K_λ, choose h∈H outside all the cones below θ_f for f∈F; the same comparison now serves all members. The comparisons may coincide, so the menu size is at most |H|.
2. Conversely, map each comparison Φ in a universal batch menu to its shifted threshold h_Φ. If this set of codes were covered by cones with tops W, take one entire witness f_w for each w using `eventual_zero_of_dominated`. That theorem guarantees that **every** Φ with h_Φ≤*w fails on the same f_w. The batch {f_w:w∈W} therefore defeats the menu, contradiction. No interchange of the two existential choices is used.

If λ<𝔟, every family of λ cone tops has a common eventual upper bound. Hence K_λ is exactly the bounded ideal, and the least set outside it has size 𝔟. For λ≥𝔟 a set of size ≤λ is covered by its own cones. If λ<𝔡, no λ cone tops dominate ω^ω; a fixed dominating set D of size 𝔡 contains an h avoiding those tops: take g avoiding them and then h∈D with g≤*h. If λ≥𝔡, a dominating set of tops covers all of ω^ω.

## Mixed batches (sustained plus intermittent)

Let the caps be κ≥1 for sustained jobs and λ≥0 for intermittent jobs. A universal menu exists exactly when κ<𝔟 and λ<𝔡. When it exists, its least size is 𝔡. For each batch, bound the sustained codes by g₁; choose a g₂ avoiding all the intermittent codes; dominate max(g₁,g₂) from one fixed dominating menu of size 𝔡. The hull of that choice still dominates the sustained codes and supports the intermittent step comparison from part 1. The sustained singleton case gives the lower bound 𝔡; the strong and weak resisting-family equalities rule out κ≥𝔟 and λ≥𝔡 respectively. Empty batches of either type are allowed.

This does **not** assert a common path. For e^z and e^(−z) there is no path on which both moduli tend to infinity, since their product is identically one. Both functions are transcendental entire.

## Verification and prior art

The proof above is a mathematical consequence of the directed maps in the source, not a new analytic envelope construction. The abstract batch lift is supplied in the sibling Lean file. Lean 4.35.0-rc2 accepted all three declarations with warnings as errors and no axioms; replay with `lean -DwarningAsError=true research/batch-bridge/BatchBridge.lean`. The entire-function instantiation and cardinal corollaries are written here, not part of that Lean check. The combinatorial technique is the standard Galois–Tukey comparison of relational systems (see [Brendle, Hrušák and Parente](https://arxiv.org/abs/2410.18595) for a different application). This is a targeted search, not an originality finding.

**Next question:** for 𝔟≤λ<𝔡 and λ⁺<𝔡, when can an H of size λ⁺ escape every λ-cone cover? A sufficient condition is that H has size λ⁺ and meets each principal cone in at most λ elements. Search strongly unbounded families and forcing models before treating this as an open set-theoretic problem.
