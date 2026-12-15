# Class-relative comparison thresholds

For a class 𝒞 of transcendental entire functions let

- u(𝒞) = least size of a menu of divergent comparisons Φ such that every f ∈ 𝒞 has
  a path γ to infinity and a menu member Φ with |f(γ(t))| / Φ(M(f, |γ(t)|)) → ∞;
- 𝔡(𝒞) = least size of a family of integer sequences eventually bounding every
  growth code n ↦ ⌊M(f, n)⌋, f ∈ 𝒞.

| Statement | Lean | Status |
|---|---|---|
| u(𝒞) ≤ 𝔡(𝒞) for every class | `RelativeThreshold.relUniversal_le_relDominating` | proved |
| u(𝒞) = 𝔡(𝒞) if members have finite order along asymptotic paths | `RelativeThreshold.relUniversal_eq_relDominating` | proved |
| one comparison works for all finite-order functions | `RelativeThreshold.single_comparison_finite_order` | proved |
| the hypothesis is necessary: positive-axis class has u ≤ 1 < 𝔡 = 𝔡(𝒞) | `PositiveAxis.hypothesis_necessary` | proved |

The full class gives back u₅₁₄ = 𝔡 (`SectorSpikes.exact_threshold_unconditional`), and
the small-menu theorem is the full-class case.

Upper bound: the inverse-growth step comparison of a cover member, combined with the
superpolynomial path of part (i) (Boas; Lewis–Rossi–Weitsman 1984; Wu 1985; Lean proof
by He). Lower bound: the threshold argument of `dominating_of_universal`, applied to
each member's own growth code. Sharpness: the series Σₖ exp(λₖ(z − k)) has nonnegative
Taylor coefficients, attains its maximum modulus on the positive axis, and with
λₖ ≥ log(g(k+1)+1) has growth code at least g; along the positive axis √ already
succeeds.

Reading: fast growth alone does not force large menus. What forces 𝔡 is growth
combined with smallness along every escaping path, as in the Hayman-type spike
functions.

How new: the finite-order collapse is a short corollary of part (i). The relative
theorem repackages the two known directions and is the natural general statement.
The sharpness example is elementary but shows the hypothesis is exactly the right one.
No prior work found linking 𝔟 or 𝔡 to entire-function growth; nearest set-theoretic
work on entire functions concerns Wetzel families (Erdős 1964; Schilhan–Weinert,
J. London Math. Soc. 2024, https://arxiv.org/abs/2310.19473).
