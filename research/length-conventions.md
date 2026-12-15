# A first-hit bound does not bound total disk visits

This is a counterexample to a comparison of path-length conventions, not a
counterexample to either Erdős problem. The same path can be used with the
finite-order entire function exp(z). A straight positive ray still gives exp
a linear total-disc path, so the existential assertion in 1115 is not being
refuted by this example.

Start at 0 and move on the nonnegative real axis at unit speed. For each n≥0:
on first reaching Rₙ=4ⁿ, go back to aₙ=2ⁿ, return to Rₙ, then advance toward
Rₙ₊₁. The zero-length turn at n=0 does nothing. Each compact time interval
contains only finitely many turn points, and additivity of variation across
these points gives exact arc-length parametrization. The path escapes since
the future troughs tend to infinity. Along it |exp(z)| tends to infinity
faster than every power of |z|.

**First hit.** For r>0 the first-hit time is exactly
T(r)=r+2∑_{4ⁿ<r}(4ⁿ−2ⁿ). The strict cutoff matters at a peak: the turn
happens after its first hit. If m is the largest index with 4ᵐ<r,
∑_{n≤m}4ⁿ < (4/3)r, so T(r) ≤ (11/3)r at all radii (including the
empty-sum case).

**Total visits.** For any m≥1, put r=4ᵐ. The first traversal contributes r.
Each later backtrack with m≤n<2m has Rₙ≥r and aₙ≤r/2, so the two visits
contribute 2(r−aₙ)≥r in disjoint time intervals. Endpoints at radius r have
zero time measure. Thus L(4ᵐ)≥(m+1)4ᵐ, ruling out O(r). In fact, the exact
formula is L(r)=r+2∑_{n≥0} max(0,min(r,4ⁿ)−2ⁿ), a finite sum at each r.

The companion Lean file verifies the natural-number certificates at peak radii:
3T(4ᵐ)≤5·4ᵐ and the subtotal of the m later visits is ≥m·4ᵐ.
It intentionally does not yet implement real piecewise-linear interpolation,
the arc-length parameter proof, or the link to `lengthInDisc`. The all-real
proof above is separate.

    lake env lean research/LengthConventionWitness.lean

**Upstream implication.** Do not use an upper bound on first-hit length to
discharge an all-visits upper bound, or a total-visits lower bound as a
first-hit lower bound. Compare the exact 1115 model in
[Svyable/erdos-1115](https://github.com/Svyable/erdos-1115/blob/1c2e02973dd4cd52e42043c52fed9bbbbed9d05a/Erdos1115/Statement.lean)
and [Formal Conjectures #8514](https://github.com/google-deepmind/formal-conjectures/pull/8514).
Keep the regression in the research repo until the interface proofs are checked.
