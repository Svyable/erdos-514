# Simultaneous Galois–Tukey coding for entire-function growth

2026-12-08. Sven Hardy Benson research, with material ChatGPT assistance.
This is an additional deduction from the existing cardinal and function-side
threshold work, not a new proof of a classical analytic theorem. Lean
certification is pending CI, and historical priority is not asserted.

Let E be the transcendental entire functions and P the real comparisons
diverging to positive infinity. Let S(f,Φ) mean sustained success on an
escaping path, and W(f,Φ) mean arbitrarily large quotient on an escaping
path on which |f| tends to infinity. On N^N write g ≤* h for eventual
domination and g <∞ h for strict inequality infinitely often.

## Theorem

There exist four maps A:E→N^N, B:N^N→P, C:N^N→E, D:P→N^N such that
simultaneously for all f, h, g, Φ,

    A(f) ≤* h    implies S(f,B(h)),
    A(f) <∞ h    implies W(f,B(h)),
    S(C(g),Φ)    implies g ≤* D(Φ),
    W(C(g),Φ)    implies g <∞ D(Φ).

Thus the *same* maps exhibit both Galois–Tukey equivalences. The earlier
four cardinal identities are numerical consequences; they do not alone
assert a simultaneous pair of morphisms. This result does not claim
pointwise equivalence, inverse maps, or Borel/continuous choices.

## Proof

The established strong and weak upper reductions give codes s(f), w(f).
For strong success, any eventual bound k of s(f) gives S(f,step(k)).
For weak success, w(f)<∞h gives W(f,step(hull(h))). Define
A(f)=max(s(f),w(f)) pointwise and B(h)=step(hull(h)), with
hull(h)(n)=sum_{j≤n}h(j). The hull dominates h pointwise; this proves
both forward implications with one comparison construction.

For the reverse maps let C(g) be the sum of a single localized spike
family with envelope g. The same choice works for every Φ. Define
D(Φ)(n)=max(threshold(Φ,exp(n^n)),threshold(Φ,exp((n+1)^(n+1)))),
using the existing integer threshold choice (no monotonicity of that
choice is assumed). The discrete envelope and finite order along
asymptotic paths imply, by threshold_ge_of_strong_success, that
S(C(g),Φ) forces g≤*threshold(Φ,exp(n^n))≤*D(Φ).

If g<∞D(Φ) fails, then eventually D(Φ)(n)≤g(n), hence the shifted
threshold is eventually bounded by g. For every admissible path for
C(g), put n=floor(|γ(t)|), x=n+1. The spike at radius n gives
M_C(g)(|γ(t)|)≥g(n) for n≥2, by the maximum-modulus principle.
Finite order along the path gives eventually |C(g)(γ(t))|≤exp(x^(x-1)).
The comparison is at least exp(x^x), so the quotient is nonnegative
and at most 1/x, tending to zero. This contradicts W(C(g),Φ).
Consequently W implies g<∞D(Φ). QED.

The formalization extracts the eventual-zero proof for a fixed spike
family, then combines the two forward and two reverse implications.
It introduces no analytic axiom, and uses the same Lean definitions
as the existing cardinal and dual results. The prior literature on
Galois–Tukey reductions is credited in FunctionSideThresholds.md.
A targeted public search did not establish a distinct antecedent for
the simultaneous four-map formulation, but that does not establish
historical priority. Do not add to Palomar until independently replayed
and the exact publication scope and authorship record are reviewed.
