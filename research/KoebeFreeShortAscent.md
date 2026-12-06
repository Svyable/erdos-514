# A Koebe-free local derivative bound and short-ascent reduction

2026-12-06. Written proof proposal, not Lean-certified or independently reviewed. This replaces the Koebe-quarter normalization in [ShortAscentAnnularArea.md](ShortAscentAnnularArea.md) by the very same injective area formula used later in that note. It uses neither a global logarithm lift, Rouché's theorem, a Bloch theorem, nor a Hardy-space estimate. Constants are deliberately nonoptimal. No novelty or priority claim.

## 1. Local logarithmic derivative estimate from area alone

**Lemma.** Let F be injective and holomorphic on the open unit disk and let w be omitted by F. Then for every |z|<1,

    |F'(z)/(F(z)-w)| <= 16/(1-|z|).

Proof. Put h=F'/(F-w), holomorphic since F-w has no zeros. Fix z_0 in the disk and 0<R<1-|z_0|. On the compact closed disk |z-z_0|<=R, maximize the continuous nonnegative quantity

    (R-|z-z_0|)|h(z)|.

If the maximum is zero then h(z_0)=0, and the desired bound at z_0 is trivial. Otherwise a maximizer a is interior. Write d=R-|a-z_0|>0 and m=|h(a)|>0. For |z-a|<=d/2 the triangle inequality gives R-|z-z_0|>=d/2, so maximality yields

    |h(z)| <= 2m.

For every z in this smaller disk, the line segment from a to z is contained there. Differentiating the real function log|F(a+t(z-a))-w| along the segment gives

    d/dt log|F(a+t(z-a))-w| = Re(h(a+t(z-a)) (z-a)).

Thus the absolute change of the real logarithm is <=2m|z-a|<=md. No complex logarithm branch is needed. Set s=|F(a)-w|>0. The image of the smaller open disk lies in the closed annulus

    s exp(-md) <= |u-w| <= s exp(md).

The injective conformal area formula (the real Jacobian determinant is |F'|^2) now gives, with planar area dA,

    integral_{|z-a|<d/2} |h(z)|^2 dA(z)
      = integral_{F({|z-a|<d/2})} |u-w|^(-2) dA(u)
      <= integral_{s exp(-md)<=|u-w|<=s exp(md)} |u-w|^(-2) dA(u)
      = 2*pi*log(exp(2md))
      = 4*pi*md.

The holomorphic mean-value formula for h on each circle centered at a, followed by Cauchy–Schwarz and integration in the circle radius, gives the reverse bound

    integral_{|z-a|<d/2} |h(z)|^2 dA(z) >= pi*(d/2)^2*m^2.

Combining and dividing by the positive pi*md proves md<=16. By the original maximization, R|h(z_0)|<=md<=16. Let R increase to 1-|z_0|. This proves the lemma.

Every use of area is over a bounded annulus avoiding w; no global finiteness of the logarithmic derivative energy is assumed. Injectivity is essential to the area upper bound.

## 2. Replace the first-half estimate in the annular proof

Let F map the unit disk conformally onto a proper simply connected plane domain D, with F(0)=a_0. Choose w outside D with s_0=|a_0-w|>0. For 0<=r<=1/2 the lemma gives |h(r exp(i theta))|<=32. The same real-log differentiation shows

    |F(r exp(i theta))-w| <= s_0 exp(32r),
    |F'(r exp(i theta))| <= 32 s_0 exp(32r).

Integrating, every first half-radius has length <=s_0(exp(16)-1), and

    |F(r exp(i theta))-a_0| <= s_0(exp(16)-1), 0<=r<=1/2.

Normalize H=(F-a_0)/s_0 and take R_0=exp(16)+1. This establishes exactly the initial bounded-image and bounded-length conditions of ShortAscentAnnularArea.md, without Koebe quarter or distortion.

For completeness, given a measurable good-angle set G of measure at least b>0 (b<=2*pi), choose R>R_0 with 2*pi*log(2)/log(R/R_0)<b/4. The annular crossing energy with metric 1_{R_0<|u|<R}/|u| gives that bound on the angular measure of rays of H reaching beyond R. For the rays remaining in |u|<=R, their outer-half lengths have squared bound by log(2) times the radial area energy of 1_{|u|<=R}; total angular energy is <=pi R^2. Choose L so pi R^2 log(2)/L^2<b/4. Both arguments are exactly sections 2-3 of the parent note: Cauchy–Schwarz on [1/2,1), then injective area change and polar integration.

Some angle in G avoids both exceptional sets; the normalized ray length is <=exp(16)-1+L. Choose w with s_0<=2 dist(a_0, boundary D), possible since D is proper and a_0 is interior. A finite-length ray has a finite endpoint in the boundary by completeness and continuity of the conformal inverse, as in the parent note. The resulting original length bound is

    length <= 2 (exp(16)-1+L) dist(a_0, boundary D).

For the application to the local ascent of an entire function, use the near-maximal good-angle set supplied by the Hall estimate proposed in [PR #34](https://github.com/Svyable/erdos-514/pull/34). The Hall proof is a separate dependency and is not proved here. For a fixed positive measure b the constant above is universal. The sublevel topology, Riemann map and boundary endpoint value remain required.

## 3. Formalization footprint and audit boundary

The replacement leverages the existing theorem Erdos514.ShortAscent.injective_area_budget in [Erdos514/ShortAscentArea.lean](../Erdos514/ShortAscentArea.lean).

Suggested separate Lean targets:

1. The weighted maximum lemma on a closed complex ball: existence of an interior maximizer when the maximum is positive, the factor-two bound on the half ball, and the comparison R*|h(z_0)|<=d*m.
2. The real logarithm-of-modulus segment derivative and its Lipschitz consequence for nonvanishing F-w.
3. The holomorphic disk mean-square lower bound (circle mean-value identity plus Cauchy–Schwarz and polar integration).
4. The radial inverse-square annulus integral and the conformal-to-real Jacobian identity. Then combine with the existing injective area budget to prove the local logarithmic derivative estimate.
5. Derive the first-half radial length estimate; feed it into the existing annular-area selection and, separately, the Hall argument.

This removes Koebe quarter from the proposed analytic dependency graph in addition to the Hardy maximal estimates already removed by the annular-area argument. It is not a proof of Riemann mapping, Hall, or the unconditional global path-length result. The local estimate itself still needs formalization and independent checking. No changes to Comparator, Palomar, upstream status, existing proofs or axioms.
