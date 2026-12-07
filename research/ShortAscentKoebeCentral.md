# A one-theorem central length bound from Koebe quarter

This is a proof route for the **central part** of Erdős 514(ii), not a Lean verification or a solution of (ii). It complements the [area-only route](https://github.com/Svyable/erdos-514/pull/69), rather than replacing the outer-tail energy or Hall estimate. It uses a single classical conformal theorem: Koebe quarter, no separate distortion theorem, good image circle, or Cauchy estimate.

## Exact statement and proof

Let F be holomorphic and injective on the open unit disk, and let w be omitted. Put a=F(0) and d=|a−w|>0. For every unit u, the radial image p(t)=F(tu), 0≤t≤1/8, has length at most d; in particular |p(t)−a|≤d on this whole interval.

1. At any v in the unit disk, set R=1−|v| and normalize the holomorphic injection on B(v,R) by
   G(ζ) = [F(v+Rζ)−F(v)]/[R F′(v)].
   Here F′(v)≠0 by holomorphic injectivity; G(0)=0 and G′(0)=1. Koebe quarter contains the disk of radius R|F′(v)|/4 about F(v) in F(B(v,R)). Since that disk cannot contain w, (1−|v|)|F′(v)|≤4|F(v)−w|.
2. For p(t) let Q(t)=|p(t)−w|². The real squared-norm chain rule gives Q′(t)=2 Re(conj(p(t)−w)p′(t)). By step 1, (1−t)Q′(t)≤8Q(t) for 0≤t≤1/8. Thus [(1−t)^8 Q(t)]′≤0. By monotonicity, Q(t)≤d²/(1−t)^8. This avoids differentiating either |p−w| or a logarithm.
3. Back in step 1, |p′(t)|≤4d/(1−t)^5≤4(8/7)^5 d<8d; the last inequality is 131072<134456. Integrating over [0,1/8], or applying the derivative-to-Lipschitz bound and summing over finite partitions, gives variation at most d. The displacement bound follows from variation.

For the affine normalized H=(F−a)/d used in the smooth energy argument, the whole central segment therefore has length at most 1 and |H(u/8)|≤1. Thus the outer-tail crossing estimate with starting radius at most 2 already suffices on this route; no generalized central cutoff is needed. If the normalized tail bound is (L/2)√(1+exp L), the total original length is at most d[1+(L/2)√(1+exp L)]. To splice the two bounds use additive variation at 1/8, or combine the two nonnegative speed integrals before applying the half-open variation lemma.

## Lean handoff and choice of route

The exact [ATLAS Koebe theorem](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Analysis/Complex/KoebeQuarter.lean#L2250-L2257) is a normalized unit-disk declaration with a proof body, on its [Lean 4.35.0 pin](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/lean-toolchain). No external source has been copied or added as a dependency. Check license, exact Mathlib compatibility, and the transitive axioms before any reuse. The current erdos-514 stable replay uses 4.35.0-rc2; the Tau Ceti branch uses a different pin. Tau Ceti's [Conformal.Koebe](https://taucetiproject.org/docs/TauCeti/Analysis/Complex/Conformal/Koebe.html) is the Riemann-mapping square-root step, not the quarter theorem. OpenAI's [DerivativeDistortion](https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/Analysis/StrictMeans/DerivativeDistortion.lean) provides a separate possible fallback: its upstream second-coefficient bound yields quarter by applying it to f and f/(1−f/w) for a normalized f omitting w, but that is unnecessary if the ATLAS declaration replays.

Recommended wiring: (1) prove the re-centering wrapper against an explicit normalized quarter hypothesis so it can be checked independently of the import; (2) use HasDerivAt.norm_sq, product differentiation and monotoneOn_of_deriv_nonneg/its negated version; (3) invoke the existing variation-to-speed interface. Only then discharge the quarter hypothesis with a pin-compatible, independently audited declaration. If that port costs more than the area-only route, retain the latter. This note does not change main, the comparator statements, or Hall factorization.
