# Explicit finite-grid Hall estimate for 514(ii)

2026-12-06. Supplement to HolomorphicHall.md (PR #34). Written proof candidate, not a Lean certificate. Replaces the compact-subset/greedy triple-arc argument with three fixed nested dyadic partitions; gives concrete constants and removes topological regularity of the maximal bad set from that part of the proof. No priority claim.

## 1. Three-grid weak estimate for an arbitrary positive circle measure

Use angular circumference 2π, angular distance d, and angular length |.|. For 0<h<π let I(θ,h) be the open arc of radius h; at h=π use the entire circle. Write

    Mν(θ) = sup_(0<h<=π) ν(I(θ,h))/h.

For each of the three translations j*2π/3, j=0,1,2, partition the circle into half-open dyadic arcs of length L_k=2π/2^k (k>=0), with the translated origin as the common starting point. Each grid is nested, and its level-zero cell is the whole circle. At each k>=1 the boundary sets of the three grids, viewed modulo L_k, have offsets 0,L_k/3,2L_k/3 in some order (because 2^k is coprime to 3).

For every arc I(θ,h) there exists a dyadic cell J, in one of the three grids, such that

    I(θ,h) subset J,    θ in J,    |J| <= 12h.

If 6h>=2π use the whole circle. Otherwise choose the smallest dyadic length strictly greater than 6h, so it is <=12h. If that length is 2π, again use the whole circle. At a smaller length L, the open arc of length 2h<L/3 crosses at most one of the three boundary sets, so choose a grid with no boundary in the open arc. This includes arcs wrapping around the angular origin and measures with atoms; half-open cells partition exactly.

For a single grid define its maximal density D_jν(θ) as the supremum of ν(J)/|J| over its cells containing θ. For t>0, choose all dyadic cells with density >t whose strict ancestors have density <=t. They are pairwise disjoint (by nesting) and their union is exactly {D_jν>t}: a strict supremum has a witness at a finite level, and there is a first witnessing level. Therefore, by countable additivity,

    |{D_jν>t}| <= ν(circle)/t.

No regularity or compact approximation of the maximal bad set is used. The entire argument also works on any finite depth, in which case only finite disjoint sums are needed.

By the covering property, any point with Mν>λ belongs to at least one {D_jν>λ/12}. Their union is a measurable superset of angular length at most 36ν(circle)/λ. In particular the same bound holds for outer angular measure of the centered maximal bad set; its measurability is not needed. The three-grid union, not the centered maximal function itself, can be used as the measurable exceptional set in Lean.

## 2. Poisson-type convolution

For x in (0,1], set P_x(d)=x/(x²+d²). Split the circle into d<x and shells 2^(k-1)x<=d<2^k x, k>=1. The first term of the integral of P_x is <= Mν. The kth shell contributes <=4*2^(-k) Mν by the kernel bound 4/(2^(2k)x) and the mass bound min(2^k x,π) Mν. Use the full circle when the outer radius reaches π, including the antipodal point. Consequently

    integral P_x(d(θ,φ)) dν(φ) <= 5 Mν(θ).

The dyadic shell proof uses only nonnegative summation; alternatively the shells can be truncated after reaching π. It is uniform in x.

## 3. Explicit Green majorants

Follow the finite Blaschke reduction in HolomorphicHall.md. For a zero a=q exp(iφ), write y=1-q, x=1-r, d=d(θ,φ). Its Green contribution is

    G = (1/2) log(1+(1-r²)(1-q²)/|r exp(iθ)-a|²).

All statements below are away from the finitely many zero directions; include those directions as a null exceptional set. This avoids relying on a real logarithm at zero in the majorants.

For q<=1/2, use the existing majorant log(2π/(qd)). Its integral is 2π(log(2/q)+1) <= 8π log(1/q) <= 4π² log(1/q). Indeed log(1/q)>=log 2>=1/2 and log(2/q)<=2 log(1/q).

For q>1/2 and r>=1/4, the lower bound

    |r exp(iθ)-a|² >= (x-y)²+d²/(2π²)

holds by the elementary cosine inequality. If y is outside [x/2,2x], then the right side is >= (x²+d²)/(2π²). If y is in that interval but d>=x/2, then it is >= (x²+d²)/(10π²), using x²<=4d². In either case log(1+u)<=u and (1-r²)(1-q²)<=4xy imply G<=20π² y P_x(d).

In the remaining case x<=2y, so

    G <= K_y(d) := (1/2) log(1+16π²y²/d²).

For r<1/4, the denominator is at least 1/16, giving G<=16y. Since x>=3/4 and d<=π, P_x(d)>=(3/4)/(1+π²); thus G<=40π² y P_x(d). Combining cases gives the uniform bound

    G <= 40π² y P_x(d)+K_y(d).

There is an exact full-line integral identity (A>0):

    integral_R (1/2) log(1+A²/u²) du = π A.

To prove it, write the integrand for u!=0 as integral_0^A t/(u²+t²) dt; use Tonelli and integral_R t/(u²+t²) du=π for t>0 by scaling and the arctangent integral. Restricting to [-π,π] and taking A=4πy gives integral_circle K_y <=4π²y. Since 1-q<=log(1/q), the sum of all inner and outer singular majorants J has integral <=4π² v_0, where v_0=log(B/|g(0)|) is the initial deficit.

## 4. Explicit Hall constant and good-angle budget

As in HolomorphicHall.md, let ν be the positive Poisson boundary measure of the harmonic remainder plus the outer-zero measure with atoms of weight 1-q. Its total mass is <=v_0. The ordinary Poisson kernel is <=40π² P_x(d): for r>=1/4 its denominator is >=x²+d²/π² and numerator <=2x; for r<1/4 it is <=5/3 and the same lower bound on P_x applies. We therefore have uniformly in r

    log(B/|g(r exp(iθ))|) <= J(θ)+200π² Mν(θ)

on the truncated zero-free-boundary disk, outside the finite exceptional directions. The strict modulus bad event at threshold L is contained in {J>L/2} together with the three measurable dyadic exceptional sets at thresholds L/(4800π²) for their D_jν. Markov gives the first set length <=8π² v_0/L. The three-grid estimate for Mν gives the other union length <=14400π² v_0/L. Hence one explicit absolute Hall constant is

    C_H = 14408π².

The bad set itself is measurable using rational radial times and continuity of the strict modulus condition. Remove truncation exactly as in HolomorphicHall.md by an increasing sequence of radii avoiding boundary zeros, and continuity from below. The constant is uniform and does not require an infinite zero factorization.

For the short-ascent application choose α=1/2 and

    b = 1 + π/(4 C_H).

When 0<s<t<=bs, put B=exp(t), L=t-s/2, v_0=t-s. Then v_0/L<=2(b-1), and the bad angular length is <=π/2. Thus the good angular set has length at least 3π/2. The annular-area result may safely use the fixed lower bound m=π, with slack. No optimized constants are asserted.

## 5. Formalization implications and boundaries

The new combinatorial target is the finite-depth dyadic maximal bound on nested half-open partitions; only after proving it should one take the countable union. The grid covering geometry, finite divisor-free kernel inequalities, one-variable integral, and truncation transfer are separate targets. This formulation eliminates the open-ball lower-semicontinuity, compact subcover, greedy triple enlargement and inner-regularity obligations from the Hall maximal step. It does not eliminate the Riemann mapping theorem, finite Blaschke factorization, Poisson representation, Koebe quarter, or the analytic-to-rectifiable-path bridge.

Source context: the specialized Hall argument in HolomorphicHall.md and Lewis–Rossi–Weitsman (1984), https://doi.org/10.1007/BF02384375 . The shifted-dyadic-grid maximal-function device is standard; no originality for that method is claimed. These are written reductions and explicit estimates, not a claim that part (ii) is solved in Lean or accepted by a registry.
