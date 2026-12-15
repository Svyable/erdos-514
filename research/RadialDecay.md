# Prescribed radial decay at the bounding-number frontier

Sven Hardy Benson, AI-assisted research, 2026-12-08.

For a menu of fewer than the bounding number b of divergent comparison
functions Phi_i, choose independently for each i ANY finite real sequence
R_i(n), and choose ANY integer radial envelope E(n). Then a single
transcendental entire f has M_f(n) >= E(n) eventually, finite order on
each admissible path, and on every such path

    max(1,R_i(floor(|gamma(t)|))) * |f(gamma(t))| / Phi_i(M_f(|gamma(t)|)) -> 0.

This includes arbitrary prescribed superexponential decay schedules,
without regularity, common bounds on the schedules, or common onset times.
The cutoff is allowed to depend on i and gamma. It is not a claim about
paths where |f| fails to tend to infinity.

Proof: take the natural threshold a_i(n) beyond which Phi_i is at least
max(1,R_i(n))*exp((n+1)^(n+1)). The family of a_i has size below b, so choose
a common eventual majorant g. Set G(n)=max(g(n),E(n)). Construct the
already verified localized spike family with envelope G, and take its
entire sum f. For each admissible gamma, finite path order supplies C
with |f(gamma(t))| <= exp(r^C) eventually, r=|gamma(t)|. Put n=floor r,
x=n+1. For n>=2 the radius-n spike and maximum-modulus principle give
M_f(r)>=G(n); for large n, C<=n, so the numerator is at most exp(x^(x-1)).
The weighted quotient is nonnegative and at most
exp(x^(x-1))/exp(x^x) <= 1/x, which tends to zero. This proves the assertion.

Sharpness in the minimum-cardinality sense: at cardinal b there is a
weakly universal menu (existing exact_weak_threshold). Taking all R_i=1,
every transcendental entire f has an admissible path on which at least
one quotient is arbitrarily large on every tail. Thus no universal
counterexample exists for that menu, even without an extra growth
envelope. The rate-prescription strengthening therefore preserves the
sharp threshold b. This sharpness argument uses the prior certified
weak threshold, rather than a new analytic existence result.

Related research: PR #24 studies synchronized spatial barriers and
prescribed decay there. The present theorem concerns eventual decay on
every admissible path at all sufficiently late times, with individually
specified radial schedules. No historical novelty or independent
publication is claimed. Lean certification is pending the new audit.
