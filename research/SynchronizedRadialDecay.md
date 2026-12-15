# Synchronized prescribed radial decay at the dominating-number frontier

Sven Hardy Benson research, with material ChatGPT assistance, 2026-12-08.

Fix fewer than d divergent comparisons Phi_i, arbitrary finite real
schedules R_i(n) and arbitrary integer envelope E(n). One transcendental
entire f has finite order on every admissible path and M_f(n)>=E(n)
eventually. There are infinite sets A_s of integer annuli, one per finite
submenu s, chosen independently of every path and tolerance.

For each admissible path gamma and eta>0 there exists a cutoff T such
that for ALL t>=T and ALL finite s, whenever floor(|gamma(t)|) is in A_s,
every i in s satisfies

    0 <= Q_i(t),  max(1,R_i(floor(|gamma(t)|)))*Q_i(t) < eta,

where Q_i=|f(gamma(t))|/Phi_i(M_f(|gamma(t)|)). The cutoff is independent of
the finite submenu and comparison index conditional on visiting its good
annuli. Every admissible path crosses each A_s arbitrarily late by
continuity and escape. This does not assert decay outside the good
annuli or on paths along which |f| does not tend to infinity.

## Proof

For each i let a_i(n) be the integer threshold beyond which Phi_i is at
least max(1,R_i(n))*exp((n+1)^(n+1)). For finite s put
H_s(n)=sum_{i in s} a_i(n). Finset(iota) has size below d: it is finite
if iota is finite, otherwise its cardinality equals that of iota.
The family H_s is not dominating, so some g beats each H_s infinitely
often. No regularity of d is needed.

Put G=max(g,E) and construct the localized spike family with envelope G.
Let A_s={n : a_i(n)<=G(n) for every i in s}. Each A_s is infinite;
indeed these sets are closed under finite intersections in the sense
A_(s union u)=A_s intersect A_u.

For an admissible path gamma take its finite-order exponent C, and
eventually n=floor(r)>=max(2,C,1/eta), r=|gamma(t)|. This cutoff depends
on neither s nor i. The radius-n spike gives M_f(r)>=G(n). If n is in
A_s, every comparison in s is at least its assigned weight times
exp((n+1)^(n+1)). The numerator is at most exp((n+1)^n), so the weighted
quotients are nonnegative and at most 1/(n+1)<eta. The intermediate
value theorem yields crossings of arbitrarily large radii in A_s after
any given time.

## Scope and sharpness

The annular theorem is distinct from the spatial Jordan-barrier
objective in PR #24. Compared with PR #94, recurrence replaces
eventual decay and the menu threshold increases from b to d (which
need not be strictly larger in ZFC). The cutoff is uniform over
comparisons with the good-annulus condition.

At d a strongly universal menu exists. Choosing weights one and
singleton submenus contradicts recurrent smallness on the successful
path: the numerator tends to infinity there, since the denominator
also tends to infinity for an entire transcendental function.
This proves sharpness in the minimum-cardinality sense using the
existing certified cardinal theorem. This explanatory deduction is
not a new Lean declaration. Historical priority and external registry
acceptance are not claimed. Dedicated Lean certification is pending.
