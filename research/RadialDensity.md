# A coherent upper-density-one radial obstruction

Sven Hardy Benson research, with material ChatGPT assistance, 2026-12-08.

## Theorem

For any family of fewer than d divergent real comparisons F_i, any
independent finite real radial schedules R_i(k), and any integer growth
envelope E(k), there is one transcendental entire f with M_f(k)>=E(k)
eventually and finite order on admissible paths, and a family of sets
A_s of natural radii indexed by finite submenus s, satisfying:

* A_empty = N and A_(s union u) = A_s intersect A_u.
* Each A_s is unbounded and has upper natural density one.
* For every admissible path gamma and tolerance eta>0 there exists T
  independent of s, i, and the good radius such that for all t>=T with
  k=floor(|gamma(t)|) in A_s and i in s, the quotient Q_i(t) is
  nonnegative and max(1,R_i(k))*Q_i(t)<eta.

The finite intersection law is important: arbitrary upper-density-one
sets need not have even nonempty intersection. Here all finite
intersections are themselves upper-density-one sets. Consequently
these sets and the cofinite sets generate a free filter all of whose
members have upper natural density one. (The filter phrasing is a
written consequence, not an additional formal declaration.)

## Proof

Apply finite_block_escape to the thresholds a_i(k)=decayCode(F_i,R_i,k)
and B_n=[n,n+n^2]∩N. It yields g dominating each finite submenu's
thresholds on infinitely many such windows. Put G=max(g,E), choose a
localized spike family for G and take f to be its sum. Define
A_s={k: a_i(k)<=G(k) for every i in s}. The empty-set and union laws
are immediate. Each A_s contains infinitely many quadratic windows.

For each natural q and initial N0, select a good window starting
at n>=max(q,N0); put N=n+n^2. The complement of A_s in [0,N] has at
most n elements, so q*|[0,N]\A_s| <= n^2 <= N+1. This is the
exact integer formulation of upper natural density one, avoiding
unnecessary real-valued limsup machinery. Supersets preserve it.
The start n of each good window itself belongs to A_s, so A_s is
unbounded. The already certified pointwise uniform annular estimate
gives the decay conclusion on A_s. No new analytic existence result
or assumption about the regularity of d is needed.

The filter conclusion follows because intersections of finitely many
A_s have the form A_(union s), and deleting a finite initial segment
does not affect upper density one. All supersets of such intersections
have upper density one, and every generator is infinite. This does
not imply all sets of upper density one form a filter, or that the
lower density is one, or that the radial density equals a time density
for any parametrization.

## Scope

PR #95 and PR #96 have passed their dedicated Lean audits and all
reported regression workflows and are merged. The new module
formalizes the integer density criterion, monotonicity, and coherent
simultaneous upper-density-one obstruction. Historical priority and
external registry recognition are not asserted. Certification of
these three additional declarations is pending the dedicated CI audit.
