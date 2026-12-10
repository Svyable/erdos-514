# A common radial filter for simultaneous prescribed growth obstruction

Sven Hardy Benson research, with material ChatGPT assistance, 2026-12-09.

For a family of fewer than d divergent comparisons, arbitrary radial
schedules and an arbitrary maximum-modulus envelope, one transcendental
entire function f and one free filter L on N can be chosen in advance.
Every member of L contains arbitrarily remote quadratic windows and has
upper natural density one. For each admissible path gamma, put

    P_gamma = atTop ∧ comap(t ↦ floor(|gamma(t)|), L).

Then P_gamma is nontrivial, and each weighted quotient converges to
zero along P_gamma. This is a genuine common-filter convergence
statement, not separate subsequences chosen for each comparison.
The filter depends on the menu and schedules, but not on the path.

Proof: use the certified finite block escape construction with quadratic
windows. As in RadialDensity, obtain one spike family and coherent sets
A_s, containing arbitrarily remote quadratic windows and satisfying
A_(s union u)=A_s intersect A_u. Define L to consist of supersets of
A_s intersect [N,infinity) for finite s and natural N. The union identity
gives closure under intersection, the tails give L <= atTop (Lean's
reverse-inclusion order), and every member contains late quadratic
windows, hence is nonempty and upper-density-one.

For any spatially escaping continuous path, any L-member is crossed
after any given time by the intermediate value theorem. Consequently
the intersection of the late-time filter with the radial pullback
is nontrivial: no vacuous convergence on the bottom filter. For each
comparison i, A_{i} is in L; hence its preimage is eventual on
P_gamma. The already certified uniform annular estimate and the
late-time restriction give the weighted quotient eventually between
zero and any positive tolerance. This yields convergence to zero in
the real topology.

The sharpness at d follows from the existing strong universal menu:
take all weights equal to one, and its successful path for f. Because
M_f tends to infinity, the denominator does too, so that path is
admissible. Its quotient diverges atTop and thus on the nontrivial
refinement P_gamma, contradicting convergence to zero. Sharpness is
a written deduction, not a new audited Lean declaration.

Every filter member has upper density one, not necessarily lower
density one. The result is about radial filters, not time density or
all spatially escaping paths for the convergence conclusion.
No historical priority or independent registry recognition is claimed.
No new analytic hypothesis or admitted proof has been introduced.
The four-declaration audit is required for certification.
