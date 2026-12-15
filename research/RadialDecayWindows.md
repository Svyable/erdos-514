# Prescribed radial decay windows

Sven Hardy Benson research, with material ChatGPT assistance, 2026-12-08.

## Statement

Fix a family of fewer than the dominating number d of divergent comparison
functions F_i, independent finite real radial weights R_i(k), a natural
growth envelope E(k), and an arbitrary window-length function L:N→N.
There exists one transcendental entire f, with M_f(k)≥E(k) eventually and
finite order on every admissible path (both |γ| and |f∘γ| tend to infinity),
and infinite sets A_s of starting radii for each finite submenu s.

For each admissible γ and each η>0, there is a time T such that, for all
t≥T, every finite s and every n∈A_s, if n≤floor(|γ(t)|)≤n+L(n), then
for all i∈s the quotient Q_i(t)=|f(γ(t))|/F_i(M_f(|γ(t)|)) is nonnegative
and max(1,R_i(floor(|γ(t)|))) Q_i(t)<η.

All lengths and weights precede the choice of f. The sets A_s precede the
choice of path and tolerance. The eventual cutoff is independent of s,
n and i. More generally replace [n,n+L(n)] by any finite B_n⊆{n,n+1,...};
the B_n may overlap.

## Proof

Use the preceding decayCode a_i(k) as the threshold beyond which F_i
exceeds max(1,R_i(k)) exp((k+1)^(k+1)). Define compressed integer codes

    c_i(n) = Σ_{k∈B_n} a_i(k).

The already Lean-verified finite_submenu_escape theorem supplies g such
that for each finite s, at infinitely many n all c_i(n)≤g(n), i∈s.
Since each k∈B_n is ≥n, hull(g)(k)=Σ_{j≤k}g(j)≥g(n)≥c_i(n)≥a_i(k).
Thus G(k)=max(hull(g)(k),E(k)) dominates every required threshold
throughout each of those blocks. This argument works even for overlapping
blocks; only finitely many start indices can contribute to each k.

Choose one localized spike family with envelope G and let f be its sum.
Set A_s={n: all k∈B_n and i∈s satisfy a_i(k)≤G(k)}. Each A_s is unbounded.
The prior spike_decay_uniform_on_good_annuli estimate applies at every
late time whose radial floor lies in a good block. This proves the uniform
quantifier order, with no additional analytic construction. Taking
B_n=[n,n+L(n)]∩N gives the interval claim.

## Consequences and limitations

* Arbitrarily wide synchronized annular windows: L can grow faster than
  any preassigned rate. No assertion is made about the length of time
  a particular parametrization spends in such a window.
* With L(n)=n², the union of good integer windows for each finite submenu
  has upper natural density one: along N=n+n², at least n²+1 of the
  first N+1 indices lie in one good window, and this fraction tends to
  one. This is an elementary written consequence, not a separate
  Lean declaration about densities; lower density and eventual coverage
  are not asserted.
* The d threshold remains sharp because a universal sustained-success
  menu of size d defeats even the singleton recurrence conclusion
  with weights one. This uses the existing cardinal theorem.
* The decay estimate only applies on admissible paths, not on all
  spatially escaping paths. No historical priority or external
  registration is claimed. A new three-declaration Lean audit is
  required before merging.

The analytic estimate and finite-submenu combinatorics are those of
PR #95 (dedicated audit passed). The block compression and monotone
envelope are the new strengthening. The existing source and all previous
attribution are retained; no axioms or admissions are introduced.
