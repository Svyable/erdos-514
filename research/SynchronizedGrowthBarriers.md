# Sharp cardinal thresholds for synchronized geometric growth barriers

Research note, 6 December 2026. A strengthening of the cardinal growth
comparison project, using the verified localized spike construction in
Erdos514/SectorSpikes.lean and LocalizedEnvelope.lean. This is a written
mathematical proof under review; the full analytic/topological theorem
has not yet been formalized. The companion GrowthJumps module attempts
to certify the new combinatorial selection lemma. No mathematical
priority, accepted eponym or independent human review is claimed.

## Definitions and exact theorem

Let E be the transcendental entire functions. For f in E and a real
comparison Φ with Φ(u) → +∞, define, wherever the denominator is positive,

    Q_Φ(z) = |f(z)| / Φ(M_f(|z|)),
    M_f(r) = max_{|z|=r} |f(z)|.

A barrier is a piecewise smooth Jordan curve enclosing 0. Its inner
radius is min |z| on the curve. For a fixed menu F of divergent
comparisons and a witness f, say:

* Common-sequence property: there is a sequence of barriers whose
  inner radii tend to infinity, and for every Φ in F, the denominator
  is eventually positive on each curve and sup Q_Φ on that curve
  tends to zero. The sequence is independent of Φ.
* Finite-synchronization property: for each finite S ⊆ F, each
  R > 0 and ε > 0, there is ONE barrier of inner radius at least R
  on which the denominator is positive and Q_Φ ≤ ε for EVERY Φ in S
  and every point on the curve. The curve may depend on S, R, ε.

Define B_seq (respectively B_fin) as the least cardinality of a menu
such that NO f in E has the corresponding property for that menu.
The finite property is weaker than the common sequence property.

**Theorem.**

    B_seq = b,     B_fin = d.

Here b and d are the standard bounding and dominating numbers of
(N^N, ≤*). More quantitatively, fix arbitrary positive nonincreasing
ε_n → 0 and arbitrary nonnegative finite H_n. Use R_n=n+2.
For any menu F with |F|<d there is a SINGLE f in E with
M_f(R_n)≥H_n for every n and the following property. For each finite
S⊆F, there is an infinite set I_S of indices so that for all n<m in
I_S there is a barrier Γ_{n,m} with inner/outer radii R_n,R_m and

    sup_{z∈Γ_{n,m}} Q_Φ(z) ≤ ε_n   (every Φ∈S).

The curves Γ_{n,m} themselves use a fixed geometry independent of f,
the menu, the path and the rate. If |F|<b, the witness and geometry
can be chosen so that for each individual Φ, I_Φ contains all
sufficiently large integers. In particular a common sequence of
unit-width barriers Γ_{n,n+1} works, with the prescribed rate ε_n.
Moreover, in the latter case on every admissible escaping path
(|γ(t)|→∞ and |f(γ(t))|→∞), Q_Φ(γ(t))≤ε_floor(|γ(t)|)-2 eventually.

The rates on Γ_{n,m} are indexed by the inner radius, NOT by each
point's own radius. No bound on m-n is asserted in the <d case.
Eventual onset may depend on Φ and the path; simultaneous eventual
onset for all members of an infinite family is NOT asserted.

## 1. Adaptive jump lemma

For a family T_i:N→N of nondecreasing expansive maps (T_i(k)≥k+1)
indexed by |I|<d, and any prescribed integer lower envelope e(n),
there exists a strictly increasing integer sequence x_n≥e(n) with
infinitely many jumps x_{n+1}>T_i(x_n) for every i.

Indeed let A_i(n)=T_i^n(n) (n-fold iteration). Because |I|<d,
these sequences are not dominating. Choose g∈N^N such that for
every i, g(n)>A_i(n) infinitely often. Choose x_n≥g(n),e(n),
strictly increasing. If x_{n+1}≤T_i(x_n) eventually, say n≥N,
induction gives x_n≤T_i^{n-N}(x_N) for n≥N. For n≥max(N,x_N),
monotonicity and expansiveness give x_n≤T_i^n(n)=A_i(n),
contradicting infinitely many g(n)>A_i(n).
This is not just a non-domination argument against fixed thresholds:
it controls thresholds depending on previous construction choices.

If |I|<b, use a common eventual upper bound H(k) of the T_i(k).
Choose x_{n+1}>max(x_n,H(x_n),e(n+1)) recursively. Since x_n→∞,
every i has x_{n+1}>T_i(x_n) for all sufficiently large n.

The same argument works with an initial x_{-1}=1 and a shifted
index, by applying the lemma to the sequence beginning at x_{-1}.

## 2. Fix the analytic building blocks before choosing the menu jumps

Use the explicit dyadic sectors U_n=SectorSpikes.region n. They
are open, pairwise disjoint, and their closures are angularly
separated from all other sectors away from the origin. Let
w_n=exp(-n), E_0=sum w_n. For every n,k∈N choose once and for all
one localized spike p_{n,k} supplied by SectorSpikes.local_spike,
with a peak at z_n=peakPoint n, |z_n|=R_n, of modulus at least

    k + exp(R_n) + E_0.

These countably many choices are made before the jump sequence.
Each p_{n,k} is entire, bounded by w_n on |z|≤n+1 and off U_n,
and of finite order in the sense used by LocalizedEnvelope.
For every strictly increasing sequence x_n of nonnegative integers,
the series

    f(z)=sum_{n≥0} p_{n,x_n}(z)

converges locally uniformly. The existing SpikeFamily lemmas give
entireness, algebraic transcendence over C[z], M_f(r)→∞,
M_f(R_n)≥x_n+exp(R_n), and |f(z)|≤E_0 outside all sectors.
For completeness, compact convergence follows by summability of
the weights on each fixed disk for all sufficiently late terms.
At z_n all other terms are bounded by their weights, so cancellation
loses at most E_0. The exponential peak lower bounds rule out
polynomial growth and therefore algebraicity. M_f is nondecreasing
by the maximum modulus principle.

For each n,k define the finite deterministic bound

    B(n,k)=1+E_0+sum_{j<n} max_{0≤l≤k}
                        max_{|z|≤R_{n+1}} |p_{j,l}(z)|.

The maxima exist by compactness and continuity, and B is
nondecreasing in k. If x_j≤k for all j<n, then
* on |z|=R_n outside U_n, |f(z)|≤B(n,k): prior terms by
  definition; current term by its exterior bound; future terms
  by the small disk bound since j+1≥R_n for j>n;
* on the closed annulus [R_n,R_{n+1}] outside U_n∪U_{n+1},
  |f(z)|≤B(n,k): the two indicated terms by exterior bounds,
  all j≥n+2 by small disk bounds;
* everywhere off all sectors, |f(z)|≤E_0.

The decisive point: B(n,k) does not depend on x_n or any future
choice. It is a bound over a finite collection of possible past
constructions, not the maximum of an unbounded family.

## 3. Select jumps that pay for all prior analytic growth

For each nonempty finite S⊆F choose a_S(n,k) as the least
nonnegative integer such that, for every Φ∈S and every real
u≥a_S(n,k),

    Φ(u) ≥ B(n,k)/ε_n > 0.

This exists by divergence and finiteness, without continuity or
monotonicity of any Φ. Minimality and monotonicity of B imply
a_S(n,k) is nondecreasing in k. Set

    T_S(k) = max(k+1, max_{0≤n≤k+1} a_S(n,k)).

It is nondecreasing and expansive. For an infinite menu of
cardinality κ<d the set of finite submenus has cardinality κ,
so the jump lemma applies; finite and empty menus are immediate
(the empty case has no constraints). Require x_{-1}=1 (or any
positive starting value), x_{n-1}≥n, x_n≥ceil H_n,
and x_n>x_{n-1}. The shift in section 1 handles this: start
the auxiliary sequence at index 0 and call its value x_{-1}
(not necessarily exactly 1; at least 1 is sufficient).
For each S there are infinitely many indices n with

    x_n > T_S(x_{n-1}) ≥ a_S(n,x_{n-1}).

Call these I_S. At every such good index and every Φ∈S,
the maximum modulus lower bound and monotonicity imply

    Φ(M_f(r)) ≥ B(n,x_{n-1})/ε_n     for all r≥R_n.

In particular Q_Φ≤ε_n on the circle R_n outside U_n,
and on the unit annulus outside U_n∪U_{n+1}. Also Q_Φ≤ε_n
at every point outside all sectors with |z|≥R_n.
These are uniform spatial estimates, not estimates along a
chosen path.

For |F|<b apply the eventual-jump version to T_{ {Φ} }
(or to all finite submenus). Then every individual Φ has
all sufficiently large n good. The same f works for all Φ.

## 4. Construct the actual geometric separator

Take n<m good for S. Write the angular interval of U_n as
(a_n,b_n)⊂(0,π/2). Define Γ_{n,m} as the union of:
1. the inner circle of radius R_n with the OPEN angular arc
   (a_n,b_n) removed;
2. the outer circular arc at radius R_m over the CLOSED interval
   [a_n,b_n];
3. the two radial segments on angles a_n,b_n between the radii.

This is a simple piecewise smooth closed curve, winding once
about 0; the bounded complementary component contains the open
disk |z|<R_n. Its inner and outer radii are exactly R_n and R_m.
The inner arc lies outside U_n, the outer arc outside U_m
(the dyadic sector closures are separated), and the radial
segments outside all U_j. Consequently the three bounds are
respectively ε_n, ε_m≤ε_n, ε_n, so the desired uniform bound
holds on the entire curve, for every Φ∈S.
This proves finite synchronization at arbitrary distances and
accuracy; choose n,m sufficiently far in I_S. Every continuous
crossing from the inner disk to the exterior must meet this
single barrier by the Jordan curve theorem. No escaping path
or path-dependent threshold was used in constructing it.

For |F|<b the same construction with m=n+1 gives the common
sequence, with each Φ good at both indices eventually.
If γ is admissible, eventually |f(γ(t))|>E_0 and its connected
tail lies in one fixed U_j (the verified confinement argument
in LocalizedEnvelope). For large r=|γ(t)| put n=floor(r)-2.
Then n>j and z=γ(t) lies outside U_n∪U_{n+1}.
The unit-annulus estimate gives the asserted prescribed
decay on every sufficiently late point of the path.

## 5. Sharpness of B_seq

Choose an unbounded family H⊂N^N of size b. For each h∈H let
s_h(k)=sum_{j≤k} h(j) and use the positive nondecreasing
divergent step comparison

    P_h(u)=max({1} ∪ {k∈N : max(k,s_h(k))≤u}).

The same construction appears in the weak threshold argument;
no new analytic assumption is needed. Fix any f∈E and any
sequence of enclosing Jordan curves Γ_n whose inner radii
tend to infinity. The established escape-path theorem
(Boas, as recorded by Erdős) gives an admissible γ.
For every sufficiently large n, γ(0) is in the bounded
component of Γ_n and the path eventually exits it. Select
intersection points z_n=γ(t_n), t_n≥0. Because |z_n|→∞ and γ
is bounded on each compact time interval, t_n→∞. Therefore
|f(z_n)|→∞. Pass to a subsequence indexed by j≥1 with
|f(z_{n_j})|≥j² and take g(j)∈N ≥ M_f(|z_{n_j}|).
By unboundedness some h∈H satisfies h(j)>g(j) infinitely
often. At each such j, no k≥j can be admitted to the step
comparison because s_h(k)≥h(j)>M_f(|z_{n_j}|).
Thus P_h≤j and Q_{P_h}(z_{n_j})≥j on infinitely many curves.
This rules out uniform convergence to zero for the member P_h.
The menu is fixed before f and the entire curve sequence.

The comparison menu has cardinality at most b, and the
construction below b proved no smaller menu can obstruct
the common-sequence property. Hence B_seq=b (duplicates
in the menu do not affect this argument).

## 6. Sharpness of B_fin

Take the already independently replayed universal menu
construction of size d. For every f∈E it selects a member Φ
and an escaping γ with Q_Φ(γ(t))→∞. For every sufficiently
remote enclosing Jordan curve, γ crosses it at a late time,
so some point has Q_Φ>1. Thus even the singleton S={Φ}
cannot have arbitrarily remote barriers with sup Q_Φ≤1.
No f can have finite synchronization for that fixed menu.
The construction below d proves B_fin=d.

## 7. Additional consequences and scope

There is a common free filter, even a free ultrafilter (by
the ultrafilter lemma in ZFC), on pairs (n,m), n<m, along
which sup Q_Φ on Γ_{n,m} tends to zero for every Φ∈F of
size <d: the sets of good pairs for finite submenus and
n≥N have the finite intersection property. This is NOT
a common sequential limit. The exact b/d distinction
expresses the difference between sequential and finitely
synchronized spatial obstructions. If b=d the intermediate
regime is empty; strict inequality is not asserted in ZFC.

These are bounds on relative growth, not uniform absolute
bounds on f. Absolute bounds on enclosing curves arbitrarily
far away would contradict the maximum modulus principle.
There is no assertion of optimal number of turns, curve
length, a uniform upper bound on outer radius in terms of
inner radius in the <d case, or arbitrary prescribed rate
measured at every point's own radius in that case.

The classical analytic input is the verified disjoint-sector
spike construction; the new work is the adaptive iteration
diagonal, synchronized geometric separators, and the two
sharp obstruction thresholds. Related literature includes
Hayman (1960), On the growth of integral functions on
asymptotic paths; Hayman–Lingham, Research Problems in Function
Theory, https://arxiv.org/abs/1809.07200; the existing
repository's PriorityRefereeReview.md; and Blass,
Combinatorial Cardinal Characteristics of the Continuum,
https://doi.org/10.1007/978-1-4020-5764-9_7.
A preliminary search found related nested Jordan-curve
alternatives in Asymptotic values of strongly normal functions,
https://doi.org/10.1007/BF02383611, and minimum-modulus
results in transcendental dynamics, not a verified exact
antecedent of these two thresholds. This is not an exhaustive
priority search; the construction and literature require
specialist review before an originality or naming claim.

The earlier cardinal proof was independently replayed at
https://github.com/Svyable/erdos-514/actions/runs/47681773715.
The earlier weak-threshold CI at
https://github.com/Svyable/erdos-514/actions/runs/47687163971
failed on two local elaboration mistakes despite PR #22 being
merged. This change repairs the reported shadowed variable
and missing existential witness; rerun CI before claiming
that proof passes. No full geometric Lean proof is claimed.

## Integration note

The two elaboration failures in `GrowthJumps` are addressed by clearing dependent induction hypotheses and explicitly converting a negated eventual weak inequality to a frequent strict inequality. The branch incorporates #23's verified growth-threshold repair and preserves its function-side audit. CI must independently replay the revised jump proof; the geometric theorem remains a written argument, not a kernel-certified theorem.
