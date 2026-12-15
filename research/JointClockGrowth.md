# Sharp joint clock and maximum-modulus growth thresholds

Research extension, 6 December 2026. Base revision
e1541a211de01ef524327baf31c3dd3319c3c0899b95322385e627adb3178a93
includes the four relative-growth thresholds (TukeyThreshold.lean)
and the square-level arc-time reduction. The new result couples the
two lines of work. This is a written proof, not a claim that the
complete theorem has passed Lean or independent review. The unrestricted
positive direction uses the classical short-ascent lemma of Lewis,
Rossi and Weitsman via research/ArcTimeEscape.md; its full formalization
is still open. The order-zero positive-coefficient subclass below
requires no short-ascent input.

## 1. Definitions and theorem

Let E be the transcendental entire functions. Let E0+ be the subclass
of entire functions of order zero with strictly positive real Taylor
coefficients at every nonnegative integer index. Use real nonnegative
arclength time t. An admissible trajectory here is a continuous escaping
path parametrized by arclength on [0,infinity); the lower bounds below
hold more generally for every continuous escaping path with
|gamma(t)| <= t+C for some finite C. No growth of |f(gamma(t))| is
assumed for the intermittent predicate.

A clock W:[0,infinity)->(0,infinity) is superpolynomial if
W(t)/t^k -> infinity for every integer k>=0. A comparison Phi is a
real-valued function on R tending to +infinity at +infinity. The joint
quotient, at sufficiently late times, is

    J(t) = |f(gamma(t))| / [W(t) Phi(M_f(|gamma(t)|))].

Call a pair (W,Phi) strongly successful for f if there is an arclength
escaping path on which J->infinity, and weakly successful if there is
such a path on which J is unbounded on every tail. A fixed family of
pairs is universal if every f in the specified class admits a successful
member. A resistant family of functions is one for which no single
pair succeeds for all members. Define the four least cardinalities
U_strong, U_weak, R_strong, R_weak accordingly.

**Joint threshold theorem.** For E0+, unconditionally, and for E
using the classical arc-time existence theorem, the four attained
minima are exactly

    (U_weak, U_strong, R_strong, R_weak) = (b, d, b, d).

Here b and d are the bounding and dominating numbers on N^N under
eventual domination. In both universality upper bounds the menu can
be chosen with the *same integer code* controlling the clock and
the maximum-modulus comparison. On E the stronger positive conclusion
holds for every time-power escape path, with the successful member
allowed to depend on the path. The upper bound path also satisfies
the repo's all-visits length bound L_gamma(r)=o(M_f(r)^epsilon)
for every epsilon>0. The negative results use the clock alone,
and hold even when weak success is defined without admissibility
of the modulus; this is unlike the comparison-only weak theorem.

**Uniform obstruction.** If |F|<d for a family F of pairs, one
explicit order-zero entire f with positive coefficients has, for
each pair, an unbounded sequence of times (depending on the clock,
NOT on the path) along which J->0 for every speed-bounded escaping
path. If |F|<b, the same conclusion strengthens to J->0 at all
sufficiently late times, for each pair and path. The onset can depend
on the pair and on the finite path-start offset. The numerator/clock
bound is uniform over all paths with a fixed common offset C. This
does not assert a common sequence for all clocks in the <d case.

## 2. Explicit slow entire function: the new analytic ingredient

For any strictly increasing unbounded sequence g(n)>=n+1 of real
numbers (integer sequences suffice for the cardinal proof), set

    R_k = max(exp(k), g(k)+k+1),
    f_g(z) = sum_{k>=0} [exp(-k)/R_k^k] z^k,
    E_* = sum_{k>=0} exp(-k).

The coefficients are strictly positive, with the convention R_0^0=1.
For any r>=1, the terms are bounded by exp(-k^2-k)r^k. Completing
the square gives the global bound

    M_{f_g}(r) <= E_* exp((log r)^2/4).

The series converges locally uniformly, hence is entire. It has
infinitely many nonzero Taylor coefficients, hence is not a polynomial
(and is algebraically transcendental over C[z], since an algebraic
entire function has polynomial growth by the polynomial root bound
and is a polynomial by Cauchy estimates). The displayed global bound
gives order zero; the order cannot be negative for a transcendental
entire function. In fact M(r)=f_g(r) for r>=0, since the coefficients
are positive and the triangle inequality is attained on the positive ray.
In particular M(r)->infinity.

For any integer n>=0 and r<=R_{n+1}, the head k<=n is bounded by
exp(-k) max(1,r)^n, using R_k>=1. For k>=n+1, R_k>=R_{n+1}>=r,
so the tail is bounded by exp(-k), also <=exp(-k) max(1,r)^n.
Consequently

    M_{f_g}(r) <= E_* max(1,r)^n  whenever 0<=r<=R_{n+1}.       (1)

Take any speed-bounded path |gamma(t)|<=t+C, and t in
[g(n),g(n+1)), n>=C, t>=max(2,C). By (1),

    |f_g(gamma(t))| <= E_* (t+C)^n.

Whenever W(t)>=t^(2n), this gives

    |f_g(gamma(t))|/W(t) <= E_* (2/t)^n.                     (2)

The estimate is uniform over the entire reachable disk of radius
t+C, not merely along one trajectory. At t=g(n) it holds too.
For large t (e.g. t>=4) and n->infinity the bound tends to zero.
Every escaping path has Phi(M_f(|gamma(t)|))>=1 eventually,
so the same obstruction applies to J. No arbitrary reparametrization
can evade (2) while maintaining the radial speed bound.

## 3. Negative cardinal bounds and resistance witnesses

For each clock W define an integer threshold a_W(n) such that
W(t)>=t^(2n) for all t>=a_W(n), with a_W(n)>=2. Such thresholds
exist by superpolynomial growth; no regularity is required.
If a menu has cardinality <d, the sequences a_W are not dominating:
choose g_0:N->N with g_0(n)>a_W(n) infinitely often for each W.
Replace it by an increasing majorant g>=g_0, g(n)>=n+1.
For t=g(n) on the good indices apply (2). This defeats strong
universality for each pair on every speed-bounded escaping path.

If the menu has cardinality <b, the a_W have a common eventual
upper bound. Take g increasing above that bound. For each W,
every sufficiently large n satisfies g(n)>=a_W(n). For each
late t use the unique n with g(n)<=t<g(n+1); as t->infinity,
n->infinity. Apply (2) to prove J->0, defeating weak universality.

The constructions are uniform in g. Taking an unbounded family of
g_0 of size b yields a strongly resistant family of slow functions:
for each W at least one g_0 exceeds a_W infinitely often. Taking a
dominating family of size d yields a weakly resistant family: for
each W at least one g_0 eventually dominates a_W. Replacing by
increasing majorants preserves these properties. All the counterexamples
belong to E0+, and each has a canonical superpolynomial escape ray
gamma(t)=t; so resistance is not a consequence of absence of escape paths.

## 4. Positive joint coding: one integer sequence for both factors

Write A(t)=|f(gamma(t))|, B(t)=M_f(|gamma(t)|). Suppose the arclength
path is escaping and A(t)>=t^k eventually for each integer k.
For E0+ the real ray has this property, by a single coefficient of
degree k+1. For E use the classical argument in ArcTimeEscape.md:
short-ascent lemma, geometric (or square) growth levels, the
inverse-radius estimate from verified part (i), then the recurrence
bound. The unconditional formal TimePowerEscapeExistence gate has
not yet been discharged. The compact-time local boundedness of B
follows from compactness of disks and continuity of f; B->infinity
because B>=A.

For h:N->N define the integer-valued positive step function

    P_h(u)=max({1} union {k in N : max(k,h(k))<=u}).
    Phi_h(u)=P_h(u), W_h(t)=max(1,t)^(P_h(t)).

Both are nondecreasing, Phi_h diverges, W_h is superpolynomial
(the exponent tends to infinity). All are fixed independently of f.

Strong success: choose T(k)>=1 with A(t)>=max(t^(4k),k^4)
for t>=T(k). Choose an integer code g(k)>=T(k) and strictly greater
than sup_{0<=t<=T(k)} B(t). If h eventually dominates g, then for
large t both P_h(t) and P_h(B(t)) exceed the threshold index for
domination. Put p=P_h(t), q=P_h(B(t)). Each is then an admitted
integer, not merely the default 1. Since h(p)<=t and h(p)>=T(p),
W_h(t)=t^p<=A(t)^(1/4). Since h(q)<=B(t) but h(q)>sup of B on
[0,T(q)], necessarily t>T(q), and Phi_h(B(t))=q<=A(t)^(1/4).
Thus

    J(t) >= sqrt(A(t)) -> infinity.

A dominating family of h of size d therefore gives a universal
strong joint menu. For a family of fewer than b functions, choose
a time-power path and code for each. A common eventual upper bound
h gives one pair succeeding for them all. This proves the reverse
bound for strong resistance.

Weak success: put H_h(k)=sum_{j<=k} h(j). Choose t_n>=max(2,n)
with A(t_n)>=t_n^(n+2), and g(n)>=max(t_n,B(t_n)), integer.
If h(n)>g(n), then P_{H_h}(t_n)<=n and P_{H_h}(B(t_n))<=n,
since all indices k>=n have H_h(k)>=h(n). At good n>=1,

    J(t_n) >= t_n^2/n >= n.

An unbounded family of h of size b yields such infinitely many n
for every code g. This gives a weak universal menu of size b, with
the same H_h used in both factors. For fewer than d functions, their
selected codes g_f are not dominating; choose one h exceeding every
g_f infinitely often. Its pair succeeds weakly for the entire family.
This proves the reverse bound for weak resistance.

The four lower/upper bounds establish the minima exactly, including
on E0+. Distinct pairs/functions need not be proved injective: the
lower bounds force any realizing family to have the required size.
The set-theoretic codes use choice in ZFC; no strict inequality b<d
is asserted.

## 5. Exact single-clock frontier (no comparison factor)

Let w(t)>0 eventually, arbitrary, not necessarily continuous or
monotone. For time-power paths the following sharp classifications
hold for existence of a successful path for every f in E0+ (and E
using the classical time-power theorem):

    universal sustained |f(gamma(t))|/w(t)->infinity
        iff w(t)=O(t^k) for some fixed integer k;

    universal intermittent |f(gamma(t))|/w(t) unbounded on every tail
        iff for some fixed integer k and C>0, w(t)<=C t^k
            at arbitrarily large t.

The sufficiency in each case follows by using the k+1 power bound on
the time-power path. If no polynomial eventual upper bound exists,
select strictly increasing real g(n)>=n+1 with w(g(n))>=g(n)^(2n);
this is possible for every n by failure of the polynomial O bound.
Equation (2) gives an unbounded sequence of path-independent failure
times for the explicit f_g. If no polynomial bound holds at arbitrarily
late times, w(t)/t^k->infinity for all k, so the single-clock eventual
obstruction of section 3 gives uniform failure on every path.
The dichotomy includes highly irregular clocks and shows why
"superpolynomial growth" is a qualitative guarantee, not one fixed
superpolynomial rate universal for all entire functions.

## 6. Evidence and limitations

The new complex analytic ingredient is an explicit positive-coefficient
slow entire family with uniform bounds on whole reachable disks,
rather than another localized fast-peak example. The exact joint law
does not assume order, tract geometry, or global relative comparison
can be improved by slowing a parameter. It preserves the four-way
comparison/function-side framework but adds a simultaneous time cost
and the fixed-speed quantifier. It does not settle the geometric
barrier spacing problem or the missing formal short-ascent lemma.

Sources: the repository's TukeyThreshold.lean and FunctionSideThresholds.md
for the four relative thresholds, PathLength.lean/ArcTime.lean and
ArcTimeEscape.md for time-power and all-visits length. J. Lewis,
J. Rossi, A. Weitsman, On the growth of subharmonic functions along
paths, Ark. Mat. 22 (1984), 109-119, Lemma 1,
https://doi.org/10.1007/BF02384375. A. Blass, Combinatorial Cardinal
Characteristics of the Continuum,
https://doi.org/10.1007/978-1-4020-5764-9_7. Related slow entire
function literature: The Growth Irregularity of Slowly Growing Entire
Functions (2006), https://geodesic.mathdoc.fr/item/FAA_2006_40_4_a6/.
Classical positive-coefficient power-series majorants and cardinal
coding techniques are not claimed original. Exact priority of the
joint theorem has not been established.

The companion Lean file formalizes the scalar simultaneous weak
selection, the explicit power-series majorant, and differentiability
as proof attempts with standard foundations. The full cardinal
classification, nonpolynomial proof for slowSum, and the classical
short-ascent existence gate still need formal integration and independent
replay. Do not report CI success before checking the exact revision.


## 7. Stronger residual time-power certificate (second increment)

The strong upper bound can be sharpened further: the same pair
selected from a dominating family leaves a quotient that STILL
outgrows every polynomial in elapsed time, not merely a divergent
quotient. Select T(n)>=max(1,n) such that A(t)>=t^(2n+2)
for t>=T(n), and g(n)>=T(n) and strictly above the supremum of
B on [0,T(n)]. Suppose h eventually dominates g.
Both step indices p=P_h(t) and q=P_h(B(t)) are eventually
arbitrarily large, attained integers (finite candidate sets).
Thus t>=h(p)>=g(p)>=T(p), and t>T(q)>=q. For every fixed k,
eventually p>=k, so

    t^k W_h(t) Phi_h(B(t))
        = t^(k+p) q
        <= t^(k+p+1)
        <= t^(2p+2)
        <= A(t).

Therefore the joint quotient retains the entire time-power
certificate. This is stronger than the square-root bound in
section 4 as a guarantee of residual superpolynomial growth
(in general the two quantitative bounds are not ordered).

The new Lean declarations joint_strong_code and
joint_strong_of_dominating implement this direct reduction without
logarithms or a root extraction. stepComparison_attained proves
the integer supremum is an actual candidate. clock_superpolynomial
states the genuine ratio definition. slowTerm_summable,
slowSum_ray_lower and slowSum_ray_time_power prove the slow
family's canonical straight-ray lower growth without needing
a complex-analytic path existence theorem. The first joint-growth
CI at 47691353146 failed on a single elaboration error (add_le_add_right
argument ordering in slowRadius_mono); the present increment
replaces it with linear arithmetic. The expanded twelve-declaration
audit is required before calling the new declarations verified.
The complete joint cardinal theorem still requires formal
transcendence and negative cardinal coding.

## 8. Spatially uniform quantitative obstruction (third increment)

The second audit at 47691954496 failed on an unfolded-composition mismatch in the strong code and an obsolete singleton identifier in the ray proof. Both are repaired. For t≥4, 0≤C≤min(t,k+2), t≤g(k+1), and W≥t^(2k), the reachable disk satisfies

    sup_{|z|≤t+C} |slowSum_g(z)| / W ≤ E_* 2^(-k).

Indeed 2(t+C)≤4t≤t², so 2^k(t+C)^k≤t^(2k). Combine the earlier whole-disk estimate with this inequality and divide by the positive clock. If P≥1, the identical bound holds with denominator WP. This is a pointwise finite estimate, uniform over the disk, not merely a claim about a chosen path. Two new Lean targets state the bounds directly, increasing the audit to 14 declarations. The cardinal quantifiers, transcendence of the explicit witness and full analytic time-power existence theorem are still not formally discharged; the updated CI has not yet run.
