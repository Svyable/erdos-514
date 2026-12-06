# Short ascent without Koebe's quarter theorem

2026-12-06. AI-assisted written proof proposal with Sven Hardy Benson. Not Lean-verified, independently reviewed, or claimed novel. Stacked on the holomorphic Hall proposal (#34). This replaces just the normalization step of [ShortAscentAnnularArea.md](ShortAscentAnnularArea.md). It uses a deliberately nonsharp elementary disk-image lemma (a Bloch-type argument), not a proof or invocation of the Koebe quarter theorem. All constants are absolute; optimizing them is irrelevant to the short-ascent application.

## 1. Elementary local image disk

Let W be holomorphic on the unit disk. If W'(0) is nonzero, its image contains an open disk of radius at least R |W'(0)|/32 for each 0<R<1 (the center can depend on R).

Proof. On |z|<=R choose z_0 maximizing the continuous function

    (R-|z|)|W'(z)|.

The maximum M_0 is positive, attained in the interior, and at least R|W'(0)|. Write A=|W'(z_0)| and r=(R-|z_0|)/2, so Ar=M_0/2. For |z-z_0|<=r, maximality gives |W'(z)|<=2A: indeed R-|z|>=r.

Expand W' in a Taylor series about z_0. Cauchy's coefficient estimate on the radius-r circle gives for |h|<=r/8

    |W'(z_0+h)-W'(z_0)| <= 2A sum_{k>=1} (|h|/r)^k
                          <= 2A/7.

Integrate along the straight segment to obtain

    |W(z_0+h)-W(z_0)-W'(z_0)h| <= (2A/7)|h|.

Put rho=r/8. For |b-W(z_0)|<A rho/2 and |h|=rho, the difference of W(z_0+h)-b from W'(z_0)h has modulus strictly less than

    (2/7+1/2) A rho < A rho.

Rouche's theorem gives a zero of W(z_0+h)-b inside the radius-rho disk. Thus the image contains the open disk about W(z_0) of radius A rho/2 = M_0/32 >= R|W'(0)|/32. The argument does not require W to be injective.

## 2. A logarithmic omitted-point estimate

Suppose F maps the disk conformally onto a proper plane domain D, F(0)=a, and w is any point outside D. Set d=|a-w|>0. The holomorphic nonvanishing function (F-w)/(a-w) on the disk has a holomorphic logarithm W with W(0)=0. This is the usual primitive construction on a simply connected disk: integrate F'/(F-w), normalize to vanish at zero, and differentiate the ratio of exp W to (F-w)/(a-w). No boundary extension or growth theorem is used.

The map exp W is injective because F is injective. Consequently the image W(disk) cannot contain any open disk of radius >pi: such a disk would contain its center plus and minus pi*i, two different values with the same exponential, contradicting injectivity of exp W.

Section 1, for all R<1, therefore implies

    |W'(0)| <= 32 pi.

Apply the same lemma to u -> W(z+(1-|z|)u) on the unit disk. Its exponential is still injective. We obtain at every z

    |W'(z)| <= 32 pi/(1-|z|).

On each first half-radius z=t exp(i theta), 0<=t<=1/2, integration yields |W(z)|<=32 pi, and |W'(z)|<=64 pi. With H=(F-a)/d we have

    |H(z)| <= 1+exp(32 pi),
    |H'(z)| = |exp W(z)| |W'(z)| <= 64 pi exp(32 pi).

Therefore the first half-radius of H has length at most 32 pi exp(32 pi). Set R_0=2+exp(32 pi). The entire first half-radius stays strictly inside the disk of radius R_0.

## 3. Replacement in the annular-area proof

Use precisely the remainder of ShortAscentAnnularArea.md with this larger R_0 and initial length constant. For completeness, if R>R_0, every radial image reaching beyond R crosses the normalized annulus after radial time 1/2. For the metric 1/|H| in that annulus, its weighted length is at least log(R/R_0); Cauchy-Schwarz with polar weight t, Tonelli, and injective area change give

    angular_length{theta : sup |H(t exp(i theta))|>R}
       <= 2 pi log(2)/log(R/R_0).

On the remaining rays the outer length squared is at most log(2) times their radial area energy in the closed disk of radius R. The integral of this energy over angles is at most pi R^2, again by injective area change. Thus the angles on nonescaping rays with outer length greater than L have measure at most pi R^2 log(2)/L^2. For any measurable angle set G of measure at least m>0, choose R and L so each exception has measure less than m/4. Some ray in G then has F-length at most

    d (32 pi exp(32 pi)+L).

Take w outside D with d<=2 dist(a, boundary D) to get the same C_m dist(a,boundary D) conclusion as the original annular-area argument. Such w exists by the positive distance from a to the complement of an open set and the equality of complement and boundary distances for interior points. The finite length gives a Cauchy endpoint, which lies on the boundary by continuity of the conformal inverse. These are the original endpoint arguments, not new assumptions.

In particular one can feed the positive-angular-measure good rays from [HolomorphicHall.md](HolomorphicHall.md) into this proof, then use the existing stage and arc-time reductions. The maximum-modulus/length conclusion is unchanged.

## 4. Formalization decision and precise remaining obligations

This replacement removes the need to import or port a *sharp* Koebe quarter or distortion theorem, conditional on formalizing this much weaker image-disk estimate. It does not remove the Riemann mapping theorem, the harmonic Poisson and finite Blaschke Hall proof, injective conformal area change, polar integration, or the sublevel topology and endpoint/arc-length interfaces. None is silently assumed in Lean.

The first independent formal target should be Section 1 with a nonsharp constant. It depends on maximum attainment on a closed disk, Cauchy estimates/Taylor expansion for W', integration along a segment, and Rouche (or a contraction mapping proof using the same derivative bound). For example the last step can avoid Rouche by using the map T(h)=h-(W(z_0+h)-b)/W'(z_0): on the closed radius-rho disk it has Lipschitz constant <=2/7, and maps the disk into itself because |T(0)|<rho/2. Completeness then gives a fixed point. This alternative trades complex argument-principle machinery for ordinary metric fixed-point theory. Neither alternative has been checked against the pinned Mathlib API in this note.

A formal dependency comparison should select whichever of the existing Koebe route or this nonsharp local route actually has the shorter standard-axiom implementation. No claim is made that the latter has a measured lower implementation cost. It is a mathematical alternative eliminating an exact theorem dependency, not a new unconditional Lean proof of 514(ii).

## Provenance

The disk-image lemma is the classical elementary proof pattern of Bloch's theorem (local maximizing derivative, Taylor bound and a disk covering argument); no historical priority is claimed. The annular area mechanism and application are inherited from the preceding repository notes and the Lewis–Rossi–Weitsman 1984 short-ascent approach, https://doi.org/10.1007/BF02384375. This note neither changes Palomar/Comparator targets nor claims the analytic bridge is formally complete.
