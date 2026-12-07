# Avoiding Koebe quarter by truncated circular length-area

Proof route proposed 2026-12-07; only the circle/segment intersection lemma
is implemented in Lean at this point, awaiting CI. No claim of full proof
or historical priority. This removes the need to port an additional deep
theorem if the remaining elementary circle-crossing and Cauchy estimates
can be discharged.

Normalize the disk injection H so H(0)=0 and it omits v with |v|=1
(by subtracting the center image and dividing by the distance to an omitted
point). For each 0<rho<1 the image of the circle |z|=rho meets [0,v]:
the image of the smaller open disk contains 0, is open by the holomorphic
open mapping theorem for injections, and omits v. A boundary point along
the segment belongs to the compact image of the smaller closed disk, but
not to the image of its interior. Thus its preimage lies on the circle.
In particular, the image circle has a point of norm <=1.

Define S = {z in unit disk : |H(z)| <= 2}. The target area of H(S) is
at most 4*pi. Tau Ceti v4.37.0-rc1, Conformal/LengthArea.lean,
exists_circleImageLength_sq_lt_of_volume_image, gives a radius rho in
(r0,1/2) with circleImageLength H S 0 rho < 1 whenever
8*pi^2 < log((1/2)/r0). Choose r0=(1/2)*exp(-100) (using pi<4,
a larger exponent such as 200 suffices with this coarse bound).
Use r0=(1/2)*exp(-200) henceforth. The square-length threshold is 1.
If the image circle reaches norm 2 from a point of norm <=1, its
first-crossing arc lies in S. Its endpoint distance is at least 1 by
the reverse triangle inequality. The tagged
ofReal_dist_le_circleImageLength theorem contradicts length <1.
Thus the entire circle has norm <2. Maximum modulus on its disk gives
|H|<=2 on ball 0 r0. Cauchy's derivative estimate on circles of radius
r0/2 around points of ball 0 (r0/2) bounds |H'| by 4/r0;
the first r0/2 of each ray has length <=2. No Koebe theorem needed.

For the rest of the radial proof use a=r0/2, a universal positive constant.
The general Cauchy-Schwarz bound is
(∫_a^1 v)^2 <= ((1-a)/a) ∫_a^1 r*v^2 <= (1/a) ∫_a^1 r*v^2.
The existing outer-half result is its special case. The same truncated
annular metric and disk-indicator selection work with the larger fixed
constant 1/a, at the cost of much worse but irrelevant universal constants.
The local-to-global recurrence needs only an absolute finite constant.

Still required in Lean: measurable preimage S; apply tagged Wolff estimate
to S; formalize the first circle crossing and chord lower bound; maximum
modulus and Cauchy derivative estimate; general outer radius estimate and
annular crossing metric budget; combine with Hall good-direction selection.
No assumptions may be inserted as axioms.
