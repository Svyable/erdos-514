# Finite Hall assembly: exact remaining interfaces

2026-12-07. Integration companion to PR #65. The written argument below
uses the already merged canonical decomposition, polar/inner Green bounds,
angular transport and singular-scale integrals. New Lean declarations in
HallPeriodicLift and HallZeroBudget await exact-head CI. No unconditional
finite Hall or 514(ii) kernel claim.

## Budget and constants

Set M = log B - log |g(0)|, using the hypotheses of
HallCanonical.exists_hall_center_budget. Write H = deficit B h for the
zero-free remainder and m_a for the positive divisor multiplicities.
For each actual zero a, write q_a=|a| and phi_a=phase(a) in [0,2pi].

The center identity is
    H(0) + sum_a m_a log(1/q_a) = M,
with nonnegative summands.

On the one-period angular volume mu, form the positive measure
    nu = H(exp(i phi)) mu(dphi)/(2pi)
         + sum_{q_a>1/2} m_a (1-q_a) delta_phi_a.
The boundary values H are nonnegative by HallDeficit, and their normalized
integral is H(0) by deficit_center_average. Since 1-q<=log(1/q),
nu has mass <=M and is supported on [0,2pi]. Both endpoint representatives
are allowed; the continuous boundary part charges neither endpoint.

Let J(theta)=sum_a m_a singular(q_a,phi_a,theta), using HallZeroBudget.
Its proposed formal bound is int J dmu <= C_J M, where
    C_J = 384pi + 6pi + 24pi/log 2.
The finite union of zero directions (including seam copies) is null.

Away from these directions and for every r in [0,1), canonical Green
factors and the harmonic Poisson kernel satisfy the pointwise majorant
    deficit B g(r exp(i theta))
       <= 16 M + J(theta)
          + 4pi^2 int P_(1-r)(d(theta,phi)) dnu(phi).
The small-radius outer Green constant 16 and harmonic constant 2 are
both paid by the same center budget, not counted twice. The regular
outer-zero coefficient and harmonic coefficient are both 4pi^2.

For M<=L/64 set j=L/4, lambda=L/(128pi^2). Then the constant term,
singular threshold and regular potential outside the exceptional set
are each <=L/4. The wrapped maximal transport gives
    mu(exceptional) <=30 M/lambda.
The singular Markov bound is <=4 C_J M/L. Thus the finite-disk Hall
constant can be taken as
    C_H = 4 C_J + 3840pi^2.
When M>L/64, the trivial 2pi total mass bound suffices since C_H>=128pi.
All statements are in strict modulus-event form at a zero; no real log
at zero is needed.

## Remaining Lean integration (not hidden premises)

1. Discharge the explicit real weak maximal premise in
   HallPeriodicLift.exceptional_measure_le using PR #48's
   real_weak_maximal_bound when it is audited and on main.
2. Implement the actual boundary measure with withDensity of angularVolume.
   Convert deficit_center_average and deficit_poisson using
   Real.circleAverage_def, intervalIntegral.integral_of_le,
   integral_Icc_eq_integral_Ioc, ofReal_integral_eq_lintegral_ofReal
   and lintegral_withDensity_eq_lintegral_mul. The boundary density
   is continuous on the compact interval and nonnegative there.
   For measurability on the whole line, clamp the angle to [0,2pi].
3. Add finite weighted dirac measures and prove the regular potential is
   their lintegral plus the boundary-data lintegral. All phase points
   are in the window. The mass bound is the existing center identity.
4. Prove every interior zero lies in the finite divisor support.
   Analyticity, nonidentity and isolated zeros give positive order.
   Then off the finite phase-null set, g(r exp(i theta)) is nonzero
   (r=0 is already nonzero).
5. Combine HallZeroBudget.canonical_le_envelopes and polar_poisson_bound,
   sum with multiplicities, apply wrapped_radial_bad_measure_le,
   and translate strict modulus events to the deficit inequality.
   Use HallTruncation to pass to full-disk rays once good radii exist.

This is one finite-disk Hall theorem, not a collection of unrelated
inequalities. The alternative chord-metric route in PR #60 can use
the same center identity and singular majorants; do not add the two
routes' exceptional-set bounds together. The remaining short-ascent
geometry is independently being developed in PRs #54, #61–#63.
