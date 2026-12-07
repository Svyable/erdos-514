# Smooth bounded potential for the short-ascent escape budget

**Written alternative for #514(ii), not a Lean proof.** This replaces the logarithmic annulus first/last-hit step in [the active Riemann-mapping work](https://github.com/Svyable/erdos-514/pull/44) by a chain-rule estimate with a smooth globally defined function. It does not settle Hall's angle estimate or close the unconditional theorem.

For K=e^L>1 and z∈ℂ, set

    Φ_K(z)= ½ log[(1+|z|²)/(1+|z|²/K)],
    ρ_K(z)= K / [(K+|z|²) sqrt(1+|z|²)].

On every C¹ radial image g, the chain rule gives |(Φ_K∘g)'|≤ρ_K(g)|g'|. Indeed the derivative of Φ_K with respect to r² is (K−1)/(2(1+r²)(K+r²)); use |Re(conj(g)g')|≤r|g'| and r≤sqrt(1+r²). Also

    ∫_ℂ ρ_K² ≤ π log(1+K)+π/2 ≤ 2πL  (L≥2).

For the energy, split the plane into r≤√K and r>√K. The two bounds for ρ_K² are respectively 1/(1+r²) and K²/r⁶, giving the two terms.

Suppose all the considered rays have |g(a)|≤2 at a fixed a>0. If at any later interior radius a ray has |g(t)|≥√K, then the potential gain is at least ½ log((1+K)/10)≥L/4 for L≥2 log 10. Integrating the derivative inequality on [a,t] shows that the weighted length on that ray is at least L/4, regardless of how many times the image enters or leaves the disk. Cauchy–Schwarz, with radial area weight r≥a, then gives squared weighted-speed budget at least a L²/16 along each escaping angle. The polar conformal energy bound and Markov make the unnormalized angular measure of these angles at most 32π/(aL). In a cutoff Lean formulation one can first restrict to larger and larger centered disk cutoffs for the nonnegative energy and pass by monotone convergence; the potential estimate itself does not require any cutoff.

One angular budget is enough. Write T_u for the weighted length from a to 1. The energy estimate and Cauchy–Schwarz bound the measure of {T_u≥L/4} by 32π/(aL). If a particular ray has T_u<L/4, it never reaches |g|=√K by the potential gain above. On that disk one has ρ_K≥1/(2 sqrt(1+K)). Its ordinary tail length is therefore <(L/2)sqrt(1+K), using the **same** T_u bound. There is no second area cutoff, Markov estimate, or union step.

For a modulus-good angular set of unnormalized measure μ>0, use 0<a<1, L≥max(2,2 log 10), and L>32π/(aμ). The intersection with good weighted-length rays has positive measure. Add the central length and undo the normalization by the distance from center to omitted point. The existing weighted-energy lemma accepts the measurable global metric ρ_K directly. Passing from closed finite FTC segments to the open radial tail uses only endpoints of measure zero.

## Landing and Lean decomposition

Land this and the chord Hall argument as a written research note, independently of any claim that #514(ii) is fully proved. For the Lean follow-up, check the real derivative and on-disk lower bound first; next check the polar integral bound, then the finite-segment FTC crossing and one Markov comparison. The generic covering prerequisite of the Hall proof requires a successful dedicated check on [#48](https://github.com/Svyable/erdos-514/pull/48). The active [#44](https://github.com/Svyable/erdos-514/pull/44) mapping/topology infrastructure and its exact audit are separate. The final goal is the exact normalized UniformShortAscent and an unconditional comparator replay, not simply a green build of this written-note branch.
