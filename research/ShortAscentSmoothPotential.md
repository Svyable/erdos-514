# Smooth bounded potential for the short-ascent escape budget

**Written alternative for #514(ii), not a Lean proof.** This replaces the logarithmic annulus first/last-hit step in [the active Riemann-mapping work](https://github.com/Svyable/erdos-514/pull/44) by a chain-rule estimate with a smooth globally defined function. It does not settle Hall's angle estimate or close the unconditional theorem.

For K=e^L>1 and z∈ℂ, set

    Φ_K(z)= ½ log[(1+|z|²)/(1+|z|²/K)],
    ρ_K(z)= K / [(K+|z|²) sqrt(1+|z|²)].

On every C¹ radial image g, the chain rule gives |(Φ_K∘g)'|≤ρ_K(g)|g'|. Indeed the derivative of Φ_K with respect to r² is (K−1)/(2(1+r²)(K+r²)); use |Re(conj(g)g')|≤r|g'| and r≤sqrt(1+r²). Also

    ∫_ℂ ρ_K² ≤ π log(1+K)+π/2 ≤ 2πL  (L≥2).

For the energy, split the plane into r≤√K and r>√K. The two bounds for ρ_K² are respectively 1/(1+r²) and K²/r⁶, giving the two terms.

Suppose all the considered rays have |g(a)|≤2 at a fixed a>0. If at any later interior radius a ray has |g(t)|≥√K, then the potential gain is at least ½ log((1+K)/10)≥L/4 for L≥2 log 10. Integrating the derivative inequality on [a,t] shows that the weighted length on that ray is at least L/4, regardless of how many times the image enters or leaves the disk. Cauchy–Schwarz, with radial area weight r≥a, then gives squared weighted-speed budget at least a L²/16 along each escaping angle. The polar conformal energy bound and Markov make the unnormalized angular measure of these angles at most 32π/(aL). In a cutoff Lean formulation one can first restrict to larger and larger centered disk cutoffs for the nonnegative energy and pass by monotone convergence; the potential estimate itself does not require any cutoff.

For example, if the modulus-good angular set has measure μ>0, choosing L>128π/(aμ) makes the escaping bad-angle measure smaller than μ/4. On nonescaping rays the ordinary speed is bounded by the existing cutoff area budget πK, and the second speed threshold can be selected so its bad-angle budget is also <μ/4. The existing union selection and boundary/rectifiability work then apply once the Hall estimate and central hypotheses have been proved with the required normalizations. This avoids a last lower hit, a first upper hit, and all composition with log |g| near zero.
