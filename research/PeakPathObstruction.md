# Following a fixed fraction of the maximum modulus can fail at finite order

Let `f(z) = exp(z⁴+z²)(1+sin z)` and let `M(r)` be the circle maximum
modulus from the repository's exact Erdős 514 definitions.
Every continuous escaping curve has arbitrarily late points where
`|f(z)|/M(|z|)<ε`, for each ε>0. Moreover `exp(r⁴+r²)≤M(r)≤exp(2r⁴)`
for r≥2. Thus the example has order four.

Use the exact exponent deficit `8x²(r²−x²)+2x²` for `x=|Im z|`.
At alternating sine extrema on the real axis, the bad half-circle
has ratio at most `8/r²` for r≥4. For x<1/2 on it, write
`1+sin z=1−cos(z−z₀)` at the bad real endpoint, and combine its
quadratic zero with the exponential deficit. For x≥1/2 the exponent
deficit alone suffices. The imaginary-axis ratio is also at most
`8/r²`. Thus an eventually good path would have fixed sign of its
real part and must hit a bad half-circle, contradiction.

This is a fixed-fraction obstruction, **not** a counterexample to
escape at `M(r)^ε` and not a path-length estimate. For background on
the different exact-maximizer discontinuity problem, see Pardo-Simón
and Sixsmith, [arXiv:1911.05408](https://arxiv.org/abs/1911.05408).
No literature priority is asserted.

Reproduce:
```sh
lake build Erdos514.Defs
lake env lean -DwarningAsError=true research/PeakPathObstruction.lean
```
