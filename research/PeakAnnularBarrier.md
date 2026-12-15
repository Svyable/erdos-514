# Annular separation for the finite-order peak obstruction

For the witness from PR #100, `f(z) = exp(z^4 + z^2) (1 + sin z)`,
`Peak514.annular_peak_barrier` proves that any preconnected subset of
the complex plane meeting both `|z| < R` and `|z| > R + 2π`, for
`R ≥ 4`, contains a point in the closed intervening annulus with
`|f(z)| / M(|z|) ≤ 8 / R²`. No path parametrization is assumed.

The continuous scalar separator has its zero set on the positive and
negative bad half-circles, joined by the necessary interval on the axis.
Intermediate value on preconnected sets forces a zero.
`Peak514.bounded_preconnected_fraction` then bounds every preconnected
subset of a fixed positive-fraction superlevel set, including each
connected component. This neither decides the power-comparison statement
nor supplies a lower bound on the length of a superpolynomial escape path.

The proof source is the previously audited `PeakAnnularBarrier.lean`
(SHA-256 `0379e45ee2189adac53adf0b6259c80bb6be61c074059eb020cc7eee42ad3eae`).
Replay on the repository's pinned toolchain:

```sh
lake build Erdos514.Defs
mkdir -p .lake/build/lib/lean/research
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/PeakPathObstruction.olean research/PeakPathObstruction.lean
lake env lean -DwarningAsError=true -o .lake/build/lib/lean/research/PeakAnnularBarrier.olean research/PeakAnnularBarrier.lean
```

Both target declarations print only standard axioms. Mathematical and
formalization priority beyond this repository is not asserted.
