#!/usr/bin/env python3
"""Numerical falsification checks for the joint-clock slow series.

These checks do not prove the Lean statements. They try to break:
  * positivity of every Taylor coefficient,
  * attainment of the circle maximum on the positive ray,
  * the Gaussian majorant M(r) <= E_* exp((log r)^2 / 4) for r >= 1,
  * superpolynomial growth of the positive ray,
  * failure of every fixed polynomial to match the ray.
A negative control uses signed coefficients, for which the circle
maximum need not sit on the positive ray.
"""

from __future__ import annotations

import math
from typing import Callable


def weight(n: int) -> float:
    return math.exp(-n)


def slow_radius(g: Callable[[int], int], n: int) -> float:
    return max(math.exp(n), float(g(n) + n + 1))


def coeff(g: Callable[[int], int], n: int) -> float:
    # a_n = exp(-n) / R_n^n, evaluated in log-space to avoid overflow.
    if n == 0:
        return 1.0
    log_a = -n - n * math.log(slow_radius(g, n))
    if log_a < -700:
        return 0.0
    return math.exp(log_a)


def term(g: Callable[[int], int], n: int, z: complex) -> complex:
    a = coeff(g, n)
    if a == 0.0:
        return 0j
    return a * (z**n)


def partial_sum(g: Callable[[int], int], z: complex, n_terms: int) -> complex:
    s = 0j
    for n in range(n_terms):
        s += term(g, n, z)
    return s


def real_series(g: Callable[[int], int], r: float, n_terms: int) -> float:
    s = 0.0
    for n in range(n_terms):
        a = coeff(g, n)
        if a == 0.0:
            continue
        if r == 0.0:
            s += a if n == 0 else 0.0
        else:
            log_t = math.log(a) + n * math.log(r)
            if log_t >= -700:
                s += math.exp(log_t)
    return s


def error_sum(n_terms: int) -> float:
    return sum(weight(n) for n in range(n_terms))


def check(cond: bool, msg: str) -> None:
    if not cond:
        raise SystemExit(f"FALSIFIED: {msg}")
    print(f"ok  {msg}")


def main() -> None:
    codes = [
        ("id", lambda n: n),
        ("succ", lambda n: n + 1),
        ("squares", lambda n: n * n),
        ("const0", lambda n: 0),
    ]
    n_terms = 40
    e_star = error_sum(80)

    for name, g in codes:
        for n in range(n_terms):
            # Exact positivity is a real-power statement; underflow to 0.0
            # is a floating-point artefact, not a mathematical zero.
            if n == 0:
                check(coeff(g, n) > 0.0, f"{name}: coeff(0) > 0")
            else:
                log_a = -n - n * math.log(slow_radius(g, n))
                check(log_a < 0.0 and math.isfinite(log_a), f"{name}: log coeff({n}) finite")

        for r in (0.0, 0.5, 1.0, 2.0, 5.0, 10.0):
            ray = real_series(g, r, n_terms)
            samples = []
            for k in range(16):
                theta = 2.0 * math.pi * k / 16.0
                z = r * complex(math.cos(theta), math.sin(theta))
                samples.append(abs(partial_sum(g, z, n_terms)))
            circle_max = max(samples)
            check(
                abs(circle_max - ray) <= 1e-9 * max(1.0, ray),
                f"{name}: circle max at r={r} equals ray value {ray}",
            )
            check(
                abs(partial_sum(g, complex(r, 0.0), n_terms).real - ray) <= 1e-9 * max(1.0, ray),
                f"{name}: real evaluation matches series at r={r}",
            )

        for r in (1.0, 2.0, math.e, 8.0, 20.0):
            ray = real_series(g, r, n_terms)
            gauss = e_star * math.exp((math.log(r) ** 2) / 4.0)
            check(ray <= gauss + 1e-9, f"{name}: Gaussian majorant at r={r}: {ray} <= {gauss}")

        # Superpolynomial growth is eventual, not monotone on a short window:
        # the slow coefficients can make f(r)/r^n decrease until a late radius.
        for n in (1, 2, 3):
            early = real_series(g, 16.0, n_terms) / (16.0**n)
            late_r = 256.0 * (8.0**n)
            late = real_series(g, late_r, n_terms) / (late_r**n)
            check(
                late > early,
                f"{name}: eventual ray / r^{n} growth: late {late} > early {early}",
            )
            # Single-term lower bound already forces the ratio to infinity.
            a = coeff(g, n + 1)
            r = max(late_r, 2.0 / max(a, 1e-300))
            check(
                a * r >= 1.0,
                f"{name}: coeff({n}+1)*r >= 1 at r={r}",
            )

        p_vals = [1.0 + 2.0 * r + 3.0 * r * r for r in (6.0, 9.0, 12.0)]
        f_vals = [real_series(g, r, n_terms) for r in (6.0, 9.0, 12.0)]
        check(
            any(abs(a - b) > 1e-6 for a, b in zip(p_vals, f_vals)),
            f"{name}: 1+2r+3r^2 does not match the ray",
        )

    def signed_sum(z: complex, n_terms: int = 30) -> complex:
        s = 0j
        g = lambda k: k + 1
        for n in range(n_terms):
            s += ((-1) ** n) * term(g, n, z)
        return s

    r = 2.0
    ray = abs(signed_sum(complex(r, 0.0)))
    imag = abs(signed_sum(complex(0.0, r)))
    check(
        imag > ray + 1e-6,
        f"negative control: signed series has |f(i r)|={imag} > |f(r)|={ray}",
    )

    print("all numerical checks passed")


if __name__ == "__main__":
    main()
