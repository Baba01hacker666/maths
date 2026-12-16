#!/usr/bin/env python3
"""Numerical audit of the generator `tet6` on `[-1, 1]` for the physical slope.

The physical slope `a1` is the smaller root of the compatibility quadratic
`A a1^2 + B a1 + C = 0` with `A < 0`, `B > 0`, `C < 0`.

Two questions matter for the global `C^2` extension:

* is `tet6` nonnegative on `[-1, 1]`?  (the lower logarithmic branch
  `log (tet6 (y + 1)) / L` needs `tet6 > 0` there);
* is `tet6` strictly increasing on `[-1, 1]`?

The script prints `min tet6` and `min tet6'` for a range of bases and locates
the critical base at which `tet6` starts to dip below zero.
"""
import math

# ---------------------------------------------------------------- coefficients
def quad_coeffs(b, L):
    """Coefficients `A`, `B`, `C` of the compatibility quadratic."""
    A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
    B = -(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2) - \
        (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8)
    C = (1 - 4 * L) * (15 * b * L) - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2)
    return A, B, C


def phys_slope(b, L):
    """The smaller root of the compatibility quadratic."""
    A, B, C = quad_coeffs(b, L)
    disc = B * B - 4 * A * C
    return (-B + math.sqrt(disc)) / (2 * A)


def coefficients(b, L, a1):
    """The generator coefficients `a2, ..., a6`."""
    a2 = ((1 + b * L ** 3) * a1 ** 2 - (7 + 16 * L + 7 * b * L ** 2) * a1 +
          15 * b * L) / (2 * (1 - b * L ** 2))
    a5 = ((1 + b * L ** 2) / (4 * L) + 1) * a1 - 3 * b / 4
    a3 = b / 2 - a1 - a5
    a6 = (b * L ** 2 - 1) / (4 * L) * a1 + a2 - (b - 2)
    a4 = (b - 2) / 2 - a2 - a6
    return a2, a3, a4, a5, a6


def tet6(b, L, a1, y):
    a2, a3, a4, a5, a6 = coefficients(b, L, a1)
    return (1 + a1 * y + a2 * y ** 2 + a3 * y ** 3 + a4 * y ** 4 +
            a5 * y ** 5 + a6 * y ** 6)


def tet6_deriv(b, L, a1, y):
    a2, a3, a4, a5, a6 = coefficients(b, L, a1)
    return (a1 + 2 * a2 * y + 3 * a3 * y ** 2 + 4 * a4 * y ** 3 +
            5 * a5 * y ** 4 + 6 * a6 * y ** 5)


# ------------------------------------------------------------------- scanning
def scan(L, n=4001):
    """Return `(min tet6, argmin, min tet6', argmin)` on `[-1, 1]`."""
    b = math.exp(L)
    a1 = phys_slope(b, L)
    best = (1e18, 0.0)
    bestd = (1e18, 0.0)
    for i in range(n):
        y = -1 + 2 * i / (n - 1)
        v = tet6(b, L, a1, y)
        if v < best[0]:
            best = (v, y)
        d = tet6_deriv(b, L, a1, y)
        if d < bestd[0]:
            bestd = (d, y)
    return best + bestd


def threshold(n=2001):
    """Locate the critical `L` at which `min tet6` becomes negative."""
    lo, hi = 1 / math.e, 6.0
    for _ in range(45):
        mid = (lo + hi) / 2
        if scan(mid, n)[0] < 0:
            hi = mid
        else:
            lo = mid
    return (lo + hi) / 2


if __name__ == "__main__":
    print(f"{'L':>8} {'b':>12} {'a1':>9} {'min tet6':>12} {'argmin':>8} "
          f"{'min tet6prime':>14} {'argmin':>8}")
    for i in range(0, 25):
        L = 1 / math.e + (5 - 1 / math.e) * i / 24
        b = math.exp(L)
        a1 = phys_slope(b, L)
        v, y, d, yd = scan(L)
        print(f"{L:8.4f} {b:12.5f} {a1:9.5f} {v:12.6f} {y:8.4f} {d:14.6f} {yd:8.4f}")
    print()
    Lstar = threshold()
    print(f"critical base: L* = {Lstar:.6f}, b* = {math.exp(Lstar):.4f}")
    b = math.exp(Lstar)
    a1 = phys_slope(b, Lstar)
    a2, a3, a4, a5, a6 = coefficients(b, Lstar, a1)
    print(f"  a1 = {a1:.6f}  a2 = {a2:.6f}  a3 = {a3:.6f}  a4 = {a4:.6f}  "
          f"a5 = {a5:.6f}  a6 = {a6:.6f}")
