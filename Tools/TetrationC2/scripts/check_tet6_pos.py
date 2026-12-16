#!/usr/bin/env python3
"""Check that the generator `tet6` is positive on `(-1, 1]` for the physical
slope, and locate the worst base.

The physical slope is the smaller root of the compatibility quadratic
`A a1^2 + B a1 + C = 0` with `A < 0`, `B > 0`, `C < 0`.
"""
import math


def coeffs(b, L):
    a2 = ((1 + b * L ** 3) * 0 - (7 + 16 * L + 7 * b * L ** 2) * 0 + 15 * b * L) / 0 if False else None
    return a2


def quad_coeffs(b, L):
    A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
    B = -(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2) - (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8)
    C = (1 - 4 * L) * (15 * b * L) - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2)
    return A, B, C


def phys_slope(b, L):
    A, B, C = quad_coeffs(b, L)
    disc = B * B - 4 * A * C
    return (-B + math.sqrt(disc)) / (2 * A)


def a2(b, L, a1):
    return ((1 + b * L ** 3) * a1 ** 2 - (7 + 16 * L + 7 * b * L ** 2) * a1 + 15 * b * L) / \
        (2 * (1 - b * L ** 2))


def a5(b, L, a1):
    return ((1 + b * L ** 2) / (4 * L) + 1) * a1 - 3 * b / 4


def a3(b, L, a1):
    return b / 2 - a1 - a5(b, L, a1)


def a6(b, L, a1):
    return (b * L ** 2 - 1) / (4 * L) * a1 + a2(b, L, a1) - (b - 2)


def a4(b, L, a1):
    return (b - 2) / 2 - a2(b, L, a1) - a6(b, L, a1)


def tet6(b, L, a1, y):
    return (1 + a1 * y + a2(b, L, a1) * y ** 2 + a3(b, L, a1) * y ** 3 +
            a4(b, L, a1) * y ** 4 + a5(b, L, a1) * y ** 5 + a6(b, L, a1) * y ** 6)


def min_on(b, L, a1, n=20001):
    lo, hi = -1.0, 1.0
    best = (1e18, 0.0)
    for i in range(n):
        y = lo + (hi - lo) * i / (n - 1)
        v = tet6(b, L, a1, y)
        if v < best[0]:
            best = (v, y)
    return best


if __name__ == "__main__":
    print(f"{'L':>10} {'b':>14} {'a1':>12} {'min tet6':>14} {'argmin':>8}")
    worst = (1e18, None)
    for i in range(0, 61):
        L = 1 / math.e + (4 - 1 / math.e) * i / 60
        b = math.exp(L)
        try:
            a1 = phys_slope(b, L)
        except ValueError:
            print(f"{L:10.6f}  negative discriminant")
            continue
        v, y = min_on(b, L, a1, 2001)
        if v < worst[0]:
            worst = (v, (L, b, a1, y))
        if i % 5 == 0:
            print(f"{L:10.6f} {b:14.8f} {a1:12.6f} {v:14.8f} {y:8.4f}")
    print()
    print("worst:", worst)
    L, b, a1, y = worst[1]
    print(f"  L = {L}, b = {b}, a1 = {a1}, argmin = {y}")
    print(f"  coefficients: a2 = {a2(b,L,a1)}, a3 = {a3(b,L,a1)}, a4 = {a4(b,L,a1)},")
    print(f"                a5 = {a5(b,L,a1)}, a6 = {a6(b,L,a1)}")
    print(f"  tet6(-1) = {tet6(b,L,a1,-1)}, tet6(0) = {tet6(b,L,a1,0)}, tet6(1) = {tet6(b,L,a1,1)}")
