#!/usr/bin/env python3
"""Numerical exploration of the slope quadratic for Tools/TetrationC2.

Goal: understand where the discriminant
    Delta = B^2 - 4 A C
is smallest, as a function of L = log b with b = exp L, so that the Lean
proof can be organised into regimes with clean rational bounds.
"""
import math

def coeffs(b, L):
    A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
    B = (-(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2)
         - (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8))
    C = ((1 - 4 * L) * (15 * b * L)
         - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2))
    return A, B, C

def Q(b, L, x):
    A, B, C = coeffs(b, L)
    return A * x * x + B * x + C

def disc(b, L):
    A, B, C = coeffs(b, L)
    return B * B - 4 * A * C

if __name__ == "__main__":
    print("L        b          A         B         C        Delta      Q(2)      ratio")
    best = None
    N = 20000
    lo, hi = 1 / math.e, 4.0
    for i in range(N + 1):
        L = lo + (hi - lo) * i / N
        b = math.exp(L)
        A, B, C = coeffs(b, L)
        D = B * B - 4 * A * C
        q2 = Q(b, L, 2.0)
        ratio = B * B / (4 * abs(A) * abs(C))
        if best is None or ratio < best[0]:
            best = (ratio, L, b, A, B, C, D, q2)
    L = best[1]; b = best[2]; A, B, C = best[3], best[4], best[5]
    print("worst ratio at L =", L, "b =", b)
    print("  A,B,C =", A, B, C)
    print("  Delta =", best[6], " Q(2) =", best[7], " ratio =", best[0])

    # ratio as a function of L, coarse picture
    print()
    print("   L        b        ratio B^2/(4|A||C|)    Q(2)        A           B           C")
    for i in range(0, 41):
        L = lo + (hi - lo) * i / 40
        b = math.exp(L)
        A, B, C = coeffs(b, L)
        ratio = B * B / (4 * abs(A) * abs(C))
        print(f"{L:8.4f} {b:9.4f} {ratio:12.4f} {Q(b,L,2.0):12.4f} "
              f"{A:11.4f} {B:11.4f} {C:11.4f}")
