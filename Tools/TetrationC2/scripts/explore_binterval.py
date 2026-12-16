#!/usr/bin/env python3
"""For fixed L, find the interval of b on which Delta(b, L) > 0 that contains
b = exp L, and compare it with the tangent lower bound b >= 1 + L.

If Delta > 0 holds on [1 + L, U(L)] with U(L) comfortably above exp L, the
Lean proof only needs an upper bound for exp L, not a full interval analysis.
"""
import math

def A_of(b, L):
    return (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)

def B_of(b, L):
    return (-(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2)
            - (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8))

def C_of(b, L):
    return ((1 - 4 * L) * (15 * b * L)
            - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2))

def disc(b, L):
    return B_of(b, L) ** 2 - 4 * A_of(b, L) * C_of(b, L)

def roots_of_disc(b, L):
    """Roots of the quartic in b, found by scanning (the quartic is tame)."""
    xs = [i * 0.05 for i in range(1, 4000)]
    vals = [disc(x, L) for x in xs]
    roots = []
    for i in range(len(xs) - 1):
        if vals[i] == 0:
            roots.append(xs[i])
        elif vals[i] * vals[i + 1] < 0:
            lo, hi = xs[i], xs[i + 1]
            for _ in range(80):
                mid = (lo + hi) / 2
                if disc(lo, L) * disc(mid, L) <= 0:
                    hi = mid
                else:
                    lo = mid
            roots.append((lo + hi) / 2)
    return roots

print(f"{'L':>8} {'exp L':>10} {'1+L':>8} {'roots of Delta(b,L)':>60} {'U/e^L':>8}")
for i in range(0, 25):
    L = 1 / math.e + (4 - 1 / math.e) * i / 24
    b = math.exp(L)
    rs = roots_of_disc(b, L)
    # interval containing b
    up = None
    for r in rs:
        if r > b:
            up = r
            break
    ratio = (up / b) if up else float('nan')
    print(f"{L:8.4f} {b:10.4f} {1+L:8.4f} {str([round(r,3) for r in rs]):>60} {ratio:8.4f}")
