#!/usr/bin/env python3
"""Data for the range `L >= 9/4` of the compact-range discriminant proof.

For `L > 9/4` the witness expression
    F_L(b) = 256 L^2 + 4 - b L P(L) + b^2 L^3 (4 - 9 + ...)   [4-4L >= 0 flips]
is *convex* in b, so we complete the square:
    F_L(b) >= 256 L^2 + 4 - P(L)^2 / (4 L (4 L - 9)).
We need  k(L) := 4 L (4L - 9) (256 L^2 + 4) - P(L)^2 > 0.
"""
from fractions import Fraction as Fr
import math

def P_of(L):
    return 32 * L ** 3 - 136 * L ** 2 + 176 * L - 39

def k_of(L):
    return 4 * L * (4 * L - 9) * (256 * L ** 2 + 4) - P_of(L) ** 2

def expand_at(poly_coeffs, L0):
    """poly: list of coefficients (deg 0 first).  Returns coefficients of poly(L0+t)."""
    deg = len(poly_coeffs) - 1
    # (L0+t)^i
    powers = []
    for i in range(deg + 1):
        row = [Fr(0)] * (i + 1)
        for j in range(i + 1):
            row[j] = Fr(math.comb(i, j)) * Fr(L0) ** (i - j)
        powers.append(row)
    out = [Fr(0)] * (deg + 1)
    for i in range(deg + 1):
        c = Fr(poly_coeffs[i])
        if c == 0:
            continue
        for j in range(i + 1):
            out[j] += c * powers[i][j]
    return out

def k_coeffs():
    # k(L) = -1024 L^6 + 12800 L^5 - 38976 L^4 + 50368 L^3 - 41584 L^2 + 13728 L - 1521
    # (recomputed below from scratch to be safe)
    P = [Fr(-39), Fr(176), Fr(-136), Fr(32)]
    # P^2
    Psq = [Fr(0)] * 7
    for i in range(4):
        for j in range(4):
            Psq[i + j] += P[i] * P[j]
    # 4L(4L-9)(256L^2+4) = 4096 L^4 - 9216 L^3 + 64 L^2 - 144 L
    Q = [Fr(0), Fr(-144), Fr(64), Fr(-9216), Fr(4096)] + [Fr(0)] * 2
    k = [Q[i] - Psq[i] for i in range(7)]
    return k

if __name__ == "__main__":
    k = k_coeffs()
    print("k coefficients (deg 0 first):", [str(x) for x in k])
    for L in [2.3, 2.4, 2.5, 2.75, 3.0, 3.5, 4.0]:
        print(f"  k({L}) = {float(k_of(L)):.4f}")
    print()
    for L0, L1 in ((Fr(23, 10), Fr(3)), (Fr(3), Fr(4))):
        a = expand_at(k, L0)
        h = L1 - L0
        lb = a[0]
        for j in range(1, len(a)):
            if a[j] < 0:
                lb += a[j] * h ** j
        print(f"interval [{L0}, {L1}]  h = {h}")
        print(f"   coeffs: {[str(x) for x in a]}")
        print(f"   crude lower bound = {lb} = {float(lb):.4f}")
        # numeric check of the minimum
        vals = [k_of(float(L0) + float(h) * j / 2000) for j in range(2001)]
        print(f"   numeric min = {min(vals):.4f}")
