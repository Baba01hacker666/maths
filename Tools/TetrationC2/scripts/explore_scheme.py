#!/usr/bin/env python3
"""Design the Lean proof of `quadPoly b L 2 > 0` (or a better witness).

For a witness x0 the condition is
    Q(x0) > 0   <=>   B > |A| x0 + |C| / x0
which is linear in b; write  S_L(b) := B - |A| x0 - |C|/x0  (decreasing in b
where |A|,|C| are increasing).  We bound b = e^L from above by a rational c
and prove S_L(c) > 0 on a regime of L's.

For each candidate x0 we report
  * the minimum over L of the root r_+(L) of S_L (i.e. how much slack the
    constant-b bound has),
  * a greedy partition into regimes,
  * for each regime, the expansion-based lower bound (expand S_L(c) at the
    left endpoint, keep the negative coefficients at their worst value).
"""
import math
from fractions import Fraction as Fr

def coeffs(b, L):
    A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
    B = (-(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2)
         - (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8))
    C = ((1 - 4 * L) * (15 * b * L)
         - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2))
    return A, B, C

def S(L, b, x0):
    """B - |A| x0 - |C| / x0, using the true signs of A and C on b > e^(1/e)."""
    A, B, C = coeffs(b, L)
    return B - abs(A) * x0 - abs(C) / x0

def rplus(L, x0):
    lo, hi = 0.0, 1e6
    for _ in range(300):
        mid = (lo + hi) / 2
        if S(L, mid, x0) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

def expansion_bound(L0, L1, c, x0):
    """Lower bound for S_L(c) on [L0, L1]: expand at L0, t = L - L0 in [0,h]."""
    h = L1 - L0
    # coefficients of S_{L0+t}(c) in t, via numeric polynomial expansion
    import numpy as np  # noqa
    coefs = np.polyfit  # placeholder
    # do it manually with sympy-free approach: sample and solve? use exact via
    # polynomial arithmetic on the closed form instead:
    # S_L(c) = c^2 L^3 (4L-9)*(-1)?  -> use explicit formula:
    # For L <= 9/4 and b=c:  F_L(c) = 256L^2+4 - c L P(L) - c^2 L^3 (9-4L)
    # with P(L) = 32L^3-136L^2+176L-39.   S_L(c) = F_L(c)/(2 x0)  (check)
    # Actually Q(x0) = A x0^2 + B x0 + C ; F = 2 Q(2) ; general:
    # Q(x0) = A x0^2 + B x0 + C = -|A| x0^2 + B x0 - |C|
    #   => B x0 - |A| x0^2 - |C| = x0 * (B - |A| x0 - |C|/x0) = x0 * S
    # so S = Q(x0)/x0.
    # Q_L(c; x0) = A(c,L) x0^2 + B(c,L) x0 + C(c,L)
    def Qpoly(t):
        L = L0 + t
        A, B, C = coeffs(c, L)
        return A * x0 ** 2 + B * x0 + C
    # exact coefficient extraction by finite differences on a degree-4 poly
    vals = [Qpoly(i * 0.001) for i in range(9)]
    # solve Vandermonde for coefficients a0..a4
    import numpy.linalg as la
    M = [[ (i*0.001)**k for k in range(5)] for i in range(5)]
    a = la.solve(M, [vals[i] for i in range(5)])
    a = list(a)
    total = a[0]
    for k in range(1, 5):
        if a[k] < 0:
            total += a[k] * h ** k
    return total, a

def greedy(x0, LO, HI, safety=1.0):
    pts = [LO]
    for _ in range(40):
        Li = pts[-1]
        best = None
        N2 = 3000
        for k in range(1, N2 + 1):
            L1 = Li + (HI - Li) * k / N2
            if L1 > HI:
                break
            c = math.exp(L1)
            rmin = min(rplus(Li + (L1 - Li) * j / 80, x0) for j in range(81))
            if c * safety < rmin:
                best = L1
            else:
                break
        if best is None:
            break
        pts.append(best)
        if best >= HI - 1e-9:
            break
    return pts

if __name__ == "__main__":
    LO, HI = 1 / math.e, 9 / 4
    for x0 in [2.0, 2.25, 2.3, 2.4, 2.5]:
        rs = [rplus(LO + (HI - LO) * i / 200, x0) for i in range(201)]
        print(f"x0={x0}:  min r_+ = {min(rs):.4f}   (e^L ranges {math.exp(LO):.4f}..{math.exp(HI):.4f})")
        pts = greedy(x0, LO, HI, safety=1.02)
        print(f"   greedy partition: {[round(p,4) for p in pts]}")
        for k in range(len(pts) - 1):
            Li, L1 = pts[k], pts[k + 1]
            c = math.exp(L1)
            vals = [S(Li + (L1 - Li) * j / 200, c, x0) for j in range(201)]
            print(f"     [{Li:.4f},{L1:.4f}] c={c:.4f}  min S = {min(vals):10.4f}")
        print()
