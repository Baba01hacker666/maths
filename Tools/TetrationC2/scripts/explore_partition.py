#!/usr/bin/env python3
"""Find a workable partition for the proof that quadPoly b L 2 > 0.

Write  F_L(b) = 2 * quadPoly b L 2 = 256 L^2 + 4 - b L P(L) - b^2 L^3 (9 - 4L)
for L <= 9/4, with P(L) = 32 L^3 - 136 L^2 + 176 L - 39 > 0.
F_L is strictly decreasing in b, so F_L(e^L) > 0 follows from F_L(c) > 0 for
any rational c >= e^L.

Strategy: partition [1/e, 9/4] into regimes; in each regime use the constant
c = e^{L_{i+1}} (rounded up to a rational).  We need F_L(c) > 0 for every
L in the regime, i.e. c < r_+(L) where r_+ is the positive root of F_L.
"""
import math

def P_of(L):
    return 32 * L ** 3 - 136 * L ** 2 + 176 * L - 39

def F_of(L, b):
    """F_L(b) = 2 * quadPoly b L 2, valid (as written) for L <= 9/4."""
    return 256 * L ** 2 + 4 - b * L * P_of(L) - b * b * L ** 3 * (9 - 4 * L)

def rplus(L):
    """Positive root of F_L (F_L(0) > 0, F_L -> -inf)."""
    lo, hi = 0.0, 400.0
    for _ in range(200):
        mid = (lo + hi) / 2
        if F_of(L, mid) > 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2

LO, HI = 1 / math.e, 9 / 4
print("r_+(L) and margin ratio r_+(L)/e^L:")
N = 40
for i in range(N + 1):
    L = LO + (HI - LO) * i / N
    b = math.exp(L)
    rp = rplus(L)
    print(f"  L={L:7.4f}  e^L={b:9.4f}  r_+={rp:9.4f}  ratio={rp/b:7.4f}"
          f"  F_L(e^L)={F_of(L,b):14.4f}")

print()
print("=== greedy partition: L_{i+1} as large as possible with e^{L_{i+1}} < min r_+ on the regime ===")
pts = [LO]
i = 0
while pts[-1] < HI - 1e-9:
    Li = pts[-1]
    # max L1 such that e^{L1} < r_+(L) for all L in [Li, L1];  r_+ has its min
    # near L = 2.05, so scan
    best = None
    N2 = 4000
    for k in range(1, N2 + 1):
        L1 = Li + (HI - Li) * k / N2
        if L1 > HI:
            break
        c = math.exp(L1)
        # min r_+ over [Li, L1]
        rmin = min(rplus(Li + (L1 - Li) * j / 60) for j in range(61))
        if c < rmin:
            best = L1
        else:
            break
    if best is None:
        print("  stuck at", Li)
        break
    pts.append(best)
    i += 1
    if i > 40:
        break

print("partition points:", [round(p, 6) for p in pts])
print()
for k in range(len(pts) - 1):
    Li, L1 = pts[k], pts[k + 1]
    c = math.exp(L1)
    vals = [F_of(Li + (L1 - Li) * j / 400, c) for j in range(401)]
    print(f"  regime [{Li:.5f}, {L1:.5f}]  c=e^({L1:.5f})={c:.5f}  "
          f"min F_L(c) = {min(vals):12.4f}  at L={Li + (L1-Li)*vals.index(min(vals))/400:.5f}")
