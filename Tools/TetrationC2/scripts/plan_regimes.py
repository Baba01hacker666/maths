#!/usr/bin/env python3
"""Exact rational planner for the compact-range discriminant proof.

Two witnesses are used.

* `x0 = 2` for `1/e < L <= 9/4`.  Here
      F(b,L) := 2 * quadPoly b L 2 = 256 L^2 + 4 - b L P(L) - b^2 L^3 (9 - 4 L)
  with `P(L) = 32 L^3 - 136 L^2 + 176 L - 39 > 0` on `[1/3, 9/4]`, so `F` is
  strictly decreasing in `b`.  A rational upper bound `B >= e^{L_hi}` therefore
  suffices, and we need `F(B, L) > 0` on `[L_lo, L_hi]`.

* `x0 = 9/(2L)` for `9/4 < L < 4`.  Here the `b^2` term cancels and
      4 * quadPoly b L (9/(2L)) * L
        = 1056 L^2 + 360 L - 306 + b L (96 L^3 - 204 L^2 - 129 L + 81).

Everything below is exact rational arithmetic.
"""
from fractions import Fraction as Fr
import math

# --------------------------------------------------------------------- P
def P_of(L):
    return 32 * L ** 3 - 136 * L ** 2 + 176 * L - 39

def F_of(b, L):
    """2 * quadPoly b L 2."""
    return 256 * L ** 2 + 4 - b * L * P_of(L) - b * b * L ** 3 * (9 - 4 * L)

# ------------------------------------------------- quartic in L for fixed b
def F_coeffs(b):
    """coefficients (deg 0 first) of F(b, L) as a polynomial in L."""
    return [Fr(4), Fr(39) * b, Fr(256) - Fr(176) * b,
            Fr(136) * b - Fr(9) * b * b, Fr(4) * b * b - Fr(32) * b]

def expand_at(coefs, L0):
    """Return the coefficients of sum coefs[i] * (L0 + t)^i."""
    deg = len(coefs) - 1
    out = [Fr(0)] * (deg + 1)
    for i in range(deg + 1):
        if coefs[i] == 0:
            continue
        for j in range(i + 1):
            out[j] += coefs[i] * Fr(math.comb(i, j)) * Fr(L0) ** (i - j)
    return out

def one_sided_bound(a, h):
    """lower bound valid for 0 <= t <= h, keeping positive monomials."""
    lb = a[0]
    for k in range(1, len(a)):
        if a[k] < 0:
            lb += a[k] * h ** k
    return lb

def cascade(a, h):
    """Tighter lower bound for 0 <= t <= h.

    For a negative leading coefficient `c` we use `c t^k >= c h t^(k-1)`
    (valid because `t^k <= h t^(k-1)` for `0 <= t <= h`), folding the
    coefficient one degree down; the process is repeated from the top.
    Negative coefficients that survive are finally bounded at `t = h`.
    """
    c = list(a)
    for k in range(len(c) - 1, 0, -1):
        if c[k] < 0:
            c[k - 1] += c[k] * h
            c[k] = 0
    lb = c[0]
    for k in range(1, len(c)):
        if c[k] < 0:
            lb += c[k] * h ** k
    return lb, c

def mid_bound(a, h):
    """lower bound valid for |t| <= h/2 using |a_k| t^k."""
    H = h / 2
    lb = a[0]
    for k in range(1, len(a)):
        lb -= abs(a[k]) * H ** k
    return lb

# -------------------------------------------------------- exp upper bounds
E1 = Fr(27182818286, 10 ** 10)      # exp 1 < 2.7182818286

def T5(x):
    """1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6*7/4320  (exp x upper bound, 0<=x<=1)"""
    return (Fr(1) + x + x ** 2 / 2 + x ** 3 / 6 + x ** 4 / 24 + x ** 5 / 120
            + x ** 6 * 7 / 4320)

def exp_upper(L1):
    """Rational upper bound for exp(L1) for L1 >= 0."""
    if L1 <= 1:
        return T5(L1)
    if L1 <= 2:
        return E1 * T5(L1 - 1)
    if L1 <= 3:
        return E1 * E1 * T5(L1 - 2)
    return E1 ** 3 * T5(L1 - 3)

def ceil_q(x, den=1000):
    return Fr(math.ceil(float(x) * den), den)

# ----------------------------------------------------------------- regimes
def analyse(L0, L1, B=None, verbose=True):
    if B is None:
        B = ceil_q(exp_upper(L1))
    a = expand_at(F_coeffs(B), L0)
    h = L1 - L0
    lb1 = one_sided_bound(a, h)
    lb2 = mid_bound(a, h)
    lb3, cc = cascade(a, h)
    vals = [float(F_of(B, float(L0) + float(h) * j / 4000)) for j in range(4001)]
    if verbose:
        print(f"  [{L0} , {L1}]  B = {B} = {float(B):.4f}")
        print(f"      a = {[str(x) for x in a]}")
        print(f"      h = {h}")
        print(f"      one-sided lb = {lb1} = {float(lb1):.4f}")
        print(f"      midpoint  lb = {lb2} = {float(lb2):.4f}")
        print(f"      cascade   lb = {lb3} = {float(lb3):.4f}   coeffs {[str(x) for x in cc]}")
        print(f"      true min    = {min(vals):.4f}")
    return B, a, h, lb1, lb2, lb3, min(vals)


if __name__ == "__main__":
    import sys
    PART = [Fr(1, 3), Fr(3, 4), Fr(10, 7), Fr(12, 7), Fr(15, 8), Fr(2),
            Fr(21, 10), Fr(9, 4)]
    if len(sys.argv) > 1:
        PART = [Fr(s) for s in sys.argv[1:]]
    print("exp upper bounds:")
    for p in PART:
        print(f"   e^{p} <= {exp_upper(p)} = {float(exp_upper(p)):.6f}   (true {math.exp(float(p)):.6f})")
    print()
    print("regimes (x0 = 2):")
    worst = 1e18
    for i in range(len(PART) - 1):
        B, a, h, lb1, lb2, lb3, tmin = analyse(PART[i], PART[i + 1])
        print()
        worst = min(worst, float(lb3))
    print(f"worst bound = {worst}")
