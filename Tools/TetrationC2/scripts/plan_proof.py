#!/usr/bin/env python3
"""Produce the exact rational data for the Lean proof that
`quadPoly b (log b) 2 > 0` for `1/e < log b <= 9/4`.

Scheme
------
For L <= 9/4 put  P(L) = 32 L^3 - 136 L^2 + 176 L - 39  (> 0 on [1/e, 9/4]).
Then, purely algebraically,

    2 * quadPoly b L 2 = 256 L^2 + 4 - b L P(L) - b^2 L^3 (9 - 4 L),

which is *decreasing* in b (as P(L) > 0 and 9 - 4 L >= 0).  So it suffices to
bound e^L from above by a rational c (constant on a short regime) and to
prove the right hand side positive for L in that regime.

The regime check expands the quartic at the left endpoint L0:
    q_c(L0 + t) = a0 + a1 t + a2 t^2 + a3 t^3 + a4 t^4,   0 <= t <= h,
and bounds it below by  a0 + sum_{a_k < 0} a_k h^k.
"""
from fractions import Fraction as Fr
import math

def P_of(L):
    return 32 * L ** 3 - 136 * L ** 2 + 176 * L - 39

def q(c, L):
    """2 * quadPoly c L 2."""
    return 256 * L ** 2 + 4 - c * L * P_of(L) - c * c * L ** 3 * (9 - 4 * L)

def coeffs(c, L0):
    """a0..a4 with q_c(L0 + t) = sum a_k t^k."""
    # exact rational arithmetic via sympy-free polynomial interpolation on
    # the closed form
    # build the polynomial in t symbolically with Fractions
    # q(c, L0+t) = (4c^2-32c) L^4 + (136c-9c^2) L^3 + (256-176c) L^2 + 39c L + 4
    def expand(coef, deg):
        # (L0+t)^deg as coefficient list
        res = [Fr(0)] * (deg + 1)
        for i in range(deg + 1):
            res[i] = Fr(math.comb(deg, i)) * Fr(L0) ** (deg - i)
        return res
    A = [Fr(4) * Fr(c) ** 2 - Fr(32) * Fr(c)]
    B = [Fr(136) * Fr(c) - Fr(9) * Fr(c) ** 2]
    C = [Fr(256) - Fr(176) * Fr(c)]
    D = [Fr(39) * Fr(c)]
    E = [Fr(4)]
    out = [Fr(0)] * 5
    for coef, deg in ((A, 4), (B, 3), (C, 2), (D, 1), (E, 0)):
        e = expand(coef[0], deg)
        for i in range(deg + 1):
            out[i] += coef[0] * e[i]
    return out

# ---------------------------------------------------------------- data
# L1 and the rational upper bound c for e^{L1}
REGIMES = [
    # (L0, L1, c)  -- c must be >= exp(L1)
    (Fr(1, 3), Fr(3, 4), Fr(4)),          # placeholder, replaced below
]

def T5(x):
    """1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/100  (upper bound for exp x on [0,1])."""
    return (Fr(1) + x + x ** 2 / 2 + x ** 3 / 6 + x ** 4 / 24 + x ** 5 / 100)

E = Fr(27182818286, 10 ** 10)   # 2.7182818286  (upper bound for exp 1)

def exp_bound(L1):
    """Rational upper bound for exp(L1), for L1 in [0, 9/4]."""
    if L1 <= 1:
        return T5(L1)
    if L1 <= 2:
        return E * T5(L1 - 1)
    return E * E * T5(L1 - 2)

if __name__ == "__main__":
    pts = [Fr(3, 4), Fr(10, 7), Fr(12, 7), Fr(15, 8), Fr(2), Fr(21, 10), Fr(9, 4)]
    print("exp bounds (rational):")
    for p in pts:
        b = exp_bound(p)
        true = math.exp(float(p))
        print(f"  e^{p} = {float(p):.6f}  true={true:.6f}  bound={float(b):.6f}"
              f"  rel={float(b)/true-1:+.5%}")

    print()
    print("regime table:")
    L0 = Fr(1, 3)   # 1/e ~ 0.3679 > 1/3
    bounds = [Fr(1, 3)] + pts
    for i in range(len(pts)):
        L1 = pts[i]
        c = exp_bound(L1)
        # round up slightly to a friendly rational
        c = Fr(math.ceil(float(c) * 1000) + 1, 1000)
        h = L1 - bounds[i]
        a = coeffs(c, bounds[i])
        lb = a[0]
        for k in range(1, 5):
            if a[k] < 0:
                lb += a[k] * h ** k
        # also the true minimum of q on the regime (numeric check)
        vals = [q(float(c), float(bounds[i]) + (float(h)) * j / 2000) for j in range(2001)]
        print(f"  [{float(bounds[i]):.6f}, {float(L1):.6f}]  c = {c} = {float(c):.6f}")
        print(f"      a0..a4 = {[str(x) for x in a]}")
        print(f"      h = {h} = {float(h):.6f}")
        print(f"      lower bound = {lb} = {float(lb):.6f}   numeric min q = {min(vals):.6f}")
