#!/usr/bin/env python3
"""Exact-rational planner for the positivity certificate of ``tet6``.

.. note::

   This is the first draft of the base-2 planner.  It is superseded by
   ``emit_positivity.py``, which produces the certificate that is actually
   compiled (``Tools/TetrationC2/Positivity.lean``).  The square-root step
   below is known to be wrong (it truncates ``sqrt D`` instead of bracketing
   it), so the numbers printed here must not be used; use
   ``emit_positivity.py`` and ``check_positivity.py`` instead.

The certificate has two parts.

1.  A rational bracket for the physical slope ``a1 = physSlope b L`` on a
    box of bases ``b ∈ [b1, b2]`` (with ``L = log b`` bracketed by
    ``[L1, L2]``).
2.  Rational brackets for the six coefficients ``a1, …, a6`` of the generator
    and for the six Bernstein coefficients of ``tet6'`` on ``[-1, 1]``.

All the arithmetic here is exact (``fractions.Fraction``); the numbers that
appear in the Lean file are the rationals computed below.

The Bernstein coefficients are the key device: a degree-5 polynomial ``p`` is
positive on ``[-1, 1]`` as soon as all six of its Bernstein coefficients are
positive, because

    p (2 t - 1) = (1/32) * sum_k beta_k * C(5,k) * (y+1)^k * (1-y)^(5-k)

with every factor nonnegative on ``[-1, 1]``.
"""
from fractions import Fraction as F
import math


# --------------------------------------------------------------- interval box
class I:
    """A closed rational interval."""

    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert lo <= hi, (lo, hi)
        self.lo = F(lo)
        self.hi = F(hi)

    def __repr__(self):
        return f"[{self.lo}, {self.hi}]"

    def __add__(self, other):
        return I(self.lo + other.lo, self.hi + other.hi)

    def __sub__(self, other):
        return I(self.lo - other.hi, self.hi - other.lo)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __mul__(self, other):
        corners = [self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi]
        return I(min(corners), max(corners))

    def scale(self, c):
        """Multiply by a rational constant."""
        c = F(c)
        corners = [self.lo * c, self.hi * c]
        return I(min(corners), max(corners))

    def recip(self):
        assert self.lo > 0 or self.hi < 0
        corners = [1 / self.lo, 1 / self.hi]
        return I(min(corners), max(corners))

    def div(self, other):
        return self * other.recip()

    def contains(self, x):
        return self.lo <= x <= self.hi


def const(x):
    return I(x, x)


# ------------------------------------------------------- polynomial in (b, L)
def poly_A(b, L):
    """`quadA b L` in expanded form."""
    return b * L ** 3 * (1 - 4 * L) - 4 * L + b * L ** 2


def poly_B(b, L):
    """`quadB b L` in expanded form."""
    return b ** 2 * L ** 4 + 20 * b * L ** 3 - 16 * b * L ** 2 + 64 * L ** 2 + 20 * L + 1


def poly_C(b, L):
    """`quadC b L` in expanded form."""
    return (b * L * (39 - 120 * L + 48 * L ** 2) - 48 * L - 9 * b ** 2 * L ** 3) / 2


def check_expansions():
    """Sanity check: the expanded forms agree with the definitions."""
    for (b, L) in [(F(2), F(3, 2)), (F(10), F(23, 10)), (F(5), F(7, 4)),
                   (F(21, 10), F(3, 4)), (F(3), F(11, 10))]:
        A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
        B = -(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2) - \
            (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8)
        C = (1 - 4 * L) * (15 * b * L) - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2)
        assert A == poly_A(b, L), (A, poly_A(b, L))
        assert B == poly_B(b, L), (B, poly_B(b, L))
        assert C == poly_C(b, L), (C, poly_C(b, L))


# ------------------------------------------------------- Bernstein machinery
def bernstein_weights(deg):
    """Weights `w[k][j]` with `beta_k = sum_j w[k][j] * p_j` for `p(t) = sum_j p_j t^j`
    in the variable `t` of the interval `[0, 1]`."""
    from math import comb
    # monomial coefficients of p(2t-1)
    tcoef = []
    for i in range(deg + 1):
        c = F(0)
        for j in range(i, deg + 1):
            c += comb(j, i) * (2 ** i) * ((-1) ** (j - i))
        tcoef.append(c)
    w = []
    for k in range(deg + 1):
        row = []
        for j in range(k + 1):
            row.append(F(comb(k, j), comb(deg, j)))
        for j in range(k + 1, deg + 1):
            row.append(F(0))
        w.append(row)
    return tcoef, w


def bernstein_from_monomial(p):
    """Bernstein coefficients of `p` (monomial coefficients on `[-1, 1]`)."""
    from math import comb
    deg = len(p) - 1
    tcoef = []
    for i in range(deg + 1):
        c = F(0)
        for j in range(i, deg + 1):
            c += p[j] * comb(j, i) * (2 ** i) * ((-1) ** (j - i))
        tcoef.append(c)
    beta = []
    for k in range(deg + 1):
        s = F(0)
        for j in range(k + 1):
            s += tcoef[j] * F(comb(k, j), comb(deg, j))
        beta.append(s)
    return beta


def bernstein_weights_of_monomial(deg):
    """`w[k][j]`: `beta_k = sum_j w[k][j] * p_j` where `p_j` are the monomial
    coefficients of the polynomial on `[-1, 1]` (not of `p(2t-1)`)."""
    from math import comb
    # p(2t-1) has monomial coefficients c_i = sum_j p_j comb(j,i) 2^i (-1)^(j-i)
    # beta_k = sum_{i<=k} c_i comb(k,i)/comb(deg,i)
    w = []
    for k in range(deg + 1):
        row = []
        for j in range(deg + 1):
            c = F(0)
            for i in range(j + 1):
                c += comb(j, i) * (2 ** i) * ((-1) ** (j - i)) * F(comb(k, i), comb(deg, i)) \
                    if i <= k else F(0)
            row.append(c)
        w.append(row)
    return w


def check_bernstein():
    """The Bernstein reconstruction must reproduce the polynomial."""
    import random
    from math import comb
    random.seed(7)
    for _ in range(5):
        p = [F(random.randint(-20, 20)) for _ in range(6)]
        beta = bernstein_from_monomial(p)
        w = bernstein_weights_of_monomial(5)
        for k in range(6):
            assert sum(w[k][j] * p[j] for j in range(6)) == beta[k]
        # reconstruction at t = 1/3
        t = F(1, 3)
        recon = sum(beta[k] * comb(5, k) * t ** k * (1 - t) ** (5 - k) for k in range(6))
        val = sum(p[j] * (2 * t - 1) ** j for j in range(6))
        assert recon == val, (recon, val)


# ------------------------------------------------------- the actual planning
def plan(b1, b2, L1, L2, label):
    """Plan the certificate for `b ∈ [b1, b2]`, `L ∈ [L1, L2]`."""
    B = I(b1, b2)
    L = I(L1, L2)

    # --- basic products
    L2i = L * L
    L3i = L2i * L
    a1sq_placeholder = None

    # --- coefficients of the quadratic
    # A = b L^3 (1 - 4L) - (1 - b L^2) = b L^3 - 4 b L^4 + b L^2 - 4 L
    bL2 = B * L2i
    bL3 = B * L3i
    bL4 = bL3 * L
    Ai = bL3.scale(1) + bL4.scale(-4) + bL2.scale(1) + L.scale(-4)
    # B = b^2 L^4 + 20 b L^3 - 16 b L^2 + 64 L^2 + 20 L + 1
    b2L4 = (B * B) * (L * L * L * L)
    Bi = b2L4 + bL3.scale(20) + bL2.scale(-16) + L2i.scale(64) + L.scale(20) + const(1)
    # 2C = 39 b L - 120 b L^2 + 48 b L^3 - 48 L - 9 b^2 L^3
    Ci2 = (bL3.scale(48) + bL2.scale(-120) + (B * L).scale(39) + L.scale(-48)
           - ((B * B) * L3i).scale(9))
    Ci = Ci2.scale(F(1, 2))

    print(f"=== {label}: b in [{b1}, {b2}], L in [{L1}, {L2}]")
    print(f"  A  in {Ai}")
    print(f"  B  in {Bi}")
    print(f"  C  in {Ci}")

    # --- discriminant
    Bsq = Bi * Bi
    AC = Ai * Ci
    Di = Bsq - AC.scale(4)
    print(f"  D  in {Di}")

    # --- a1 bracket:  a1 = (B - sqrt D) / (-2 A)
    u = Ai.scale(-2)          # -2A > 0
    Dupper = Di.hi
    # rational D with D^2 >= Dupper
    import math as _m
    Ds = _m.isqrt(_m.numerator(Dupper) // _m.denominator(Dupper))
    while F(Ds + 1) ** 2 <= Dupper:
        Ds += 1
    while F(Ds) ** 2 > Dupper:
        Ds -= 1
    D = F(Ds + 1)             # D^2 > Dupper
    print(f"  sqrt D <= {D}  (D^2 = {D ** 2} >= {Dupper})")
    if D >= Bi.lo:
        print("  !! D >= B.lo, numerator sign not determined")
    # a1 >= (B.lo - D) / u.hi ,  a1 <= B.hi / u.lo
    a1_lo = (Bi.lo - D) / u.hi
    a1_hi = Bi.hi / u.lo
    print(f"  a1 in [{a1_lo}, {a1_hi}]")
    return dict(B=B, L=L, A=Ai, Bc=Bi, C=Ci, D=Di, Ds=D, a1=(a1_lo, a1_hi),
                L2=L2i, L3=L3i, bL2=bL2, bL3=bL3, bL=(B * L))


if __name__ == "__main__":
    check_expansions()
    check_bernstein()
    print("expansions and Bernstein machinery OK\n")
    # single base 10
    plan(F(10), F(10), F(23025850926, 10 ** 10), F(23025850934, 10 ** 10), "base 10")
    print()
    # range
    plan(F(21, 10), F(7, 2), F(6931471803, 10 ** 10), F(10986122888, 10 ** 10),
         "range [21/10, 7/2]")
