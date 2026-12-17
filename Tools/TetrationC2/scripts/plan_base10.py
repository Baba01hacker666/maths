#!/usr/bin/env python3
"""Exact-rational planner for the Lean certificate at base 10.

It produces, in order, the rational numbers that appear in
``Tools/TetrationC2/Proofs.lean`` (section ``BaseTen``):

* bounds for ``L = log 10`` and its powers,
* bounds for the three coefficients ``A``, ``B``, ``C`` of the compatibility
  quadratic and for its discriminant,
* a rational upper bound for ``sqrt (quadDisc 10 (log 10))``,
* a rational bracket for the physical slope ``a1 = physSlope 10 (log 10)``,
* rational brackets for the six coefficients ``a1, ..., a6`` of the generator,
* rational brackets for the six Bernstein coefficients of ``tet6'`` on
  ``[-1, 1]``,
* the benchmark values ``a4`` and ``tet6 10 (log 10) a1 (1/2)``.

Every bound is obtained by outward rounding of an exact rational interval, so
each number printed here is a genuine rational bound.
"""
from fractions import Fraction as F
import math


# ------------------------------------------------------------------ rounding
def rnd(x, sig=12):
    """Round a rational outward to `sig` significant digits."""
    x = F(x)
    if x == 0:
        return F(0)
    sign = -1 if x < 0 else 1
    ax = abs(x)
    # exponent such that 10^(e-1) <= ax < 10^e
    e = math.floor(math.log10(float(ax))) + 1
    step = F(10) ** (e - sig)
    lo = F(math.floor(float(ax / step))) * step
    hi = F(math.ceil(float(ax / step))) * step
    if sign > 0:
        return lo if lo == x else lo
    return -hi


def rlo(x, sig=12):
    """Round down (outward) to a rational with at most `sig` digits."""
    x = F(x)
    if x == 0:
        return F(0)
    neg = x < 0
    ax = abs(x)
    e = math.floor(math.log10(float(ax))) + 1
    step = F(10) ** (e - sig)
    lo = F(math.floor(float(ax / step))) * step
    return -lo if neg else lo


def rhi(x, sig=12):
    """Round up (outward)."""
    x = F(x)
    if x == 0:
        return F(0)
    neg = x < 0
    ax = abs(x)
    e = math.floor(math.log10(float(ax))) + 1
    step = F(10) ** (e - sig)
    hi = F(math.ceil(float(ax / step))) * step
    return -hi if neg else hi


# ------------------------------------------------------------------- interval
class I:
    __slots__ = ("lo", "hi")

    def __init__(self, lo, hi):
        assert F(lo) <= F(hi), (lo, hi)
        self.lo = F(lo)
        self.hi = F(hi)

    def __repr__(self):
        return f"[{self.lo}, {self.hi}]"

    def __add__(self, o):
        return I(self.lo + o.lo, self.hi + o.hi)

    def __sub__(self, o):
        return I(self.lo - o.hi, self.hi - o.lo)

    def __neg__(self):
        return I(-self.hi, -self.lo)

    def __mul__(self, o):
        c = [self.lo * o.lo, self.lo * o.hi, self.hi * o.lo, self.hi * o.hi]
        return I(min(c), max(c))

    def sc(self, k):
        k = F(k)
        c = [self.lo * k, self.hi * k]
        return I(min(c), max(c))

    def div(self, o):
        c = [self.lo / o.lo, self.lo / o.hi, self.hi / o.lo, self.hi / o.hi]
        return I(min(c), max(c))

    def rounded(self, sig=12):
        return I(rlo(self.lo, sig), rhi(self.hi, sig))


def C(x):
    return I(x, x)


def s(x):
    """Format a rational as a Lean literal."""
    x = F(x)
    if x.denominator == 1:
        return str(x.numerator)
    n, d = x.numerator, x.denominator
    sign = "-" if n < 0 else ""
    n = abs(n)
    if d == 10 ** (len(str(n)) - 1) and len(str(n)) > 1:
        return f"{sign}{n // (d // 10 ** (len(str(n)) - 1))}" if False else \
            f"{sign}{n // 10 ** (len(str(n)) - 1)}.{str(n % 10 ** (len(str(n)) - 1)).zfill(len(str(n)) - 1)}"
    return f"({sign}{n} : ℝ) / {d}"


# ------------------------------------------------------------------- the plan
def plan():
    out = {}

    # --- L = log 10 in [23025850926/10^10, 23025850934/10^10]
    L = I(F(23025850926, 10 ** 10), F(23025850934, 10 ** 10))
    L2 = (L * L).rounded()
    L3 = (L2 * L).rounded()
    L4 = (L2 * L2).rounded()
    print("L  =", L)
    print("L2 =", L2)
    print("L3 =", L3)
    print("L4 =", L4)

    # --- the quadratic coefficients at b = 10
    # A = 10 L^3 - 40 L^4 + 10 L^2 - 4 L
    A = (L3.sc(10) + L4.sc(-40) + L2.sc(10) + L.sc(-4)).rounded()
    # B = 100 L^4 + 200 L^3 - 96 L^2 + 20 L + 1
    B = (L4.sc(100) + L3.sc(200) + L2.sc(-96) + L.sc(20) + C(1)).rounded()
    # 2 C = 342 L - 1200 L^2 - 420 L^3
    C2 = (L.sc(342) + L2.sc(-1200) + L3.sc(-420)).rounded()
    Cc = C2.sc(F(1, 2)).rounded()
    print("A  =", A)
    print("B  =", B)
    print("2C =", C2, " C =", Cc)

    # --- discriminant D = B^2 - 4 A C  (A < 0, C < 0, so A C > 0)
    Bsq = (B * B).rounded()
    AC = (A * Cc).rounded()
    D = (Bsq - AC.sc(4)).rounded()
    print("B^2 =", Bsq)
    print("AC  =", AC)
    print("D   =", D)

    # --- rational bounds for sqrt D
    # Droot^2 >= D.hi  gives  sqrt D <= Droot;  sroot^2 <= D.lo  gives sroot <= sqrt D.
    Droot = F(math.ceil(math.sqrt(float(D.hi))) + 1)
    while Droot ** 2 < D.hi:
        Droot += 1
    sroot = F(math.floor(math.sqrt(float(D.lo))))
    while (sroot + 1) ** 2 <= D.lo:
        sroot += 1
    while sroot ** 2 > D.lo:
        sroot -= 1
    print(f"sqrt D in [{sroot}, {Droot}]  (Droot^2 = {Droot ** 2} >= D.hi = {D.hi}, "
          f"sroot^2 = {sroot ** 2} <= D.lo = {D.lo})")
    out["Droot"] = Droot
    out["sroot"] = sroot

    # --- the physical slope  a1 = (B - sqrt D) / (-2 A)
    u = A.sc(-2).rounded()          # -2 A > 0
    num_lo = (B.lo - Droot)
    num_hi = (B.hi - sroot)
    a1 = I(rlo(num_lo / u.hi), rhi(num_hi / u.lo)).rounded()
    print("u   =", u)
    print("a1  =", a1)
    out["a1"] = a1

    # --- products involving a1
    a12 = (a1 * a1).rounded()
    La1 = (L * a1).rounded()
    La12 = (L * a12).rounded()
    L2a1 = (L2 * a1).rounded()
    L2a12 = (L2 * a12).rounded()
    L3a12 = (L2 * La12).rounded()
    bL = L.sc(10).rounded()
    bL2 = L2.sc(10).rounded()
    bL3 = L3.sc(10).rounded()
    bL4 = L4.sc(10).rounded()
    bL2a1 = (bL2 * a1).rounded()
    bL3a12 = (bL3 * a12).rounded()
    print("a1^2 =", a12, " La1 =", La1, " La1^2 =", La12)
    print("L^2 a1 =", L2a1, " L^2 a1^2 =", L2a12, " L^3 a1^2 =", L3a12)
    print("10L =", bL, " 10L^2 =", bL2, " 10L^3 =", bL3, " 10L^4 =", bL4)
    print("10 L^2 a1 =", bL2a1, " 10 L^3 a1^2 =", bL3a12)

    # --- a2 = ( (1 + 10 L^3) a1^2 - (7 + 16 L + 70 L^2) a1 + 150 L ) / (2 (10 L^2 - 1))
    N2 = (a12 + bL3a12 + a1.sc(-7) + La1.sc(-16) + bL2a1.sc(-7) + bL.sc(15)).rounded()
    E2 = (bL2.sc(2) - C(2)).rounded()          # 2 (10 L^2 - 1) > 0
    a2 = (N2.sc(-1).div(E2)).rounded()
    print("N2 =", N2, " E2 =", E2)
    print("a2 =", a2)

    # --- a5 = ((1 + 10 L^2) a1) / (4 L) + a1 - 15/2
    num5 = (a1 + bL2a1).rounded()
    a5 = (num5.div(L.sc(4)) + a1 + I(F(-15, 2), F(-15, 2))).rounded()
    print("a5 =", a5)

    # --- a3 = 5 - a1 - a5
    a3 = (C(5) - a1 - a5).rounded()
    print("a3 =", a3)

    # --- a6 = ((10 L^2 - 1) a1) / (4 L) + a2 - 8
    num6 = (bL2a1 - a1).rounded()
    a6 = (num6.div(L.sc(4)) + a2 + I(-8, -8)).rounded()
    print("a6 =", a6)

    # --- a4 = 4 - a2 - a6
    a4 = (C(4) - a2 - a6).rounded()
    print("a4 =", a4)

    out.update(dict(L=L, L2=L2, L3=L3, L4=L4, A=A, B=B, C2=C2, C=Cc,
                    Bsq=Bsq, AC=AC, D=D, u=u, a1=a1, a12=a12, La1=La1,
                    La12=La12, L2a1=L2a1, L2a12=L2a12, L3a12=L3a12, bL=bL,
                    bL2=bL2, bL3=bL3, bL4=bL4, bL2a1=bL2a1, bL3a12=bL3a12,
                    N2=N2, E2=E2, num5=num5, num6=num6, a2=a2, a3=a3, a4=a4,
                    a5=a5, a6=a6))

    # --- Bernstein coefficients of tet6' on [-1, 1]
    from math import comb
    deg = 5
    mono = [I(1, 1), a1, a2.sc(2), a3.sc(3), a4.sc(4), a5.sc(5), a6.sc(6)]
    betas = []
    for k in range(deg + 1):
        acc = I(0, 0)
        for i in range(k + 1):
            ci = None
            for j in range(i, deg + 1):
                sgn = (-1) ** (j - i)
                p = mono[j + 1]
                t = p.sc(comb(j, i) * (2 ** i) * sgn)
                ci = t if ci is None else ci + t
            w = F(comb(k, i), comb(deg, i))
            acc = acc + ci.sc(w)
        betas.append(acc.rounded())
    for k, b in enumerate(betas):
        print(f"beta_{k} = {b}")
    out["betas"] = betas

    # --- benchmarks:  a4 and f(1/2)
    half = I(F(1, 2), F(1, 2))
    fhalf = (C(1) + a1.sc(F(1, 2)) + a2.sc(F(1, 4)) + a3.sc(F(1, 8))
             + a4.sc(F(1, 16)) + a5.sc(F(1, 32)) + a6.sc(F(1, 64))).rounded()
    print("f(1/2) =", fhalf)
    out["fhalf"] = fhalf
    return out


if __name__ == "__main__":
    plan()
