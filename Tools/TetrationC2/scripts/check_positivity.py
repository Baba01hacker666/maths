#!/usr/bin/env python3
"""High-precision cross-check of the rational certificate of `emit_positivity.py`.

The certificate brackets are computed with exact rational arithmetic.  This
script recomputes the same quantities with 60-digit decimal arithmetic and
checks that every bracket really contains the true value.  It is an
independent check of the sign conventions and of the rounding directions.
"""
from decimal import Decimal, getcontext
from math import comb
import sys

sys.path.insert(0, __file__.rsplit("/", 1)[0])
import emit_positivity as ep

getcontext().prec = 60


def D(x):
    return Decimal(x.numerator) / Decimal(x.denominator)


def main():
    c = ep.compute()
    L = D(ep.F(2)).ln()
    print(f"log 2            = {L}")
    L2, L3, L4 = L * L, L * L * L, L * L * L * L
    A = 2 * L2 + 2 * L3 - 8 * L4 - 4 * L
    B = 4 * L4 + 40 * L3 + 32 * L2 + 20 * L + 1
    C2 = 30 * L - 240 * L2 + 60 * L3
    print(f"A                = {A}")
    print(f"B                = {B}")
    print(f"2 C              = {C2}")
    Dd = B * B - 4 * A * (C2 / 2)
    print(f"disc             = {Dd}")
    s = Dd.sqrt()
    print(f"sqrt disc        = {s}")
    S = (-B + s) / (2 * A)
    print(f"slope            = {S}")
    a2 = ((1 + 2 * L3) * S * S - (7 + 16 * L + 14 * L2) * S + 30 * L) / (2 * (1 - 2 * L2))
    a5 = ((1 + 2 * L2) / (4 * L) + 1) * S - Decimal(3) / 2
    a3 = 1 - S - a5
    a6 = ((2 * L2 - 1) / (4 * L)) * S + a2
    a4 = -a2 - a6
    print(f"a2               = {a2}")
    print(f"a3               = {a3}")
    print(f"a4               = {a4}")
    print(f"a5               = {a5}")
    print(f"a6               = {a6}")

    w = ep.bernstein_weights(5)
    mono = [S, 2 * a2, 3 * a3, 4 * a4, 5 * a5, 6 * a6]
    for k in range(6):
        beta = sum(Decimal(w[k][j].numerator) / Decimal(w[k][j].denominator) * mono[j]
                   for j in range(6))
        print(f"beta {k}           = {beta}")

    # --- the brackets ------------------------------------------------------
    checks = [
        ("L", L, "L0", "L1"),
        ("L^2", L2, "L2_LO", "L2_HI"),
        ("L^3", L3, "L3_LO", "L3_HI"),
        ("L^4", L4, "L4_LO", "L4_HI"),
        ("A", A, "A_LO", "A_HI"),
        ("B", B, "B_LO", "B_HI"),
        ("2C", C2, "C2_LO", "C2_HI"),
        ("disc", Dd, "D_LO", "D_HI"),
    ]
    ok = True
    for name, value, lo, hi in checks:
        good = D(c[lo]) <= value <= D(c[hi])
        ok &= good
        print(f"{'OK ' if good else 'BAD'} {name:6s} in [{float(c[lo]):.12g}, {float(c[hi]):.12g}]"
              f"  true = {float(value):.12g}")
    # the square root brackets
    good = D(c["SROOT"]) ** 2 <= Dd <= D(c["DROOT"]) ** 2
    ok &= good
    print(f"{'OK ' if good else 'BAD'} sqrt disc bracket")
    # the slope bracket
    good = D(c["S_LO"]) <= S <= D(c["S_HI"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} slope in [{float(c['S_LO']):.12g}, {float(c['S_HI']):.12g}]"
          f"  true = {float(S):.12g}")
    # the numerator and denominator of the slope
    X = -2 * A
    MN = B - s
    for name, value, lo, hi in (("X", X, "X_LO", "X_HI"), ("MN", MN, "MN_LO", "MN_HI")):
        good = D(c[lo]) <= value <= D(c[hi])
        ok &= good
        print(f"{'OK ' if good else 'BAD'} {name} in [{float(c[lo]):.12g}, {float(c[hi]):.12g}]"
              f"  true = {float(value):.12g}")
    # the closed facts used by the Lean proof of the slope bound
    good = D(c["S_LO"]) * D(c["X_HI"]) <= D(c["MN_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} S_LO * X_HI <= MN_LO")
    good = D(c["MN_HI"]) <= D(c["S_HI"]) * D(c["X_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} MN_HI <= S_HI * X_LO")
    good = D(c["A2_LO"]) * D(c["D2_HI"]) <= D(c["N2_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} A2_LO * D2_HI <= N2_LO")
    good = D(c["N2_HI"]) <= D(c["A2_HI"]) * D(c["D2_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} N2_HI <= A2_HI * D2_LO")
    L0 = Decimal(c["L0"].numerator) / Decimal(c["L0"].denominator)
    L1 = Decimal(c["L1"].numerator) / Decimal(c["L1"].denominator)
    # `a5` has a positive coefficient: the bounds are read off with `L1` on the
    # lower side and with `L0` on the upper side.
    good = D(c["A5_LO"]) * (4 * L1) <= D(c["N5_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} A5_LO * 4 L1 <= N5_LO")
    good = D(c["N5_HI"]) <= D(c["A5_HI"]) * (4 * L0)
    ok &= good
    print(f"{'OK ' if good else 'BAD'} N5_HI <= A5_HI * 4 L0")
    # `a6` has a negative coefficient: the two roles of `L0` and `L1` are
    # exchanged.
    good = D(c["A6_LO"]) * (4 * L0) <= D(c["N6_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} A6_LO * 4 L0 <= N6_LO")
    good = D(c["N6_HI"]) <= D(c["A6_HI"]) * (4 * L1)
    ok &= good
    print(f"{'OK ' if good else 'BAD'} N6_HI <= A6_HI * 4 L1")

    # --- the two obligations of the slope bound in the Lean file -------------
    # `le_div_iff_of_neg`: `(-B + sqrt D) <= S_LO * (2 A)`, read at the worst
    # corner `B = B_LO`, `sqrt D = DROOT`, `A = A_HI`.
    good = (-D(c["B_LO"]) + D(c["DROOT"])) <= D(c["S_LO"]) * (2 * D(c["A_HI"]))
    ok &= good
    print(f"{'OK ' if good else 'BAD'} -B_LO + DROOT <= S_LO * 2 A_HI")
    # `div_le_iff_of_neg`: `S_HI * (2 A) <= (-B + sqrt D)`, read at the worst
    # corner `B = B_HI`, `sqrt D = SROOT`, `A = A_HI`.
    good = D(c["S_HI"]) * (2 * D(c["A_HI"])) <= (-D(c["B_HI"]) + D(c["SROOT"]))
    ok &= good
    print(f"{'OK ' if good else 'BAD'} S_HI * 2 A_HI <= -B_HI + SROOT")
    # --- the two obligations of the discriminant bound ------------------------
    good = D(c["B_LO"]) ** 2 - D(c["X_HI"]) * D(c["Y_HI"]) >= D(c["D_LO"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} B_LO^2 - X_HI Y_HI >= D_LO")
    good = D(c["B_HI"]) ** 2 - D(c["X_LO"]) * D(c["Y_LO"]) <= D(c["D_HI"])
    ok &= good
    print(f"{'OK ' if good else 'BAD'} B_HI^2 - X_LO Y_LO <= D_HI")
    # the coefficient brackets
    for name, value, lo, hi in (("a2", a2, "A2_LO", "A2_HI"),
                                ("a3", a3, "A3_LO", "A3_HI"),
                                ("a4", a4, "A4_LO", "A4_HI"),
                                ("a5", a5, "A5_LO", "A5_HI"),
                                ("a6", a6, "A6_LO", "A6_HI")):
        good = D(c[lo]) <= value <= D(c[hi])
        ok &= good
        print(f"{'OK ' if good else 'BAD'} {name} in [{float(c[lo]):.12g}, {float(c[hi]):.12g}]"
              f"  true = {float(value):.12g}")
    # the Bernstein brackets
    for k, (lo, hi) in enumerate(c["betas"]):
        value = sum(Decimal(w[k][j].numerator) / Decimal(w[k][j].denominator) * mono[j]
                    for j in range(6))
        good = D(lo) <= value <= D(hi)
        ok &= good
        print(f"{'OK ' if good else 'BAD'} beta {k} in [{float(lo):.12g}, {float(hi):.12g}]"
              f"  true = {float(value):.12g}")
    print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
