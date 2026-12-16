#!/usr/bin/env python3
"""Emit Lean-ready certificates for the compact-range discriminant proof.

For every regime of the partition we print

  * the rational upper bound `B` for `exp (L1)`,
  * the coefficients `a0 .. a4` of `quadPolyTwo B (L0 + t)` in the variable `t`,
  * the sign facts needed by the cascade lemma.

The output is copied verbatim into `Tools/TetrationC2/Proofs.lean`.
"""
from fractions import Fraction as Fr
import math
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from plan_regimes import (F_coeffs, expand_at, cascade, exp_upper, ceil_q)

PART = [Fr(1, 3), Fr(3, 4), Fr(10, 7), Fr(12, 7), Fr(15, 8), Fr(2),
        Fr(21, 10), Fr(9, 4)]


def lean_rat(x):
    """Render a Fraction as a Lean rational literal."""
    x = Fr(x)
    if x.denominator == 1:
        return str(x.numerator)
    return f"({x.numerator} : ℝ) / {x.denominator}"


def emit():
    for i in range(len(PART) - 1):
        L0, L1 = PART[i], PART[i + 1]
        B = ceil_q(exp_upper(L1))
        a = expand_at(F_coeffs(B), L0)
        h = L1 - L0
        a3f = a[3] + a[4] * h
        print(f"--- regime [{L0}, {L1}] ---")
        print(f"B  = {lean_rat(B)}")
        print(f"a0 = {lean_rat(a[0])}")
        print(f"a1 = {lean_rat(a[1])}")
        print(f"a2 = {lean_rat(a[2])}")
        print(f"a3 = {lean_rat(a[3])}")
        print(f"a4 = {lean_rat(a[4])}")
        print(f"h  = {lean_rat(h)}")
        print(f"a3 + a4*h = {lean_rat(a3f)}")
        print(f"  a0 > 0 : {a[0] > 0}")
        print(f"  a1 >= 0: {a[1] >= 0}")
        print(f"  a2 >= 0: {a[2] >= 0}")
        print(f"  a3+a4h>=0: {a3f >= 0}")
        print(f"  a4 <= 0: {a[4] <= 0}")
        print()


if __name__ == "__main__":
    emit()
