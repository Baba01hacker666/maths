#!/usr/bin/env python3
"""Emit the Lean source of the seven compact-range regime lemmas."""
from fractions import Fraction as Fr
import math
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from plan_regimes import F_coeffs, expand_at, exp_upper, ceil_q

PART = [Fr(1, 3), Fr(3, 4), Fr(10, 7), Fr(12, 7), Fr(15, 8), Fr(2),
        Fr(21, 10), Fr(9, 4)]

EXP_LEMMA = {Fr(3, 4): "exp_le_three_quarters", Fr(10, 7): "exp_le_ten_sevenths",
             Fr(12, 7): "exp_le_twelve_sevenths", Fr(15, 8): "exp_le_fifteen_eighths",
             Fr(2): "exp_le_two", Fr(21, 10): "exp_le_twentyone_tenths",
             Fr(9, 4): "exp_le_nine_quarters"}


def lean_rat(x):
    """A parenthesised Lean rational literal."""
    x = Fr(x)
    if x.denominator == 1:
        return f"(({x.numerator} : ℝ))"
    return f"(({x.numerator} : ℝ) / {x.denominator})"


def emit():
    for i in range(len(PART) - 1):
        L0, L1 = PART[i], PART[i + 1]
        B = ceil_q(exp_upper(L1))
        a = expand_at(F_coeffs(B), L0)
        h = L1 - L0
        neg = a[4] <= 0
        print(f"/-- `quadPolyTwo b L > 0` when `L` lies in `[{L0}, {L1}]` and `b = exp L`. -/")
        print(f"theorem quadPolyTwo_pos_r{i + 1} (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)")
        print(f"    (h0 : {lean_rat(L0)} ≤ L) (h1 : L ≤ {lean_rat(L1)}) :")
        print(f"    0 < quadPolyTwo b L := by")
        print(f"  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL")
        print(f"  have hbB : b ≤ {lean_rat(B)} := by")
        print(f"    rw [← hexpL]")
        print(f"    exact le_trans (Real.exp_le_exp.mpr (by linarith [h1])) {EXP_LEMMA[L1]}")
        print(f"  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])")
        print(f"  have hmono : quadPolyTwo {lean_rat(B)} L ≤ quadPolyTwo b L :=")
        print(f"    quadPolyTwo_mono hb.le hbB (by linarith [h0]) hP (by nlinarith [h1])")
        print(f"  have hq : 0 < quadPolyTwo {lean_rat(B)} L := by")
        if neg:
            print(f"    refine quadPolyTwo_pos_of_expansion (L0 := {lean_rat(L0)}) (h := {lean_rat(h)})")
            print(f"      {lean_rat(a[0])} {lean_rat(a[1])} {lean_rat(a[2])} {lean_rat(a[3])} {lean_rat(a[4])}")
            print(f"      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)")
            print(f"      (by norm_num) ?_")
        else:
            print(f"    refine quadPolyTwo_pos_of_expansion_nonneg (L0 := {lean_rat(L0)})")
            print(f"      {lean_rat(a[0])} {lean_rat(a[1])} {lean_rat(a[2])} {lean_rat(a[3])} {lean_rat(a[4])}")
            print(f"      h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_")
        print(f"    unfold quadPolyTwo slopeQuadP")
        print(f"    ring")
        print(f"  linarith")
        print()


if __name__ == "__main__":
    emit()
