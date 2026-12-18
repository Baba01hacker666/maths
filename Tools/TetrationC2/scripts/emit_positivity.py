#!/usr/bin/env python3
"""Generate the Lean certificate for the positivity of the generator at base 2.

The certificate is a self-contained, fully rational proof that

    0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y   for -1 < y ≤ 1.

It is built from three ingredients.

* Exact rational brackets for `log 2` and its first three powers, for the
  coefficients `A`, `B`, `C` of the compatibility quadratic, for its
  discriminant `Δ` and for `√Δ`, for the physical slope
  `a₁ = physSlope 2 (Real.log 2)`, and for the six coefficients `a₂, …, a₆`
  of the generator.  Every bracket is obtained by outward rounding, so the
  brackets are valid enclosures, not approximations.
* The Bernstein form of the derivative `tet6'` on `[-1, 1]`: the six Bernstein
  coefficients are all strictly positive.
* A monotonicity argument: `tet6' > 0` on `(-1, 1)` and `tet6 (-1) = 0`, so
  `tet6 > 0` on `(-1, 1]`.

All arithmetic here is exact rational arithmetic; the decimal rounding and
the square roots are computed with integers only, so the emitted file is
reproducible bit for bit.  Every Lean step mirrors one interval-arithmetic
step of this script, and the script *checks* each of those steps before
emitting anything, so the Lean file is a certificate rather than a transcript
of floating-point computations.

Usage:

    python3 emit_positivity.py            # print the Lean module
    python3 emit_positivity.py --write    # write ../Positivity.lean
"""
from fractions import Fraction as F
from math import comb, isqrt
import os
import re
import sys

SIG = 12          # significant decimal digits kept in the outward rounding


# --------------------------------------------------------------- rational I/O
def dec_exp(x):
    """The integer `e` with `10^(e-1) <= x < 10^e`, for a positive rational `x`."""
    assert x > 0
    e = 1
    while F(10) ** e <= x:
        e += 1
    while F(10) ** (e - 1) > x:
        e -= 1
    return e


def round_sig(x, sig, up):
    """Round the rational `x` to `sig` significant decimal digits, outwards.

    With `up = True` the result is `>= x`, with `up = False` it is `<= x`.
    """
    x = F(x)
    if x == 0:
        return F(0)
    neg = x < 0
    ax = -x if neg else x
    e = dec_exp(ax)
    k = e - sig                       # number of decimal places kept
    if k >= 0:
        num, den = ax.numerator, ax.denominator * 10 ** k
    else:
        num, den = ax.numerator * 10 ** (-k), ax.denominator
    if neg:
        # rounding the magnitude up rounds the value down, and vice versa
        v = num // den if up else -((-num) // den)
        return -F(v) * F(10) ** k
    v = -((-num) // den) if up else num // den
    return F(v) * F(10) ** k


def rd(x, sig=SIG):
    """Round down to `sig` significant digits."""
    return round_sig(x, sig, False)


def ru(x, sig=SIG):
    """Round up to `sig` significant digits."""
    return round_sig(x, sig, True)


def isqrt_scaled(x, digits):
    """`floor (10^digits * sqrt x)` for a nonnegative rational `x`."""
    n, d = x.numerator, x.denominator
    return isqrt((n * 10 ** (2 * digits)) // d)


def sqrt_down(x, sig=SIG):
    """A rational `s` with `s >= 0` and `s ^ 2 <= x`."""
    assert x >= 0
    s = F(isqrt_scaled(x, sig), 10 ** sig)
    assert s >= 0 and s * s <= x, (s, x)
    return s


def sqrt_up(x, sig=SIG):
    """A rational `s` with `s >= 0` and `x <= s ^ 2`."""
    assert x >= 0
    s = F(isqrt_scaled(x, sig) + 1, 10 ** sig)
    assert s >= 0 and x <= s * s, (s, x)
    return s


def qi(x):
    """A Lean literal of type `ℝ` for the rational `x`."""
    x = F(x)
    if x.denominator == 1:
        return f"({x.numerator} : ℝ)"
    return f"(({x.numerator} : ℝ) / {x.denominator})"


# ---------------------------------------------------------- Bernstein weights
def bernstein_weights(deg):
    """`w[k][j]` is the coefficient of the monomial coefficient `p_j` in the
    `k`-th Bernstein coefficient of a degree-`deg` polynomial on `[-1, 1]`."""
    w = []
    for k in range(deg + 1):
        row = []
        for j in range(deg + 1):
            c = F(0)
            for i in range(j + 1):
                if i > k:
                    continue
                c += (comb(j, i) * (2 ** i) * ((-1) ** (j - i))
                      * F(comb(k, i), comb(deg, i)))
            row.append(c)
        w.append(row)
    return w


def check_weights():
    """Randomised check of the Bernstein reconstruction on `[-1, 1]`."""
    import random
    random.seed(11)
    w = bernstein_weights(5)
    for _ in range(40):
        p = [F(random.randint(-30, 30)) for _ in range(6)]
        betas = [sum(w[k][j] * p[j] for j in range(6)) for k in range(6)]
        # the `t`-form, with `t = (y+1)/2`
        t = F(random.randint(-5, 5), 7)
        recon = sum(betas[kk] * comb(5, kk) * t ** kk * (1 - t) ** (5 - kk)
                    for kk in range(6))
        val = sum(p[j] * (2 * t - 1) ** j for j in range(6))
        assert recon == val, (betas, recon, val)
        # the `y`-form used in the Lean file
        y = 2 * t - 1
        recon2 = F(1, 32) * sum(
            betas[kk] * comb(5, kk) * (y + 1) ** kk * (1 - y) ** (5 - kk)
            for kk in range(6))
        val2 = sum(p[j] * y ** j for j in range(6))
        assert recon2 == val2, (betas, recon2, val2)


def beta_expr(k, names, w):
    """The `k`-th Bernstein coefficient as a Lean expression in `names`."""
    terms = []
    for j in range(6):
        c = w[k][j]
        if c == 0:
            continue
        if c == 1:
            terms.append((1, names[j]))
        elif c == -1:
            terms.append((-1, names[j]))
        elif c > 0:
            terms.append((1, f"{qi(c)} * {names[j]}"))
        else:
            terms.append((-1, f"{qi(-c)} * {names[j]}"))
    out = terms[0][1] if terms[0][0] == 1 else f"- {terms[0][1]}"
    for sign, t in terms[1:]:
        out += f" + {t}" if sign == 1 else f" - {t}"
    return f"({out})"


# ------------------------------------------------------------- the certificate
def div_bracket(nlo, nhi, dlo, dhi):
    """The bracket of `n / d` for `n ∈ [nlo, nhi]` and `d ∈ [dlo, dhi]`.

    The denominator is assumed positive.  Besides the bracket, the two facts
    that the corresponding Lean proof needs are returned:

    * `q_lo * d <= n` for every admissible `n`, `d` (used by `le_div_iff₀`);
    * `n <= q_hi * d` for every admissible `n`, `d` (used by `div_le_iff₀`).
    """
    assert 0 < dlo <= dhi
    # the extremal value of the quotient
    q_lo = nlo / dhi if nlo >= 0 else nlo / dlo
    q_hi = nhi / dlo if nhi >= 0 else nhi / dhi
    # `q_lo * d <= n` must hold for every admissible `n`, `d`: the product is
    # largest when `d` is the extreme value that matches the sign of `q_lo`
    ob_lo = q_lo * (dhi if q_lo >= 0 else dlo) <= nlo
    # `n <= q_hi * d` must hold for every admissible `n`, `d`
    ob_hi = nhi <= q_hi * (dlo if q_hi >= 0 else dhi)
    return q_lo, q_hi, ob_lo, ob_hi


def compute():
    """All the rational brackets of the certificate, with consistency checks."""
    c = {}

    # --- the powers of `L = log 2` ------------------------------------------
    L0 = F(6931471803, 10 ** 10)
    L1 = F(6931471808, 10 ** 10)
    c["L0"], c["L1"] = L0, L1
    c["L2_LO"] = rd(L0 * L0)
    c["L2_HI"] = ru(L1 * L1)
    c["L3_LO"] = rd(c["L2_LO"] * L0)
    c["L3_HI"] = ru(c["L2_HI"] * L1)
    c["L4_LO"] = rd(c["L2_LO"] * c["L2_LO"])
    c["L4_HI"] = ru(c["L2_HI"] * c["L2_HI"])
    assert c["L2_LO"] <= L0 * L0 and L1 * L1 <= c["L2_HI"]
    assert c["L3_LO"] <= (L0 * L0) * L0 and (L1 * L1) * L1 <= c["L3_HI"]
    assert c["L4_LO"] <= (L0 * L0) * (L0 * L0)
    assert (L1 * L1) * (L1 * L1) <= c["L4_HI"]

    # --- the coefficients of the compatibility quadratic ---------------------
    # quadA_expand  : L * (b * L * (1 + L - 4 L^2) - 4)
    #                = 2 L^2 + 2 L^3 - 8 L^4 - 4 L
    c["A_LO"] = rd(2 * c["L2_LO"] + 2 * c["L3_LO"] - 8 * c["L4_HI"] - 4 * L1)
    c["A_HI"] = ru(2 * c["L2_HI"] + 2 * c["L3_HI"] - 8 * c["L4_LO"] - 4 * L0)
    assert c["A_LO"] <= 2 * c["L2_LO"] + 2 * c["L3_LO"] - 8 * c["L4_HI"] - 4 * L1
    assert 2 * c["L2_HI"] + 2 * c["L3_HI"] - 8 * c["L4_LO"] - 4 * L0 <= c["A_HI"]
    assert c["A_HI"] < 0
    # quadB_expand  : b^2 L^4 + 20 b L^3 - 16 b L^2 + 64 L^2 + 20 L + 1
    c["B_LO"] = rd(4 * c["L4_LO"] + 40 * c["L3_LO"] + 32 * c["L2_LO"] + 20 * L0 + 1)
    c["B_HI"] = ru(4 * c["L4_HI"] + 40 * c["L3_HI"] + 32 * c["L2_HI"] + 20 * L1 + 1)
    assert c["B_LO"] <= 4 * c["L4_LO"] + 40 * c["L3_LO"] + 32 * c["L2_LO"] + 20 * L0 + 1
    assert 4 * c["L4_HI"] + 40 * c["L3_HI"] + 32 * c["L2_HI"] + 20 * L1 + 1 <= c["B_HI"]
    assert c["B_LO"] > 0
    # quadC_expand  : 2 * quadC = 60 L^3 - 240 L^2 + 30 L
    c["C2_LO"] = rd(60 * c["L3_LO"] - 240 * c["L2_HI"] + 30 * L0)
    c["C2_HI"] = ru(60 * c["L3_HI"] - 240 * c["L2_LO"] + 30 * L1)
    assert c["C2_LO"] <= 60 * c["L3_LO"] - 240 * c["L2_HI"] + 30 * L0
    assert 60 * c["L3_HI"] - 240 * c["L2_LO"] + 30 * L1 <= c["C2_HI"]
    assert c["C2_HI"] < 0

    # --- `X = -2 A` and `Y = -(2 C)`, both positive --------------------------
    c["X_LO"] = rd(-2 * c["A_HI"])
    c["X_HI"] = ru(-2 * c["A_LO"])
    c["Y_LO"] = rd(-c["C2_HI"])
    c["Y_HI"] = ru(-c["C2_LO"])
    assert c["X_LO"] > 0 and c["Y_LO"] > 0

    # --- the discriminant ---------------------------------------------------
    # quadDisc = quadB^2 - X * Y
    c["BQ2_LO"] = rd(c["B_LO"] * c["B_LO"])
    c["BQ2_HI"] = ru(c["B_HI"] * c["B_HI"])
    c["XY_LO"] = rd(c["X_LO"] * c["Y_LO"])
    c["XY_HI"] = ru(c["X_HI"] * c["Y_HI"])
    c["D_LO"] = rd(c["BQ2_LO"] - c["XY_HI"])
    c["D_HI"] = ru(c["BQ2_HI"] - c["XY_LO"])
    assert c["D_LO"] > 0
    assert c["D_LO"] <= c["BQ2_LO"] - c["XY_HI"]
    assert c["BQ2_HI"] - c["XY_LO"] <= c["D_HI"]

    # --- the square root of the discriminant --------------------------------
    c["SROOT"] = sqrt_down(c["D_LO"])
    c["DROOT"] = sqrt_up(c["D_HI"])
    assert c["SROOT"] ** 2 <= c["D_LO"]
    assert c["D_HI"] <= c["DROOT"] ** 2
    assert c["SROOT"] > 0

    # --- the numerator and denominator of the physical slope ----------------
    # physSlope = (-quadB + sqrt D) / (2 quadA) = MN / X  with
    # MN = quadB - sqrt D  and  X = -2 quadA, both positive.
    c["MN_LO"] = rd(c["B_LO"] - c["DROOT"])
    c["MN_HI"] = ru(c["B_HI"] - c["SROOT"])
    assert c["MN_LO"] > 0
    assert c["MN_LO"] <= c["B_LO"] - c["DROOT"]
    assert c["B_HI"] - c["SROOT"] <= c["MN_HI"]
    # the slope bracket, obtained by dividing
    q_lo, q_hi, ob_lo, ob_hi = div_bracket(c["MN_LO"], c["MN_HI"], c["X_LO"], c["X_HI"])
    c["S_LO"] = rd(q_lo)
    c["S_HI"] = ru(q_hi)
    assert ob_lo and c["S_LO"] * c["X_HI"] <= c["MN_LO"]
    assert ob_hi and c["MN_HI"] <= c["S_HI"] * c["X_LO"]
    assert 0 < c["S_LO"] <= c["S_HI"]

    # --- the products with the slope ----------------------------------------
    c["S2_LO"] = rd(c["S_LO"] * c["S_LO"])
    c["S2_HI"] = ru(c["S_HI"] * c["S_HI"])
    c["LS_LO"] = rd(L0 * c["S_LO"])
    c["LS_HI"] = ru(L1 * c["S_HI"])
    c["L2S_LO"] = rd(c["L2_LO"] * c["S_LO"])
    c["L2S_HI"] = ru(c["L2_HI"] * c["S_HI"])
    c["L3S2_LO"] = rd(c["L3_LO"] * c["S2_LO"])
    c["L3S2_HI"] = ru(c["L3_HI"] * c["S2_HI"])
    for lo, hi, ref_lo, ref_hi in (
            (c["S2_LO"], c["S2_HI"], c["S_LO"] ** 2, c["S_HI"] ** 2),
            (c["LS_LO"], c["LS_HI"], L0 * c["S_LO"], L1 * c["S_HI"]),
            (c["L2S_LO"], c["L2S_HI"], c["L2_LO"] * c["S_LO"], c["L2_HI"] * c["S_HI"]),
            (c["L3S2_LO"], c["L3S2_HI"], c["L3_LO"] * c["S2_LO"], c["L3_HI"] * c["S2_HI"])):
        assert lo <= ref_lo and ref_hi <= hi

    # --- the coefficients of the generator -----------------------------------
    # a2 = ((1 + 2 L^3) S^2 - (7 + 16 L + 14 L^2) S + 30 L) / (2 (1 - 2 L^2))
    c["N2_LO"] = rd(c["S2_LO"] + 2 * c["L3S2_LO"] - 7 * c["S_HI"]
                    - 16 * c["LS_HI"] - 14 * c["L2S_HI"] + 30 * L0)
    c["N2_HI"] = ru(c["S2_HI"] + 2 * c["L3S2_HI"] - 7 * c["S_LO"]
                    - 16 * c["LS_LO"] - 14 * c["L2S_LO"] + 30 * L1)
    assert c["N2_LO"] > 0, c["N2_LO"]
    c["D2_LO"] = rd(2 - 4 * c["L2_HI"])
    c["D2_HI"] = ru(2 - 4 * c["L2_LO"])
    assert c["D2_LO"] > 0
    q_lo, q_hi, ob_lo, ob_hi = div_bracket(c["N2_LO"], c["N2_HI"], c["D2_LO"], c["D2_HI"])
    c["A2_LO"] = rd(q_lo)
    c["A2_HI"] = ru(q_hi)
    assert ob_lo and c["A2_LO"] * c["D2_HI"] <= c["N2_LO"]
    assert ob_hi and c["N2_HI"] <= c["A2_HI"] * c["D2_LO"]

    # a5 = ((1 + 2 L^2) S + 4 L S - 6 L) / (4 L)
    c["N5_LO"] = rd(c["S_LO"] + 2 * c["L2S_LO"] + 4 * c["LS_LO"] - 6 * L1)
    c["N5_HI"] = ru(c["S_HI"] + 2 * c["L2S_HI"] + 4 * c["LS_HI"] - 6 * L0)
    q_lo, q_hi, ob_lo, ob_hi = div_bracket(c["N5_LO"], c["N5_HI"], 4 * L0, 4 * L1)
    c["A5_LO"] = rd(q_lo)
    c["A5_HI"] = ru(q_hi)
    assert ob_lo and c["A5_LO"] * (4 * L1) <= c["N5_LO"]
    assert ob_hi and c["N5_HI"] <= c["A5_HI"] * (4 * L0)

    # a6 = ((2 L^2 - 1) S + 4 L a2) / (4 L)
    c["LA2_LO"] = rd(L0 * c["A2_LO"])
    c["LA2_HI"] = ru(L1 * c["A2_HI"])
    c["N6_LO"] = rd(2 * c["L2S_LO"] - c["S_HI"] + 4 * c["LA2_LO"])
    c["N6_HI"] = ru(2 * c["L2S_HI"] - c["S_LO"] + 4 * c["LA2_HI"])
    q_lo, q_hi, ob_lo, ob_hi = div_bracket(c["N6_LO"], c["N6_HI"], 4 * L0, 4 * L1)
    c["A6_LO"] = rd(q_lo)
    c["A6_HI"] = ru(q_hi)
    assert ob_lo and c["A6_LO"] * (4 * L0) <= c["N6_LO"]
    assert ob_hi and c["N6_HI"] <= c["A6_HI"] * (4 * L1)

    # a3 = 1 - S - a5
    c["A3_LO"] = rd(1 - c["S_HI"] - c["A5_HI"])
    c["A3_HI"] = ru(1 - c["S_LO"] - c["A5_LO"])
    # a4 = -a2 - a6
    c["A4_LO"] = rd(-c["A2_HI"] - c["A6_HI"])
    c["A4_HI"] = ru(-c["A2_LO"] - c["A6_LO"])

    # --- the Bernstein coefficients of `tet6'` -------------------------------
    w = bernstein_weights(5)
    c["w"] = w
    mono = [c["S_LO"], c["S_HI"], c["A2_LO"], c["A2_HI"], c["A3_LO"], c["A3_HI"],
            c["A4_LO"], c["A4_HI"], c["A5_LO"], c["A5_HI"], c["A6_LO"], c["A6_HI"]]
    betas = []
    for k in range(6):
        lo = hi = F(0)
        for j in range(6):
            cf = w[k][j] * (j + 1)
            if cf == 0:
                continue
            a_lo, a_hi = mono[2 * j], mono[2 * j + 1]
            if cf > 0:
                lo += cf * a_lo
                hi += cf * a_hi
            else:
                lo += cf * a_hi
                hi += cf * a_lo
        betas.append((rd(lo), ru(hi)))
    c["betas"] = betas
    for k, (lo, hi) in enumerate(betas):
        assert lo > 0, (k, lo, hi)
    return c


# --------------------------------------------------------------- Lean emission
LX = "(Real.log 2)"                      # as a function argument
LP = "(Real.log 2)"                      # inside an expression
SX = f"physSlope 2 {LX}"                # as a function argument

N2EXPR = (f"((1 + 2 * {LP} ^ 3) * ({SX}) ^ 2"
           f" - (7 + 16 * {LP} + 14 * {LP} ^ 2) * ({SX})"
           f" + 30 * {LP})")
N5EXPR = f"((1 + 2 * {LP} ^ 2) * ({SX}) + 4 * {LP} * ({SX}) - 6 * {LP})"
N6EXPR = f"((2 * {LP} ^ 2 - 1) * ({SX}) + 4 * {LP} * a2 2 {LX} ({SX}))"
MNEXPR = f"(quadB 2 {LX} - Real.sqrt (quadDisc 2 {LX}))"
XEXPR = f"(-2 * quadA 2 {LX})"

TEMPLATE = r"""import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs

/-!
# Positivity of the generator at base `2`

This module certifies, with exact rational arithmetic only, that the degree-6
generator with the physical slope is strictly positive on `(-1, 1]` at base
`b = 2`.

The certificate has three parts.

* Rational brackets for `log 2` and its first three powers, for the
  coefficients `A`, `B`, `C` of the compatibility quadratic, for its
  discriminant `Δ` and for `√Δ`, for the physical slope
  `a₁ = physSlope 2 (Real.log 2)`, and for the six coefficients `a₂, …, a₆`
  of the generator.  All brackets are outward rounded, so they are valid
  enclosures.
* The Bernstein form of the derivative `tet6'` on `[-1, 1]`: the six
  Bernstein coefficients are all strictly positive.
* The conclusion `0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y` for
  `-1 < y ≤ 1`.

Every number below is produced by `scripts/emit_positivity.py`, which uses
integer arithmetic only, and every Lean step mirrors one interval-arithmetic
step of that script; the script checks each step before emitting it.  The
margins are much larger than the widths of the intervals, so positivity at
base `2` is a theorem and not a numerical accident.
-/

namespace Tools.TetrationC2

section BaseTwoPositivity

/-- Bounds for the product of two nonnegative real numbers. -/
lemma mul_bounds {x x0 x1 y y0 y1 : ℝ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) (h0 : 0 ≤ x0) (h1 : 0 ≤ y0) :
    x0 * y0 ≤ x * y ∧ x * y ≤ x1 * y1 := by
  constructor
  · exact mul_le_mul_of_nonneg' hx0 hy0 h1 h0
  · exact mul_le_mul_of_nonneg' hx1 hy1 (by linarith [h1, hy0]) (by linarith [h0, hx0, hx1])

/-- `log 2` is bracketed by `6931471803/10^10` and `6931471808/10^10`.  The
two bounds are the decimal truncations of `Real.log_two_gt_d9` and
`Real.log_two_lt_d9`; `norm_num` turns them into the rational form used
here. -/
lemma log_two_bounds :
    (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
  have e0 : (6931471803 : ℝ) / 10000000000 = (0.6931471803 : ℝ) := by norm_num
  have e1 : (6931471808 : ℝ) / 10000000000 = (0.6931471808 : ℝ) := by norm_num
  constructor
  · rw [e0]
    exact Real.log_two_gt_d9.le
  · rw [e1]
    exact Real.log_two_lt_d9.le

/-- Bounds for `(log 2)^2`. -/
lemma log_two_pow2_bounds :
    @@L2_LO@@ ≤ (Real.log 2) ^ 2 ∧ (Real.log 2) ^ 2 ≤ @@L2_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  have h := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^3`. -/
lemma log_two_pow3_bounds :
    @@L3_LO@@ ≤ (Real.log 2) ^ 3 ∧ (Real.log 2) ^ 3 ≤ @@L3_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  have h2 := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  have h3 := mul_bounds h2.1 h2.2 hL0 hL1 (by norm_num) (by norm_num)
  constructor <;> linarith [h3]

/-- Bounds for `(log 2)^4`. -/
lemma log_two_pow4_bounds :
    @@L4_LO@@ ≤ (Real.log 2) ^ 4 ∧ (Real.log 2) ^ 4 ≤ @@L4_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  have h2 := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  have h4 := mul_bounds h2.1 h2.2 h2.1 h2.2 (by norm_num) (by norm_num)
  constructor <;> linarith [h4]

/-- Bounds for the coefficient `A` of the compatibility quadratic at base `2`. -/
lemma quadA_two_bounds :
    @@A_LO@@ ≤ quadA 2 (Real.log 2) ∧ quadA 2 (Real.log 2) ≤ @@A_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadA_expand]
  constructor <;> linarith

/-- Bounds for the coefficient `B` of the compatibility quadratic at base `2`. -/
lemma quadB_two_bounds :
    @@B_LO@@ ≤ quadB 2 (Real.log 2) ∧ quadB 2 (Real.log 2) ≤ @@B_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadB_expand]
  constructor <;> linarith

/-- Bounds for twice the coefficient `C` of the compatibility quadratic at
base `2`. -/
lemma quadC_two_bounds :
    @@C2_LO@@ ≤ 2 * quadC 2 (Real.log 2) ∧
      2 * quadC 2 (Real.log 2) ≤ @@C2_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadC_expand]
  constructor <;> linarith

/-- Bounds for `Y = -(2 C)` at base `2`. -/
lemma quadY_two_bounds :
    @@Y_LO@@ ≤ -(2 * quadC 2 (Real.log 2)) ∧
      -(2 * quadC 2 (Real.log 2)) ≤ @@Y_HI@@ := by
  rcases quadC_two_bounds with ⟨hCl, hCu⟩
  constructor <;> linarith

/-- Bounds for `X = -(2 A)` at base `2`. -/
lemma quadX_two_bounds :
    @@X_LO@@ ≤ -(2 * quadA 2 (Real.log 2)) ∧
      -(2 * quadA 2 (Real.log 2)) ≤ @@X_HI@@ := by
  rcases quadA_two_bounds with ⟨hAl, hAu⟩
  constructor <;> linarith

/-- Bounds for the discriminant of the compatibility quadratic at base `2`. -/
lemma disc_two_bounds :
    @@D_LO@@ ≤ quadDisc 2 (Real.log 2) ∧ quadDisc 2 (Real.log 2) ≤ @@D_HI@@ := by
  rcases quadB_two_bounds with ⟨hBl, hBu⟩
  rcases quadX_two_bounds with ⟨hXl, hXu⟩
  rcases quadY_two_bounds with ⟨hYl, hYu⟩
  have hBq2 := mul_bounds hBl hBu hBl hBu (by norm_num) (by norm_num)
  have hXY := mul_bounds hXl hXu hYl hYu (by norm_num) (by norm_num)
  have hid : quadDisc 2 (Real.log 2) = quadB 2 (Real.log 2) ^ 2
      - (-2 * quadA 2 (Real.log 2)) * (-(2 * quadC 2 (Real.log 2))) := by
    unfold quadDisc
    ring
  rw [hid]
  constructor <;> linarith

/-- Bounds for the square root of the discriminant at base `2`. -/
lemma disc_two_sqrt_bounds :
    @@SROOT@@ ≤ Real.sqrt (quadDisc 2 (Real.log 2)) ∧
      Real.sqrt (quadDisc 2 (Real.log 2)) ≤ @@DROOT@@ := by
  rcases disc_two_bounds with ⟨hDl, hDu⟩
  constructor
  · apply Real.le_sqrt_of_sq_le
    have hs : @@SROOT@@ ^ 2 ≤ @@D_LO@@ := by norm_num
    linarith
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hs : @@D_HI@@ ≤ @@DROOT@@ ^ 2 := by norm_num
    linarith

/-- Bounds for the physical slope at base `2`.  The denominator `2 A` is
negative, so the bounds are read off with `le_div_iff_of_neg`. -/
lemma physSlope_two_bounds :
    @@S_LO@@ ≤ physSlope 2 (Real.log 2) ∧
      physSlope 2 (Real.log 2) ≤ @@S_HI@@ := by
  rcases quadA_two_bounds with ⟨hAl, hAu⟩
  rcases quadB_two_bounds with ⟨hBl, hBu⟩
  rcases disc_two_sqrt_bounds with ⟨hSl, hSu⟩
  have h2Aneg : (2 : ℝ) * quadA 2 (Real.log 2) < 0 := by linarith
  unfold physSlope
  constructor
  · rw [le_div_iff_of_neg h2Aneg]
    linarith
  · rw [div_le_iff_of_neg h2Aneg]
    linarith

/-- Bounds for the square of the physical slope at base `2`. -/
lemma slope_sq_bounds :
    @@S2_LO@@ ≤ physSlope 2 (Real.log 2) ^ 2 ∧
      physSlope 2 (Real.log 2) ^ 2 ≤ @@S2_HI@@ := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds hSl hSu hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `log 2 * physSlope 2 (log 2)`. -/
lemma slope_log_bounds :
    @@LS_LO@@ ≤ Real.log 2 * physSlope 2 (Real.log 2) ∧
      Real.log 2 * physSlope 2 (Real.log 2) ≤ @@LS_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds hL0 hL1 hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^2 * physSlope 2 (log 2)`. -/
lemma slope_log2_bounds :
    @@L2S_LO@@ ≤ (Real.log 2) ^ 2 * physSlope 2 (Real.log 2) ∧
      (Real.log 2) ^ 2 * physSlope 2 (Real.log 2) ≤ @@L2S_HI@@ := by
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds h2l h2u hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^3 * physSlope 2 (log 2)^2`. -/
lemma slope_log3_sq_bounds :
    @@L3S2_LO@@ ≤ (Real.log 2) ^ 3 * physSlope 2 (Real.log 2) ^ 2 ∧
      (Real.log 2) ^ 3 * physSlope 2 (Real.log 2) ^ 2 ≤ @@L3S2_HI@@ := by
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases slope_sq_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds h3l h3u hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for the coefficient `a₂` of the generator at base `2`. -/
lemma a2_two_bounds :
    @@A2_LO@@ ≤ a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@A2_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_sq_bounds with ⟨hQ2l, hQ2u⟩
  rcases slope_log_bounds with ⟨hQl, hQu⟩
  rcases slope_log2_bounds with ⟨hQ2l2, hQ2u2⟩
  rcases slope_log3_sq_bounds with ⟨hQ3l, hQ3u⟩
  have hN2 : @@N2_LO@@ ≤ @@N2EXPR@@ ∧ @@N2EXPR@@ ≤ @@N2_HI@@ := by
    constructor <;> linarith
  have hD2 : @@D2_LO@@ ≤ 2 * (1 - 2 * (Real.log 2) ^ 2) ∧
      2 * (1 - 2 * (Real.log 2) ^ 2) ≤ @@D2_HI@@ := by
    constructor <;> linarith
  have hD2pos : (0 : ℝ) < 2 * (1 - 2 * (Real.log 2) ^ 2) := by linarith
  have hform : a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      @@N2EXPR@@ / (2 * (1 - 2 * (Real.log 2) ^ 2)) := by
    unfold a2
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ hD2pos]
    have h1 : (0 : ℝ) ≤ @@A2_LO@@ := by norm_num
    have h2 : @@A2_LO@@ * (2 * (1 - 2 * (Real.log 2) ^ 2)) ≤
        @@A2_LO@@ * @@D2_HI@@ := mul_le_mul_of_nonneg_left hD2.2 h1
    have h3 : @@A2_LO@@ * @@D2_HI@@ ≤ @@N2_LO@@ := by norm_num
    linarith
  · rw [div_le_iff₀ hD2pos]
    have h1 : (0 : ℝ) ≤ @@A2_HI@@ := by norm_num
    have h2 : @@A2_HI@@ * @@D2_LO@@ ≤
        @@A2_HI@@ * (2 * (1 - 2 * (Real.log 2) ^ 2)) := mul_le_mul_of_nonneg_left hD2.1 h1
    have h3 : @@N2_HI@@ ≤ @@A2_HI@@ * @@D2_LO@@ := by norm_num
    linarith

/-- Bounds for the coefficient `a₅` of the generator at base `2`. -/
lemma a5_two_bounds :
    @@A5_LO@@ ≤ a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@A5_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_log_bounds with ⟨hQl, hQu⟩
  rcases slope_log2_bounds with ⟨hQ2l, hQ2u⟩
  have hN5 : @@N5_LO@@ ≤ @@N5EXPR@@ ∧ @@N5EXPR@@ ≤ @@N5_HI@@ := by
    constructor <;> linarith
  have h4Lpos : (0 : ℝ) < 4 * Real.log 2 := by linarith
  have hLpos : (0 : ℝ) < Real.log 2 := by linarith
  have hLne : Real.log 2 ≠ 0 := ne_of_gt hLpos
  have h4Lne : (4 : ℝ) * Real.log 2 ≠ 0 := ne_of_gt h4Lpos
  have hform : a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      @@N5EXPR@@ / (4 * Real.log 2) := by
    unfold a5
    field_simp [hLne, h4Lne]
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ h4Lpos]
    have h1 : (0 : ℝ) ≤ @@A5_LO@@ := by norm_num
    have h2 : @@A5_LO@@ * (4 * Real.log 2) ≤ @@A5_LO@@ * (4 * 6931471808 / 10000000000) := by
      have hL1' : Real.log 2 ≤ 6931471808 / 10000000000 := hL1
      linarith
    have h3 : @@A5_LO@@ * (4 * 6931471808 / 10000000000) ≤ @@N5_LO@@ := by norm_num
    linarith
  · rw [div_le_iff₀ h4Lpos]
    have h1 : (0 : ℝ) ≤ @@A5_HI@@ := by norm_num
    have h2 : @@A5_HI@@ * (4 * 6931471803 / 10000000000) ≤ @@A5_HI@@ * (4 * Real.log 2) := by
      have hL0' : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := hL0
      linarith
    have h3 : @@N5_HI@@ ≤ @@A5_HI@@ * (4 * 6931471803 / 10000000000) := by norm_num
    linarith

/-- Bounds for the coefficient `a₆` of the generator at base `2`. -/
lemma a6_two_bounds :
    @@A6_LO@@ ≤ a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@A6_HI@@ := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_log2_bounds with ⟨hQ2l, hQ2u⟩
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  have hLa2 : @@LA2_LO@@ ≤ Real.log 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      Real.log 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@LA2_HI@@ := by
    have h := mul_bounds hL0 hL1 hA2l hA2u (by norm_num) (by norm_num)
    constructor <;> linarith [h]
  have hN6 : @@N6_LO@@ ≤ @@N6EXPR@@ ∧ @@N6EXPR@@ ≤ @@N6_HI@@ := by
    constructor <;> linarith
  have h4Lpos : (0 : ℝ) < 4 * Real.log 2 := by linarith
  have hLpos : (0 : ℝ) < Real.log 2 := by linarith
  have hLne : Real.log 2 ≠ 0 := ne_of_gt hLpos
  have h4Lne : (4 : ℝ) * Real.log 2 ≠ 0 := ne_of_gt h4Lpos
  have hform : a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      @@N6EXPR@@ / (4 * Real.log 2) := by
    unfold a6
    field_simp [hLne, h4Lne]
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ h4Lpos]
    have h1 : @@A6_LO@@ ≤ 0 := by norm_num
    have h2 : @@A6_LO@@ * (4 * Real.log 2) ≤ @@A6_LO@@ * (4 * 6931471803 / 10000000000) := by
      have hL0' : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := hL0
      linarith
    have h3 : @@A6_LO@@ * (4 * 6931471803 / 10000000000) ≤ @@N6_LO@@ := by norm_num
    linarith
  · rw [div_le_iff₀ h4Lpos]
    have h1 : @@A6_HI@@ ≤ 0 := by norm_num
    have h2 : @@A6_HI@@ * (4 * 6931471808 / 10000000000) ≤ @@A6_HI@@ * (4 * Real.log 2) := by
      have hL1' : Real.log 2 ≤ 6931471808 / 10000000000 := hL1
      linarith
    have h3 : @@N6_HI@@ ≤ @@A6_HI@@ * (4 * 6931471808 / 10000000000) := by norm_num
    linarith

/-- Bounds for the coefficient `a₃` of the generator at base `2`. -/
lemma a3_two_bounds :
    @@A3_LO@@ ≤ a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@A3_HI@@ := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases a5_two_bounds with ⟨hA5l, hA5u⟩
  have hform : a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      1 - (physSlope 2 (Real.log 2)) -
        a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) := by
    unfold a3
    ring
  rw [hform]
  constructor <;> linarith

/-- Bounds for the coefficient `a₄` of the generator at base `2`. -/
lemma a4_two_bounds :
    @@A4_LO@@ ≤ a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ @@A4_HI@@ := by
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  rcases a6_two_bounds with ⟨hA6l, hA6u⟩
  have hform : a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      - a2 2 (Real.log 2) (physSlope 2 (Real.log 2))
        - a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) := by
    unfold a4
    ring
  rw [hform]
  constructor <;> linarith

/-- The Bernstein form of a degree-5 polynomial on `[-1, 1]`.  If
`p (y) = p₀ + p₁ y + ⋯ + p₅ y⁵` and `β₀, …, β₅` are the six Bernstein
coefficients, then
`p (y) = (1/32) Σₖ βₖ C(5,k) (y+1)ᵏ (1-y)⁵⁻ᵏ`; every factor is nonnegative
on `[-1, 1]`. -/
lemma bernstein5 (p0 p1 p2 p3 p4 p5 y : ℝ) :
    p0 + p1 * y + p2 * y ^ 2 + p3 * y ^ 3 + p4 * y ^ 4 + p5 * y ^ 5
      = (1 / 32) *
          ((@@BA0@@) * (1 - y) ^ 5
           + 5 * (@@BA1@@) * (y + 1) * (1 - y) ^ 4
           + 10 * (@@BA2@@) * (y + 1) ^ 2 * (1 - y) ^ 3
           + 10 * (@@BA3@@) * (y + 1) ^ 3 * (1 - y) ^ 2
           + 5 * (@@BA4@@) * (y + 1) ^ 4 * (1 - y)
           + (@@BA5@@) * (y + 1) ^ 5) := by
  ring

/-- The derivative of the generator is strictly positive on `(-1, 1)` at
base `2`. -/
theorem tet6Deriv_pos_two (y : ℝ) (hy0 : -1 < y) (hy1 : y < 1) :
    0 < tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) y := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  rcases a3_two_bounds with ⟨hA3l, hA3u⟩
  rcases a4_two_bounds with ⟨hA4l, hA4u⟩
  rcases a5_two_bounds with ⟨hA5l, hA5u⟩
  rcases a6_two_bounds with ⟨hA6l, hA6u⟩
  have hB0 : (0 : ℝ) < @@BB0@@ := by linarith
  have hB1 : (0 : ℝ) < @@BB1@@ := by linarith
  have hB2 : (0 : ℝ) < @@BB2@@ := by linarith
  have hB3 : (0 : ℝ) < @@BB3@@ := by linarith
  have hB4 : (0 : ℝ) < @@BB4@@ := by linarith
  have hB5 : (0 : ℝ) < @@BB5@@ := by linarith
  have hyA : (0 : ℝ) < y + 1 := by linarith
  have hyB : (0 : ℝ) < 1 - y := by linarith
  have t0 : (0 : ℝ) < @@BB0@@ * (1 - y) ^ 5 := mul_pos hB0 (pow_pos hyB 5)
  have t1 : (0 : ℝ) < 5 * @@BB1@@ * (y + 1) * (1 - y) ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB1) hyA) (pow_pos hyB 4)
  have t2 : (0 : ℝ) < 10 * @@BB2@@ * (y + 1) ^ 2 * (1 - y) ^ 3 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB2) (pow_pos hyA 2)) (pow_pos hyB 3)
  have t3 : (0 : ℝ) < 10 * @@BB3@@ * (y + 1) ^ 3 * (1 - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB3) (pow_pos hyA 3)) (pow_pos hyB 2)
  have t4 : (0 : ℝ) < 5 * @@BB4@@ * (y + 1) ^ 4 * (1 - y) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB4) (pow_pos hyA 4)) hyB
  have t5 : (0 : ℝ) < @@BB5@@ * (y + 1) ^ 5 := mul_pos hB5 (pow_pos hyA 5)
  have hrec := bernstein5 (physSlope 2 (Real.log 2))
    (2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) y
  unfold tet6Deriv
  rw [hrec]
  refine mul_pos (by norm_num) ?_
  linarith [t0, t1, t2, t3, t4, t5]

/-- The generator with the physical slope is strictly positive on `(-1, 1]` at
base `2`. -/
theorem tet6_pos_two (y : ℝ) (hy : -1 < y) (hy1 : y ≤ 1) :
    0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y := by
  rcases le_lt_or_eq_of_le hy1 with hlt | heq
  · have hder : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        0 < deriv (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2))) x := by
      intro x hx
      have h1 := tet6Deriv_pos_two x hx.1 hx.2
      have h2 := tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) x
      rw [← h2.deriv] at h1
      exact h1
    have hcont : ContinuousOn (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (Set.Icc (-1) 1) := by
      intro x hx
      exact (tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) x).continuousAt
        |>.continuousWithinAt
    have hmono : StrictMonoOn (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (Set.Icc (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
      intro x hx
      rw [interior_Icc] at hx
      exact hder x hx
    have hlt : tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1)
        < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y :=
      hmono (show (-1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
        (show y ∈ Set.Icc (-1) 1 by constructor <;> linarith) (by linarith)
    rw [tet6_neg_one] at hlt
    linarith
  · rw [heq, tet6_one]
    norm_num

end BaseTwoPositivity

#print axioms tet6_pos_two
#print axioms tet6Deriv_pos_two

end Tools.TetrationC2
"""


def emit(c):
    w = c["w"]
    # the symbolic Bernstein coefficients, in terms of `p0, …, p5`
    pnames = ["p0", "p1", "p2", "p3", "p4", "p5"]
    ba = [beta_expr(k, pnames, w) for k in range(6)]
    # the Bernstein coefficients of `tet6'`, in terms of the coefficients
    anames = [SX, f"2 * a2 2 {LX} ({SX})", f"3 * a3 2 {LX} ({SX})",
              f"4 * a4 2 {LX} ({SX})", f"5 * a5 2 {LX} ({SX})",
              f"6 * a6 2 {LX} ({SX})"]
    bb = [beta_expr(k, anames, w) for k in range(6)]

    subs = {}
    for key in ("L2_LO", "L2_HI", "L3_LO", "L3_HI", "L4_LO", "L4_HI",
                "A_LO", "A_HI", "B_LO", "B_HI", "C2_LO", "C2_HI",
                "X_LO", "X_HI", "Y_LO", "Y_HI", "D_LO", "D_HI",
                "SROOT", "DROOT", "MN_LO", "MN_HI", "S_LO", "S_HI",
                "S2_LO", "S2_HI", "LS_LO", "LS_HI", "L2S_LO", "L2S_HI",
                "L3S2_LO", "L3S2_HI", "N2_LO", "N2_HI", "D2_LO", "D2_HI",
                "A2_LO", "A2_HI", "N5_LO", "N5_HI", "A5_LO", "A5_HI",
                "LA2_LO", "LA2_HI", "N6_LO", "N6_HI", "A6_LO", "A6_HI",
                "A3_LO", "A3_HI", "A4_LO", "A4_HI"):
        subs[key] = qi(c[key])
    subs["N2EXPR"] = N2EXPR
    subs["N5EXPR"] = N5EXPR
    subs["N6EXPR"] = N6EXPR
    for k in range(6):
        subs[f"BA{k}"] = ba[k]
        subs[f"BB{k}"] = bb[k]

    text = TEMPLATE
    for k, v in subs.items():
        text = text.replace(f"@@{k}@@", v)
    assert "@@" not in text, text[text.index("@@") - 200:text.index("@@") + 200]
    # `Real.log 2` must never appear unparenthesised as the argument of a
    # function: `physSlope 2 Real.log 2` would elaborate as
    # `physSlope 2 (Real.log) 2`.
    bad = re.search(r"\w+ Real\.log 2", text)
    assert bad is None, f"unparenthesised `Real.log 2` near {text[bad.start() - 60:bad.end() + 20]}"
    return text


def main():
    check_weights()
    c = compute()
    text = emit(c)
    if "--write" in sys.argv:
        path = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..",
                            "Positivity.lean")
        with open(path, "w") as fh:
            fh.write(text)
        print(f"wrote {len(text.splitlines())} lines to {path}")
    else:
        print(text)


if __name__ == "__main__":
    main()
