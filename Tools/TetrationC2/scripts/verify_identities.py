#!/usr/bin/env python3
"""Exact-rational verification of the identities used in the Lean proofs.

Checks, for every compact-range regime:
  * `quadPolyTwo B L` equals the quartic expansion used in Lean (evaluated at
    several rational points);
  * the sign conditions (`a0 > 0`, `a1,a2 >= 0`, `a4 <= 0`, `a3 + a4 h >= 0`);
and for the witness `x0 = 9/(2 L)`:
  * `4 L quadPoly b L (9/(2L)) = R(L) + b L Q(L)` (coefficient-wise in `b`);
  * the values `Q(9/4)`, `R(9/4)`, `Q(253/100)`, `R(253/100)`.
"""
from fractions import Fraction as Fr
import sys

sys.path.insert(0, __file__.rsplit('/', 1)[0])
from plan_regimes import F_coeffs, expand_at, exp_upper, ceil_q

PART = [Fr(1, 3), Fr(3, 4), Fr(10, 7), Fr(12, 7), Fr(15, 8), Fr(2),
        Fr(21, 10), Fr(9, 4)]


def poly_eval(coefs, L):
    """Evaluate a polynomial given by coefficients (deg 0 first)."""
    out = Fr(0)
    for c in reversed(coefs):
        out = out * L + c
    return out


def quartic_eval(a, L, L0):
    """Evaluate `sum a_j (L - L0)^j`."""
    out = Fr(0)
    for c in reversed(a):
        out = out * (L - L0) + c
    return out


def check_regimes():
    ok = True
    for i in range(len(PART) - 1):
        L0, L1 = PART[i], PART[i + 1]
        B = ceil_q(exp_upper(L1))
        a = expand_at(F_coeffs(B), L0)
        h = L1 - L0
        pts = [L0, L1, (L0 + L1) / 2, L0 + h / 3]
        same = all(poly_eval(F_coeffs(B), p) == quartic_eval(a, p, L0) for p in pts)
        print(f"regime {i+1}: [{L0},{L1}] B = {B}")
        print(f"   a = {[str(x) for x in a]}   h = {h}")
        print(f"   a0 > 0 : {a[0] > 0}   a1 >= 0: {a[1] >= 0}   a2 >= 0: {a[2] >= 0}")
        print(f"   a3 >= 0: {a[3] >= 0}   a4 <= 0: {a[4] <= 0}"
              f"   a3 + a4 h >= 0: {a[3] + a[4] * h >= 0}")
        print(f"   expansion identity holds at {len(pts)} points: {same}")
        if not same:
            ok = False
    return ok


def quadA(b, L):
    return (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)


def quadB(b, L):
    return -(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2) - \
        (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8)


def quadC(b, L):
    return (1 - 4 * L) * (15 * b * L) - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2)


def quadPoly(b, L, a1):
    return quadA(b, L) * a1 ** 2 + quadB(b, L) * a1 + quadC(b, L)


def Q_of(L):
    return 96 * L ** 3 - 204 * L ** 2 - 129 * L + 81


def R_of(L):
    return 1056 * L ** 2 + 360 * L - 306


def check_witness9():
    """`4 L quadPoly b L (9/(2L)) = R(L) + b L Q(L)`, coefficient-wise in `b`."""
    ok = True
    for L in [Fr(9, 4), Fr(5, 2), Fr(7, 3), Fr(3), Fr(4)]:
        x0 = Fr(9, 2) / L
        # the left-hand side is quadratic in b, the right-hand side linear
        vals = [4 * L * quadPoly(b, L, x0) for b in (Fr(0), Fr(1), Fr(2))]
        rhs = [R_of(L), R_of(L) + 1 * L * Q_of(L), R_of(L) + 2 * L * Q_of(L)]
        good = vals == rhs
        # and the b^2 coefficient vanishes
        c0 = vals[0]
        c1 = vals[1] - vals[0]
        c2 = vals[2] - 2 * vals[1] + vals[0]
        good = good and c2 == 0
        print(f"   L = {L}: values match: {vals == rhs}   b^2 coefficient: {c2}")
        if not good:
            ok = False
    return ok


def check_values():
    print(f"Q(9/4) = {Q_of(Fr(9,4))}   (expected {Fr(-297,2)})")
    print(f"R(9/4) = {R_of(Fr(9,4))}   (expected 5850)")
    print(f"Q(253/100) = {Q_of(Fr(253,100))} = {float(Q_of(Fr(253,100))):.6f}")
    print(f"R(253/100) = {R_of(Fr(253,100))} = {float(R_of(Fr(253,100))):.4f}")
    print(f"5850 + 13 * (253/100) * (-(297/2)) = "
          f"{Fr(5850) + Fr(13) * Fr(253,100) * Fr(-297,2)}")
    print(f"Q(5/2) = {Q_of(Fr(5,2))}")
    print(f"Q is increasing on [9/4,4]? derivative 288L^2-408L-129 at 9/4 = "
          f"{288 * Fr(9,4)**2 - 408 * Fr(9,4) - 129}")


if __name__ == "__main__":
    ok = check_regimes()
    print()
    print("witness9 identity:")
    ok2 = check_witness9()
    print()
    check_values()
    print()
    print("regimes ok:", ok, " witness9 ok:", ok2)
