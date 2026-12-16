#!/usr/bin/env python3
"""Numerical audit of the benchmarks in ``2.md``.

The closed-form coefficients come from solving the anchor and C^2 seam
equations of ``1.md``.  This script checks the anchors and seams numerically,
prints the corrected Base 10 coefficients, and samples the coefficient signs
that the formal proofs assume.

This is evidence, not a proof.  The Lean development in ``Defs.lean`` and
``Proofs.lean`` is what certifies the algebra.

Note on the prose of ``2.md``: it quotes ``a4 = 2.3981726`` and
``f(0.5) = 2.060308`` for Base 10, but its own embedded script (and this
audit) gives ``a4 = 2.3981537`` and ``f(0.5) = 2.060306``.  The values printed
below are the reproducible ones.
"""

import math


def coefficients(b):
    """Return (L, [a0, a1, ..., a6]) for the C2 generator of base b."""
    L = math.log(b)
    c1 = 1.0 - 4.0 * L
    c2 = 1.0 - b * L ** 2

    A = c1 * (1.0 + b * L ** 3) - c2
    B = -c1 * (7.0 + 16.0 * L + 7.0 * b * L ** 2) - c2 * (b * L ** 2 - 8.0 * L - 8.0)
    C = c1 * (15.0 * b * L) - c2 * (1.5 * L * (16.0 - 3.0 * b))

    disc = B * B - 4.0 * A * C
    assert A < 0.0 and B > 0.0 and C < 0.0 and disc > 0.0, (b, A, B, C, disc)

    a1 = (-B + math.sqrt(disc)) / (2.0 * A)
    a2 = (
        (1.0 + b * L ** 3) * a1 ** 2
        - (7.0 + 16.0 * L + 7.0 * b * L ** 2) * a1
        + 15.0 * b * L
    ) / (2.0 * c2)
    a5 = ((1.0 + b * L ** 2) / (4.0 * L) + 1.0) * a1 - 0.75 * b
    a3 = 0.5 * b - a1 - a5
    a6 = ((b * L ** 2 - 1.0) / (4.0 * L)) * a1 + a2 - (b - 2.0)
    a4 = 0.5 * (b - 2.0) - a2 - a6
    return L, [1.0, a1, a2, a3, a4, a5, a6]


def f(c, y):
    return sum(ck * y ** k for k, ck in enumerate(c))


def df(c, y):
    return sum(k * ck * y ** (k - 1) for k, ck in enumerate(c) if k >= 1)


def d2f(c, y):
    return sum(k * (k - 1) * ck * y ** (k - 2) for k, ck in enumerate(c) if k >= 2)


def check_base(b, name):
    L, c = coefficients(b)

    # C^0 anchors.
    assert abs(f(c, -1.0)) < 1e-12
    assert abs(f(c, 0.0) - 1.0) < 1e-12
    assert abs(f(c, 1.0) - b) < 1e-12

    # C^1 seams.
    assert abs(df(c, 0.0) - L * df(c, -1.0)) < 1e-9
    assert abs(df(c, 1.0) - b * L * df(c, 0.0)) < 1e-9

    # C^2 seams.
    assert abs(d2f(c, 0.0) - (df(c, 0.0) ** 2 + L * d2f(c, -1.0))) < 1e-8
    assert abs(
        d2f(c, 1.0) - (b * L ** 2 * df(c, 0.0) ** 2 + b * L * d2f(c, 0.0))
    ) < 1e-8

    fm = f(c, -0.5)
    fp = f(c, 0.5)
    shifted = b ** fp
    residual = abs(b ** fm - fp)

    print(f"Base {name}: a1={c[1]:.7f}  a4={c[4]:.7f}")
    print(
        f"  f(-0.5)={fm:.6f}  f(0.5)={fp:.6f}  "
        f"b^f(0.5)={shifted:.6f}  seam residual={residual:.6f}"
    )


def sample_signs(lo, hi, steps=1000):
    """Check A < 0, B > 0, C < 0, disc > 0 on a log-spaced grid."""
    for i in range(1, steps + 1):
        b = lo * (hi / lo) ** (i / steps)
        L = math.log(b)
        c1 = 1.0 - 4.0 * L
        c2 = 1.0 - b * L ** 2
        A = c1 * (1.0 + b * L ** 3) - c2
        B = -c1 * (7.0 + 16.0 * L + 7.0 * b * L ** 2) - c2 * (
            b * L ** 2 - 8.0 * L - 8.0
        )
        C = c1 * (15.0 * b * L) - c2 * (1.5 * L * (16.0 - 3.0 * b))
        disc = B * B - 4.0 * A * C
        assert A < 0.0 and B > 0.0 and C < 0.0 and disc > 0.0, b
    print(
        f"Sign hypotheses held on {steps} sampled bases in "
        f"(e^(1/e), {hi:g}]; this is evidence only."
    )


def main():
    check_base(math.e, "e")
    check_base(10.0, "10")
    sample_signs(math.exp(1.0 / math.e), 1e12)


if __name__ == "__main__":
    main()
