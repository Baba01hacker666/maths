#!/usr/bin/env python3
"""Choose the best constant witness x0 for the slope quadratic.

Q(x0) > 0  <=>  B > |A| x0 + |C| / x0      (A < 0, C < 0, B > 0)

We report, for each candidate x0, the worst relative margin
    (B - |A| x0 - |C|/x0) / B
over L in (1/e, 4].  A large positive margin means the inequality can be
proved with only moderately accurate estimates of exp L.
"""
import math

def coeffs(b, L):
    A = (1 - 4 * L) * (1 + b * L ** 3) - (1 - b * L ** 2)
    B = (-(1 - 4 * L) * (7 + 16 * L + 7 * b * L ** 2)
         - (1 - b * L ** 2) * (b * L ** 2 - 8 * L - 8))
    C = ((1 - 4 * L) * (15 * b * L)
         - (1 - b * L ** 2) * (3 * L * (16 - 3 * b) / 2))
    return A, B, C

LO, HI = 1 / math.e, 4.0
N = 4000

cands = [1.5, 1.75, 2.0, 2.1, 2.2, 2.25, 2.3, 2.4, 2.5, 2.75, 3.0]

print(f"{'x0':>6} {'worst margin':>14} {'at L':>8} {'abs margin':>12}")
for x0 in cands:
    worst = None
    for i in range(N + 1):
        L = LO + (HI - LO) * i / N
        b = math.exp(L)
        A, B, C = coeffs(b, L)
        if not (A < 0 and B > 0 and C < 0):
            print("  !! sign failure at L =", L)
            break
        m = B - abs(A) * x0 - abs(C) / x0
        rel = m / B
        if worst is None or rel < worst[0]:
            worst = (rel, L, m)
    print(f"{x0:>6} {worst[0]:>14.5f} {worst[1]:>8.4f} {worst[2]:>12.5f}")

print()
print("=== L-dependent witness x0 = 2 + something ===")
# For each L, the optimal x0 = sqrt(|C|/|A|)
print("optimal x0*(L) = sqrt(|C|/|A|) and its margin:")
for i in range(0, 21):
    L = LO + (HI - LO) * i / 20
    b = math.exp(L)
    A, B, C = coeffs(b, L)
    xs = math.sqrt(abs(C) / abs(A))
    m = B - abs(A) * xs - abs(C) / xs
    print(f"  L={L:7.4f} x0*={xs:7.4f} margin={m:12.5f} rel={m/B:8.5f}")

print()
print("=== sensitivity of 2Q(2) to b and to L (for interval estimates) ===")
for L in [1/math.e, 0.5, 1.0, 1.5, 2.0, 2.051, 2.5, 3.0, 3.5, 4.0]:
    b = math.exp(L)
    A, B, C = coeffs(b, L)
    Q2 = A*4 + B*2 + C
    # d/db
    h = 1e-6
    Ap, Bp, Cp = coeffs(b+h, L)
    db = ((Ap*4+Bp*2+Cp) - Q2)/h
    # d/dL (with b = e^L)
    Ap, Bp, Cp = coeffs(b, L+h)
    dL = ((Ap*4+Bp*2+Cp) - Q2)/h
    print(f"  L={L:7.4f} Q(2)={Q2:12.4f} dQ/db={db:12.4f} dQ/dL={dL:12.4f}"
          f"  dQ/db*rel={db*b/Q2:8.4f}")
