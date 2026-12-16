#!/usr/bin/env python3
"""Symbolic exploration of the slope-quadratic discriminant in terms of
w = b * L (the quantity that controls the leading balance).

For fixed L, the discriminant is a polynomial in w; we look for a
decomposition that is manifestly positive.
"""

# Tiny polynomial helper: dict mapping (exp_b, exp_L) -> coefficient
def P(*terms):
    d = {}
    for (eb, el), c in terms:
        d[(eb, el)] = d.get((eb, el), 0) + c
    return {k: v for k, v in d.items() if v != 0}

def mul(p, q):
    r = {}
    for (b1, l1), c1 in p.items():
        for (b2, l2), c2 in q.items():
            k = (b1 + b2, l1 + l2)
            r[k] = r.get(k, 0) + c1 * c2
    return {k: v for k, v in r.items() if v != 0}

def add(p, q):
    r = dict(p)
    for k, v in q.items():
        r[k] = r.get(k, 0) + v
    return {k: v for k, v in r.items() if v != 0}

def scal(c, p):
    return {k: c * v for k, v in p.items()}

def pw(p, n):
    out = {(0, 0): 1}
    for _ in range(n):
        out = mul(out, p)
    return out

def show(p, label):
    print(f"--- {label} ---")
    for (eb, el), c in sorted(p.items()):
        terms = []
        if eb: terms.append(f"b^{eb}")
        if el: terms.append(f"L^{el}")
        if not terms: terms.append("1")
        print(f"  {c:>12} * " + " * ".join(terms))

# in terms of (b, L):
# A = (1-4L)(1+bL^3) - (1-bL^2)
A = P(((0, 0), 1), ((0, 1), -4), ((0, 2), 1), ((0, 3), -4),
      ((1, 0), -1), ((1, 2), 1), ((1, 3), 1), ((1, 4), -4))
# B = -(1-4L)(7+16L+7bL^2) - (1-bL^2)(bL^2-8L-8)
B = P(((0, 0), 1), ((0, 1), 20), ((0, 2), 64), ((1, 2), -16), ((1, 3), 20),
      ((2, 4), 1))
# 2C = (1-4L)(15bL) - (1-bL^2)(3L(16-3b)/2)
C2 = P(((0, 1), -48), ((1, 1), 39), ((1, 2), -120), ((1, 3), 48),
       ((2, 3), -9))

disc = add(pw(B, 2), scal(-2, mul(A, C2)))
show(disc, "Delta = B^2 - 4AC  (in b, L)")

print()
print("Delta in terms of w = b*L:  b = w/L")
# substitute b = w/L : multiply by L^8 to clear denominators
# b^k L^m -> w^k L^(m-k)
def to_w(p):
    out = {}
    for (eb, el), c in p.items():
        k = (eb, el - eb)
        out[k] = out.get(k, 0) + c
    return {k: v for k, v in out.items() if v != 0}

dw = to_w(disc)
show(dw, "Delta * L^(deg) in terms of w (w^k L^j)")

print()
print("=== Delta as a polynomial in w for fixed L ===")
# group by power of w
coefs = {}
for (ew, el), c in dw.items():
    coefs.setdefault(ew, {})[el] = c
for ew in sorted(coefs):
    print(f"  w^{ew} * ( " + " + ".join(f"{c}*L^{el}" for (el, c) in sorted(coefs[ew].items())) + " )")

print()
print("=== check: does Delta(L) factor nicely at L=2 ? ===")
# evaluate the coefficient polynomials at L=2 to see the polynomial in w
for ew in sorted(coefs):
    val = 0
    for el, c in coefs[ew].items():
        val += c * 2 ** el
    print(f"  w^{ew}: {val}")
