# TetrationC2

**What it is:** A Lean 4 formalization of a degree-6 polynomial generator for a
C² curvature-matched continuous-tetration extension, including its C⁰/C¹/C² seam
equations and the recursive tower shifts.
**State:** working

## What the main theorem says
For the degree-6 generator `tet6`, the anchors `tet6(-1) = 0`, `tet6(0) = 1`,
and `tet6(1) = b` hold; when `L ≠ 0` both C¹ seams hold; and when `L ≠ 0`,
`1 - b * L^2 ≠ 0`, and `C2SlopeCond` holds, both C² seams hold. The recursive
tower shifts match in value, first derivative, and second derivative at every
integer boundary.

## The math
Integer tetration is defined by `^0 b = 1` and `^(n+1) b = b ^ (^n b)`. To extend
the height continuously, write `L = log b` and put a degree-6 polynomial
`f_b(y) = tet6 b L a1 y` on the fundamental interval `[-1, 1]`. Its coefficients
`a₂, …, a₆` are fixed in terms of the free initial slope `a₁` by the three value
anchors

`f_b(-1) = 0`, `f_b(0) = 1`, `f_b(1) = b`,

the two C¹ seams

`f_b'(0) = L * f_b'(-1)`, `f_b'(1) = b * L * f_b'(0)`,

and the two C² seams

`f_b''(0) = (f_b'(0))² + L * f_b''(-1)`,
`f_b''(1) = b * L² * (f_b'(0))² + b * L * f_b''(0)`.

Eliminating `a₂, …, a₆` leaves the quadratic compatibility condition
`C2SlopeCond b L a1` for `a₁`. Upward, the generator is extended by the recursive
shift `S_{n+1}(y) = exp(L * S_n(y))`. If `S_n(1) = S_{n+1}(0)`, and the same holds
for the first and second derivatives, the polynomial pieces meet with the claimed
smoothness at every integer boundary.

The Lean development proves the anchor and seam algebra, the derivative formulas,
and the boundary matching of the recursive shifts. It does **not** prove that the
quadratic always has a real root, that the chosen root is the positive physical
branch, or that the result agrees with Kneser tetration; those are separate
questions.

## Lean
- `Defs.lean`: definitions and the main statement propositions
- `Proofs.lean`: proofs
- Main results: `anchors`, `c1_seams`, `c2_seams`, `derivatives`, `tower_glue`
- Individual results: `tet6_neg_one`, `tet6_zero`, `tet6_one`, `c1_lower`,
  `c1_upper`, `c2_lower`, `c2_upper`, `tet6_hasDerivAt`,
  `tet6Deriv_hasDerivAt`, `global_C0_glue`, `global_C1_glue`, `global_C2_glue`
- The original write-up with numerical benchmarks is in `1.md`.

## How to use it
```lean
import Tools.TetrationC2.Proofs

#check Tools.TetrationC2.c2_seams
#check Tools.TetrationC2.tower_glue
```

## Conjectures / evidence
- The numerical comparison against Kneser tetration in `1.md` is evidence only;
  it is not formalized here.
- The source claims a positive "physical" root `a₁` and good numerical agreement
  for bases `e` and `10`; neither the root selection nor the error estimates are
  proved in Lean.

## Open bits
- Prove that the quadratic has a real root for `b > e^{1/e}` and identify the
  physical branch.
- Define the total extension for all real heights `y > -2` and prove global
  continuity, differentiability, and C² regularity, rather than only seam
  matching of the recursive pieces.
- Formalize the numerical benchmarks and error bounds from `1.md`.
