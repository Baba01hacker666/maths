# TetrationC2

**What it is:** A Lean 4 formalization of a degree-6 polynomial generator for a
C² curvature-matched continuous-tetration extension, its C⁰/C¹/C² seam
equations, the recursive tower shifts, and the scaffolding for a global
extension on `(-2, ∞)`.
**State:** working

## What the main theorem says
For the degree-6 generator `tet6`, the anchors `tet6(-1) = 0`, `tet6(0) = 1`,
and `tet6(1) = b` hold; when `L ≠ 0` both C¹ seams hold; and when `L ≠ 0`,
`1 - b * L^2 ≠ 0`, and `C2SlopeCond` holds, both C² seams hold. The recursive
tower shifts match in value, first derivative, and second derivative at every
integer boundary.

On the slope quadratic, `C2SlopeCond b L a1` is equivalent to
`quadPoly b L a1 = 0`; the identity
`quadDisc = (2 A x₀ + B)² - 4 A quadPoly(x₀)` holds; and when `A < 0`, `B > 0`,
`C < 0`, and `quadDisc > 0`, the explicit root
`physSlope = (-B + √quadDisc)/(2A)` is the unique physical branch. For the
lower logarithmic branch, the value and first two derivatives match `tet6` at
`y = -1`, and the branch has the claimed first and second derivatives wherever
`f` is twice differentiable and nonzero.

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

Eliminating `a₂, …, a₆` leaves a quadratic condition on `a₁`. The Lean code
collects it as `quadPoly b L a1 = 0` with coefficients `quadA`, `quadB`,
`quadC`, and proves that this is exactly `C2SlopeCond`. For every base
`b > exp(1 / exp 1)` it now proves the coefficient signs `quadA < 0`,
`quadB > 0`, `quadC < 0`. The discriminant identity
`Δ = (2 A x₀ + B)² - 4 A Q(x₀)` reduces `Δ > 0` to finding a point where
`Q(x₀) > 0` when `A < 0`; that strict witness lemma is proved, though a
concrete witness valid on the whole range is still open. For `log b ≥ 4` the
discriminant is proved positive by a size estimate: `B > b² L⁴`,
`|A| < 4 b L⁴`, `|C| < (9/2) b² L³`, and `b L > 72` give
`B² > b⁴ L⁸ > 72 b³ L⁷ > 4 |A| |C|`. Under `A < 0`, `B > 0`, `C < 0`, and
`Δ > 0`, the smaller root `physSlope` is proved to be the physical branch, and
the physical-branch predicate is proved to determine the slope uniquely.

Upward, the generator is extended by the recursive shift
`S_{n+1}(y) = exp(L * S_n(y))`. The Lean code proves that values and first two
derivatives agree at every integer boundary. Downward, the logarithmic branch
`g(y) = log(f(y + 1)) / L` on `(-2, -1)` is set up; its seam identities at
`y = -1` are proved from the C¹/C² seam equations of `f`, and its first two
derivatives are computed pointwise. A two-sided gluing lemma is available for
splicing branches with matching derivatives. The global piecewise function
`tetGlobal` is defined, but its global C² regularity is **not** proved.

## Lean
- `Defs.lean`: definitions and the main statement propositions
- `Proofs.lean`: proofs
- Main results: `anchors`, `c1_seams`, `c2_seams`, `derivatives`, `tower_glue`
- Slope quadratic: `c2SlopeCond_iff_quadPoly`, `disc_eq_witness`,
  `disc_nonneg_of_witness`, `quadDisc_pos_of_witness`, `quadA_neg`,
  `quadB_pos`, `quadC_neg`, `quad_signs_of_base`, `physSlope_is_physical`,
  `physSlope_is_physical_of_base`, `eq_physSlope_of_isPhysicalBranch`
- Large-`L` discriminant: `exp_two_gt_seven`, `exp_four_gt_fortyNine`,
  `quadB_gt_leading`, `quadA_bound_large`, `quadC_bound_large`,
  `quadDisc_pos_of_large`, `physSlope_is_physical_of_large`
- Global scaffolding: `GlobalRegularity.hasDerivAt_piecewise_of_glue`,
  `GlobalRegularity.lower_seam_C0`, `lower_seam_C1`, `lower_seam_C2`,
  `lowerLogExt_hasDerivAt`, `lowerLogExtDeriv_hasDerivAt`, the `tetShift_*`
  unfolding lemmas, and `tetGlobal_of_lt_neg_one` / `tetGlobal_of_mem` /
  `tetGlobal_of_gt_one`
- Source write-ups: `1.md` (original construction and benchmarks) and `2.md`
  (benchmark audit, slope-quadratic plan, global-extension plan)
- Numerical audit: `python3 scripts/check_benchmarks.py`

## How to use it
```lean
import Tools.TetrationC2.Proofs

#check Tools.TetrationC2.c2_seams
#check Tools.TetrationC2.tower_glue
#check Tools.TetrationC2.physSlope_is_physical
#check Tools.TetrationC2.quad_signs_of_base
#check Tools.TetrationC2.GlobalRegularity.lower_seam_C2
```

## Conjectures / evidence
- `scripts/check_benchmarks.py` reproduces the corrected Base 10 coefficients:
  `a4 ≈ 2.3981537`, `f(0.5) ≈ 2.060306`, `b^f(0.5) ≈ 114.896224`, seam
  residual `≈ 0.021853`. The prose of `2.md` quotes slightly different last
  digits; its own embedded script agrees with the values above.
- `quadA < 0`, `quadB > 0`, `quadC < 0` are proved for all `b > e^(1/e)`.
  Positivity of the discriminant is proved for `log b ≥ 4`; numerical checks
  show `Δ > 0` on a grid of bases from `e^(1/e)` to `1e12`, but the remaining
  compact range `1/e < log b < 4` is not proved yet.
- The comparison with Kneser tetration in `1.md` is evidence only; it is not
  formalized here.

## Open bits
- Prove `quadDisc > 0` for all `b > e^(1/e)`. The range `log b ≥ 4` is done.
  For `1/e < log b < 4` it suffices to exhibit a witness with `quadPoly > 0`;
  `quadDisc_pos_of_witness` reduces `Δ > 0` to that one step. `x₀ = 2` works
  numerically on `1 / e < L < 4` (minimum about `16.5` at `L = 1/e`), but the
  compact-interval bounds are not formalized. The sketch in `2.md` uses
  interval estimates not yet formalized.
- Prove positivity of `tet6` on `(-1, 1]`, so that the logarithmic branch is
  C² on `(-2, -1]`.
- Instantiate the gluing lemma at `y = -1` and at every integer boundary to
  prove `ContDiffOn ℝ 2 (tetGlobal (tet6 b L a1) L) (Set.Ioi (-2))`.
- Formalize the numerical benchmarks and their error bounds.
