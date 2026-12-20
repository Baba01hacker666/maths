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
`physSlope = (-B + √quadDisc)/(2A)` is the unique physical branch.

**The discriminant is proved positive for every base `b > exp (1 / exp 1)`,**
that is for every base for which the construction is defined at all:
`quadDisc_pos_of_base : Real.exp (1 / Real.exp 1) < b → 0 < quadDisc b (Real.log b)`.
Consequently `physSlope_is_physical_of_all` states, without any side
condition, that `physSlope b (Real.log b)` is the physical branch for every
such base.

For the lower logarithmic branch, the value and first two derivatives match
`tet6` at `y = -1`, and the branch has the claimed first and second derivatives
wherever `f` is twice differentiable and nonzero.

**At base `b = 2` the generator is proved to be strictly positive on
`(-1, 1]`.** The module `Positivity.lean` contains the certificate
`tet6_pos_two : -1 < y → y ≤ 1 → 0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y`,
together with `tet6Deriv_pos_two`, the positivity of the first derivative on
`(-1, 1)`. The certificate uses exact rational arithmetic only: rational
brackets for `log 2`, for the coefficients `A`, `B`, `C` of the compatibility
quadratic, for the discriminant and its square root, for the physical slope and
for the six coefficients `a₂, …, a₆`, and a Bernstein form of `tet6'` whose six
coefficients are all positive. Every number is produced by
`scripts/emit_positivity.py`, which checks each interval step before
emitting the corresponding Lean step, and re-checked independently at 60 digits
by `scripts/check_positivity.py`.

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
`b > exp(1 / exp 1)` it proves the coefficient signs `quadA < 0`,
`quadB > 0`, `quadC < 0`. The discriminant identity
`Δ = (2 A x₀ + B)² - 4 A Q(x₀)` reduces `Δ > 0` to finding a point where
`Q(x₀) > 0` when `A < 0`, and the strict witness lemma `quadDisc_pos_of_witness`
makes that reduction formal. The witness is chosen in three pieces.

* **Large range `L ≥ 4`.** A size estimate: `B > b² L⁴`, `|A| < 4 b L⁴`,
  `|C| < (9/2) b² L³`, and `b L > 72` give
  `B² > b⁴ L⁸ > 72 b³ L⁷ > 4 |A| |C|`.
* **Compact range `1/3 ≤ L ≤ 9/4`.** The witness `x₀ = 2` is used. Here
  `2 * quadPoly b L 2 = quadPolyTwo b L = 256 L² + 4 - b L P(L) - b² L³ (9 - 4 L)`
  with `P(L) = 32 L³ - 136 L² + 176 L - 39`, and `P(L) ≥ 0` on `[1/3, 9/4]`
  (proved by `slopeQuadP_nonneg`), so `quadPolyTwo` decreases with `b` and a
  rational upper bound `B ≥ exp L` suffices. The interval `[1/3, 9/4]` is split
  into the seven rational regimes
  `[1/3,3/4]`, `[3/4,10/7]`, `[10/7,12/7]`, `[12/7,15/8]`, `[15/8,2]`,
  `[2,21/10]`, `[21/10,9/4]`; on each one `quadPolyTwo B L` is expanded at the
  left endpoint and bounded below by an exact rational number (the weakest
  bound is `18194003/2401000 ≈ 7.578`). The exponential bounds needed are
  proved from `Real.exp_bound'` (a six-term Taylor bound) and the decimal
  estimate `exp 1 < 2.7182818286`.
* **Middle range `9/4 ≤ L ≤ 4`.** The witness `x₀ = 9 / (2 L)` is used. There the
  `b²` term of the quadratic cancels and
  `4 L * quadPoly b L (9 / (2 L)) = R(L) + b L Q(L)` with
  `R(L) = 1056 L² + 360 L - 306` and `Q(L) = 96 L³ - 204 L² - 129 L + 81`.
  `R` is increasing, `Q` is increasing on `[9/4, 4]` with `Q(9/4) = -297/2` and
  `Q(253/100) > 0`, and `exp (253/100) ≤ 13`; these give positivity.

All the estimates are exact rational arithmetic. The numbers are reproduced by
`scripts/plan_regimes.py`, `scripts/emit_regimes.py` (which generates the seven
regime theorems) and `scripts/verify_identities.py` (which re-checks every
identity used by the Lean proofs).

Upward, the generator is extended by the recursive shift
`S_{n+1}(y) = exp(L * S_n(y))`. The Lean code proves that values and first two
derivatives agree at every integer boundary. Downward, the logarithmic branch
`g(y) = log(f(y + 1)) / L` on `(-2, -1)` is set up; its seam identities at
`y = -1` are proved from the C¹/C² seam equations of `f`, and its first two
derivatives are computed pointwise. A two-sided gluing lemma is available for
splicing branches with matching derivatives. The global piecewise function
`tetGlobal` is defined, and its global C¹ regularity is proved: it is
differentiable on `(-2, ∞)` with derivative `tetGlobalDeriv`. One step
further, the global first derivative is differentiable on `(-2, ∞)` with
derivative `tetGlobalDeriv2`. The global C² regularity — i.e. the *continuity*
of that second derivative — is still **not** proved.

## Lean
- `Defs.lean`: definitions and the main statement propositions
- `Proofs.lean`: proofs
- `Positivity.lean`: the base-2 positivity certificate (imports `Proofs.lean`)
- Main results: `anchors`, `c1_seams`, `c2_seams`, `derivatives`, `tower_glue`
- Slope quadratic: `c2SlopeCond_iff_quadPoly`, `disc_eq_witness`,
  `disc_nonneg_of_witness`, `quadDisc_pos_of_witness`, `quadA_neg`,
  `quadB_pos`, `quadC_neg`, `quad_signs_of_base`, `physSlope_is_physical`,
  `physSlope_is_physical_of_base`, `eq_physSlope_of_isPhysicalBranch`
- Large-`L` discriminant: `exp_two_gt_seven`, `exp_four_gt_fortyNine`,
  `quadB_gt_leading`, `quadA_bound_large`, `quadC_bound_large`,
  `quadDisc_pos_of_large`, `physSlope_is_physical_of_large`
- Compact-range discriminant: `exp_le_taylor6`, `exp_one_le_d9`,
  `exp_two_le_d9sq`, `exp_le_three_quarters`, `exp_le_ten_sevenths`,
  `exp_le_twelve_sevenths`, `exp_le_fifteen_eighths`, `exp_le_two`,
  `exp_le_twentyone_tenths`, `exp_le_nine_quarters`, `exp_le_two_fiftythree`,
  `slopeQuadP_nonneg`, `quadPolyTwo_mono`, `quadPolyTwo_pos_of_expansion`,
  `quadPolyTwo_pos_of_expansion_nonneg`, `quadPolyTwo_pos_r1` …
  `quadPolyTwo_pos_r7`, `quadPolyTwo_pos_of_log_small`, `slopeQuadQ_mono`,
  `slopeQuadR_mono`, `quadPoly_pos_witness9`, `quadDisc_pos_of_base`,
  `physSlope_is_physical_of_all`
- Base-2 positivity (`Positivity.lean`): `log_two_bounds`,
  `log_two_pow2_bounds` … `log_two_pow4_bounds`, `quadA_two_bounds`,
  `quadB_two_bounds`, `quadC_two_bounds`, `quadX_two_bounds`,
  `quadY_two_bounds`, `disc_two_bounds`, `disc_two_sqrt_bounds`,
  `physSlope_two_bounds`, `slope_sq_bounds`, `slope_log_bounds`,
  `slope_log2_bounds`, `slope_log3_sq_bounds`, `a2_two_bounds` …
  `a6_two_bounds`, `bernstein5`, `tet6Deriv_pos_two`, `tet6_pos_two`
- Global scaffolding: `GlobalRegularity.hasDerivAt_piecewise_of_glue`,
  `GlobalRegularity.lower_seam_C0`, `lower_seam_C1`, `lower_seam_C2`,
  `lowerLogExt_hasDerivAt`, `lowerLogExtDeriv_hasDerivAt`, the `tetShift_*`
  unfolding lemmas, and `tetGlobal_of_lt_neg_one` / `tetGlobal_of_mem` /
  `tetGlobal_of_gt_one`
- Tower glue (`Tower.lean`): `Tower.tetShift_glue_C0`,
  `Tower.tetShiftDeriv_glue_C1`, `Tower.tetShiftDeriv2_glue_C2` (the generic
  tower pieces of heights `n` and `n + 1` agree in value, in first derivative
  and in second derivative at the junction), `BaseTwo.tower_glue_C0_two` …
  `tower_glue_C2_two`, and `BaseTwo.global_c2_junctions_two`, which states that
  the spliced base-`2` construction is C² across every one of its junctions
- Piece regularity (`Global.lean`):
  `GlobalRegularity.tetShift_hasDerivAt`, `tetShiftDeriv_hasDerivAt`,
  `tetShift_continuous`, `tetShiftDeriv_continuous`, `tetShiftDeriv2_continuous`
  (the tower pieces are smooth when the seed and its derivatives are), the
  local two-sided gluing lemma
  `GlobalRegularity.hasDerivAt_piecewise_of_glue_local`, and the base-`2`
  instances `BaseTwo.tetShift_hasDerivAt_two`, `tetShiftDeriv_hasDerivAt_two`,
  `f_continuous`, `f'_continuous`, `f''_continuous`
- Splicing (`Splice.lean`): the value, first-derivative and second-derivative
  descriptions of the global extension
  (`GlobalRegularity.tetGlobal_of_lt_neg_one` / `tetGlobal_of_mem_le` /
  `tetGlobal_of_gt_one` and the `tetGlobalDeriv_*` / `tetGlobalDeriv2_*`
  counterparts), the local agreement lemmas
  `tetGlobal_eq_eventually_lower` / `tetGlobal_eq_eventually_gen` /
  `tetGlobal_eq_eventually_cell` (and their `tetGlobalDeriv_*` counterparts),
  the floor-index helpers `natFloor_index_facts` and `natFloor_eq`, and
  `BaseTwo.tetGlobal_hasDerivAt_two` — the spliced base-`2` function is
  differentiable on `(-2, ∞)`
- One derivative further (`Second.lean`): the local agreement lemmas
  `GlobalRegularity.tetGlobalDeriv_eq_eventually_lower` /
  `tetGlobalDeriv_eq_eventually_gen` / `tetGlobalDeriv_eq_eventually_cell`,
  the translated tower piece's differentiability
  `GlobalRegularity.tetShiftDeriv_cell_hasDerivAt`, and
  `BaseTwo.tetGlobalDeriv_hasDerivAt_two` — the global first derivative is
  differentiable on `(-2, ∞)`, with derivative
  `GlobalRegularity.tetGlobalDeriv2`
- Source write-ups: `1.md` (original construction and benchmarks) and `2.md`
  (benchmark audit, slope-quadratic plan, global-extension plan)
- Numerical audit: `python3 scripts/check_benchmarks.py` (benchmarks) and
  `python3 scripts/check_tet6_pos.py` (positivity of the generator)
- Base-2 certificate: `python3 scripts/emit_positivity.py --write` regenerates
  `Positivity.lean`, and `python3 scripts/check_positivity.py` re-checks every
  bracket at 60 digits (both must be run from `Tools/TetrationC2/scripts`)
- `scratch/exp_api.lean`: compiled scratch file that pins down the exact
  Mathlib lemma names, argument orders and proof shapes used above

## How to use it
```lean
import Tools.TetrationC2.Proofs

#check Tools.TetrationC2.c2_seams
#check Tools.TetrationC2.tower_glue
#check Tools.TetrationC2.physSlope_is_physical
#check Tools.TetrationC2.quad_signs_of_base
#check Tools.TetrationC2.quadDisc_pos_of_base
#check Tools.TetrationC2.physSlope_is_physical_of_all
#check Tools.TetrationC2.GlobalRegularity.lower_seam_C2
```

```lean
import Tools.TetrationC2.Positivity

#check Tools.TetrationC2.tet6_pos_two
#check Tools.TetrationC2.tet6Deriv_pos_two
```

## Conjectures / evidence
- `scripts/check_benchmarks.py` reproduces the corrected Base 10 coefficients:
  `a4 ≈ 2.3981537`, `f(0.5) ≈ 2.060306`, `b^f(0.5) ≈ 114.896224`, seam
  residual `≈ 0.021853`. The prose of `2.md` quotes slightly different last
  digits; its own embedded script agrees with the values above.
- `quadA < 0`, `quadB > 0`, `quadC < 0` are proved for all `b > e^(1/e)`, and
  `quadDisc > 0` is proved for all `b > e^(1/e)` as well.
- **The generator is not positive on the whole fundamental interval for large
  bases.** With the physical slope, `scripts/check_tet6_pos.py` finds that
  `tet6` is increasing on `[-1, 1]` (hence nonnegative, with `tet6(-1) = 0`) for
  bases up to about `b = 100`, but for larger bases the generator dips below
  zero inside `(-1, 1)`: the critical base is near `b ≈ 105` (numerically
  `L ≈ 4.66`), and at `b = 150` the minimum of `tet6` on `[-1, 1]` is about
  `-0.02`. The lower logarithmic branch `log (f(y + 1)) / L` is therefore only
  real for bases below that threshold, unless the generator is modified. This
  is evidence only, not a Lean theorem.
- The comparison with Kneser tetration in `1.md` is evidence only; it is not
  formalized here.

## Open bits
- Prove `0 < tet6 b L a1 y` on `(-1, 1]` for the other bases where it holds
  (see above); the base `b = 2` case is done (`Positivity.lean`), so that the
  logarithmic branch is C² on `(-2, -1]` at base `2`. The numerical evidence
  suggests restricting to `b ≤ 100`; the estimates on `tet6'` are still to be
  formalized for the other bases.
- Prove the *continuity* of the global second derivative
  `GlobalRegularity.tetGlobalDeriv2` on `(-2, ∞)`. The differentiability of
  the global first derivative is proved (`BaseTwo.tetGlobalDeriv_hasDerivAt_two`),
  but continuity of `tetGlobalDeriv2` is not, so
  `ContDiffOn ℝ 2 (tetGlobal (tet6 b L a1) L) (Set.Ioi (-2))` is still open.
  The pieces are available: `GlobalRegularity.tetShiftDeriv2_continuous` for
  the tower parts, `f''_continuous` for the generator, and a local two-sided
  *continuity* gluing lemma would still have to be written down (the existing
  `hasDerivAt_piecewise_of_glue_local` glues differentiability, not
  continuity).
- Formalize the numerical benchmarks and their error bounds.
