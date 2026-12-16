# Notes for TetrationC2 (agent scratchpad)

## Next steps
- Prove `0 < quadDisc b L` on the remaining compact range
  `1/e < L < 4` (large `L ≥ 4` is done). The cleanest route is still a witness
  `x₀` with `quadPoly b L x₀ > 0`; `quadDisc_pos_of_witness` then gives `Δ > 0`.
  Numerically `x₀ = 2` works on the whole range with minimum about `16.5` at
  `L = 1/e`, but the interval bounds need formalizing. This is the last gap in
  `physSlope_is_physical` for all `b > e^{1/e}`.
- Prove `0 < tet6 b L a1 y` on `(-1, 1]`, which is needed to differentiate the
  logarithmic branch across the seam.
- Instantiate `GlobalRegularity.hasDerivAt_piecewise_of_glue` together with the
  seam and tower-gluing lemmas to prove
  `ContDiffOn ℝ 2 (tetGlobal (tet6 b L a1) L) (Set.Ioi (-2))`.

## Log
- 2026-12-16: proved the large-`L` discriminant bound. Added
  `exp_two_gt_seven`, `exp_four_gt_fortyNine`, `quadB_gt_leading`,
  `quadA_bound_large`, `quadC_bound_large`, `quadDisc_pos_of_large`, and the
  corollary `physSlope_is_physical_of_large` (base `b > e^{1/e}` with
  `log b ≥ 4`). The estimate is `B > b²L⁴`, `|A| < 4bL⁴`,
  `|C| < (9/2)b²L³`, and `bL > 72`, hence
  `B² > b⁴L⁸ > 72b³L⁷ > 4|A||C|`. No `sorry`.
- 2026-12-16: proved the coefficient signs `quadA_neg`, `quadB_pos`,
  `quadC_neg` and their grouped form `quad_signs_of_base`, under
  `b > exp(1/exp 1)` (i.e. `L > 1/e`). Added `log_gt_inv_exp_of_base`,
  `quadA_expand`/`quadB_expand`/`quadC_expand`, `L_mul_poly_le_half`,
  `exp_eq_of_log`, the strict witness lemma `quadDisc_pos_of_witness`, and
  `physSlope_is_physical_of_base`. Updated `README.md`. No `sorry`, axiom
  printouts show only the standard `propext`/`Classical.choice`/`Quot.sound`.
  A full Δ>0 proof was attempted with witnesses `x₀ = 2` and `9/(2L)` but
  reverted: the large-`L` bounds were not tractable within this session.
- 2026-12-16: added repo CI (`.github/workflows/lean.yml`) that runs
  `scripts/check.sh` (build + sorry/axiom scan) on pushes, PRs, and manual
  dispatch, with Lake package/build caching. Verified `scripts/check.sh` passes
  locally with no `sorry` or forbidden axioms. Noted CI in the root `README.md`.
- 2026-12-16: imported the write-up from `1.md`; split it into `Defs.lean` and
  `Proofs.lean`; fixed the Lean so it builds; added grouped statement theorems
  and updated `README.md`/`STATUS.md`. No `sorry` or custom axioms.
- 2026-12-16: imported `2.md`. Added the collected slope quadratic
  (`quadA`, `quadB`, `quadC`, `quadPoly`, `quadDisc`), the physical-branch
  predicate and explicit root `physSlope`, the discriminant identity
  `disc_eq_witness`, the witness reduction `disc_nonneg_of_witness`, and the
  conditional branch theorems `physSlope_is_physical` and
  `eq_physSlope_of_isPhysicalBranch`. Added global-extension scaffolding:
  `lowerLogExt`, `tetShift`/`tetShiftDeriv`/`tetShiftDeriv2` for a generic base
  function, `tetGlobal`, the two-sided gluing lemma, the three lower seam
  identities, the first/second derivative lemmas for the logarithmic branch,
  and `@[simp]` unfolding lemmas. Added
  `scripts/check_benchmarks.py` and updated the README. Still no `sorry`.

## Dead ends
- The Lean code in `1.md` did not compile as written. The recursive `tetShift`
  calls omitted the `a1` argument; the `c2_lower` and `c2_upper` proofs used
  `linear_combination` coefficients that did not match the denominator-cleared
  goals; and the tower induction steps used `unfold`/`rw` on recursive functions
  whose unfolded forms no longer matched. Replaced these with helper lemmas and
  explicit induction rewrites.
- The write-up's numerical comparison with Kneser tetration is not a proof and
  was left as evidence only.
- `2.md` states `physSlope_is_physical` with `0 ≤ quadDisc`. That version is
  false: at `Δ = 0` the root equals the vertex `-B/(2A)`, so the required
  condition `0 < 2 A a₁ + B` fails. A numerical search found such a parameter
  point at `L = -1`, `b ≈ 1.0527` with `A < 0`, `B > 0`, `C < 0`, `Δ ≈ 0`.
  The formal version therefore assumes `0 < quadDisc`.
- The prose benchmark values in `2.md` do not exactly match its own embedded
  script: the prose quotes `a4 = 2.3981726`, `f(0.5) = 2.060308`, and
  `1.5`-height `114.8968`, while the script gives `a4 = 2.3981537`,
  `f(0.5) = 2.060306`, and `b^f(0.5) = 114.896224`. The audit script uses the
  reproducible values.
- The claimed proof in `2.md` that `Δ > 0` for all `b > e^{1/e}` is still only
  a sketch with interval and size estimates; the sign lemmas for `A`, `B`, `C`
  and the large-`L` size estimate (`L ≥ 4`) are now formalized, but the compact
  range `1/e < L < 4` is not. A uniform crude estimate was checked numerically
  and fails around `L ≈ 2.05` (the bound is only about `0.88` of what is
  needed), so the compact range needs either the `Q(2)` witness or sharper
  term-by-term bounds.
- The source `hasDerivAt_piecewise_of_glue` carried unused `d1` and `hval`
  arguments; the formal version drops them.
