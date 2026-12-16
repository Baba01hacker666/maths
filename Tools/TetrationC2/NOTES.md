# Notes for TetrationC2 (agent scratchpad)

## Next steps
- Prove the sign lemmas `quadA b L < 0`, `quadB b L > 0`, `quadC b L < 0` and
  `0 < quadDisc b L` for all `b > e^{1/e}` (with `L = log b`). The algebraic
  reduction is `disc_nonneg_of_witness`: it is enough to find a witness `x₀`
  with `quadPoly b L x₀ ≥ 0` and `A < 0`.
- Prove `0 < tet6 b L a1 y` on `(-1, 1]`, which is needed to differentiate the
  logarithmic branch across the seam.
- Instantiate `GlobalRegularity.hasDerivAt_piecewise_of_glue` together with the
  seam and tower-gluing lemmas to prove
  `ContDiffOn ℝ 2 (tetGlobal (tet6 b L a1) L) (Set.Ioi (-2))`.

## Log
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
- The claimed proof in `2.md` that `A < 0`, `C < 0`, and `Δ > 0` for all
  `b > e^{1/e}` is a sketch with interval and size estimates; it is not
  formalized. Do not state those signs as theorems until the estimates are
  checked.
- The source `hasDerivAt_piecewise_of_glue` carried unused `d1` and `hval`
  arguments; the formal version drops them.
