# Notes for UMTF

## Next steps

1. Review the spectral formulas and identify which are meaningful for integer,
   rational, or arbitrary real exponents before choosing formal statements.
2. Extend holonomy coverage from pure-translation commutators to mixed
   step-then-turn closure gaps and triangle holonomy; check each identity in
   `1.md` independently and preserve determinant-one hypotheses.
3. Formalize the Randers wind-limit and only then attempt general cost or
   tropical-gauge inequalities. The current gauge results are example-specific.
4. Keep `README.md` and the UMTF row in `STATUS.md` synchronized with CI.

## Log

- 2026-12-17: Added the discrete chiral-pair algebra, determinant-form identity,
  composition/group laws, normalized generator, and natural-iterate unit proof.
  GitHub Actions passed at `cc9b460` (run `49995334218`).
- 2026-12-17: Added the chiral-Heisenberg state product, identity, conditional
  inverse, and conditional associativity results. GitHub Actions passed at
  `3d1d654` (run `50015426528`).
- 2026-12-17: Added a Pell-based classification of all integer solutions to
  `x² + 2xy - 2y² = 1`, forward/backward iterate values, and an exact fractional
  real unit. Added the `(m, k, gamma) = (-1, 1, 2)` elliptic return-arc example,
  its state closure, exact Randers costs, and endpoint tropical-gauge results.
  GitHub Actions passed at `d689804` (run `50019275566`).
- 2026-12-17: Added the concrete `2 × 2` chiral matrix, proved that matrix
  multiplication realizes `chiralCompose`, and identified its determinant with
  `chiralForm`. GitHub Actions passed at `0554bf4` (run `50020903047`).
- 2026-12-17: Proved that the commutator of any two pure translations returns
  zero position and leaves central area `gamma * omega(left, right)`. GitHub
  Actions passed at `94ee644` (run `50021950094`).

## Current scope and limits

The current proofs establish selected finite algebraic statements and the exact
examples summarized in `README.md`. They do not establish the proposal's
continuous matrix powers, general spectral formulas, general holonomy or
triangle laws, arbitrary discrete-arc formulas, the quarter-disk balance,
Randers wind bounds, or general tropical-gauge inequalities. Do not state those
claims as theorems unless they are separately checked and CI-validated.

## Dead ends and validation notes

- Lean and Lake are unavailable locally; GitHub Actions is the validation path.
- Raw Actions log downloads have returned EOF. The Checks API annotations have
  been reliable for diagnosing failures.
- The example passes first required marking definitions with real rational
  coefficients as `noncomputable`. Subsequent proof failures came from
  rewriting through opaque example definitions and an oversimplified Randers
  total-cost proof; those were resolved before the passing CI run.
