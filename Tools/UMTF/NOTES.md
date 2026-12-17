# Notes for UMTF

## Next steps

1. Verify and formalize the general spectral formulas and a concrete `2 × 2`
   matrix representation of `chiralCompose`.
2. Check the general holonomy and curved-arc identities in `1.md` independently
   before proving them; preserve hypotheses such as determinant-one turns and
   nondegenerate centered cosine.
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
