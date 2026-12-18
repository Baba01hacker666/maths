# Notes for UMTF

## Next steps

1. Review the spectral formulas and identify which are meaningful for integer,
   rational, or arbitrary real exponents before choosing formal statements.
2. Add the nonzero-length ratio/holonomy corollary to the division-free signed
   sine law; then compare its hypotheses precisely with the formula in `1.md`.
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
- 2026-12-17: Formalized both position-coordinate gaps and the area-coordinate
  gap for swapping two step-then-turn states. GitHub Actions passed at
  `f02d759` (run `50024345606`).
- 2026-12-17: Proved that a closed three-step pure-translation loop has zero
  position and central area `gamma/2 * omega(first, second)`. GitHub Actions
  passed at `aa6a530` (run `50025524870`).
- 2026-12-17: Proved the chiral law of cosines for scaled unit pair-coordinate
  directions using the centered cosine of their relative composition. GitHub
  Actions passed at `1b6d17e` (run `50026143830`).
- 2026-12-17: Proved the cross-multiplied signed sine law for a closed triangle
  of scaled chiral-unit directions, using oriented-area relations and relative
  sine coordinates. GitHub Actions passed at `f398cbf` (run `50026912853`).

## Current scope and limits

The current proofs establish selected finite algebraic statements and the exact
examples summarized in `README.md`, plus pure-translation commutator, closed
three-step translation holonomy, step-then-turn swap gaps, the law of cosines
for unit pair-coordinate directions, and a division-free cross-multiplied
signed sine law. They do not establish the proposal's continuous matrix powers,
general spectral formulas, the explicit nonzero-length holonomy quotient or all
angle-parameterized triangle claims, arbitrary discrete-arc formulas, the
quarter-disk balance, Randers wind bounds, or general tropical-gauge
inequalities. Do not state those claims as theorems unless they are separately
checked and CI-validated.

## Dead ends and validation notes

- Lean and Lake are unavailable locally; GitHub Actions is the validation path.
- Raw Actions log downloads have returned EOF. The Checks API annotations have
  been reliable for diagnosing failures.
- The example passes first required marking definitions with real rational
  coefficients as `noncomputable`. Subsequent proof failures came from
  rewriting through opaque example definitions and an oversimplified Randers
  total-cost proof; those were resolved before the passing CI run.
