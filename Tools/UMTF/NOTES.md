# Notes for UMTF

## Next steps
- Formalize the generator matrix and basic Cayley–Hamilton recurrences.
- Work through `1.md` claim by claim; do not present its unproved global claims as verified.

## Log
- 2026-12-16: Added a small Lean module proving expansion and homogeneity of the proposed chiral quadratic form.

## Limitations
- Lean/Lake are not installed in this environment, so `scripts/check.sh` could not be run. The module uses only Mathlib, real arithmetic, and `ring`/`simp`-style proofs.
- Positivity is intentionally not assumed: the form is not positive definite for all m and k.
