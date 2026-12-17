# Notes for UMTF

## Next steps
- Add an explicit Mathlib matrix representation and prove its multiplication
  agrees with `chiralCompose`.
- Review the remaining results in `1.md` independently before formalizing them.

## Log
- 2026-12-17: Added the chiral-pair algebra, determinant-form identity,
  composition/group laws, normalized generator, and natural-iterate unit proof.
- 2026-12-17: GitHub Actions `Lean check` passed on commit `cc9b460`
  (run `49995334218`). Lean is not installed locally.
- Added GitHub error annotations to the build step so compiler diagnostics are
  available through the Checks API when raw Actions logs cannot be fetched.

## Dead ends
- The first CI builds identified the noncomputable real inverse and a missing
  extensionality lemma; both were corrected before the successful run.
