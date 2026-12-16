# Notes for TetrationC2 (agent scratchpad)

## Next steps
- Prove the discriminant is nonnegative for `b > e^{1/e}` and that a real `a₁`
  exists; then identify the positive physical branch.
- Define the global extension for all real heights `y > -2` and prove C⁰/C¹/C²
  regularity, not just boundary matching of the recursive pieces.
- Check the numerical benchmarks in `1.md` with a small script.

## Log
- 2026-12-16: imported the write-up from `1.md`; split it into `Defs.lean` and
  `Proofs.lean`; fixed the Lean so it builds; added grouped statement theorems
  and updated `README.md`/`STATUS.md`. No `sorry` or custom axioms.

## Dead ends
- The Lean code in `1.md` did not compile as written. The recursive `tetShift`
  calls omitted the `a1` argument; the `c2_lower` and `c2_upper` proofs used
  `linear_combination` coefficients that did not match the denominator-cleared
  goals; and the tower induction steps used `unfold`/`rw` on recursive functions
  whose unfolded forms no longer matched. Replaced these with helper lemmas and
  explicit induction rewrites.
- The write-up's numerical comparison with Kneser tetration is not a proof and
  was left as evidence only.
