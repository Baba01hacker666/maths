# SumOfOdds

**What it is:** A proof that the sum of the first n odd numbers is n².
**State:** working

## What the main theorem says
For every natural n, 1 + 3 + ... + (2n-1) = n^2.

## The math
The first n odd numbers are 1, 3, 5, ..., 2n-1. Their sum is n².

Informally, by induction: the sum of the first 0 odd numbers is 0 = 0². If the
sum of the first k odd numbers is k², then adding the next odd number 2k+1
gives k² + 2k + 1 = (k+1)².

## Lean
- `Defs.lean`: the statement `SumOfOddsStatement`
- `Proofs.lean`: the proof
- Main results: `sum_of_odds`

## How to use it
Import `Tools.SumOfOdds.Proofs` and use `sum_of_odds`.

## Conjectures / evidence
(none)

## Open bits
(none)
