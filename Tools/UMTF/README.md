# UMTF: verified quadratic-form core

**What it is:** A first Lean-verified algebraic component for the Unconventional Matrix Trigonometry Framework notes in `1.md`.
**State:** in progress

## What the main theorem says
For all real parameters and vectors, the quadratic form of a vector sum equals the sum of the two quadratic forms plus twice their polarized pairing.

## The math
The notes define the planar form

`Qₘ,ₖ(x,y) = x² + mxy + ky²`.

Its associated symmetric polarization is

`Bₘ,ₖ((x,y),(u,v)) = xu + (m/2)(xv + yu) + kyv`.

Thus `Q(z+w) = Q(z) + Q(w) + 2 B(z,w)`. This gives a verified building block for computing the squared chiral length of a resultant vector, without claiming that `Q` is positive for arbitrary parameters.

## Lean
- `Defs.lean`: definitions and direct algebraic identities
- `Proofs.lean`: theorem-facing aliases and axiom reports
- Main results: `quadrance_add`, `quadrance_homogeneous`, `quadrance_zero`

## How to use it
Import `Tools.UMTF.Proofs`, then use `quadrance m k x y` to evaluate the form. For two vectors, `quadrance_add` expands the quadrance of their sum; `quadrance_homogeneous` handles scalar multiples.

## Conjectures / evidence
The supplied `1.md` contains a broad proposed framework and numerical examples. Those claims have not been verified by this module and should be treated as conjectural until separately formalized and checked.

## Open bits
- Formalize the 2×2 generator, determinant/trace identities, and integer matrix-power recurrences.
- Add a checked solver for admissible parameters (including positivity conditions) before interpreting quadrance as squared length.
- Formalize the Heisenberg composition and signed-area accumulation.
- Validate the claims and numerical examples in `1.md`; this initial module proves only elementary quadratic-form identities.
