# UMTF

**What it is:** An initial Lean formalization of the discrete chiral-pair algebra in `1.md`.
**State:** in progress

## What the main theorem says
Composing two chiral coordinate pairs multiplies their chiral quadratic-form values; in particular, composing two determinant-one pairs preserves determinant one.

## The math
For parameters `m` and `k`, represent a chiral pair by coordinates `(c, s)` and use

```text
Q(c, s) = c² + m*c*s + k*s².
```

The associated 2-by-2 template in the proposal is
`[[c, -k*s], [s, c + m*s]]`; its determinant is exactly `Q(c, s)`. The UMTF
composition law is encoded as

```text
(c₁, s₁) · (c₂, s₂)
  = (c₁*c₂ - k*s₁*s₂,
     s₁*c₂ + c₁*s₂ + m*s₁*s₂).
```

Lean proves that this composition is associative, has `(1, 0)` as identity,
and multiplies `Q`. The inverse formula is proved for pairs with `Q = 1`.
For a normalizer `d` satisfying `d² = 1 + m + k` and `d ≠ 0`, the
normalized generator pair `(1/d, 1/d)` has `Q = 1`, and all of its
natural-number iterates retain that identity.

## Lean
- `Defs.lean`: the coordinate pair, quadratic form, composition, inverse,
  normalized generator, and natural iterates
- `Proofs.lean`: determinant identity, addition laws, composition laws,
  inverse laws, and unit preservation
- Main results: `chiralForm_compose`, `generatorPair_isUnit`,
  `generatorIterates_areUnits`

Import `Tools.UMTF.Proofs` to use the results.

## Conjectures / evidence
The longer construction in `1.md` is a proposal. Its continuous spectral
formulas, Heisenberg holonomy, discrete-arc identities, Randers bounds, tropical
gauges, and worked numerical cases are not established by this Lean
formalization and should be treated as unchecked until separately derived and
proved.

## Validation
The branch's GitHub Actions `Lean check` passed on commit `cc9b460` (run
`49995334218`). Lean and Lake are not installed locally, so this check was run
on GitHub Actions.

## Open bits
- Connect `ChiralPair` directly to Mathlib's `2 × 2` matrices and formalize the
  template multiplication theorem.
- Formalize the semidirect/Heisenberg group law and its associativity.
- Check the spectral and discrete-arc formulas from `1.md` before formalizing
them; the present development intentionally makes no claims about those parts.
