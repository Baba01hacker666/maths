# UMTF

**What it is:** A Lean formalization of the discrete chiral-pair algebra and selected chiral-Heisenberg examples proposed in `1.md`.
**State:** in progress; the formalized claims build in GitHub CI.

## What the main theorem says

The main theorem `chiralForm_compose` states that for every `m`, `k`, and
chiral pairs `left` and `right`, the quadratic form of their composition is
the product of their quadratic forms. In particular, composition preserves
value `1` when both inputs are determinant-one pairs. The same coordinate law
is also proved associative and has `(1, 0)` as identity. For two unit
chiral directions, a polarized-form identity gives the law of cosines with the
centered cosine of their relative chiral turn. For a closed triangle of scaled
unit directions, Lean proves both the cross-multiplied signed sine law and its
ratio form under nonzero side-length hypotheses. With nonzero coupling, the
ratio is also identified with the explicit area coordinate of the corresponding
three-translation path. These are pair-coordinate results: the formalization
does not yet connect the directions to `M(θ)e₁` or establish the other
angle-parameterized triangle claims in `1.md`.

For parameters `m` and `k`, a chiral pair `(c, s)` has quadratic form

```text
Q(c, s) = c² + m*c*s + k*s².
```

The UMTF composition is

```text
(c₁, s₁) · (c₂, s₂)
  = (c₁*c₂ - k*s₁*s₂,
     s₁*c₂ + c₁*s₂ + m*s₁*s₂).
```

Lean proves that this law is associative, has `(1, 0)` as identity, and
multiplies `Q`. The inverse formula and determinant-one preservation apply to
pairs with `Q = 1`. For a normalizer `d` with `d² = 1 + m + k` and `d ≠ 0`,
the normalized generator `(1/d, 1/d)` is a unit, and all its natural iterates
remain units.

The chiral-Heisenberg coordinate state records a turn, a plane displacement,
and a signed central-area coordinate. Its product has an unconditional
identity law, conditional left and right inverse laws, and conditional
associativity when the first state's turn has `Q = 1`. For pure translations,
the commutator returns to zero displacement and leaves central coordinate
`gamma * omega(left, right)`. A closed three-step translation loop has zero
position and central coordinate `gamma/2 * omega(first, second)`, i.e. gamma
times its signed coordinate area. For the step-then-turn states
`(turnᵢ, (lengthᵢ, 0), 0)`, the difference between the two multiplication
orders is also proved coordinatewise for both position and central area.

## Formalized worked examples

### Pell equation

The substitution `u = x + y`, `v = y` turns
`x² + 2xy - 2y² = 1` into `u² - 3v² = 1`. The formalization uses Mathlib's
Pell-solution group with fundamental solution `(u, v) = (2, 1)`, and proves
that every integer solution is either a transported integer power of that
generator or its common negation. The forward chiral sequence begins

```text
(1, 0), (1, 1), (3, 4), (11, 15), (41, 56), ...
```

and inverse-generator iterates begin `(3, -1), (11, -4), (41, -15), ...`.
The real pair `(sqrt(6)/3, sqrt(6)/6)` is also proved to have `Q = 1` for
`(m, k) = (2, -2)`.

### Elliptic return-arc example

For `(m, k, gamma) = (-1, 1, 2)`, the turn `(-5/7, -8/7)` is a chiral unit
and sends the first arc vector `(-3, -9/2)` to `(-3, 3/2)`. Combining the
outbound translations `(6, 0)` and `(0, 3)` with the two return-arc steps
closes the position and signed-area coordinates, while leaving a nonidentity
residual turn. Appending the inverse residual turn closes the full
chiral-Heisenberg state. The straight return chord closes position but leaves
area `18`.

For drift `(3/10, 0)`, the straight-chord Randers cost is
`sqrt(27) - 9/5`; each arc leg costs `sqrt(63/4) - 9/10`, so the two-leg cost
is `3*sqrt(7) - 9/5`. The defined `p = infinity` tropical gauge is proved to
be `sqrt(18*mu)` at the shortcut endpoint and zero at the position-and-area
closed arc endpoint. For positive `mu`, this makes the arc endpoint's tropical
gauge smaller, even though its two-leg Randers cost exceeds the chord's. These
are endpoint comparisons for this example, not general Randers or gauge
inequalities.

## Lean files and key results

- `Defs.lean`: chiral pairs, their quadratic and polarized forms, scaling and
  product, the explicit `2 × 2` chiral matrix, chiral-Heisenberg states,
  `chiralTranslationTrianglePath`, Randers cost and tropical gauge definitions,
  and example data.
- `Proofs.lean`: algebraic laws, conditional chiral-Heisenberg laws, and the
  example proofs.
- Core results: `chiralForm_compose`, `chiralMatrix_compose`,
  `chiralMatrix_det_eq_form`, `chiralLawOfCosines`, `generatorPair_isUnit`,
  `generatorIterates_areUnits`,
  `chiralTranslation_commutator`, `chiralTranslation_triangle_holonomy`,
  `chiralTriangle_translation_area_formula`,
  `chiralTriangle_sine_law_cross_multiplied`,
  `chiralTriangle_sine_law_ratios`,
  `chiralTriangle_sine_law_holonomy_quotient`, `chiralStepTurn_swap_gaps`,
  `chiralHeisenbergMul_inverse_left`,
  `chiralHeisenbergMul_inverse_right`, and `chiralHeisenbergMul_assoc`.
- Pell results: `Examples.tilted_integer_solution_iff_pell_orbit`,
  `Examples.pellForward_isUnit`, and `Examples.fractionalPellPair_isUnit`.
- Return-arc results: `Examples.ellipticArcReturnState_exact`,
  `Examples.ellipticArcClosedState_exact`,
  `Examples.ellipticArc_total_randers_cost`,
  `Examples.ellipticShortcut_randers_cost_lt_arc`,
  `Examples.ellipticShortcut_tropical_gauge`,
  `Examples.ellipticArcReturn_tropical_gauge`, and
  `Examples.ellipticArcReturn_tropical_gauge_lt_shortcut`.

Import `Tools.UMTF.Proofs` to use the theorems.

## Conjectures / unchecked proposal claims

The formalization does **not** establish the proposal's general continuous
spectral formulas or continuous matrix powers; the angle-parameterized triangle
theorem (including the bridge from `M(θ)e₁` to the pair-coordinate hypotheses,
and the half-period/interior-angle identities) or other angle-labeled
triangle-holonomy claims; arbitrary closed forms for discrete arcs or the
quarter-disk balance; Randers wind-limit positivity/bounds; or the general
Carnot homogeneity and triangle inequality for the tropical gauges. It does
prove the sine-law area quotient for a closed triangle of scaled chiral-unit
pair coordinates and its explicit pure-translation path area. This algebraic
result does not by itself formalize the proposal's angle-parameterized theorem
or other angle-dependent claims. The specific examples listed above are proved,
but should not be generalized beyond their stated hypotheses.

## Validation

GitHub Actions `Lean check` passed on commit `b5466cb` (run `50332987187`).
Lean and Lake are not available locally in this checkout; use push-triggered
GitHub CI for Lean validation.

## Next steps

- Review and formalize meaningful integer and continuous spectral formulas.
- Connect the pair-coordinate theorem to the proposal's `M(θ)e₁`
  parameterization, and formalize only the angle claims justified by that bridge.
- Then address the curved-arc, Randers-bound, and tropical-gauge claims one at a
  time, checking each statement against `1.md` before documenting it as proved.
