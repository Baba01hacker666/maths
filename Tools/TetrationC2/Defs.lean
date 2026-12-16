import Mathlib

/-!
# TetrationC2 definitions

A degree-6 polynomial generator `tet6` on `[-1, 1]`, intended as the fundamental
piece of a C² curvature-matched continuous-tetration extension.  The coefficients
`a₂, …, a₆` are written in terms of the base `b`, `L = log b`, and the free
initial slope `a₁`; `C2SlopeCond` is the quadratic compatibility condition that
makes the two C² seams consistent.

The recursive tower shifts `tetShift`, `tetShiftDeriv`, and `tetShiftDeriv2`
extend the generator upward by `exp (L * ·)`.
-/

namespace Tools.TetrationC2

/-- Coefficient `a₂` as a function of base `b`, `L = log b`, and slope `a₁`. -/
noncomputable def a2 (b L a1 : ℝ) : ℝ :=
  ((1 + b * L ^ 3) * a1 ^ 2 - (7 + 16 * L + 7 * b * L ^ 2) * a1 + 15 * b * L) /
    (2 * (1 - b * L ^ 2))

/-- Coefficient `a₅` as a function of base `b`, `L = log b`, and slope `a₁`. -/
noncomputable def a5 (b L a1 : ℝ) : ℝ :=
  ((1 + b * L ^ 2) / (4 * L) + 1) * a1 - 3 * b / 4

/-- Coefficient `a₃` as a function of base `b`, `L = log b`, and slope `a₁`. -/
noncomputable def a3 (b L a1 : ℝ) : ℝ :=
  b / 2 - a1 - a5 b L a1

/-- Coefficient `a₆` as a function of base `b`, `L = log b`, and slope `a₁`. -/
noncomputable def a6 (b L a1 : ℝ) : ℝ :=
  (b * L ^ 2 - 1) / (4 * L) * a1 + a2 b L a1 - (b - 2)

/-- Coefficient `a₄` as a function of base `b`, `L = log b`, and slope `a₁`. -/
noncomputable def a4 (b L a1 : ℝ) : ℝ :=
  (b - 2) / 2 - a2 b L a1 - a6 b L a1

/-- Quadratic compatibility condition determining the initial slope `a₁`. -/
def C2SlopeCond (b L a1 : ℝ) : Prop :=
  (1 - 4 * L) * ((1 + b * L ^ 3) * a1 ^ 2 - (7 + 16 * L + 7 * b * L ^ 2) * a1 + 15 * b * L) -
    (1 - b * L ^ 2) * (a1 ^ 2 + (b * L ^ 2 - 8 * L - 8) * a1 + 3 * L * (16 - 3 * b) / 2) = 0

/-- The degree-6 generator `f_b(y)` on `[-1, 1]`. -/
noncomputable def tet6 (b L a1 y : ℝ) : ℝ :=
  1 + a1 * y + a2 b L a1 * y ^ 2 + a3 b L a1 * y ^ 3 +
    a4 b L a1 * y ^ 4 + a5 b L a1 * y ^ 5 + a6 b L a1 * y ^ 6

/-- First derivative `f_b'(y)`. -/
noncomputable def tet6Deriv (b L a1 y : ℝ) : ℝ :=
  a1 + 2 * a2 b L a1 * y + 3 * a3 b L a1 * y ^ 2 +
    4 * a4 b L a1 * y ^ 3 + 5 * a5 b L a1 * y ^ 4 + 6 * a6 b L a1 * y ^ 5

/-- Second derivative `f_b''(y)`. -/
noncomputable def tet6Deriv2 (b L a1 y : ℝ) : ℝ :=
  2 * a2 b L a1 + 6 * a3 b L a1 * y + 12 * a4 b L a1 * y ^ 2 +
    20 * a5 b L a1 * y ^ 3 + 30 * a6 b L a1 * y ^ 4

/-- All three C⁰ anchors of `tet6` hold. -/
def AnchorsStatement : Prop :=
  ∀ b L a1 : ℝ,
    tet6 b L a1 (-1) = 0 ∧ tet6 b L a1 0 = 1 ∧ tet6 b L a1 1 = b

/-- Both C¹ seams of `tet6` hold when `L ≠ 0`. -/
def C1SeamsStatement : Prop :=
  ∀ b L a1 : ℝ, L ≠ 0 →
    tet6Deriv b L a1 0 = L * tet6Deriv b L a1 (-1) ∧
    tet6Deriv b L a1 1 = (b * L) * tet6Deriv b L a1 0

/-- Both C² seams of `tet6` hold under the stated nondegeneracy and
compatibility hypotheses. -/
def C2SeamsStatement : Prop :=
  ∀ b L a1 : ℝ, L ≠ 0 → 1 - b * L ^ 2 ≠ 0 → C2SlopeCond b L a1 →
    tet6Deriv2 b L a1 0 = (tet6Deriv b L a1 0) ^ 2 + L * tet6Deriv2 b L a1 (-1) ∧
    tet6Deriv2 b L a1 1 =
      b * L ^ 2 * (tet6Deriv b L a1 0) ^ 2 + b * L * tet6Deriv2 b L a1 0

/-- `tet6` and `tet6Deriv` have the expected first and second derivatives. -/
def DerivativeStatement : Prop :=
  ∀ b L a1 : ℝ,
    (∀ y : ℝ, HasDerivAt (tet6 b L a1) (tet6Deriv b L a1 y) y) ∧
    (∀ y : ℝ, HasDerivAt (tet6Deriv b L a1) (tet6Deriv2 b L a1 y) y)

namespace InfiniteTowerGluing

/-- Recursive upward tower shift: `tetShift b L a1 n y` represents `^(y + n)b`
for `y ∈ [0, 1]`. -/
noncomputable def tetShift (b L a1 : ℝ) : ℕ → ℝ → ℝ
  | 0, y => tet6 b L a1 y
  | n + 1, y => Real.exp (L * tetShift b L a1 n y)

/-- Recursive first derivative of the `n`-th tower shift. -/
noncomputable def tetShiftDeriv (b L a1 : ℝ) : ℕ → ℝ → ℝ
  | 0, y => tet6Deriv b L a1 y
  | n + 1, y => Real.exp (L * tetShift b L a1 n y) * (L * tetShiftDeriv b L a1 n y)

/-- Recursive second derivative of the `n`-th tower shift. -/
noncomputable def tetShiftDeriv2 (b L a1 : ℝ) : ℕ → ℝ → ℝ
  | 0, y => tet6Deriv2 b L a1 y
  | n + 1, y =>
      Real.exp (L * tetShift b L a1 n y) *
        (L ^ 2 * (tetShiftDeriv b L a1 n y) ^ 2 + L * tetShiftDeriv2 b L a1 n y)

end InfiniteTowerGluing

open InfiniteTowerGluing

/-- Values, first derivatives, and second derivatives of the recursive tower
shifts agree across every integer boundary, under the corresponding hypotheses. -/
def TowerGlueStatement : Prop :=
  (∀ b L a1 : ℝ, 0 < b → L = Real.log b →
    ∀ n : ℕ, tetShift b L a1 (n + 1) 0 = tetShift b L a1 n 1) ∧
  (∀ b L a1 : ℝ, 0 < b → L = Real.log b → L ≠ 0 →
    ∀ n : ℕ, tetShiftDeriv b L a1 (n + 1) 0 = tetShiftDeriv b L a1 n 1) ∧
  (∀ b L a1 : ℝ, 0 < b → L = Real.log b → L ≠ 0 →
    1 - b * L ^ 2 ≠ 0 → C2SlopeCond b L a1 →
    ∀ n : ℕ, tetShiftDeriv2 b L a1 (n + 1) 0 = tetShiftDeriv2 b L a1 n 1)

end Tools.TetrationC2
