import Mathlib

/-!
# TetrationC2 definitions

A degree-6 polynomial generator `tet6` on `[-1, 1]`, intended as the fundamental
piece of a C² curvature-matched continuous-tetration extension.  The coefficients
`a₂, …, a₆` are written in terms of the base `b`, `L = log b`, and the free
initial slope `a₁`; `C2SlopeCond` is the quadratic compatibility condition that
makes the two C² seams consistent.

The recursive tower shifts `tetShift`, `tetShiftDeriv`, and `tetShiftDeriv2`
extend the generator upward by `exp (L * ·)`.  The slope quadratic
`quadPoly`/`quadDisc` collects the compatibility condition, and the
`GlobalRegularity` namespace adds the lower logarithmic branch and the
piecewise global extension `tetGlobal`.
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

/-! ### The slope quadratic and its physical branch -/

/-- Coefficient `A` of the compatibility quadratic `A a₁² + B a₁ + C = 0`
obtained by collecting the terms of `C2SlopeCond`. -/
noncomputable def quadA (b L : ℝ) : ℝ :=
  (1 - 4 * L) * (1 + b * L ^ 3) - (1 - b * L ^ 2)

/-- Coefficient `B` of the compatibility quadratic. -/
noncomputable def quadB (b L : ℝ) : ℝ :=
  -(1 - 4 * L) * (7 + 16 * L + 7 * b * L ^ 2) -
    (1 - b * L ^ 2) * (b * L ^ 2 - 8 * L - 8)

/-- Coefficient `C` of the compatibility quadratic. -/
noncomputable def quadC (b L : ℝ) : ℝ :=
  (1 - 4 * L) * (15 * b * L) - (1 - b * L ^ 2) * (3 * L * (16 - 3 * b) / 2)

/-- The compatibility condition written as a quadratic polynomial in `a₁`. -/
noncomputable def quadPoly (b L a1 : ℝ) : ℝ :=
  quadA b L * a1 ^ 2 + quadB b L * a1 + quadC b L

/-- Discriminant `Δ = B² - 4 A C` of the compatibility quadratic. -/
noncomputable def quadDisc (b L : ℝ) : ℝ :=
  (quadB b L) ^ 2 - 4 * quadA b L * quadC b L

/-- The explicit smaller root `(-B + √Δ) / (2A)`.  When `A < 0` this is the
smaller of the two roots, and for the tetration bases it is the physical slope. -/
noncomputable def physSlope (b L : ℝ) : ℝ :=
  (-quadB b L + Real.sqrt (quadDisc b L)) / (2 * quadA b L)

/-- Algebraic characterization of the physical branch: a root of the quadratic
that is positive and lies left of the vertex (`2 A a₁ + B > 0`), i.e. the
smaller of the two roots when `A < 0`. -/
def IsPhysicalBranch (b L a1 : ℝ) : Prop :=
  quadPoly b L a1 = 0 ∧ 0 < a1 ∧ 0 < 2 * quadA b L * a1 + quadB b L

/-- The cubic `P(L) = 32 L³ - 136 L² + 176 L - 39` that appears when the
slope quadratic is evaluated at the witness `x₀ = 2`; it is positive on the
whole tetration range `1 / exp 1 ≤ L ≤ 9 / 4`. -/
noncomputable def slopeQuadP (L : ℝ) : ℝ :=
  32 * L ^ 3 - 136 * L ^ 2 + 176 * L - 39

/-- Twice `quadPoly b L 2`, written in the manifestly decreasing form
`256 L² + 4 - b L P(L) - b² L³ (9 - 4 L)`.  For `P(L) > 0` and `L ≤ 9/4`
this expression decreases as `b` increases, which is what makes the compact
range `1 / exp 1 < log b < 4` tractable. -/
noncomputable def quadPolyTwo (b L : ℝ) : ℝ :=
  256 * L ^ 2 + 4 - b * L * slopeQuadP L - b ^ 2 * L ^ 3 * (9 - 4 * L)

/-- The cubic `Q(L) = 96 L³ - 204 L² - 129 L + 81` that appears when the slope
quadratic is evaluated at the witness `x₀ = 9 / (2 L)`; it is strictly
increasing on `[9/4, 4]` and vanishes just above `L = 5/2`. -/
noncomputable def slopeQuadQ (L : ℝ) : ℝ :=
  96 * L ^ 3 - 204 * L ^ 2 - 129 * L + 81

/-- The quadratic `R(L) = 1056 L² + 360 L - 306` that appears alongside
`slopeQuadQ` in the witness identity at `x₀ = 9 / (2 L)`. -/
noncomputable def slopeQuadR (L : ℝ) : ℝ :=
  1056 * L ^ 2 + 360 * L - 306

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

/-! ### Global extension scaffolding

The definitions below set up the piecewise global extension on `(-2, ∞)`:
a lower logarithmic branch on `(-2, -1)`, the generator on `[-1, 1]`, and
recursive exponential shifts above `1`.  Proving that the spliced function is
globally C² is left as the main open step; see `README.md`.
-/

namespace GlobalRegularity

/-- Lower logarithmic branch `g₋₁(y) = log(f(y + 1)) / L` on `(-2, -1]`. -/
noncomputable def lowerLogExt (f : ℝ → ℝ) (L y : ℝ) : ℝ :=
  Real.log (f (y + 1)) / L

/-- First derivative of the lower logarithmic branch. -/
noncomputable def lowerLogExtDeriv (f f' : ℝ → ℝ) (L y : ℝ) : ℝ :=
  f' (y + 1) / (L * f (y + 1))

/-- Second derivative of the lower logarithmic branch. -/
noncomputable def lowerLogExtDeriv2 (f f' f'' : ℝ → ℝ) (L y : ℝ) : ℝ :=
  (f'' (y + 1) * f (y + 1) - (f' (y + 1)) ^ 2) / (L * (f (y + 1)) ^ 2)

/-- Generic recursive tower shift: `tetShift f L n y` iterates
`y ↦ exp (L * y)` `n` times over `f`. -/
noncomputable def tetShift (f : ℝ → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, y => f y
  | n + 1, y => Real.exp (L * tetShift f L n y)

/-- Recursive first derivative of the generic tower shift. -/
noncomputable def tetShiftDeriv (f f' : ℝ → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, y => f' y
  | n + 1, y => Real.exp (L * tetShift f L n y) * (L * tetShiftDeriv f f' L n y)

/-- Recursive second derivative of the generic tower shift. -/
noncomputable def tetShiftDeriv2 (f f' f'' : ℝ → ℝ) (L : ℝ) : ℕ → ℝ → ℝ
  | 0, y => f'' y
  | n + 1, y =>
      Real.exp (L * tetShift f L n y) *
        (L ^ 2 * (tetShiftDeriv f f' L n y) ^ 2 + L * tetShiftDeriv2 f f' f'' L n y)

/-- Global piecewise extension `F_b : ℝ → ℝ`, intended on `(-2, ∞)`:
the lower logarithm on `(-2, -1)`, the generator on `[-1, 1]`, and recursive
shifts above `1`. -/
noncomputable def tetGlobal (f : ℝ → ℝ) (L y : ℝ) : ℝ :=
  if y < -1 then
    lowerLogExt f L y
  else if y ≤ 1 then
    f y
  else
    let n : ℕ := Nat.floor y
    tetShift f L n (y - (n : ℝ))

/-- First derivative of the global piecewise extension: the lower branch
derivative on `(-2, -1)`, the generator derivative on `[-1, 1]`, and the
derivative of the tower piece above `1`. -/
noncomputable def tetGlobalDeriv (f f' : ℝ → ℝ) (L y : ℝ) : ℝ :=
  if y < -1 then
    lowerLogExtDeriv f f' L y
  else if y ≤ 1 then
    f' y
  else
    let n : ℕ := Nat.floor y
    tetShiftDeriv f f' L n (y - (n : ℝ))

/-- Second derivative of the global piecewise extension. -/
noncomputable def tetGlobalDeriv2 (f f' f'' : ℝ → ℝ) (L y : ℝ) : ℝ :=
  if y < -1 then
    lowerLogExtDeriv2 f f' f'' L y
  else if y ≤ 1 then
    f'' y
  else
    let n : ℕ := Nat.floor y
    tetShiftDeriv2 f f' f'' L n (y - (n : ℝ))

end GlobalRegularity

end Tools.TetrationC2
