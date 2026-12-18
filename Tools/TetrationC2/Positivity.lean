import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs

/-!
# Positivity of the generator at base `2`

This module certifies, with exact rational arithmetic only, that the degree-6
generator with the physical slope is strictly positive on `(-1, 1]` at base
`b = 2`.

The certificate has three parts.

* Rational brackets for `log 2` and its first three powers, for the
  coefficients `A`, `B`, `C` of the compatibility quadratic, for its
  discriminant `Δ` and for `√Δ`, for the physical slope
  `a₁ = physSlope 2 (Real.log 2)`, and for the six coefficients `a₂, …, a₆`
  of the generator.  All brackets are outward rounded, so they are valid
  enclosures.
* The Bernstein form of the derivative `tet6'` on `[-1, 1]`: the six
  Bernstein coefficients are all strictly positive.
* The conclusion `0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y` for
  `-1 < y ≤ 1`.

Every number below is produced by `scripts/emit_positivity.py`, which uses
integer arithmetic only, and every Lean step mirrors one interval-arithmetic
step of that script; the script checks each step before emitting it.  The
margins are much larger than the widths of the intervals, so positivity at
base `2` is a theorem and not a numerical accident.
-/

namespace Tools.TetrationC2

section BaseTwoPositivity

/-- Bounds for the product of two nonnegative real numbers. -/
lemma mul_bounds {x x0 x1 y y0 y1 : ℝ} (hx0 : x0 ≤ x) (hx1 : x ≤ x1)
    (hy0 : y0 ≤ y) (hy1 : y ≤ y1) (h0 : 0 ≤ x0) (h1 : 0 ≤ y0) :
    x0 * y0 ≤ x * y ∧ x * y ≤ x1 * y1 := by
  constructor
  · exact mul_le_mul_of_nonneg' hx0 hy0 h1 h0
  · exact mul_le_mul_of_nonneg' hx1 hy1 (by linarith [h1, hy0]) (by linarith [h0, hx0, hx1])

/-- `log 2` is bracketed by `6931471803/10^10` and `6931471808/10^10`.  The
two bounds are the decimal truncations of `Real.log_two_gt_d9` and
`Real.log_two_lt_d9`; `norm_num` turns them into the rational form used
here. -/
lemma log_two_bounds :
    (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 ∧
      Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
  have e0 : (6931471803 : ℝ) / 10000000000 = (0.6931471803 : ℝ) := by norm_num
  have e1 : (6931471808 : ℝ) / 10000000000 = (0.6931471808 : ℝ) := by norm_num
  constructor
  · rw [e0]
    exact Real.log_two_gt_d9.le
  · rw [e1]
    exact Real.log_two_lt_d9.le

/-- Bounds for `(log 2)^2`. -/
lemma log_two_pow2_bounds :
    ((480453013557 : ℝ) / 1000000000000) ≤ (Real.log 2) ^ 2 ∧ (Real.log 2) ^ 2 ≤ ((480453014251 : ℝ) / 1000000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  have h := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^3`. -/
lemma log_two_pow3_bounds :
    ((333024651613 : ℝ) / 1000000000000) ≤ (Real.log 2) ^ 3 ∧ (Real.log 2) ^ 3 ≤ ((66604930467 : ℝ) / 200000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  have h2 := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  have h3 := mul_bounds h2.1 h2.2 hL0 hL1 (by norm_num) (by norm_num)
  constructor <;> linarith [h3]

/-- Bounds for `(log 2)^4`. -/
lemma log_two_pow4_bounds :
    ((57708774559 : ℝ) / 250000000000) ≤ (Real.log 2) ^ 4 ∧ (Real.log 2) ^ 4 ≤ ((230835098903 : ℝ) / 1000000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  have h2 := mul_bounds hL0 hL1 hL0 hL1 (by norm_num) (by norm_num)
  have h4 := mul_bounds h2.1 h2.2 h2.1 h2.2 (by norm_num) (by norm_num)
  constructor <;> linarith [h4]

/-- Bounds for the coefficient `A` of the compatibility quadratic at base `2`. -/
lemma quadA_two_bounds :
    ((-299231418409 : ℝ) / 100000000000) ≤ quadA 2 (Real.log 2) ∧ quadA 2 (Real.log 2) ≤ ((-299231417391 : ℝ) / 100000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadA_expand]
  constructor <;> linarith

/-- Bounds for the coefficient `B` of the compatibility quadratic at base `2`. -/
lemma quadB_two_bounds :
    ((111204416243 : ℝ) / 2500000000) ≤ quadB 2 (Real.log 2) ∧ quadB 2 (Real.log 2) ≤ ((444817665611 : ℝ) / 10000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadB_expand]
  constructor <;> linarith

/-- Bounds for twice the coefficient `C` of the compatibility quadratic at
base `2`. -/
lemma quadC_two_bounds :
    ((-149065657829 : ℝ) / 2000000000) ≤ 2 * quadC 2 (Real.log 2) ∧
      2 * quadC 2 (Real.log 2) ≤ ((-149065657379 : ℝ) / 2000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases log_two_pow4_bounds with ⟨h4l, h4u⟩
  rw [quadC_expand]
  constructor <;> linarith

/-- Bounds for `Y = -(2 C)` at base `2`. -/
lemma quadY_two_bounds :
    ((149065657379 : ℝ) / 2000000000) ≤ -(2 * quadC 2 (Real.log 2)) ∧
      -(2 * quadC 2 (Real.log 2)) ≤ ((149065657829 : ℝ) / 2000000000) := by
  rcases quadC_two_bounds with ⟨hCl, hCu⟩
  constructor <;> linarith

/-- Bounds for `X = -(2 A)` at base `2`. -/
lemma quadX_two_bounds :
    ((299231417391 : ℝ) / 50000000000) ≤ -(2 * quadA 2 (Real.log 2)) ∧
      -(2 * quadA 2 (Real.log 2)) ≤ ((299231418409 : ℝ) / 50000000000) := by
  rcases quadA_two_bounds with ⟨hAl, hAu⟩
  constructor <;> linarith

/-- Bounds for the discriminant of the compatibility quadratic at base `2`. -/
lemma disc_two_bounds :
    ((76628813421 : ℝ) / 50000000) ≤ quadDisc 2 (Real.log 2) ∧ quadDisc 2 (Real.log 2) ≤ ((153257627699 : ℝ) / 100000000) := by
  rcases quadB_two_bounds with ⟨hBl, hBu⟩
  rcases quadX_two_bounds with ⟨hXl, hXu⟩
  rcases quadY_two_bounds with ⟨hYl, hYu⟩
  have hBq2 := mul_bounds hBl hBu hBl hBu (by norm_num) (by norm_num)
  have hXY := mul_bounds hXl hXu hYl hYu (by norm_num) (by norm_num)
  have hid : quadDisc 2 (Real.log 2) = quadB 2 (Real.log 2) ^ 2
      - (-2 * quadA 2 (Real.log 2)) * (-(2 * quadC 2 (Real.log 2))) := by
    unfold quadDisc
    ring
  rw [hid]
  constructor <;> linarith

/-- Bounds for the square root of the discriminant at base `2`. -/
lemma disc_two_sqrt_bounds :
    ((3914813237461 : ℝ) / 100000000000) ≤ Real.sqrt (quadDisc 2 (Real.log 2)) ∧
      Real.sqrt (quadDisc 2 (Real.log 2)) ≤ ((39148132484067 : ℝ) / 1000000000000) := by
  rcases disc_two_bounds with ⟨hDl, hDu⟩
  constructor
  · apply Real.le_sqrt_of_sq_le
    have hs : ((3914813237461 : ℝ) / 100000000000) ^ 2 ≤ ((76628813421 : ℝ) / 50000000) := by norm_num
    linarith
  · rw [Real.sqrt_le_iff]
    refine ⟨by norm_num, ?_⟩
    have hs : ((153257627699 : ℝ) / 100000000) ≤ ((39148132484067 : ℝ) / 1000000000000) ^ 2 := by norm_num
    linarith

/-- Bounds for the physical slope at base `2`.  The denominator `2 A` is
negative, so the bounds are read off with `le_div_iff_of_neg`. -/
lemma physSlope_two_bounds :
    ((891222258927 : ℝ) / 1000000000000) ≤ physSlope 2 (Real.log 2) ∧
      physSlope 2 (Real.log 2) ≤ ((891222290927 : ℝ) / 1000000000000) := by
  rcases quadA_two_bounds with ⟨hAl, hAu⟩
  rcases quadB_two_bounds with ⟨hBl, hBu⟩
  rcases disc_two_sqrt_bounds with ⟨hSl, hSu⟩
  have h2Aneg : (2 : ℝ) * quadA 2 (Real.log 2) < 0 := by linarith
  unfold physSlope
  constructor
  · rw [le_div_iff_of_neg h2Aneg]
    linarith
  · rw [div_le_iff_of_neg h2Aneg]
    linarith

/-- Bounds for the square of the physical slope at base `2`. -/
lemma slope_sq_bounds :
    ((397138557403 : ℝ) / 500000000000) ≤ physSlope 2 (Real.log 2) ^ 2 ∧
      physSlope 2 (Real.log 2) ^ 2 ≤ ((397138585923 : ℝ) / 500000000000) := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds hSl hSu hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `log 2 * physSlope 2 (log 2)`. -/
lemma slope_log_bounds :
    ((123549639159 : ℝ) / 200000000000) ≤ Real.log 2 * physSlope 2 (Real.log 2) ∧
      Real.log 2 * physSlope 2 (Real.log 2) ≤ ((617748218423 : ℝ) / 1000000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds hL0 hL1 hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^2 * physSlope 2 (log 2)`. -/
lemma slope_log2_bounds :
    ((8563808401 : ℝ) / 20000000000) ≤ (Real.log 2) ^ 2 * physSlope 2 (Real.log 2) ∧
      (Real.log 2) ^ 2 * physSlope 2 (Real.log 2) ≤ ((107047609011 : ℝ) / 250000000000) := by
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds h2l h2u hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for `(log 2)^3 * physSlope 2 (log 2)^2`. -/
lemma slope_log3_sq_bounds :
    ((132256929721 : ℝ) / 500000000000) ≤ (Real.log 2) ^ 3 * physSlope 2 (Real.log 2) ^ 2 ∧
      (Real.log 2) ^ 3 * physSlope 2 (Real.log 2) ^ 2 ≤ ((66128469753 : ℝ) / 250000000000) := by
  rcases log_two_pow3_bounds with ⟨h3l, h3u⟩
  rcases slope_sq_bounds with ⟨hSl, hSu⟩
  have h := mul_bounds h3l h3u hSl hSu (by norm_num) (by norm_num)
  constructor <;> linarith [h]

/-- Bounds for the coefficient `a₂` of the generator at base `2`. -/
lemma a2_two_bounds :
    ((673514071511 : ℝ) / 100000000000000) ≤ a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((168673052643 : ℝ) / 25000000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases log_two_pow2_bounds with ⟨h2l, h2u⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_sq_bounds with ⟨hQ2l, hQ2u⟩
  rcases slope_log_bounds with ⟨hQl, hQu⟩
  rcases slope_log2_bounds with ⟨hQ2l2, hQ2u2⟩
  rcases slope_log3_sq_bounds with ⟨hQ3l, hQ3u⟩
  have hN2 : ((526606817 : ℝ) / 1000000000000) ≤ ((1 + 2 * (Real.log 2) ^ 3) * (physSlope 2 (Real.log 2)) ^ 2 - (7 + 16 * (Real.log 2) + 14 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 30 * (Real.log 2)) ∧ ((1 + 2 * (Real.log 2) ^ 3) * (physSlope 2 (Real.log 2)) ^ 2 - (7 + 16 * (Real.log 2) + 14 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 30 * (Real.log 2)) ≤ ((527527961 : ℝ) / 1000000000000) := by
    constructor <;> linarith
  have hD2 : ((19546985749 : ℝ) / 250000000000) ≤ 2 * (1 - 2 * (Real.log 2) ^ 2) ∧
      2 * (1 - 2 * (Real.log 2) ^ 2) ≤ ((19546986443 : ℝ) / 250000000000) := by
    constructor <;> linarith
  have hD2pos : (0 : ℝ) < 2 * (1 - 2 * (Real.log 2) ^ 2) := by linarith
  have hform : a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      ((1 + 2 * (Real.log 2) ^ 3) * (physSlope 2 (Real.log 2)) ^ 2 - (7 + 16 * (Real.log 2) + 14 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 30 * (Real.log 2)) / (2 * (1 - 2 * (Real.log 2) ^ 2)) := by
    unfold a2
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ hD2pos]
    have h1 : (0 : ℝ) ≤ ((673514071511 : ℝ) / 100000000000000) := by norm_num
    have h2 : ((673514071511 : ℝ) / 100000000000000) * (2 * (1 - 2 * (Real.log 2) ^ 2)) ≤
        ((673514071511 : ℝ) / 100000000000000) * ((19546986443 : ℝ) / 250000000000) := mul_le_mul_of_nonneg_left hD2.2 h1
    have h3 : ((673514071511 : ℝ) / 100000000000000) * ((19546986443 : ℝ) / 250000000000) ≤ ((526606817 : ℝ) / 1000000000000) := by norm_num
    linarith
  · rw [div_le_iff₀ hD2pos]
    have h1 : (0 : ℝ) ≤ ((168673052643 : ℝ) / 25000000000000) := by norm_num
    have h2 : ((168673052643 : ℝ) / 25000000000000) * ((19546985749 : ℝ) / 250000000000) ≤
        ((168673052643 : ℝ) / 25000000000000) * (2 * (1 - 2 * (Real.log 2) ^ 2)) := mul_le_mul_of_nonneg_left hD2.1 h1
    have h3 : ((527527961 : ℝ) / 1000000000000) ≤ ((168673052643 : ℝ) / 25000000000000) * ((19546985749 : ℝ) / 250000000000) := by norm_num
    linarith

/-- Bounds for the coefficient `a₅` of the generator at base `2`. -/
lemma a5_two_bounds :
    ((215368391667 : ℝ) / 10000000000000) ≤ a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((53842239971 : ℝ) / 2500000000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_log_bounds with ⟨hQl, hQu⟩
  rcases slope_log2_bounds with ⟨hQ2l, hQ2u⟩
  have hN5 : ((59712797407 : ℝ) / 1000000000000) ≤ ((1 + 2 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * (physSlope 2 (Real.log 2)) - 6 * (Real.log 2)) ∧ ((1 + 2 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * (physSlope 2 (Real.log 2)) - 6 * (Real.log 2)) ≤ ((59712954907 : ℝ) / 1000000000000) := by
    constructor <;> linarith
  have h4Lpos : (0 : ℝ) < 4 * Real.log 2 := by linarith
  have hLpos : (0 : ℝ) < Real.log 2 := by linarith
  have hLne : Real.log 2 ≠ 0 := ne_of_gt hLpos
  have h4Lne : (4 : ℝ) * Real.log 2 ≠ 0 := ne_of_gt h4Lpos
  have hform : a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      ((1 + 2 * (Real.log 2) ^ 2) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * (physSlope 2 (Real.log 2)) - 6 * (Real.log 2)) / (4 * Real.log 2) := by
    unfold a5
    field_simp [hLne, h4Lne]
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ h4Lpos]
    have h1 : (0 : ℝ) ≤ ((215368391667 : ℝ) / 10000000000000) := by norm_num
    have h2 : ((215368391667 : ℝ) / 10000000000000) * (4 * Real.log 2) ≤ ((215368391667 : ℝ) / 10000000000000) * (4 * 6931471808 / 10000000000) := by
      have hL1' : Real.log 2 ≤ 6931471808 / 10000000000 := hL1
      linarith
    have h3 : ((215368391667 : ℝ) / 10000000000000) * (4 * 6931471808 / 10000000000) ≤ ((59712797407 : ℝ) / 1000000000000) := by norm_num
    linarith
  · rw [div_le_iff₀ h4Lpos]
    have h1 : (0 : ℝ) ≤ ((53842239971 : ℝ) / 2500000000000) := by norm_num
    have h2 : ((53842239971 : ℝ) / 2500000000000) * (4 * 6931471803 / 10000000000) ≤ ((53842239971 : ℝ) / 2500000000000) * (4 * Real.log 2) := by
      have hL0' : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := hL0
      linarith
    have h3 : ((59712954907 : ℝ) / 1000000000000) ≤ ((53842239971 : ℝ) / 2500000000000) * (4 * 6931471803 / 10000000000) := by norm_num
    linarith

/-- Bounds for the coefficient `a₆` of the generator at base `2`. -/
lemma a6_two_bounds :
    ((-291562818549 : ℝ) / 50000000000000) ≤ a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((-4546446791 : ℝ) / 781250000000) := by
  rcases log_two_bounds with ⟨hL0, hL1⟩
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases slope_log2_bounds with ⟨hQ2l, hQ2u⟩
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  have hLa2 : ((11671109489 : ℝ) / 2500000000000) ≤ Real.log 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      Real.log 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((233830501833 : ℝ) / 50000000000000) := by
    have h := mul_bounds hL0 hL1 hA2l hA2u (by norm_num) (by norm_num)
    constructor <;> linarith [h]
  have hN6 : ((-80838378223 : ℝ) / 5000000000000) ≤ ((2 * (Real.log 2) ^ 2 - 1) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * a2 2 (Real.log 2) (physSlope 2 (Real.log 2))) ∧ ((2 * (Real.log 2) ^ 2 - 1) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * a2 2 (Real.log 2) (physSlope 2 (Real.log 2))) ≤ ((-161349466923 : ℝ) / 10000000000000) := by
    constructor <;> linarith
  have h4Lpos : (0 : ℝ) < 4 * Real.log 2 := by linarith
  have hLpos : (0 : ℝ) < Real.log 2 := by linarith
  have hLne : Real.log 2 ≠ 0 := ne_of_gt hLpos
  have h4Lne : (4 : ℝ) * Real.log 2 ≠ 0 := ne_of_gt h4Lpos
  have hform : a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      ((2 * (Real.log 2) ^ 2 - 1) * (physSlope 2 (Real.log 2)) + 4 * (Real.log 2) * a2 2 (Real.log 2) (physSlope 2 (Real.log 2))) / (4 * Real.log 2) := by
    unfold a6
    field_simp [hLne, h4Lne]
    ring
  rw [hform]
  constructor
  · rw [le_div_iff₀ h4Lpos]
    have h1 : ((-291562818549 : ℝ) / 50000000000000) ≤ 0 := by norm_num
    have h2 : ((-291562818549 : ℝ) / 50000000000000) * (4 * Real.log 2) ≤ ((-291562818549 : ℝ) / 50000000000000) * (4 * 6931471803 / 10000000000) := by
      have hL0' : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := hL0
      linarith
    have h3 : ((-291562818549 : ℝ) / 50000000000000) * (4 * 6931471803 / 10000000000) ≤ ((-80838378223 : ℝ) / 5000000000000) := by norm_num
    linarith
  · rw [div_le_iff₀ h4Lpos]
    have h1 : ((-4546446791 : ℝ) / 781250000000) ≤ 0 := by norm_num
    have h2 : ((-4546446791 : ℝ) / 781250000000) * (4 * 6931471808 / 10000000000) ≤ ((-4546446791 : ℝ) / 781250000000) * (4 * Real.log 2) := by
      have hL1' : Real.log 2 ≤ 6931471808 / 10000000000 := hL1
      linarith
    have h3 : ((-161349466923 : ℝ) / 10000000000000) ≤ ((-4546446791 : ℝ) / 781250000000) * (4 * 6931471808 / 10000000000) := by norm_num
    linarith

/-- Bounds for the coefficient `a₃` of the generator at base `2`. -/
lemma a3_two_bounds :
    ((436204065423 : ℝ) / 5000000000000) ≤ a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((872409019063 : ℝ) / 10000000000000) := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases a5_two_bounds with ⟨hA5l, hA5u⟩
  have hform : a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      1 - (physSlope 2 (Real.log 2)) -
        a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) := by
    unfold a3
    ring
  rw [hform]
  constructor <;> linarith

/-- Bounds for the coefficient `a₄` of the generator at base `2`. -/
lemma a4_two_bounds :
    ((-23186755331 : ℝ) / 25000000000000) ≤ a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) ∧
      a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) ≤ ((-90388434413 : ℝ) / 100000000000000) := by
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  rcases a6_two_bounds with ⟨hA6l, hA6u⟩
  have hform : a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) =
      - a2 2 (Real.log 2) (physSlope 2 (Real.log 2))
        - a6 2 (Real.log 2) (physSlope 2 (Real.log 2)) := by
    unfold a4
    ring
  rw [hform]
  constructor <;> linarith

/-- The Bernstein form of a degree-5 polynomial on `[-1, 1]`.  If
`p (y) = p₀ + p₁ y + ⋯ + p₅ y⁵` and `β₀, …, β₅` are the six Bernstein
coefficients, then
`p (y) = (1/32) Σₖ βₖ C(5,k) (y+1)ᵏ (1-y)⁵⁻ᵏ`; every factor is nonnegative
on `[-1, 1]`. -/
lemma bernstein5 (p0 p1 p2 p3 p4 p5 y : ℝ) :
    p0 + p1 * y + p2 * y ^ 2 + p3 * y ^ 3 + p4 * y ^ 4 + p5 * y ^ 5
      = (1 / 32) *
          (((p0 - p1 + p2 - p3 + p4 - p5)) * (1 - y) ^ 5
           + 5 * ((p0 - ((3 : ℝ) / 5) * p1 + ((1 : ℝ) / 5) * p2 + ((1 : ℝ) / 5) * p3 - ((3 : ℝ) / 5) * p4 + p5)) * (y + 1) * (1 - y) ^ 4
           + 10 * ((p0 - ((1 : ℝ) / 5) * p1 - ((1 : ℝ) / 5) * p2 + ((1 : ℝ) / 5) * p3 + ((1 : ℝ) / 5) * p4 - p5)) * (y + 1) ^ 2 * (1 - y) ^ 3
           + 10 * ((p0 + ((1 : ℝ) / 5) * p1 - ((1 : ℝ) / 5) * p2 - ((1 : ℝ) / 5) * p3 + ((1 : ℝ) / 5) * p4 + p5)) * (y + 1) ^ 3 * (1 - y) ^ 2
           + 5 * ((p0 + ((3 : ℝ) / 5) * p1 + ((1 : ℝ) / 5) * p2 - ((1 : ℝ) / 5) * p3 - ((3 : ℝ) / 5) * p4 - p5)) * (y + 1) ^ 4 * (1 - y)
           + ((p0 + p1 + p2 + p3 + p4 + p5)) * (y + 1) ^ 5) := by
  ring

/-- The derivative of the generator is strictly positive on `(-1, 1)` at
base `2`. -/
theorem tet6Deriv_pos_two (y : ℝ) (hy0 : -1 < y) (hy1 : y < 1) :
    0 < tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) y := by
  rcases physSlope_two_bounds with ⟨hSl, hSu⟩
  rcases a2_two_bounds with ⟨hA2l, hA2u⟩
  rcases a3_two_bounds with ⟨hA3l, hA3u⟩
  rcases a4_two_bounds with ⟨hA4l, hA4u⟩
  rcases a5_two_bounds with ⟨hA5l, hA5u⟩
  rcases a6_two_bounds with ⟨hA6l, hA6u⟩
  have hB0 : (0 : ℝ) < (physSlope 2 (Real.log 2) - 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hB1 : (0 : ℝ) < (physSlope 2 (Real.log 2) - ((3 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((3 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hB2 : (0 : ℝ) < (physSlope 2 (Real.log 2) - ((1 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hB3 : (0 : ℝ) < (physSlope 2 (Real.log 2) + ((1 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hB4 : (0 : ℝ) < (physSlope 2 (Real.log 2) + ((3 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((3 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hB5 : (0 : ℝ) < (physSlope 2 (Real.log 2) + 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) := by linarith
  have hyA : (0 : ℝ) < y + 1 := by linarith
  have hyB : (0 : ℝ) < 1 - y := by linarith
  have t0 : (0 : ℝ) < (physSlope 2 (Real.log 2) - 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (1 - y) ^ 5 := mul_pos hB0 (pow_pos hyB 5)
  have t1 : (0 : ℝ) < 5 * (physSlope 2 (Real.log 2) - ((3 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((3 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (y + 1) * (1 - y) ^ 4 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB1) hyA) (pow_pos hyB 4)
  have t2 : (0 : ℝ) < 10 * (physSlope 2 (Real.log 2) - ((1 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (y + 1) ^ 2 * (1 - y) ^ 3 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB2) (pow_pos hyA 2)) (pow_pos hyB 3)
  have t3 : (0 : ℝ) < 10 * (physSlope 2 (Real.log 2) + ((1 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (y + 1) ^ 3 * (1 - y) ^ 2 :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB3) (pow_pos hyA 3)) (pow_pos hyB 2)
  have t4 : (0 : ℝ) < 5 * (physSlope 2 (Real.log 2) + ((3 : ℝ) / 5) * 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + ((1 : ℝ) / 5) * 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((1 : ℝ) / 5) * 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) - ((3 : ℝ) / 5) * 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) - 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (y + 1) ^ 4 * (1 - y) :=
    mul_pos (mul_pos (mul_pos (by norm_num) hB4) (pow_pos hyA 4)) hyB
  have t5 : (0 : ℝ) < (physSlope 2 (Real.log 2) + 2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)) + 6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) * (y + 1) ^ 5 := mul_pos hB5 (pow_pos hyA 5)
  have hrec := bernstein5 (physSlope 2 (Real.log 2))
    (2 * a2 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (3 * a3 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (4 * a4 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (5 * a5 2 (Real.log 2) (physSlope 2 (Real.log 2)))
    (6 * a6 2 (Real.log 2) (physSlope 2 (Real.log 2))) y
  unfold tet6Deriv
  rw [hrec]
  refine mul_pos (by norm_num) ?_
  linarith [t0, t1, t2, t3, t4, t5]

/-- The generator with the physical slope is strictly positive on `(-1, 1]` at
base `2`. -/
theorem tet6_pos_two (y : ℝ) (hy : -1 < y) (hy1 : y ≤ 1) :
    0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y := by
  rcases le_lt_or_eq_of_le hy1 with hlt | heq
  · have hder : ∀ x ∈ Set.Ioo (-1 : ℝ) 1,
        0 < deriv (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2))) x := by
      intro x hx
      have h1 := tet6Deriv_pos_two x hx.1 hx.2
      have h2 := tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) x
      rw [← h2.deriv] at h1
      exact h1
    have hcont : ContinuousOn (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (Set.Icc (-1) 1) := by
      intro x hx
      exact (tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) x).continuousAt
        |>.continuousWithinAt
    have hmono : StrictMonoOn (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (Set.Icc (-1) 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hcont ?_
      intro x hx
      rw [interior_Icc] at hx
      exact hder x hx
    have hlt : tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1)
        < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y :=
      hmono (show (-1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
        (show y ∈ Set.Icc (-1) 1 by constructor <;> linarith) (by linarith)
    rw [tet6_neg_one] at hlt
    linarith
  · rw [heq, tet6_one]
    norm_num

end BaseTwoPositivity

#print axioms tet6_pos_two
#print axioms tet6Deriv_pos_two

end Tools.TetrationC2
