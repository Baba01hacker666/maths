import Mathlib
import Tools.TetrationC2.Defs

/-!
# Scratch checks for the Mathlib API used by `Tools/TetrationC2/Proofs.lean`

This file is compiled by `lake build` (it lives inside the `Tools` library), so
it double-checks the exact lemma names, argument orders and proof shapes used
in the compact-range discriminant proof.  It contains no `sorry` and states
nothing new: every statement is an `example` that mirrors a step of the main
proof.
-/

namespace Tools.TetrationC2.Scratch

open Real

/-- `Real.exp_bound'` with `n = 6`, together with the explicit evaluation of the
partial sum: this is the shape used by `exp_le_taylor6`. -/
example (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) +
      x ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound' hx0 hx1 (n := 6) (by norm_num)
  have hs : (∑ m ∈ Finset.range 6, x ^ m / m.factorial)
      = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    have h6 : (6 : ℕ) = 5 + 1 := by norm_num
    rw [h6, Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3,
        Finset.sum_range_succ _ 2, Finset.sum_range_succ _ 1, Finset.sum_range_succ _ 0]
    simp only [Finset.sum_range_zero]
    norm_num [Nat.factorial]
    <;> ring
  rw [hs] at h
  convert h using 1 <;> norm_num [Nat.factorial] <;> ring

/-- `mul_self_le_mul_self` takes the nonnegativity of the *smaller* argument
first. -/
example (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 2 / 3) : x * x ≤ (2 / 3 : ℝ) * (2 / 3) :=
  mul_self_le_mul_self h0 h1

/-- `mul_le_mul_of_nonneg_left` takes the inequality first. -/
example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b :=
  mul_le_mul_of_nonneg_left h hc

/-- `mul_le_mul_of_nonneg_right` takes the inequality first. -/
example (a b c : ℝ) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c :=
  mul_le_mul_of_nonneg_right h hc

/-- `mul_le_mul_of_nonpos_right` takes the inequality first. -/
example (a b c : ℝ) (h : a ≤ b) (hc : c ≤ 0) : b * c ≤ a * c :=
  mul_le_mul_of_nonpos_right h hc

/-- `mul_le_mul` takes the two nonnegativity side conditions last. -/
example (a b c d : ℝ) (h1 : a ≤ b) (h2 : c ≤ d) (hc : 0 ≤ c) (hb : 0 ≤ b) :
    a * c ≤ b * d :=
  mul_le_mul h1 h2 hc hb

/-- The identity `2 * quadPoly b L 2 = quadPolyTwo b L`. -/
example (b L : ℝ) : 2 * quadPoly b L 2 = quadPolyTwo b L := by
  unfold quadPoly quadA quadB quadC quadPolyTwo slopeQuadP
  ring

/-- The witness identity `4 L quadPoly b L (9 / (2L)) = R(L) + b L Q(L)`. -/
example (b L : ℝ) (hL : L ≠ 0) :
    4 * L * quadPoly b L (9 / (2 * L)) = slopeQuadR L + b * L * slopeQuadQ L := by
  have h2L : (2 : ℝ) * L ≠ 0 := by
    intro h
    have h3' : L = 0 := by linarith
    exact hL h3'
  unfold quadPoly quadA quadB quadC slopeQuadR slopeQuadQ
  field_simp [h2L]
  ring

/-- `one_div_lt_one_div_of_lt` is the tool for `1/3 < 1/exp 1`. -/
example : (1 / 3 : ℝ) < 1 / Real.exp 1 :=
  one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_three

/-- `Real.exp_one_lt_d9` is the decimal upper bound for `exp 1`. -/
example : Real.exp 1 ≤ (2.7182818286 : ℝ) := le_of_lt Real.exp_one_lt_d9

end Tools.TetrationC2.Scratch
