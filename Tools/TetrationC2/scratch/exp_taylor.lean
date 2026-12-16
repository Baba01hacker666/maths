import Mathlib

/-!
Scratch checks for the compact-range discriminant proof.

These are *not* part of the tool; they exist so that CI can confirm that the
Mathlib lemma names and proof shapes used in `Proofs.lean` really work.
-/

open Real

/-- The Taylor upper bound, spelled out. -/
example (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.exp x ≤ (1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120) +
      x ^ 6 * (7 / 4320) := by
  have h := Real.exp_bound' hx0 hx1 (n := 6) (by norm_num)
  have hs : (∑ m ∈ Finset.range 6, x ^ m / m.factorial)
      = 1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 + x ^ 5 / 120 := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num [Nat.factorial]
  rw [hs] at h
  convert h using 1 <;> norm_num

/-- A numerical instance of the Taylor bound. -/
example : Real.exp ((3 : ℝ) / 4) ≤ 1059/500 := by
  have h := Real.exp_bound' (x := (3 : ℝ) / 4) (by norm_num) (by norm_num) (n := 6) (by norm_num)
  norm_num at h
  linarith

/-- `exp (k + x) = exp k * exp x`. -/
example (k x : ℝ) : Real.exp (k + x) = Real.exp k * Real.exp x := Real.exp_add k x

/-- Multiplying an inequality by a nonpositive number. -/
example (a b c : ℝ) (h1 : c ≤ 0) (h2 : a ≤ b) : a * c ≤ b * c := by
  exact mul_le_mul_of_nonpos_right h1 h2

/-- The `mul_pos_iff` shape used to cancel a positive factor. -/
example (a b : ℝ) (h : 0 < a * b) : 0 < b := (mul_pos_iff.mp h).2

/-- `Real.exp_le_exp`. -/
example (a b : ℝ) (h : a ≤ b) : Real.exp a ≤ Real.exp b := Real.exp_le_exp.mpr h

/-- `one_div_lt_one_div_of_lt`. -/
example : (1 / 3 : ℝ) < 1 / Real.exp 1 :=
  one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_three
