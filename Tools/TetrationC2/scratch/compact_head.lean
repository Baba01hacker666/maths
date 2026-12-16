section CompactRange

/-- Taylor upper bound for the exponential on `[0, 1]`: the sum of the first six
terms of the exponential series together with the first omitted tail term.
This is `Real.exp_bound'` with `n = 6`, spelled out. -/
lemma exp_le_taylor6 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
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

/-- The decimal upper bound `exp 1 < 2.7182818286`. -/
lemma exp_one_le_d9 : Real.exp 1 ≤ 27182818286 / 10 ^ 10 := le_of_lt Real.exp_one_lt_d9

/-- `exp 2 ≤ (2.7182818286)²`. -/
lemma exp_two_le_d9sq : Real.exp 2 ≤ (27182818286 / 10 ^ 10) ^ 2 := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  calc Real.exp 1 * Real.exp 1
      ≤ (27182818286 / 10 ^ 10) * (27182818286 / 10 ^ 10) :=
        mul_le_mul exp_one_le_d9 exp_one_le_d9 (Real.exp_pos 1) (by positivity)
    _ = (27182818286 / 10 ^ 10) ^ 2 := by ring

/-- `exp (3/4) ≤ 1059/500`. -/
lemma exp_le_three_quarters : Real.exp ((3 : ℝ) / 4) ≤ 1059/500 := by
  have h := exp_le_taylor6 ((3 : ℝ) / 4) (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- `exp (10/7) ≤ 4173/1000`. -/
lemma exp_le_ten_sevenths : Real.exp ((10 : ℝ) / 7) ≤ 4173/1000 := by
  have h1 := exp_one_le_d9
  have h2 := exp_le_taylor6 ((10 : ℝ) / 7 - 1) (by norm_num) (by norm_num)
  have h3 : Real.exp ((10 : ℝ) / 7) = Real.exp 1 * Real.exp ((10 : ℝ) / 7 - 1) := by
    rw [show (10 : ℝ) / 7 = 1 + ((10 : ℝ) / 7 - 1) by ring, Real.exp_add]
  have hmul : Real.exp 1 * Real.exp ((10 : ℝ) / 7 - 1)
      ≤ (27182818286 / 10 ^ 10 : ℝ) *
        (1 + ((10 : ℝ) / 7 - 1) + ((10 : ℝ) / 7 - 1) ^ 2 / 2 +
          ((10 : ℝ) / 7 - 1) ^ 3 / 6 + ((10 : ℝ) / 7 - 1) ^ 4 / 24 +
          ((10 : ℝ) / 7 - 1) ^ 5 / 120 + ((10 : ℝ) / 7 - 1) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- `exp (12/7) ≤ 5553/1000`. -/
lemma exp_le_twelve_sevenths : Real.exp ((12 : ℝ) / 7) ≤ 5553/1000 := by
  have h1 := exp_one_le_d9
  have h2 := exp_le_taylor6 ((12 : ℝ) / 7 - 1) (by norm_num) (by norm_num)
  have h3 : Real.exp ((12 : ℝ) / 7) = Real.exp 1 * Real.exp ((12 : ℝ) / 7 - 1) := by
    rw [show (12 : ℝ) / 7 = 1 + ((12 : ℝ) / 7 - 1) by ring, Real.exp_add]
  have hmul : Real.exp 1 * Real.exp ((12 : ℝ) / 7 - 1)
      ≤ (27182818286 / 10 ^ 10 : ℝ) *
        (1 + ((12 : ℝ) / 7 - 1) + ((12 : ℝ) / 7 - 1) ^ 2 / 2 +
          ((12 : ℝ) / 7 - 1) ^ 3 / 6 + ((12 : ℝ) / 7 - 1) ^ 4 / 24 +
          ((12 : ℝ) / 7 - 1) ^ 5 / 120 + ((12 : ℝ) / 7 - 1) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- `exp (15/8) ≤ 6521/1000`. -/
lemma exp_le_fifteen_eighths : Real.exp ((15 : ℝ) / 8) ≤ 6521/1000 := by
  have h1 := exp_one_le_d9
  have h2 := exp_le_taylor6 ((15 : ℝ) / 8 - 1) (by norm_num) (by norm_num)
  have h3 : Real.exp ((15 : ℝ) / 8) = Real.exp 1 * Real.exp ((15 : ℝ) / 8 - 1) := by
    rw [show (15 : ℝ) / 8 = 1 + ((15 : ℝ) / 8 - 1) by ring, Real.exp_add]
  have hmul : Real.exp 1 * Real.exp ((15 : ℝ) / 8 - 1)
      ≤ (27182818286 / 10 ^ 10 : ℝ) *
        (1 + ((15 : ℝ) / 8 - 1) + ((15 : ℝ) / 8 - 1) ^ 2 / 2 +
          ((15 : ℝ) / 8 - 1) ^ 3 / 6 + ((15 : ℝ) / 8 - 1) ^ 4 / 24 +
          ((15 : ℝ) / 8 - 1) ^ 5 / 120 + ((15 : ℝ) / 8 - 1) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- `exp 2 ≤ 739/100`. -/
lemma exp_le_two : Real.exp 2 ≤ 739/100 := by
  have h := exp_two_le_d9sq
  norm_num at h ⊢
  linarith

/-- `exp (21/10) ≤ 8167/1000`. -/
lemma exp_le_twentyone_tenths : Real.exp ((21 : ℝ) / 10) ≤ 8167/1000 := by
  have h1 := exp_two_le_d9sq
  have h2 := exp_le_taylor6 ((21 : ℝ) / 10 - 2) (by norm_num) (by norm_num)
  have h3 : Real.exp ((21 : ℝ) / 10) = Real.exp 2 * Real.exp ((21 : ℝ) / 10 - 2) := by
    rw [show (21 : ℝ) / 10 = 2 + ((21 : ℝ) / 10 - 2) by ring, Real.exp_add]
  have hmul : Real.exp 2 * Real.exp ((21 : ℝ) / 10 - 2)
      ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 2 *
        (1 + ((21 : ℝ) / 10 - 2) + ((21 : ℝ) / 10 - 2) ^ 2 / 2 +
          ((21 : ℝ) / 10 - 2) ^ 3 / 6 + ((21 : ℝ) / 10 - 2) ^ 4 / 24 +
          ((21 : ℝ) / 10 - 2) ^ 5 / 120 + ((21 : ℝ) / 10 - 2) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- `exp (9/4) ≤ 1186/125`. -/
lemma exp_le_nine_quarters : Real.exp ((9 : ℝ) / 4) ≤ 1186/125 := by
  have h1 := exp_two_le_d9sq
  have h2 := exp_le_taylor6 ((9 : ℝ) / 4 - 2) (by norm_num) (by norm_num)
  have h3 : Real.exp ((9 : ℝ) / 4) = Real.exp 2 * Real.exp ((9 : ℝ) / 4 - 2) := by
    rw [show (9 : ℝ) / 4 = 2 + ((9 : ℝ) / 4 - 2) by ring, Real.exp_add]
  have hmul : Real.exp 2 * Real.exp ((9 : ℝ) / 4 - 2)
      ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 2 *
        (1 + ((9 : ℝ) / 4 - 2) + ((9 : ℝ) / 4 - 2) ^ 2 / 2 +
          ((9 : ℝ) / 4 - 2) ^ 3 / 6 + ((9 : ℝ) / 4 - 2) ^ 4 / 24 +
          ((9 : ℝ) / 4 - 2) ^ 5 / 120 + ((9 : ℝ) / 4 - 2) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- `exp (253/100) ≤ 13`. -/
lemma exp_le_two_fiftythree : Real.exp ((253 : ℝ) / 100) ≤ 13 := by
  have h1 := exp_two_le_d9sq
  have h2 := exp_le_taylor6 ((253 : ℝ) / 100 - 2) (by norm_num) (by norm_num)
  have h3 : Real.exp ((253 : ℝ) / 100) = Real.exp 2 * Real.exp ((253 : ℝ) / 100 - 2) := by
    rw [show (253 : ℝ) / 100 = 2 + ((253 : ℝ) / 100 - 2) by ring, Real.exp_add]
  have hmul : Real.exp 2 * Real.exp ((253 : ℝ) / 100 - 2)
      ≤ (27182818286 / 10 ^ 10 : ℝ) ^ 2 *
        (1 + ((253 : ℝ) / 100 - 2) + ((253 : ℝ) / 100 - 2) ^ 2 / 2 +
          ((253 : ℝ) / 100 - 2) ^ 3 / 6 + ((253 : ℝ) / 100 - 2) ^ 4 / 24 +
          ((253 : ℝ) / 100 - 2) ^ 5 / 120 + ((253 : ℝ) / 100 - 2) ^ 6 * (7 / 4320)) := by
    exact mul_le_mul h1 h2 (Real.exp_pos _) (by positivity)
  rw [h3]
  norm_num at hmul ⊢
  linarith

/-- The cubic `P(L) = 32 L³ - 136 L² + 176 L - 39` is nonnegative on
`[1/3, 9/4]`.  Writing `t = L - 1` one has `P = 33 - 40 t² + 32 t³`.

For `t ≤ 0` (that is `L ≤ 1`) we have `t² ≤ 4/9` and `32 t³ ≤ 0`, so
`P ≥ 33 - 160/9 = 137/9 > 0`.  For `t ≥ 0` the identity
`32 t³ - 40 t² + 250/27 = 32 (t - 5/6)² (t + 5/12)` gives
`P ≥ 33 - 250/27 = 641/27 > 0`. -/
lemma slopeQuadP_nonneg {L : ℝ} (h0 : (1 / 3 : ℝ) ≤ L) (h1 : L ≤ 9 / 4) :
    0 ≤ slopeQuadP L := by
  have hsh : slopeQuadP L = 33 - 40 * (L - 1) ^ 2 + 32 * (L - 1) ^ 3 := by
    unfold slopeQuadP
    ring
  rw [hsh]
  by_cases hle : L ≤ 1
  · have hsq : (L - 1) ^ 2 ≤ 4 / 9 := by
      have h2' : (1 - L) ^ 2 ≤ (2 / 3 : ℝ) ^ 2 :=
        mul_self_le_mul_self (by linarith) (by linarith)
      have h3' : (1 - L) ^ 2 = (L - 1) ^ 2 := by ring
      rw [h3'] at h2'
      norm_num at h2'
      exact h2'
    have hcube : (L - 1) ^ 3 ≤ 0 := by
      have h1' : (L - 1) ^ 3 = (L - 1) ^ 2 * (L - 1) := by ring
      have h2' : (L - 1) ^ 2 * (L - 1) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith)
      rw [h1']
      exact h2'
    have hmain : 33 - 40 * (L - 1) ^ 2 + 32 * (L - 1) ^ 3
        ≥ 33 - 40 * (4 / 9 : ℝ) := by
      linarith
    have hconst : 0 < 33 - 40 * (4 / 9 : ℝ) := by norm_num
    linarith
  · have ht0 : (0 : ℝ) ≤ L - 1 := by linarith
    have hid : 32 * (L - 1) ^ 3 - 40 * (L - 1) ^ 2 + 250 / 27
        = 32 * ((L - 1) - 5 / 6) ^ 2 * ((L - 1) + 5 / 12) := by ring
    have hpos : 0 ≤ 32 * ((L - 1) - 5 / 6) ^ 2 * ((L - 1) + 5 / 12) := by
      exact mul_nonneg (by positivity) (by linarith)
    rw [hid] at hpos
    have hconst : 0 < 33 - 250 / 27 := by norm_num
    linarith

/-- `quadPolyTwo` is decreasing in `b` on the region `L ≥ 0`, `P(L) ≥ 0`,
`9 - 4 L ≥ 0`. -/
lemma quadPolyTwo_mono {b B L : ℝ} (hB : b ≤ B) (hL : 0 ≤ L)
    (hP : 0 ≤ slopeQuadP L) (h94 : 0 ≤ 9 - 4 * L) :
    quadPolyTwo B L ≤ quadPolyTwo b L := by
  have h1 : 0 ≤ B - b := by linarith
  have h2 : 0 ≤ L * slopeQuadP L := mul_nonneg hL hP
  have h3 : 0 ≤ L ^ 3 := by positivity
  have h4 : 0 ≤ B + b := by linarith
  have h5 : 0 ≤ (B - b) * (L * slopeQuadP L) := mul_nonneg h1 h2
  have h6 : 0 ≤ (B - b) * (B + b) * L ^ 3 * (9 - 4 * L) :=
    mul_nonneg (mul_nonneg (mul_nonneg h1 h4) h3) h94
  have hid : quadPolyTwo b L - quadPolyTwo B L
      = (B - b) * (L * slopeQuadP L) + (B - b) * (B + b) * L ^ 3 * (9 - 4 * L) := by
    unfold quadPolyTwo slopeQuadP
    ring
  rw [hid]
  exact add_nonneg h5 h6

/-- A quartic that is written in the shifted variable `t = L - L0` with a
nonpositive leading coefficient is bounded below by its constant term on
`[L0, L0 + h]`, provided the folded coefficient `a₃ + a₄ h` is nonnegative.
Indeed `a₄ t⁴ ≥ a₄ h t³` for `0 ≤ t ≤ h`. -/
lemma quadPolyTwo_pos_of_expansion {b L : ℝ} {L0 h : ℝ} (a0 a1 a2 a3 a4 : ℝ)
    (hL0 : L0 ≤ L) (hL1 : L ≤ L0 + h) (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2)
    (h4 : a4 ≤ 0) (h3 : 0 ≤ a3 + a4 * h)
    (hexp : quadPolyTwo b L
      = a0 + a1 * (L - L0) + a2 * (L - L0) ^ 2 + a3 * (L - L0) ^ 3 + a4 * (L - L0) ^ 4) :
    0 < quadPolyTwo b L := by
  have ht0 : 0 ≤ L - L0 := by linarith
  have hth : L - L0 ≤ h := by linarith
  have hp3 : 0 ≤ (L - L0) ^ 3 := by positivity
  have hp4 : (L - L0) ^ 4 ≤ h * (L - L0) ^ 3 := by
    have hx := mul_le_mul_of_nonneg_right hth hp3
    nlinarith [hx]
  have hfold : a4 * (L - L0) ^ 4 ≥ a4 * (h * (L - L0) ^ 3) := by
    have hx := mul_le_mul_of_nonpos_right h4 hp4
    nlinarith [hx]
  have hA : 0 ≤ a1 * (L - L0) := mul_nonneg h1 ht0
  have hB : 0 ≤ a2 * (L - L0) ^ 2 := mul_nonneg h2 (by positivity)
  have hC : 0 ≤ (a3 + a4 * h) * (L - L0) ^ 3 := mul_nonneg h3 hp3
  have hD : 0 ≤ a3 * (L - L0) ^ 3 + a4 * (L - L0) ^ 4 := by nlinarith [hfold, hC]
  rw [hexp]
  nlinarith [hA, hB, hD, h0]

/-- The same estimate for a quartic whose coefficients are all nonnegative. -/
lemma quadPolyTwo_pos_of_expansion_nonneg {b L : ℝ} {L0 : ℝ} (a0 a1 a2 a3 a4 : ℝ)
    (hL0 : L0 ≤ L) (h0 : 0 < a0) (h1 : 0 ≤ a1) (h2 : 0 ≤ a2) (h3 : 0 ≤ a3)
    (h4 : 0 ≤ a4)
    (hexp : quadPolyTwo b L
      = a0 + a1 * (L - L0) + a2 * (L - L0) ^ 2 + a3 * (L - L0) ^ 3 + a4 * (L - L0) ^ 4) :
    0 < quadPolyTwo b L := by
  have ht0 : 0 ≤ L - L0 := by linarith
  have hA : 0 ≤ a1 * (L - L0) := mul_nonneg h1 ht0
  have hB : 0 ≤ a2 * (L - L0) ^ 2 := mul_nonneg h2 (by positivity)
  have hC : 0 ≤ a3 * (L - L0) ^ 3 := mul_nonneg h3 (by positivity)
  have hD : 0 ≤ a4 * (L - L0) ^ 4 := mul_nonneg h4 (by positivity)
  rw [hexp]
  nlinarith [hA, hB, hC, hD, h0]
