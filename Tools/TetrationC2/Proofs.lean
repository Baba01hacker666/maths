import Mathlib
import Tools.TetrationC2.Defs

/-!
# TetrationC2 proofs

The proofs below check the `tet6` anchors and C¹/C² seams, the derivatives of
`tet6`, and the seam matching of the recursive tower shifts at every integer
boundary.  They do **not** prove existence of a global C² function on all of ℝ,
nor agreement with Kneser tetration; see `README.md` for the precise scope.
-/

namespace Tools.TetrationC2

/-- Clearing the denominator in the definition of `a₂`. -/
lemma a2_mul_den (b L a1 : ℝ) (hbL2 : 1 - b * L ^ 2 ≠ 0) :
    2 * (1 - b * L ^ 2) * a2 b L a1 =
      (1 + b * L ^ 3) * a1 ^ 2 - (7 + 16 * L + 7 * b * L ^ 2) * a1 + 15 * b * L := by
  unfold a2
  field_simp [hbL2]

/-- The compatibility condition rewritten as a linear relation for `a₂`. -/
lemma slope_relation (b L a1 : ℝ) (hbL2 : 1 - b * L ^ 2 ≠ 0)
    (hquad : C2SlopeCond b L a1) :
    (2 - 8 * L) * a2 b L a1 =
      a1 ^ 2 + (b * L ^ 2 - 8 * L - 8) * a1 + 3 * L * (16 - 3 * b) / 2 := by
  have hP := a2_mul_den b L a1 hbL2
  unfold C2SlopeCond at hquad
  rw [← hP] at hquad
  have h : (1 - b * L ^ 2) *
      ((2 - 8 * L) * a2 b L a1 -
        (a1 ^ 2 + (b * L ^ 2 - 8 * L - 8) * a1 + 3 * L * (16 - 3 * b) / 2)) = 0 := by
    convert hquad using 1
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hbL2)

/-- A denominator-cleared form of `f_b''(-1)`, used for the lower C² seam. -/
lemma L_mul_tet6Deriv2_neg_one (b L a1 : ℝ) (hL : L ≠ 0) :
    L * tet6Deriv2 b L a1 (-1) =
      8 * L * a2 b L a1 + (b * L ^ 2 - 8 * L - 8) * a1 + 24 * L - 9 * b * L / 2 := by
  unfold tet6Deriv2 a3 a4 a5 a6
  field_simp [hL]
  ring

/-- A denominator-cleared identity relating the upper C² seam to `C2SlopeCond`. -/
lemma upper_identity (b L a1 : ℝ) (hL : L ≠ 0) (hbL2 : 1 - b * L ^ 2 ≠ 0) :
    L * (1 - b * L ^ 2) *
      (tet6Deriv2 b L a1 1 -
        (b * L ^ 2 * (tet6Deriv b L a1 0) ^ 2 + b * L * tet6Deriv2 b L a1 0)) =
      - ((1 - 4 * L) *
            ((1 + b * L ^ 3) * a1 ^ 2 - (7 + 16 * L + 7 * b * L ^ 2) * a1 + 15 * b * L) -
          (1 - b * L ^ 2) *
            (a1 ^ 2 + (b * L ^ 2 - 8 * L - 8) * a1 + 3 * L * (16 - 3 * b) / 2)) := by
  simp only [tet6Deriv, tet6Deriv2, a2, a3, a4, a5, a6]
  have hbL2' : 1 - L ^ 2 * b ≠ 0 := by rwa [mul_comm] at hbL2
  field_simp [hL, hbL2, hbL2']
  ring

/-- Anchor 1: `f_b(-1) = 0`. -/
theorem tet6_neg_one (b L a1 : ℝ) : tet6 b L a1 (-1) = 0 := by
  unfold tet6 a3 a4
  ring

/-- Anchor 2: `f_b(0) = 1`. -/
theorem tet6_zero (b L a1 : ℝ) : tet6 b L a1 0 = 1 := by
  unfold tet6
  ring

/-- Anchor 3: `f_b(1) = b`. -/
theorem tet6_one (b L a1 : ℝ) : tet6 b L a1 1 = b := by
  unfold tet6 a3 a4
  ring

/-- C¹ seam 1 (lower): `f_b'(0) = L * f_b'(-1)`. -/
theorem c1_lower (b L a1 : ℝ) (hL : L ≠ 0) :
    tet6Deriv b L a1 0 = L * tet6Deriv b L a1 (-1) := by
  unfold tet6Deriv a3 a4 a5 a6
  field_simp [hL]
  ring

/-- C¹ seam 2 (upper): `f_b'(1) = (b * L) * f_b'(0)`. -/
theorem c1_upper (b L a1 : ℝ) (hL : L ≠ 0) :
    tet6Deriv b L a1 1 = (b * L) * tet6Deriv b L a1 0 := by
  unfold tet6Deriv a3 a4 a5 a6
  field_simp [hL]
  ring

/-- C² seam 1 (lower): `f_b''(0) = (f_b'(0))² + L * f_b''(-1)`. -/
theorem c2_lower (b L a1 : ℝ) (hL : L ≠ 0) (hbL2 : 1 - b * L ^ 2 ≠ 0)
    (hquad : C2SlopeCond b L a1) :
    tet6Deriv2 b L a1 0 = (tet6Deriv b L a1 0) ^ 2 + L * tet6Deriv2 b L a1 (-1) := by
  have hrel := slope_relation b L a1 hbL2 hquad
  have hneg := L_mul_tet6Deriv2_neg_one b L a1 hL
  rw [hneg]
  simp only [tet6Deriv, tet6Deriv2]
  linear_combination hrel

/-- C² seam 2 (upper): `f_b''(1) = b * L² * (f_b'(0))² + b * L * f_b''(0)`. -/
theorem c2_upper (b L a1 : ℝ) (hL : L ≠ 0) (hbL2 : 1 - b * L ^ 2 ≠ 0)
    (hquad : C2SlopeCond b L a1) :
    tet6Deriv2 b L a1 1 =
      b * L ^ 2 * (tet6Deriv b L a1 0) ^ 2 + b * L * tet6Deriv2 b L a1 0 := by
  have hG : L * (1 - b * L ^ 2) *
      (tet6Deriv2 b L a1 1 -
        (b * L ^ 2 * (tet6Deriv b L a1 0) ^ 2 + b * L * tet6Deriv2 b L a1 0)) = 0 := by
    rw [upper_identity b L a1 hL hbL2]
    unfold C2SlopeCond at hquad
    rw [hquad]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hG).resolve_left (mul_ne_zero hL hbL2))

/-- Formal first derivative of `tet6` on ℝ. -/
theorem tet6_hasDerivAt (b L a1 y : ℝ) :
    HasDerivAt (tet6 b L a1) (tet6Deriv b L a1 y) y := by
  unfold tet6 tet6Deriv
  have h1 : HasDerivAt (fun t : ℝ => 1 + a1 * t) a1 y := by
    simpa using ((hasDerivAt_id y).const_mul a1).const_add 1
  have h2 : HasDerivAt (fun t : ℝ => a2 b L a1 * t ^ 2) (2 * a2 b L a1 * y) y := by
    convert ((hasDerivAt_pow 2 y).const_mul (a2 b L a1)) using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => a3 b L a1 * t ^ 3) (3 * a3 b L a1 * y ^ 2) y := by
    convert ((hasDerivAt_pow 3 y).const_mul (a3 b L a1)) using 1
    ring
  have h4 : HasDerivAt (fun t : ℝ => a4 b L a1 * t ^ 4) (4 * a4 b L a1 * y ^ 3) y := by
    convert ((hasDerivAt_pow 4 y).const_mul (a4 b L a1)) using 1
    ring
  have h5 : HasDerivAt (fun t : ℝ => a5 b L a1 * t ^ 5) (5 * a5 b L a1 * y ^ 4) y := by
    convert ((hasDerivAt_pow 5 y).const_mul (a5 b L a1)) using 1
    ring
  have h6 : HasDerivAt (fun t : ℝ => a6 b L a1 * t ^ 6) (6 * a6 b L a1 * y ^ 5) y := by
    convert ((hasDerivAt_pow 6 y).const_mul (a6 b L a1)) using 1
    ring
  convert (((((h1.add h2).add h3).add h4).add h5).add h6) using 1

/-- Formal second derivative of `tet6` on ℝ. -/
theorem tet6Deriv_hasDerivAt (b L a1 y : ℝ) :
    HasDerivAt (tet6Deriv b L a1) (tet6Deriv2 b L a1 y) y := by
  unfold tet6Deriv tet6Deriv2
  have h1 : HasDerivAt (fun t : ℝ => a1 + 2 * a2 b L a1 * t) (2 * a2 b L a1) y := by
    simpa using ((hasDerivAt_id y).const_mul (2 * a2 b L a1)).const_add a1
  have h2 : HasDerivAt (fun t : ℝ => 3 * a3 b L a1 * t ^ 2) (6 * a3 b L a1 * y) y := by
    convert ((hasDerivAt_pow 2 y).const_mul (3 * a3 b L a1)) using 1
    ring
  have h3 : HasDerivAt (fun t : ℝ => 4 * a4 b L a1 * t ^ 3) (12 * a4 b L a1 * y ^ 2) y := by
    convert ((hasDerivAt_pow 3 y).const_mul (4 * a4 b L a1)) using 1
    ring
  have h4 : HasDerivAt (fun t : ℝ => 5 * a5 b L a1 * t ^ 4) (20 * a5 b L a1 * y ^ 3) y := by
    convert ((hasDerivAt_pow 4 y).const_mul (5 * a5 b L a1)) using 1
    ring
  have h5 : HasDerivAt (fun t : ℝ => 6 * a6 b L a1 * t ^ 5) (30 * a6 b L a1 * y ^ 4) y := by
    convert ((hasDerivAt_pow 5 y).const_mul (6 * a6 b L a1)) using 1
    ring
  convert ((((h1.add h2).add h3).add h4).add h5) using 1

namespace InfiniteTowerGluing

/-- First derivative of every integer-height shift. -/
theorem tetShift_hasDerivAt (b L a1 : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (tetShift b L a1 n) (tetShiftDeriv b L a1 n y) y := by
  induction n with
  | zero => exact tet6_hasDerivAt b L a1 y
  | succ n ih =>
    simp only [tetShift, tetShiftDeriv]
    simpa [mul_comm] using (ih.const_mul L).exp

/-- Second derivative of every integer-height shift. -/
theorem tetShiftDeriv_hasDerivAt (b L a1 : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (tetShiftDeriv b L a1 n) (tetShiftDeriv2 b L a1 n y) y := by
  induction n with
  | zero => exact tet6Deriv_hasDerivAt b L a1 y
  | succ n ih =>
    simp only [tetShiftDeriv, tetShiftDeriv2]
    have h_exp : HasDerivAt (fun t => Real.exp (L * tetShift b L a1 n t))
        (Real.exp (L * tetShift b L a1 n y) * (L * tetShiftDeriv b L a1 n y)) y := by
      simpa [mul_comm] using ((tetShift_hasDerivAt b L a1 n y).const_mul L).exp
    have h_lin : HasDerivAt (fun t => L * tetShiftDeriv b L a1 n t)
        (L * tetShiftDeriv2 b L a1 n y) y := ih.const_mul L
    convert h_exp.mul h_lin using 1
    ring

/-- Global C⁰ seam: values agree across every integer boundary `n → n + 1`. -/
theorem global_C0_glue (b L a1 : ℝ) (hb : 0 < b) (hL : L = Real.log b) (n : ℕ) :
    tetShift b L a1 (n + 1) 0 = tetShift b L a1 n 1 := by
  induction n with
  | zero =>
    simp only [tetShift, tet6_zero, tet6_one, mul_one, hL]
    exact Real.exp_log hb
  | succ n ih =>
    simp only [tetShift]
    have h : Real.exp (L * tetShift b L a1 n 0) = tetShift b L a1 n 1 := by
      simpa only [tetShift] using ih
    rw [h]

/-- Global C¹ seam: first derivatives agree across every integer boundary `n → n + 1`. -/
theorem global_C1_glue (b L a1 : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (hL_ne : L ≠ 0) (n : ℕ) :
    tetShiftDeriv b L a1 (n + 1) 0 = tetShiftDeriv b L a1 n 1 := by
  induction n with
  | zero =>
    simp only [tetShiftDeriv, tetShift, tet6_zero]
    have hexp : Real.exp (L * 1) = b := by rw [mul_one, hL]; exact Real.exp_log hb
    rw [hexp, c1_upper b L a1 hL_ne]
    simp only [tet6Deriv]
    ring
  | succ n ih =>
    simp only [tetShiftDeriv]
    have h : Real.exp (L * tetShift b L a1 n 0) * (L * tetShiftDeriv b L a1 n 0) =
        tetShiftDeriv b L a1 n 1 := by
      simpa only [tetShiftDeriv] using ih
    rw [h, global_C0_glue b L a1 hb hL n]

/-- Global C² seam: second derivatives agree across every integer boundary `n → n + 1`. -/
theorem global_C2_glue (b L a1 : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (hL_ne : L ≠ 0) (hbL2 : 1 - b * L ^ 2 ≠ 0) (hquad : C2SlopeCond b L a1) (n : ℕ) :
    tetShiftDeriv2 b L a1 (n + 1) 0 = tetShiftDeriv2 b L a1 n 1 := by
  induction n with
  | zero =>
    simp only [tetShiftDeriv2, tetShift, tet6_zero]
    have hexp : Real.exp (L * 1) = b := by rw [mul_one, hL]; exact Real.exp_log hb
    rw [hexp, c2_upper b L a1 hL_ne hbL2 hquad]
    simp only [tetShiftDeriv]
    ring
  | succ n ih =>
    simp only [tetShiftDeriv2]
    have h : Real.exp (L * tetShift b L a1 n 0) *
        (L ^ 2 * (tetShiftDeriv b L a1 n 0) ^ 2 + L * tetShiftDeriv2 b L a1 n 0) =
        tetShiftDeriv2 b L a1 n 1 := by
      simpa only [tetShiftDeriv2] using ih
    rw [h, global_C0_glue b L a1 hb hL n, global_C1_glue b L a1 hb hL hL_ne n]

end InfiniteTowerGluing

open InfiniteTowerGluing

/-- The three C⁰ anchors hold for every `b`, `L`, and `a₁`. -/
theorem anchors : AnchorsStatement := by
  intro b L a1
  exact ⟨tet6_neg_one b L a1, tet6_zero b L a1, tet6_one b L a1⟩

/-- Both C¹ seams hold when `L ≠ 0`. -/
theorem c1_seams : C1SeamsStatement := by
  intro b L a1 hL
  exact ⟨c1_lower b L a1 hL, c1_upper b L a1 hL⟩

/-- Both C² seams hold under the stated nondegeneracy and compatibility hypotheses. -/
theorem c2_seams : C2SeamsStatement := by
  intro b L a1 hL hbL2 hquad
  exact ⟨c2_lower b L a1 hL hbL2 hquad, c2_upper b L a1 hL hbL2 hquad⟩

/-- `tet6` has the expected first and second derivatives. -/
theorem derivatives : DerivativeStatement := by
  intro b L a1
  exact ⟨fun y => tet6_hasDerivAt b L a1 y, fun y => tet6Deriv_hasDerivAt b L a1 y⟩

/-- Values, first derivatives, and second derivatives agree across every integer
boundary of the recursive tower shifts. -/
theorem tower_glue : TowerGlueStatement := by
  refine ⟨?_, ?_, ?_⟩
  · intro b L a1 hb hL n
    exact global_C0_glue b L a1 hb hL n
  · intro b L a1 hb hL hL_ne n
    exact global_C1_glue b L a1 hb hL hL_ne n
  · intro b L a1 hb hL hL_ne hbL2 hquad n
    exact global_C2_glue b L a1 hb hL hL_ne hbL2 hquad n

#print axioms anchors
#print axioms c1_seams
#print axioms c2_seams
#print axioms derivatives
#print axioms tower_glue

end Tools.TetrationC2
