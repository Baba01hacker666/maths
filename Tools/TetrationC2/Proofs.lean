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

/-! ### The slope quadratic: collected form, discriminant, physical branch -/

set_option maxHeartbeats 2000000 in
/-- The C² compatibility condition is exactly the vanishing of the collected
quadratic `quadPoly`. -/
theorem c2SlopeCond_iff_quadPoly (b L a1 : ℝ) :
    C2SlopeCond b L a1 ↔ quadPoly b L a1 = 0 := by
  unfold C2SlopeCond quadPoly quadA quadB quadC
  constructor <;> intro h
  · linear_combination h
  · linear_combination h

/-- Key algebraic identity: `Δ = (2 A x₀ + B)² - 4 A Q(x₀)`. -/
theorem disc_eq_witness (b L x0 : ℝ) :
    quadDisc b L = (2 * quadA b L * x0 + quadB b L) ^ 2 - 4 * quadA b L * quadPoly b L x0 := by
  unfold quadDisc quadPoly
  ring

/-- Nonnegativity of the discriminant from a sign-change witness `x₀`: if
`A < 0` and `Q(x₀) ≥ 0`, then `Δ ≥ 0`. -/
theorem disc_nonneg_of_witness (b L x0 : ℝ) (hA : quadA b L < 0)
    (hx0 : 0 ≤ quadPoly b L x0) :
    0 ≤ quadDisc b L := by
  rw [disc_eq_witness b L x0]
  have h1 : 0 ≤ (2 * quadA b L * x0 + quadB b L) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ -4 * quadA b L * quadPoly b L x0 := by nlinarith
  linarith

set_option maxHeartbeats 2000000 in
/-- The explicit root `(-B + √Δ)/(2A)` is the physical branch when the
quadratic has positive discriminant and the coefficient signs are
`A < 0`, `B > 0`, `C < 0`. -/
theorem physSlope_is_physical (b L : ℝ)
    (hA : quadA b L < 0) (hB : 0 < quadB b L) (hC : quadC b L < 0)
    (hdisc : 0 < quadDisc b L) :
    IsPhysicalBranch b L (physSlope b L) := by
  have hAne : quadA b L ≠ 0 := ne_of_lt hA
  have hsq : Real.sqrt (quadDisc b L) ^ 2 = quadDisc b L := Real.sq_sqrt (le_of_lt hdisc)
  have hs_pos : 0 < Real.sqrt (quadDisc b L) := Real.sqrt_pos.mpr hdisc
  have hD_lt_B2 : quadDisc b L < (quadB b L) ^ 2 := by
    unfold quadDisc
    nlinarith
  have hs_lt_B : Real.sqrt (quadDisc b L) < quadB b L :=
    (Real.sqrt_lt (le_of_lt hdisc) (le_of_lt hB)).2 hD_lt_B2
  refine ⟨?_, ?_, ?_⟩
  · unfold physSlope quadPoly
    unfold quadDisc at hsq ⊢
    field_simp [hAne]
    rw [show quadB b L ^ 2 - quadA b L * 4 * quadC b L =
      quadB b L ^ 2 - 4 * quadA b L * quadC b L by ring]
    linear_combination hsq
  · unfold physSlope
    exact div_pos_of_neg_of_neg (by linarith) (by linarith)
  · unfold physSlope
    field_simp [hAne]
    nlinarith

set_option maxHeartbeats 2000000 in
/-- The physical-branch predicate determines the slope uniquely: when `A < 0`,
any `a₁` satisfying `IsPhysicalBranch` equals `physSlope`. -/
theorem eq_physSlope_of_isPhysicalBranch (b L a1 : ℝ) (hA : quadA b L < 0)
    (h : IsPhysicalBranch b L a1) :
    a1 = physSlope b L := by
  obtain ⟨hroot, hpos, hside⟩ := h
  have hAne : quadA b L ≠ 0 := ne_of_lt hA
  have hsq : (2 * quadA b L * a1 + quadB b L) ^ 2 = quadDisc b L := by
    unfold quadDisc
    unfold quadPoly at hroot
    linear_combination (4 * quadA b L) * hroot
  have hsqrt : Real.sqrt (quadDisc b L) = 2 * quadA b L * a1 + quadB b L := by
    rw [← hsq]
    exact Real.sqrt_sq (le_of_lt hside)
  unfold physSlope
  rw [hsqrt]
  field_simp [hAne]
  ring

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

/-! ### Global extension scaffolding

Definitions live in `Defs.lean` under `Tools.TetrationC2.GlobalRegularity`.
Here we prove the two-sided gluing principle, the lower logarithmic seam
identities, the derivatives of the lower branch, and the unfolding lemmas for
the generic tower shifts and for `tetGlobal`.
-/

namespace GlobalRegularity

/-- Two-sided C¹ gluing lemma across a boundary point `c`: if `F` agrees with a
left branch and a right branch that share the same derivative at `c`, then `F`
is differentiable at `c` with that derivative. -/
theorem hasDerivAt_piecewise_of_glue {gL gR F : ℝ → ℝ} {c d0 : ℝ}
    (hFL : ∀ x ≤ c, F x = gL x)
    (hFR : ∀ x ≥ c, F x = gR x)
    (hgL : HasDerivAt gL d0 c)
    (hgR : HasDerivAt gR d0 c) :
    HasDerivAt F d0 c := by
  have hleft : HasDerivWithinAt F d0 (Set.Iic c) c := by
    refine (hgL.hasDerivWithinAt).congr (fun x hx => hFL x hx) (hFL c le_rfl)
  have hright : HasDerivWithinAt F d0 (Set.Ici c) c := by
    refine (hgR.hasDerivWithinAt).congr (fun x hx => hFR x hx) (hFR c le_rfl)
  have hunion := hleft.union hright
  rwa [Set.Iic_union_Ici, hasDerivWithinAt_univ] at hunion

/-- C⁰ matching at `y = -1` between the lower logarithmic branch and `f`. -/
theorem lower_seam_C0 {f : ℝ → ℝ} {L : ℝ} (hf0 : f 0 = 1) (hfm1 : f (-1) = 0) :
    lowerLogExt f L (-1) = f (-1) := by
  unfold lowerLogExt
  norm_num [hf0, hfm1]

/-- C¹ matching at `y = -1` between the lower logarithmic branch and `f`. -/
theorem lower_seam_C1 {f f' : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0) (hf0 : f 0 = 1)
    (hc1 : f' 0 = L * f' (-1)) :
    lowerLogExtDeriv f f' L (-1) = f' (-1) := by
  unfold lowerLogExtDeriv
  norm_num [hf0, hc1]
  field_simp [hL]

/-- C² matching at `y = -1` between the lower logarithmic branch and `f`. -/
theorem lower_seam_C2 {f f' f'' : ℝ → ℝ} {L : ℝ} (hL : L ≠ 0) (hf0 : f 0 = 1)
    (hc2 : f'' 0 = (f' 0) ^ 2 + L * f'' (-1)) :
    lowerLogExtDeriv2 f f' f'' L (-1) = f'' (-1) := by
  unfold lowerLogExtDeriv2
  norm_num [hf0, hc2]
  field_simp [hL]

/-- The lower logarithmic branch has the claimed first derivative wherever `f`
is differentiable at `y + 1` and nonzero there. -/
theorem lowerLogExt_hasDerivAt {f f' : ℝ → ℝ} {L y : ℝ}
    (hf : HasDerivAt f (f' (y + 1)) (y + 1)) (hne : f (y + 1) ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (lowerLogExt f L) (lowerLogExtDeriv f f' L y) y := by
  have h1 : HasDerivAt (fun t : ℝ => f (t + 1)) (f' (y + 1)) y :=
    hf.comp_add_const y 1
  have h2 : HasDerivAt (fun t : ℝ => Real.log (f (t + 1))) (f' (y + 1) / f (y + 1)) y :=
    h1.log hne
  have h3 : HasDerivAt (fun t : ℝ => Real.log (f (t + 1)) / L)
      ((f' (y + 1) / f (y + 1)) / L) y :=
    h2.div_const L
  have hderiv : (f' (y + 1) / f (y + 1)) / L = lowerLogExtDeriv f f' L y := by
    unfold lowerLogExtDeriv
    field_simp [hL, hne]
  rw [hderiv] at h3
  unfold lowerLogExt
  exact h3

/-- The lower logarithmic branch has the claimed second derivative wherever `f`
is twice differentiable at `y + 1` and nonzero there. -/
theorem lowerLogExtDeriv_hasDerivAt {f f' f'' : ℝ → ℝ} {L y : ℝ}
    (hf : HasDerivAt f (f' (y + 1)) (y + 1))
    (hf' : HasDerivAt f' (f'' (y + 1)) (y + 1))
    (hne : f (y + 1) ≠ 0) (hL : L ≠ 0) :
    HasDerivAt (lowerLogExtDeriv f f' L) (lowerLogExtDeriv2 f f' f'' L y) y := by
  have h1 : HasDerivAt (fun t : ℝ => f (t + 1)) (f' (y + 1)) y :=
    hf.comp_add_const y 1
  have h1' : HasDerivAt (fun t : ℝ => f' (t + 1)) (f'' (y + 1)) y :=
    hf'.comp_add_const y 1
  have hq : HasDerivAt (fun t : ℝ => f' (t + 1) / (L * f (t + 1)))
      ((f'' (y + 1) * (L * f (y + 1)) - f' (y + 1) * (L * f' (y + 1))) /
        (L * f (y + 1)) ^ 2) y :=
    h1'.fun_div (h1.const_mul L) (mul_ne_zero hL hne)
  have hderiv :
      (f'' (y + 1) * (L * f (y + 1)) - f' (y + 1) * (L * f' (y + 1))) /
          (L * f (y + 1)) ^ 2 = lowerLogExtDeriv2 f f' f'' L y := by
    unfold lowerLogExtDeriv2
    field_simp [hL, hne]
  rw [hderiv] at hq
  unfold lowerLogExtDeriv
  exact hq

@[simp] theorem tetShift_zero (f : ℝ → ℝ) (L y : ℝ) : tetShift f L 0 y = f y := rfl

@[simp] theorem tetShift_succ (f : ℝ → ℝ) (L : ℝ) (n : ℕ) (y : ℝ) :
    tetShift f L (n + 1) y = Real.exp (L * tetShift f L n y) := rfl

@[simp] theorem tetShiftDeriv_zero (f f' : ℝ → ℝ) (L y : ℝ) :
    tetShiftDeriv f f' L 0 y = f' y := rfl

@[simp] theorem tetShiftDeriv_succ (f f' : ℝ → ℝ) (L : ℝ) (n : ℕ) (y : ℝ) :
    tetShiftDeriv f f' L (n + 1) y =
      Real.exp (L * tetShift f L n y) * (L * tetShiftDeriv f f' L n y) := rfl

@[simp] theorem tetShiftDeriv2_zero (f f' f'' : ℝ → ℝ) (L y : ℝ) :
    tetShiftDeriv2 f f' f'' L 0 y = f'' y := rfl

@[simp] theorem tetShiftDeriv2_succ (f f' f'' : ℝ → ℝ) (L : ℝ) (n : ℕ) (y : ℝ) :
    tetShiftDeriv2 f f' f'' L (n + 1) y =
      Real.exp (L * tetShift f L n y) *
        (L ^ 2 * (tetShiftDeriv f f' L n y) ^ 2 + L * tetShiftDeriv2 f f' f'' L n y) := rfl

/-- Value of `tetGlobal` below `-1`. -/
@[simp] theorem tetGlobal_of_lt_neg_one {f : ℝ → ℝ} {L y : ℝ} (h : y < -1) :
    tetGlobal f L y = lowerLogExt f L y := by
  unfold tetGlobal
  rw [ite_eq_left h]

/-- Value of `tetGlobal` on `[-1, 1]`. -/
@[simp] theorem tetGlobal_of_mem {f : ℝ → ℝ} {L y : ℝ} (h1 : ¬ y < -1) (h2 : y ≤ 1) :
    tetGlobal f L y = f y := by
  unfold tetGlobal
  rw [ite_eq_right h1, ite_eq_left h2]

/-- Value of `tetGlobal` above `1`. -/
@[simp] theorem tetGlobal_of_gt_one {f : ℝ → ℝ} {L y : ℝ} (h : 1 < y) :
    tetGlobal f L y = tetShift f L (Int.toNat ⌊y⌋) (y - (Int.toNat ⌊y⌋ : ℝ)) := by
  have h1 : ¬ y < -1 := by linarith
  have h2 : ¬ y ≤ 1 := by linarith
  unfold tetGlobal
  rw [ite_eq_right h1, ite_eq_right h2]

end GlobalRegularity

#print axioms anchors
#print axioms c1_seams
#print axioms c2_seams
#print axioms derivatives
#print axioms tower_glue
#print axioms physSlope_is_physical
#print axioms eq_physSlope_of_isPhysicalBranch
#print axioms GlobalRegularity.hasDerivAt_piecewise_of_glue
#print axioms GlobalRegularity.lower_seam_C2
#print axioms GlobalRegularity.lowerLogExtDeriv_hasDerivAt

end Tools.TetrationC2
