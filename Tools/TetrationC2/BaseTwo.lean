import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs
import Tools.TetrationC2.Positivity

/-!
# The generator at base `2`

This module assembles the pieces that the base-2 positivity certificate
(`Tools.TetrationC2.Positivity`) makes available into the statements that the
global extension needs at base `2`.

* The hypotheses of the seam theorems hold at base `2`: `log 2 ≠ 0`,
  `1 - 2 (log 2)² ≠ 0`, the signs of `A`, `B`, `C`, a positive discriminant,
  and the compatibility condition `C2SlopeCond` for the physical slope.
* Consequently both C¹ seams and both C² seams hold at base `2`.
* The lower logarithmic branch `y ↦ log (f (y + 1)) / L` is a genuine
  logarithm on `(-2, -1]`, because the generator is positive there; it has the
  claimed first and second derivatives, and it joins the generator at
  `y = -1` with matching value, first derivative and second derivative.

What is *not* proved here is the global C² regularity of the spliced function
`tetGlobal`: the tower shifts above `1` still have to be glued at every
integer boundary.  See `README.md`.
-/

namespace Tools.TetrationC2

namespace BaseTwo

/-- The generator at base `2` with the physical slope. -/
noncomputable abbrev f : ℝ → ℝ := tet6 2 (Real.log 2) (physSlope 2 (Real.log 2))

/-- The first derivative of `f`. -/
noncomputable abbrev f' : ℝ → ℝ := tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2))

/-- The second derivative of `f`. -/
noncomputable abbrev f'' : ℝ → ℝ :=
  tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2))

/-- `log 2` is positive. -/
theorem log_two_pos : (0 : ℝ) < Real.log 2 := by
  rcases log_two_bounds with ⟨hL0, _⟩
  linarith

/-- `log 2 ≠ 0`. -/
theorem log_two_ne : Real.log 2 ≠ 0 := ne_of_gt log_two_pos

/-- `1 - 2 (log 2)² > 0`. -/
theorem one_sub_two_log_sq_pos : (0 : ℝ) < 1 - 2 * (Real.log 2) ^ 2 := by
  rcases log_two_pow2_bounds with ⟨_, h2u⟩
  linarith

/-- `1 - 2 (log 2)² ≠ 0`. -/
theorem one_sub_two_log_sq_ne : (1 : ℝ) - 2 * (Real.log 2) ^ 2 ≠ 0 :=
  ne_of_gt one_sub_two_log_sq_pos

/-- The signs of the three coefficients of the compatibility quadratic at
base `2`. -/
theorem quad_signs_two :
    quadA 2 (Real.log 2) < 0 ∧ 0 < quadB 2 (Real.log 2) ∧ quadC 2 (Real.log 2) < 0 := by
  rcases quadA_two_bounds with ⟨_, hAu⟩
  rcases quadB_two_bounds with ⟨hBl, _⟩
  rcases quadC_two_bounds with ⟨_, hCu⟩
  refine ⟨?_, ?_, ?_⟩ <;> linarith

/-- The discriminant of the compatibility quadratic is positive at base `2`. -/
theorem quadDisc_pos_two : 0 < quadDisc 2 (Real.log 2) := by
  rcases disc_two_bounds with ⟨hDl, _⟩
  linarith

/-- The physical slope is the physical branch at base `2`. -/
theorem physSlope_is_physical_two :
    IsPhysicalBranch 2 (Real.log 2) (physSlope 2 (Real.log 2)) :=
  physSlope_is_physical 2 (Real.log 2) quad_signs_two.1 quad_signs_two.2.1 quad_signs_two.2.2
    quadDisc_pos_two

/-- The compatibility condition holds at base `2` with the physical slope. -/
theorem c2SlopeCond_two : C2SlopeCond 2 (Real.log 2) (physSlope 2 (Real.log 2)) :=
  (c2SlopeCond_iff_quadPoly 2 (Real.log 2) (physSlope 2 (Real.log 2))).mpr
    physSlope_is_physical_two.1

/-- Both C¹ seams hold at base `2`. -/
theorem c1_seams_two :
    tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0 =
        Real.log 2 * tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1) ∧
      tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 1 =
        (2 * Real.log 2) * tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0 :=
  c1_seams 2 (Real.log 2) (physSlope 2 (Real.log 2)) log_two_ne

/-- Both C² seams hold at base `2`. -/
theorem c2_seams_two :
    tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0 =
        (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) ^ 2 +
          Real.log 2 * tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1) ∧
      tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) 1 =
        2 * (Real.log 2) ^ 2 * (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) ^ 2 +
          2 * Real.log 2 * tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0 :=
  c2_seams 2 (Real.log 2) (physSlope 2 (Real.log 2)) log_two_ne one_sub_two_log_sq_ne
    c2SlopeCond_two

/-- The generator is positive on `(-1, 1]` at base `2`. -/
theorem f_pos (y : ℝ) (hy : -1 < y) (hy1 : y ≤ 1) :
    0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) y :=
  tet6_pos_two y hy hy1

/-- The argument of the lower logarithmic branch is positive on `(-2, -1]`;
this is what makes that branch a genuine logarithm. -/
theorem f_pos_lower (y : ℝ) (hy : -2 < y) (hy1 : y ≤ -1) :
    0 < tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) (y + 1) := by
  have h := f_pos (y + 1) (by linarith) (by linarith)
  exact h

/-- The lower logarithmic branch has the claimed first derivative at base `2`. -/
theorem lowerLogExt_hasDerivAt_two (y : ℝ) (hy : -2 < y) (hy1 : y ≤ -1) :
    HasDerivAt (GlobalRegularity.lowerLogExt
        (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2))
      (GlobalRegularity.lowerLogExtDeriv
        (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2) y) := by
  refine GlobalRegularity.lowerLogExt_hasDerivAt (f := f) (f' := f') (L := Real.log 2)
    (y := y) ?_ ?_ log_two_ne
  · exact tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) (y + 1)
  · intro hcontra
    exact (ne_of_gt (f_pos_lower y hy hy1)) hcontra.symm

/-- The lower logarithmic branch has the claimed second derivative at base
`2`. -/
theorem lowerLogExtDeriv_hasDerivAt_two (y : ℝ) (hy : -2 < y) (hy1 : y ≤ -1) :
    HasDerivAt (GlobalRegularity.lowerLogExtDeriv
        (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2))
      (GlobalRegularity.lowerLogExtDeriv2
        (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2) y) := by
  refine GlobalRegularity.lowerLogExtDeriv_hasDerivAt (f := f) (f' := f') (f'' := f'')
    (L := Real.log 2) (y := y) ?_ ?_ ?_ log_two_ne
  · exact tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) (y + 1)
  · exact tet6Deriv_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) (y + 1)
  · intro hcontra
    exact (ne_of_gt (f_pos_lower y hy hy1)) hcontra.symm

/-- At base `2` the lower logarithmic branch joins the generator at `y = -1`:
value, first derivative and second derivative all agree. -/
theorem lower_seam_two :
    GlobalRegularity.lowerLogExt (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
        (Real.log 2) (-1) = tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1) ∧
      GlobalRegularity.lowerLogExtDeriv (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
          (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2) (-1) =
        tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1) ∧
      GlobalRegularity.lowerLogExtDeriv2 (tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)))
          (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)))
          (tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2))) (Real.log 2) (-1) =
        tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · exact GlobalRegularity.lower_seam_C0 (f := f) (L := Real.log 2)
      (tet6_zero 2 (Real.log 2) (physSlope 2 (Real.log 2)))
      (tet6_neg_one 2 (Real.log 2) (physSlope 2 (Real.log 2)))
  · exact GlobalRegularity.lower_seam_C1 (f := f) (f' := f') (L := Real.log 2) log_two_ne
      (tet6_zero 2 (Real.log 2) (physSlope 2 (Real.log 2))) c1_seams_two.1
  · exact GlobalRegularity.lower_seam_C2 (f := f) (f' := f') (f'' := f'') (L := Real.log 2)
      log_two_ne (tet6_zero 2 (Real.log 2) (physSlope 2 (Real.log 2))) c2_seams_two.1

end BaseTwo

#print axioms BaseTwo.c1_seams_two
#print axioms BaseTwo.c2_seams_two
#print axioms BaseTwo.lowerLogExt_hasDerivAt_two
#print axioms BaseTwo.lowerLogExtDeriv_hasDerivAt_two
#print axioms BaseTwo.lower_seam_two

end Tools.TetrationC2
