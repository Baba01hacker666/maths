import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs
import Tools.TetrationC2.BaseTwo

/-!
# Gluing of the tower pieces of the global extension

The global extension `GlobalRegularity.tetGlobal` is spliced from three kinds
of pieces: the lower logarithmic branch on `(-2, -1)`, the generator on
`[-1, 1]`, and the tower pieces `tetShift f L n (y - n)` on `[n, n + 1]`.

For the spliced function to be globally C², the pieces have to agree in
value, in first derivative and in second derivative at every junction:

* at `y = -1` the lower logarithmic branch meets the generator — this is the
  lower seam, established in `Tools.TetrationC2.BaseTwo`;
* at `y = n + 1` the tower piece of height `n` meets the tower piece of
  height `n + 1` — this is what this module proves.

The tower pieces of `tetGlobal` are the *generic* shifts
`GlobalRegularity.tetShift f L n` (seeded with the generator `f`), so the
gluing is first proved for an arbitrary seed `f` under the natural
compatibility hypotheses, and only then instantiated at base `2`, where the
compatibility is exactly the C¹ and C² seams of the generator (`c1_upper` and
`c2_upper`).

# Main results

* `Tower.tetShift_glue_C0`, `Tower.tetShiftDeriv_glue_C1`,
  `Tower.tetShiftDeriv2_glue_C2`: the tower pieces of heights `n` and `n + 1`
  agree in value, in first derivative and in second derivative at the
  junction, for an arbitrary seed `f`.
* `BaseTwo.tower_glue_C0_two`, `tower_glue_C1_two`, `tower_glue_C2_two`: at
  base `2` the generator satisfies the three compatibility conditions.
* `BaseTwo.global_c2_junctions_two`: the spliced base-`2` construction is C²
  across every one of its junctions.

What is *not* proved here is that each piece is itself twice differentiable
as a function of `y`, and that the resulting second derivatives are
continuous; see `README.md`.
-/

namespace Tools.TetrationC2

namespace Tower

/-! ### The generic tower glue

The three statements below have the same shape: the piece of height `n + 1`
evaluated at the left endpoint of its interval agrees with the piece of
height `n` evaluated at the right endpoint of its interval, in value, in
first derivative and in second derivative. -/

/-- **C⁰ gluing of the tower pieces.**  If the seed satisfies
`f 1 = exp (L * f 0)`, the tower piece of height `n` and the tower piece of
height `n + 1` agree in value at the junction. -/
theorem tetShift_glue_C0 {f : ℝ → ℝ} {L : ℝ} (h : f 1 = Real.exp (L * f 0)) :
    ∀ n : ℕ, GlobalRegularity.tetShift f L (n + 1) 0 = GlobalRegularity.tetShift f L n 1 := by
  intro n
  induction n with
  | zero =>
      simp only [GlobalRegularity.tetShift_succ, GlobalRegularity.tetShift_zero]
      exact h.symm
  | succ n ih =>
      calc GlobalRegularity.tetShift f L ((n + 1) + 1) 0
          = Real.exp (L * GlobalRegularity.tetShift f L (n + 1) 0) :=
            GlobalRegularity.tetShift_succ f L (n + 1) 0
        _ = Real.exp (L * GlobalRegularity.tetShift f L n 1) := by rw [ih]
        _ = GlobalRegularity.tetShift f L (n + 1) 1 :=
            (GlobalRegularity.tetShift_succ f L n 1).symm

/-- **C¹ gluing of the tower pieces.**  If the seed and its first derivative
satisfy the value and derivative compatibility conditions, the tower pieces of
heights `n` and `n + 1` agree in first derivative at the junction. -/
theorem tetShiftDeriv_glue_C1 {f f' : ℝ → ℝ} {L : ℝ}
    (h0 : f 1 = Real.exp (L * f 0))
    (h1 : f' 1 = Real.exp (L * f 0) * (L * f' 0)) :
    ∀ n : ℕ, GlobalRegularity.tetShiftDeriv f f' L (n + 1) 0
      = GlobalRegularity.tetShiftDeriv f f' L n 1 := by
  intro n
  induction n with
  | zero =>
      simp only [GlobalRegularity.tetShiftDeriv_succ, GlobalRegularity.tetShiftDeriv_zero,
        GlobalRegularity.tetShift_zero]
      exact h1.symm
  | succ n ih =>
      have ih0 : GlobalRegularity.tetShift f L (n + 1) 0 = GlobalRegularity.tetShift f L n 1 :=
        tetShift_glue_C0 h0 n
      have ih1 : GlobalRegularity.tetShiftDeriv f f' L (n + 1) 0
          = GlobalRegularity.tetShiftDeriv f f' L n 1 := ih
      calc GlobalRegularity.tetShiftDeriv f f' L ((n + 1) + 1) 0
          = Real.exp (L * GlobalRegularity.tetShift f L (n + 1) 0) *
              (L * GlobalRegularity.tetShiftDeriv f f' L (n + 1) 0) :=
            GlobalRegularity.tetShiftDeriv_succ f f' L (n + 1) 0
        _ = Real.exp (L * GlobalRegularity.tetShift f L n 1) *
              (L * GlobalRegularity.tetShiftDeriv f f' L n 1) := by
              rw [ih0, ih1]
        _ = GlobalRegularity.tetShiftDeriv f f' L (n + 1) 1 :=
            (GlobalRegularity.tetShiftDeriv_succ f f' L n 1).symm

/-- **C² gluing of the tower pieces.**  If the seed, its first derivative and
its second derivative satisfy the value, derivative and second-derivative
compatibility conditions, the tower pieces of heights `n` and `n + 1` agree in
second derivative at the junction. -/
theorem tetShiftDeriv2_glue_C2 {f f' f'' : ℝ → ℝ} {L : ℝ}
    (h0 : f 1 = Real.exp (L * f 0))
    (h1 : f' 1 = Real.exp (L * f 0) * (L * f' 0))
    (h2 : f'' 1 = Real.exp (L * f 0) * (L ^ 2 * (f' 0) ^ 2 + L * f'' 0)) :
    ∀ n : ℕ, GlobalRegularity.tetShiftDeriv2 f f' f'' L (n + 1) 0
      = GlobalRegularity.tetShiftDeriv2 f f' f'' L n 1 := by
  intro n
  induction n with
  | zero =>
      simp only [GlobalRegularity.tetShiftDeriv2_succ, GlobalRegularity.tetShiftDeriv2_zero,
        GlobalRegularity.tetShiftDeriv_zero, GlobalRegularity.tetShift_zero]
      exact h2.symm
  | succ n ih =>
      have ih0 : GlobalRegularity.tetShift f L (n + 1) 0 = GlobalRegularity.tetShift f L n 1 :=
        tetShift_glue_C0 h0 n
      have ih1 : GlobalRegularity.tetShiftDeriv f f' L (n + 1) 0
          = GlobalRegularity.tetShiftDeriv f f' L n 1 := tetShiftDeriv_glue_C1 h0 h1 n
      have ih2 : GlobalRegularity.tetShiftDeriv2 f f' f'' L (n + 1) 0
          = GlobalRegularity.tetShiftDeriv2 f f' f'' L n 1 := ih
      calc GlobalRegularity.tetShiftDeriv2 f f' f'' L ((n + 1) + 1) 0
          = Real.exp (L * GlobalRegularity.tetShift f L (n + 1) 0) *
              (L ^ 2 * (GlobalRegularity.tetShiftDeriv f f' L (n + 1) 0) ^ 2 +
                L * GlobalRegularity.tetShiftDeriv2 f f' f'' L (n + 1) 0) :=
            GlobalRegularity.tetShiftDeriv2_succ f f' f'' L (n + 1) 0
        _ = Real.exp (L * GlobalRegularity.tetShift f L n 1) *
              (L ^ 2 * (GlobalRegularity.tetShiftDeriv f f' L n 1) ^ 2 +
                L * GlobalRegularity.tetShiftDeriv2 f f' f'' L n 1) := by
              rw [ih0, ih1, ih2]
        _ = GlobalRegularity.tetShiftDeriv2 f f' f'' L (n + 1) 1 :=
            (GlobalRegularity.tetShiftDeriv2_succ f f' f'' L n 1).symm

end Tower

namespace BaseTwo

/-! ### The base-`2` instance

At base `2` the generator `f` has `f 0 = 1`, `f 1 = 2` and
`Real.exp (Real.log 2 * f 0) = 2`, so the value compatibility condition is
automatic; the derivative conditions are exactly the upper C¹ and C² seams of
the generator. -/

/-- At base `2` the generator satisfies the value compatibility condition for
the tower pieces. -/
theorem tower_glue_C0_two :
    tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) 1 =
      Real.exp (Real.log 2 * tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) := by
  rw [tet6_one, tet6_zero, mul_one]
  exact (Real.exp_log (by norm_num : (0 : ℝ) < 2)).symm

/-- At base `2` the generator satisfies the first-derivative compatibility
condition for the tower pieces. -/
theorem tower_glue_C1_two :
    tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 1 =
      Real.exp (Real.log 2 * tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) *
        (Real.log 2 * tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) := by
  rw [c1_upper 2 (Real.log 2) (physSlope 2 (Real.log 2)) log_two_ne, tet6_zero, mul_one]
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- At base `2` the generator satisfies the second-derivative compatibility
condition for the tower pieces. -/
theorem tower_glue_C2_two :
    tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) 1 =
      Real.exp (Real.log 2 * tet6 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) *
        ((Real.log 2) ^ 2 * (tet6Deriv 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) ^ 2 +
          Real.log 2 * tet6Deriv2 2 (Real.log 2) (physSlope 2 (Real.log 2)) 0) := by
  rw [c2_upper 2 (Real.log 2) (physSlope 2 (Real.log 2)) log_two_ne one_sub_two_log_sq_ne
    c2SlopeCond_two, tet6_zero, mul_one]
  rw [Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  ring

/-- At base `2` the tower pieces of heights `n` and `n + 1` agree in value at
the junction `y = n + 1`. -/
theorem global_tower_glue_C0_two (n : ℕ) :
    GlobalRegularity.tetShift f (Real.log 2) (n + 1) 0 = GlobalRegularity.tetShift f (Real.log 2) n 1 :=
  Tower.tetShift_glue_C0 tower_glue_C0_two n

/-- At base `2` the tower pieces of heights `n` and `n + 1` agree in first
derivative at the junction `y = n + 1`. -/
theorem global_tower_glue_C1_two (n : ℕ) :
    GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (n + 1) 0
      = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) n 1 :=
  Tower.tetShiftDeriv_glue_C1 tower_glue_C0_two tower_glue_C1_two n

/-- At base `2` the tower pieces of heights `n` and `n + 1` agree in second
derivative at the junction `y = n + 1`. -/
theorem global_tower_glue_C2_two (n : ℕ) :
    GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (n + 1) 0
      = GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) n 1 :=
  Tower.tetShiftDeriv2_glue_C2 tower_glue_C0_two tower_glue_C1_two tower_glue_C2_two n

/-- **The spliced base-`2` construction is C² across every one of its
junctions.**  The lower logarithmic branch and the generator agree in value,
in first derivative and in second derivative at `y = -1`; and the tower
pieces of consecutive heights agree in value, in first derivative and in
second derivative at every integer boundary `y = n + 1`. -/
theorem global_c2_junctions_two :
    (∀ n : ℕ,
        GlobalRegularity.tetShift f (Real.log 2) (n + 1) 0
          = GlobalRegularity.tetShift f (Real.log 2) n 1) ∧
      (∀ n : ℕ,
        GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (n + 1) 0
          = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) n 1) ∧
      (∀ n : ℕ,
        GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (n + 1) 0
          = GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) n 1) ∧
      (GlobalRegularity.lowerLogExt f (Real.log 2) (-1) = f (-1) ∧
        GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2) (-1) = f' (-1) ∧
        GlobalRegularity.lowerLogExtDeriv2 f f' f'' (Real.log 2) (-1) = f'' (-1)) := by
  refine ⟨?_, ?_, ?_, lower_seam_two⟩
  · intro n
    exact global_tower_glue_C0_two n
  · intro n
    exact global_tower_glue_C1_two n
  · intro n
    exact global_tower_glue_C2_two n

end BaseTwo

#print axioms Tower.tetShift_glue_C0
#print axioms Tower.tetShiftDeriv_glue_C1
#print axioms Tower.tetShiftDeriv2_glue_C2
#print axioms BaseTwo.tower_glue_C0_two
#print axioms BaseTwo.tower_glue_C1_two
#print axioms BaseTwo.tower_glue_C2_two
#print axioms BaseTwo.global_c2_junctions_two

end Tools.TetrationC2
