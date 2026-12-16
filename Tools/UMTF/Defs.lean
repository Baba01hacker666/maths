import Mathlib

/-!
# A small, verified algebraic core for UMTF

This module formalizes the quadratic form used in the UMTF notes. It does not
formalize the broader geometric interpretations or the numerical algorithms.
-/

namespace Tools.UMTF

/-- The chiral quadratic form Qₘ,ₖ(x,y) = x² + mxy + ky². -/
def quadrance (m k x y : ℝ) : ℝ := x ^ 2 + m * x * y + k * y ^ 2

/-- The polarized bilinear expression associated with the chiral quadratic form. -/
def pairing (m k x y u v : ℝ) : ℝ :=
  x * u + (m / 2) * (x * v + y * u) + k * y * v

/-- Adding two vectors expands the quadratic form into the two self-terms and
its polarized cross-term. This is the basic computation behind the triangle
side-length formula in the UMTF notes. -/
theorem quadrance_add_formula (m k x y u v : ℝ) :
    quadrance m k (x + u) (y + v) =
      quadrance m k x y + quadrance m k u v + 2 * pairing m k x y u v := by
  unfold quadrance pairing
  ring

/-- Scaling both coordinates by t scales the quadratic form by t squared. -/
theorem quadrance_scale (m k t x y : ℝ) :
    quadrance m k (t * x) (t * y) = t ^ 2 * quadrance m k x y := by
  unfold quadrance
  ring

/-- The quadratic form vanishes at the zero vector. -/
theorem quadrance_zero (m k : ℝ) : quadrance m k 0 0 = 0 := by
  simp [quadrance]

end Tools.UMTF
