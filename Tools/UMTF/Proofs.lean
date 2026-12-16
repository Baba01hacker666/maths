import Tools.UMTF.Defs

/-!
# Verified identities for the UMTF quadratic-form calculator
-/

namespace Tools.UMTF

/-- The chiral quadrance of a sum is the sum of the two quadrances plus twice
 their polarized pairing. -/
theorem quadrance_add (m k x y u v : ℝ) :
    quadrance m k (x + u) (y + v) =
      quadrance m k x y + quadrance m k u v + 2 * pairing m k x y u v :=
  quadrance_add_formula m k x y u v

/-- The chiral quadrance is homogeneous of degree two. -/
theorem quadrance_homogeneous (m k t x y : ℝ) :
    quadrance m k (t * x) (t * y) = t ^ 2 * quadrance m k x y :=
  quadrance_scale m k t x y

#print axioms quadrance_add
#print axioms quadrance_homogeneous

end Tools.UMTF
