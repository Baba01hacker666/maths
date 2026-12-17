import Mathlib

/-!
# UMTF algebraic definitions

This file formalizes the finite algebraic core of the UMTF proposal: the
chiral-pair product and natural iterates, together with coordinate definitions
for the chiral-Heisenberg group law. Continuous matrix powers and the gauge
constructions remain outside the current formalization.
-/

namespace Tools.UMTF

/-- A pair of chiral cosine and sine coordinates. -/
structure ChiralPair where
  cosine : ℝ
  sine : ℝ

/-- The chiral quadratic form `c² + m*c*s + k*s²` on a coordinate pair. -/
def chiralForm (m k : ℝ) (p : ChiralPair) : ℝ :=
  p.cosine ^ 2 + m * p.cosine * p.sine + k * p.sine ^ 2

/-- The determinant of the chiral template
`[[c, -k*s], [s, c + m*s]]`, written as a scalar expression. -/
def chiralDeterminant (m k : ℝ) (p : ChiralPair) : ℝ :=
  p.cosine * (p.cosine + m * p.sine) - (-k * p.sine) * p.sine

/-- Composition of two chiral coordinate pairs, using the UMTF addition laws. -/
def chiralCompose (m k : ℝ) (left right : ChiralPair) : ChiralPair :=
  ⟨left.cosine * right.cosine - k * left.sine * right.sine,
    left.sine * right.cosine + left.cosine * right.sine +
      m * left.sine * right.sine⟩

/-- The identity pair, corresponding to the identity chiral template. -/
def chiralIdentity : ChiralPair := ⟨1, 0⟩

/-- The inverse-coordinate candidate for a chiral pair. It is an inverse when
`chiralForm m k p = 1`. -/
def chiralInverse (m : ℝ) (p : ChiralPair) : ChiralPair :=
  ⟨p.cosine + m * p.sine, -p.sine⟩

/-- A chiral unit is a pair whose template has determinant one. -/
def IsChiralUnit (m k : ℝ) (p : ChiralPair) : Prop :=
  chiralForm m k p = 1

/-- The coordinate pair in the first column of the normalized UMTF generator.
Here `normalizer² = 1 + m + k` is the determinant-normalization condition. -/
noncomputable def generatorPair (normalizer : ℝ) : ChiralPair :=
  ⟨normalizer⁻¹, normalizer⁻¹⟩

/-- Coordinate-wise addition of two plane vectors represented as pairs. -/
def chiralAdd (left right : ChiralPair) : ChiralPair :=
  ⟨left.cosine + right.cosine, left.sine + right.sine⟩

/-- The zero plane vector. -/
def chiralZero : ChiralPair := ⟨0, 0⟩

/-- Negation of a plane vector. -/
def chiralNeg (v : ChiralPair) : ChiralPair :=
  ⟨-v.cosine, -v.sine⟩

/-- The canonical oriented area form `x₁*y₂ - y₁*x₂`. -/
def chiralOmega (left right : ChiralPair) : ℝ :=
  left.cosine * right.sine - left.sine * right.cosine

/-- A coordinate description of a chiral-Heisenberg group element: its chiral
turn, plane displacement, and central area coordinate. -/
structure ChiralHeisenbergState where
  turn : ChiralPair
  position : ChiralPair
  area : ℝ

/-- The semidirect Heisenberg composition law for chiral states. -/
noncomputable def chiralHeisenbergMul (m k gamma : ℝ)
    (left right : ChiralHeisenbergState) : ChiralHeisenbergState :=
  ⟨chiralCompose m k left.turn right.turn,
    chiralAdd left.position (chiralCompose m k left.turn right.position),
    left.area + right.area +
      gamma / 2 * chiralOmega left.position
        (chiralCompose m k left.turn right.position)⟩

/-- The identity state: no turn, displacement, or area. -/
def chiralHeisenbergIdentity : ChiralHeisenbergState :=
  ⟨chiralIdentity, chiralZero, 0⟩

/-- The inverse candidate in the chiral-Heisenberg coordinates. -/
def chiralHeisenbergInverse (m k : ℝ) (state : ChiralHeisenbergState) :
    ChiralHeisenbergState :=
  ⟨chiralInverse m state.turn,
    chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position),
    -state.area⟩

/-- The `n`-fold chiral product of a single step, for a natural-number step
count. -/
def nStep (m k : ℝ) (step : ChiralPair) : ℕ → ChiralPair
  | 0 => chiralIdentity
  | n + 1 => chiralCompose m k (nStep m k step n) step

end Tools.UMTF
