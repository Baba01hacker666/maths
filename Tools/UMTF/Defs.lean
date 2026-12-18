import Mathlib
import Mathlib.NumberTheory.Pell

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

/-- The centered cosine `c + (m/2)*s` used in the UMTF unit identity. -/
noncomputable def chiralCenteredCosine (m : ℝ) (p : ChiralPair) : ℝ :=
  p.cosine + m / 2 * p.sine

/-- The symmetric bilinear form obtained by polarizing `chiralForm`. -/
noncomputable def chiralInner (m k : ℝ) (left right : ChiralPair) : ℝ :=
  left.cosine * right.cosine +
    m / 2 * (left.cosine * right.sine + left.sine * right.cosine) +
    k * left.sine * right.sine

/-- The determinant of the chiral template
`[[c, -k*s], [s, c + m*s]]`, written as a scalar expression. -/
def chiralDeterminant (m k : ℝ) (p : ChiralPair) : ℝ :=
  p.cosine * (p.cosine + m * p.sine) - (-k * p.sine) * p.sine

/-- Composition of two chiral coordinate pairs, using the UMTF addition laws. -/
def chiralCompose (m k : ℝ) (left right : ChiralPair) : ChiralPair :=
  ⟨left.cosine * right.cosine - k * left.sine * right.sine,
    left.sine * right.cosine + left.cosine * right.sine +
      m * left.sine * right.sine⟩

/-- The real `2 × 2` chiral template whose first column is `(cosine, sine)`. -/
def chiralMatrix (m k : ℝ) (p : ChiralPair) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![p.cosine, -k * p.sine; p.sine, p.cosine + m * p.sine]

/-- The first column of a `2 × 2` matrix, represented as a chiral pair. It is
the coordinate vector obtained by applying the matrix to the first basis vector. -/
def chiralMatrixFirstColumn (M : Matrix (Fin 2) (Fin 2) ℝ) : ChiralPair :=
  ⟨M 0 0, M 1 0⟩

/-- The identity pair, corresponding to the identity chiral template. -/
def chiralIdentity : ChiralPair := ⟨1, 0⟩

/-- The inverse-coordinate candidate for a chiral pair. It is an inverse when
`chiralForm m k p = 1`. -/
def chiralInverse (m : ℝ) (p : ChiralPair) : ChiralPair :=
  ⟨p.cosine + m * p.sine, -p.sine⟩

/-- The sine coordinate of the relative chiral composition. -/
def chiralRelativeSine (m k : ℝ) (left right : ChiralPair) : ℝ :=
  (chiralCompose m k (chiralInverse m left) right).sine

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

/-- Scalar multiplication of a plane vector. -/
def chiralScale (r : ℝ) (v : ChiralPair) : ChiralPair :=
  ⟨r * v.cosine, r * v.sine⟩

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

/-- A pure translation in the chiral-Heisenberg state coordinates. -/
def chiralTranslationState (v : ChiralPair) : ChiralHeisenbergState :=
  ⟨chiralIdentity, v, 0⟩

/-- The state obtained by traversing three pure translation edges in order. -/
noncomputable def chiralTranslationTrianglePath (m k gamma : ℝ)
    (first second third : ChiralPair) : ChiralHeisenbergState :=
  chiralHeisenbergMul m k gamma
    (chiralHeisenbergMul m k gamma
      (chiralTranslationState first) (chiralTranslationState second))
    (chiralTranslationState third)

/-- A step-then-turn state with step length `length` along the first basis
vector. -/
def chiralStepTurnState (turn : ChiralPair) (length : ℝ) : ChiralHeisenbergState :=
  ⟨turn, ⟨length, 0⟩, 0⟩

/-- The inverse candidate in the chiral-Heisenberg coordinates. -/
def chiralHeisenbergInverse (m k : ℝ) (state : ChiralHeisenbergState) :
    ChiralHeisenbergState :=
  ⟨chiralInverse m state.turn,
    chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position),
    -state.area⟩

/-- The Randers directional cost `sqrt(Q(v)) + beta·v`. This is used on the
elliptic parameter slice where the square root is defined. -/
noncomputable def chiralRandersCost (m k betaX betaY : ℝ) (v : ChiralPair) : ℝ :=
  Real.sqrt (chiralForm m k v) + betaX * v.cosine + betaY * v.sine

/-- The `p = infinity` tropical-Korányi gauge of a state, combining its
Randers displacement cost with its weighted central-area cost. -/
noncomputable def chiralTropicalGauge (m k betaX betaY mu : ℝ)
    (state : ChiralHeisenbergState) : ℝ :=
  max (chiralRandersCost m k betaX betaY state.position)
    (Real.sqrt (mu * |state.area|))

/-- The `n`-fold chiral product of a single step, for a natural-number step
count. -/
def nStep (m k : ℝ) (step : ChiralPair) : ℕ → ChiralPair
  | 0 => chiralIdentity
  | n + 1 => chiralCompose m k (nStep m k step n) step

/-- The direction given by `n` natural iterates of the normalized generator.
This is the pair-coordinate model for nonnegative integer powers; it does not
introduce a continuous angle parameter. -/
noncomputable def chiralGeneratorIterate (m k normalizer : ℝ) (n : ℕ) :
    ChiralPair :=
  nStep m k (generatorPair normalizer) n

namespace Examples

/-- The fundamental positive solution `(u, v) = (2, 1)` of `u² - 3v² = 1`. -/
def pellFundamental : Pell.Solution₁ 3 :=
  Pell.Solution₁.mk 2 1 (by norm_num)

/-- Convert Pell coordinates `(u, v)` back to the tilted coordinates
`(x, y) = (u - v, v)`. -/
def pellToChiral (p : Pell.Solution₁ 3) : ℤ × ℤ :=
  (p.x - p.y, p.y)

/-- The complete Pell orbit transported to tilted coordinates. -/
def pellChiralOrbit (n : ℤ) : ℤ × ℤ :=
  pellToChiral (pellFundamental ^ n)

/-- The integer-coordinate generator pair for `m = 2`, `k = -2`. -/
def pellForwardStep : ChiralPair := ⟨1, 1⟩

/-- Natural forward iterates of the Pell generator under the UMTF law. -/
def pellForward (n : ℕ) : ChiralPair :=
  nStep 2 (-2) pellForwardStep n

/-- The inverse generator pair for the negative Pell iterates. -/
def pellBackwardStep : ChiralPair := ⟨3, -1⟩

/-- Natural iterates of the inverse generator. -/
def pellBackward (n : ℕ) : ChiralPair :=
  nStep 2 (-2) pellBackwardStep n

/-- An exact fractional real solution of `x² + 2xy - 2y² = 1`. -/
noncomputable def fractionalPellPair : ChiralPair :=
  ⟨Real.sqrt 6 / 3, Real.sqrt 6 / 6⟩

/-- The elliptic turn `(cosine, sine)` used in the discrete return-arc example. -/
noncomputable def ellipticArcTurn : ChiralPair := ⟨-5 / 7, -8 / 7⟩

/-- First vector of the two-step return arc. -/
noncomputable def ellipticArcVector1 : ChiralPair := ⟨-3, -9 / 2⟩

/-- Second vector of the two-step return arc. -/
noncomputable def ellipticArcVector2 : ChiralPair := ⟨-3, 3 / 2⟩

/-- First outbound vector in the zero-holonomy example. -/
def ellipticOutboundVector1 : ChiralPair := ⟨6, 0⟩

/-- Second outbound vector in the zero-holonomy example. -/
def ellipticOutboundVector2 : ChiralPair := ⟨0, 3⟩

/-- A pure translation state, with no turn or initial area. -/
def translationState (v : ChiralPair) : ChiralHeisenbergState :=
  ⟨chiralIdentity, v, 0⟩

/-- The outbound state after the two translations. -/
noncomputable def ellipticOutboundState : ChiralHeisenbergState :=
  chiralHeisenbergMul (-1) 1 2
    (translationState ellipticOutboundVector1)
    (translationState ellipticOutboundVector2)

/-- The result of closing the outbound displacement with a straight chord. -/
noncomputable def ellipticShortcutState : ChiralHeisenbergState :=
  chiralHeisenbergMul (-1) 1 2 ellipticOutboundState
    (translationState ⟨-6, -3⟩)

/-- A single chiral step of the curved return arc. -/
noncomputable def ellipticArcStepState : ChiralHeisenbergState :=
  ⟨ellipticArcTurn, ellipticArcVector1, 0⟩

/-- The result after the two curved return steps. Its position and area vanish;
the turn coordinate still records the net angle `2*alpha`. -/
noncomputable def ellipticArcReturnState : ChiralHeisenbergState :=
  chiralHeisenbergMul (-1) 1 2
    (chiralHeisenbergMul (-1) 1 2 ellipticOutboundState ellipticArcStepState)
    ellipticArcStepState

/-- Net turn after the two equal arc steps. -/
noncomputable def ellipticArcTurnAfterTwo : ChiralPair :=
  chiralCompose (-1) 1 ellipticArcTurn ellipticArcTurn

/-- A final pure turn cancelling the residual `2*alpha` turn. -/
noncomputable def ellipticArcTurnCorrection : ChiralHeisenbergState :=
  chiralHeisenbergInverse (-1) 1
    ⟨ellipticArcTurnAfterTwo, chiralZero, 0⟩

/-- The complete group return after adding the final turn correction. -/
noncomputable def ellipticArcClosedState : ChiralHeisenbergState :=
  chiralHeisenbergMul (-1) 1 2 ellipticArcReturnState ellipticArcTurnCorrection

end Examples

end Tools.UMTF
