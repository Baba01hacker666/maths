import Mathlib

/-!
# UMTF algebraic definitions

This file formalizes the two-coordinate chiral algebra from `1.md`. It focuses
on the finite, algebraic core: the chiral quadratic form, the addition law for
pairs, and natural iterates of a normalized generator. Continuous matrix powers,
the Heisenberg lift, and the gauge constructions remain outside the current
formalization.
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

/-- The `n`-fold chiral product of a single step, for a natural-number step
count. -/
def nStep (m k : ℝ) (step : ChiralPair) : ℕ → ChiralPair
  | 0 => chiralIdentity
  | n + 1 => chiralCompose m k (nStep m k step n) step

end Tools.UMTF
