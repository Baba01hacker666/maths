import Mathlib
import Tools.UMTF.Defs

/-!
# UMTF algebraic proofs

The results here cover the discrete chiral-pair algebra used by the UMTF
proposal. They do not assert the unformalized continuous-angle, arc, or
Heisenberg-gauge claims from `1.md`.
-/

namespace Tools.UMTF

/-- Two chiral pairs are equal when their cosine and sine coordinates agree. -/
@[ext]
theorem chiralPair_ext {p q : ChiralPair}
    (hcosine : p.cosine = q.cosine) (hsine : p.sine = q.sine) : p = q := by
  rcases p with ⟨pCos, pSin⟩
  rcases q with ⟨qCos, qSin⟩
  change pCos = qCos at hcosine
  change pSin = qSin at hsine
  subst qCos
  subst qSin
  rfl

/-- The determinant of the chiral template is exactly its chiral quadratic
form. -/
theorem chiralDeterminant_eq_form (m k : ℝ) (p : ChiralPair) :
    chiralDeterminant m k p = chiralForm m k p := by
  simp only [chiralDeterminant, chiralForm]
  ring

/-- The chiral quadratic form is multiplicative under the UMTF composition
law. -/
theorem chiralForm_compose (m k : ℝ) (left right : ChiralPair) :
    chiralForm m k (chiralCompose m k left right) =
      chiralForm m k left * chiralForm m k right := by
  simp only [chiralForm, chiralCompose]
  ring

/-- The cosine coordinate of a composed pair obeys the UMTF addition formula. -/
theorem chiralCompose_cosine (m k : ℝ) (left right : ChiralPair) :
    (chiralCompose m k left right).cosine =
      left.cosine * right.cosine - k * left.sine * right.sine := by
  rfl

/-- The sine coordinate of a composed pair obeys the UMTF addition formula. -/
theorem chiralCompose_sine (m k : ℝ) (left right : ChiralPair) :
    (chiralCompose m k left right).sine =
      left.sine * right.cosine + left.cosine * right.sine +
        m * left.sine * right.sine := by
  rfl

/-- Chiral composition is associative. -/
theorem chiralCompose_assoc (m k : ℝ) (a b c : ChiralPair) :
    chiralCompose m k (chiralCompose m k a b) c =
      chiralCompose m k a (chiralCompose m k b c) := by
  ext <;> simp [chiralCompose] <;> ring

/-- Multiplication of chiral matrices agrees with the coordinate composition law. -/
theorem chiralMatrix_compose (m k : ℝ) (left right : ChiralPair) :
    chiralMatrix m k (chiralCompose m k left right) =
      chiralMatrix m k left * chiralMatrix m k right := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [chiralMatrix, chiralCompose, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

/-- The first column of the chiral matrix is its defining coordinate pair. -/
theorem chiralMatrix_firstColumn (m k : ℝ) (p : ChiralPair) :
    chiralMatrixFirstColumn (chiralMatrix m k p) = p := by
  ext <;> simp [chiralMatrixFirstColumn, chiralMatrix]

/-- The matrix template of an `n`-fold chiral iterate is the `n`th matrix
power of the one-step template. -/
theorem chiralMatrix_nStep_eq_pow (m k : ℝ) (step : ChiralPair)
    (n : ℕ) :
    chiralMatrix m k (nStep m k step n) =
      (chiralMatrix m k step) ^ n := by
  induction n with
  | zero =>
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [nStep, chiralIdentity, chiralMatrix]
  | succ n ih =>
      calc
        chiralMatrix m k (nStep m k step (n + 1)) =
            chiralMatrix m k (chiralCompose m k (nStep m k step n) step) := rfl
        _ = chiralMatrix m k (nStep m k step n) * chiralMatrix m k step :=
          chiralMatrix_compose m k (nStep m k step n) step
        _ = (chiralMatrix m k step) ^ n * chiralMatrix m k step := by rw [ih]
        _ = (chiralMatrix m k step) ^ (n + 1) := by rw [pow_succ]

/-- The determinant of the chiral matrix is its chiral quadratic form. -/
theorem chiralMatrix_det_eq_form (m k : ℝ) (p : ChiralPair) :
    (chiralMatrix m k p).det = chiralForm m k p := by
  rw [Matrix.det_fin_two]
  simp [chiralMatrix, chiralForm]
  ring

/-- The chiral inner product equals the centered cosine of the relative
composition with the formal inverse of its first argument. -/
theorem chiralInner_eq_centeredCosine_relative (m k : ℝ)
    (left right : ChiralPair) :
    chiralInner m k left right =
      chiralCenteredCosine m (chiralCompose m k (chiralInverse m left) right) := by
  simp [chiralInner, chiralCenteredCosine, chiralCompose, chiralInverse]
  ring

/-- The chiral form of the difference of two scaled vectors expands by the
polarized bilinear form. -/
theorem chiralForm_scaled_difference (m k a b : ℝ)
    (left right : ChiralPair) :
    chiralForm m k
        (chiralAdd (chiralScale b right) (chiralNeg (chiralScale a left))) =
      b ^ 2 * chiralForm m k right + a ^ 2 * chiralForm m k left -
        2 * a * b * chiralInner m k left right := by
  simp [chiralForm, chiralInner, chiralScale, chiralAdd, chiralNeg]
  ring

/-- The chiral law of cosines for two scaled determinant-one directions. -/
theorem chiralLawOfCosines (m k a b : ℝ) (left right : ChiralPair)
    (hleft : IsChiralUnit m k left) (hright : IsChiralUnit m k right) :
    chiralForm m k
        (chiralAdd (chiralScale b right) (chiralNeg (chiralScale a left))) =
      a ^ 2 + b ^ 2 -
        2 * a * b *
          chiralCenteredCosine m (chiralCompose m k (chiralInverse m left) right) := by
  rw [chiralForm_scaled_difference]
  rw [show chiralForm m k left = 1 from hleft,
    show chiralForm m k right = 1 from hright,
    chiralInner_eq_centeredCosine_relative]
  ring

/-- The sine coordinate of the relative chiral composition equals the
oriented area form of the two directions. -/
theorem chiralRelativeSine_eq_omega (m k : ℝ) (left right : ChiralPair) :
    chiralRelativeSine m k left right = chiralOmega left right := by
  simp [chiralRelativeSine, chiralCompose, chiralInverse, chiralOmega]
  ring

/-- Scalar multiplication scales oriented area by the product of the scales. -/
theorem chiralOmega_scale (a b : ℝ) (left right : ChiralPair) :
    chiralOmega (chiralScale a left) (chiralScale b right) =
      a * b * chiralOmega left right := by
  simp [chiralOmega, chiralScale]
  ring

/-- The oriented areas of the three pairs of edges of a closed triangle agree. -/
theorem chiralOmega_closed_triangle (first second third : ChiralPair)
    (hClosure : chiralAdd (chiralAdd first second) third = chiralZero) :
    chiralOmega first second = chiralOmega second third ∧
      chiralOmega second third = chiralOmega third first := by
  have hCos : first.cosine + second.cosine + third.cosine = 0 := by
    have h := congrArg ChiralPair.cosine hClosure
    simpa [chiralAdd, chiralZero] using h
  have hSin : first.sine + second.sine + third.sine = 0 := by
    have h := congrArg ChiralPair.sine hClosure
    simpa [chiralAdd, chiralZero] using h
  have hThird : third = chiralNeg (chiralAdd first second) := by
    apply chiralPair_ext
    · change third.cosine = -(first.cosine + second.cosine)
      linarith
    · change third.sine = -(first.sine + second.sine)
      linarith
  have hFirst : first = chiralNeg (chiralAdd second third) := by
    apply chiralPair_ext
    · change first.cosine = -(second.cosine + third.cosine)
      linarith
    · change first.sine = -(second.sine + third.sine)
      linarith
  constructor
  · rw [hThird]
    simp [chiralOmega, chiralNeg, chiralAdd]
    ring
  · rw [hFirst]
    simp [chiralOmega, chiralNeg, chiralAdd]
    ring

/-- The cross-multiplied oriented-area relations for the edges of a closed
triangle with scalar lengths `a`, `b`, and `c`. -/
theorem chiralTriangle_scaled_area_relations (a b c : ℝ)
    (first second third : ChiralPair)
    (hClosure :
      chiralAdd (chiralAdd (chiralScale a first) (chiralScale b second))
        (chiralScale c third) = chiralZero) :
    a * b * chiralOmega first second =
        b * c * chiralOmega second third ∧
      b * c * chiralOmega second third =
        c * a * chiralOmega third first := by
  simpa only [chiralOmega_scale] using
    chiralOmega_closed_triangle (chiralScale a first) (chiralScale b second)
      (chiralScale c third) hClosure

/-- The cross-multiplied signed law of sines for a closed triangle whose three
edge directions are chiral units. -/
theorem chiralTriangle_sine_law_cross_multiplied (m k a b c : ℝ)
    (first second third : ChiralPair)
    (hFirst : IsChiralUnit m k first) (hSecond : IsChiralUnit m k second)
    (hThird : IsChiralUnit m k third)
    (hClosure :
      chiralAdd (chiralAdd (chiralScale a first) (chiralScale b second))
        (chiralScale c third) = chiralZero) :
    a * b * chiralRelativeSine m k first second =
        b * c * chiralRelativeSine m k second third ∧
      b * c * chiralRelativeSine m k second third =
        c * a * chiralRelativeSine m k third first := by
  simpa only [chiralRelativeSine_eq_omega] using
    chiralTriangle_scaled_area_relations a b c first second third hClosure

/-- When all side lengths are nonzero, the cross-multiplied signed sine law
can be written as equality of side-normalized relative sines. -/
theorem chiralTriangle_sine_law_ratios (m k a b c : ℝ)
    (first second third : ChiralPair)
    (hFirst : IsChiralUnit m k first) (hSecond : IsChiralUnit m k second)
    (hThird : IsChiralUnit m k third)
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hClosure :
      chiralAdd (chiralAdd (chiralScale a first) (chiralScale b second))
        (chiralScale c third) = chiralZero) :
    chiralRelativeSine m k first second / c =
        chiralRelativeSine m k second third / a ∧
      chiralRelativeSine m k second third / a =
        chiralRelativeSine m k third first / b := by
  have hCross := chiralTriangle_sine_law_cross_multiplied m k a b c
    first second third hFirst hSecond hThird hClosure
  have h₁ : b * (a * chiralRelativeSine m k first second) =
      b * (c * chiralRelativeSine m k second third) := by
    calc
      b * (a * chiralRelativeSine m k first second) =
          a * b * chiralRelativeSine m k first second := by ring
      _ = b * c * chiralRelativeSine m k second third := hCross.1
      _ = b * (c * chiralRelativeSine m k second third) := by ring
  have h₂ : c * (b * chiralRelativeSine m k second third) =
      c * (a * chiralRelativeSine m k third first) := by
    calc
      c * (b * chiralRelativeSine m k second third) =
          b * c * chiralRelativeSine m k second third := by ring
      _ = c * a * chiralRelativeSine m k third first := hCross.2
      _ = c * (a * chiralRelativeSine m k third first) := by ring
  have hRatio₁ : a * chiralRelativeSine m k first second =
      c * chiralRelativeSine m k second third := mul_left_cancel₀ hb h₁
  have hRatio₂ : b * chiralRelativeSine m k second third =
      a * chiralRelativeSine m k third first := mul_left_cancel₀ hc h₂
  constructor
  · field_simp [ha, hc]
    nlinarith [hRatio₁]
  · field_simp [ha, hb]
    nlinarith [hRatio₂]

/-- Composing on the left with the identity pair does not change a pair. -/
theorem chiralCompose_identity_left (m k : ℝ) (p : ChiralPair) :
    chiralCompose m k chiralIdentity p = p := by
  ext <;> simp [chiralCompose, chiralIdentity]

/-- Composing on the right with the identity pair does not change a pair. -/
theorem chiralCompose_identity_right (m k : ℝ) (p : ChiralPair) :
    chiralCompose m k p chiralIdentity = p := by
  ext <;> simp [chiralCompose, chiralIdentity]

/-- The identity pair has determinant-one chiral form. -/
theorem chiralIdentity_isUnit (m k : ℝ) : IsChiralUnit m k chiralIdentity := by
  simp [IsChiralUnit, chiralForm, chiralIdentity]

/-- Composing two determinant-one chiral pairs again gives a determinant-one
pair. -/
theorem chiralCompose_isUnit (m k : ℝ) (left right : ChiralPair)
    (hleft : IsChiralUnit m k left) (hright : IsChiralUnit m k right) :
    IsChiralUnit m k (chiralCompose m k left right) := by
  change chiralForm m k (chiralCompose m k left right) = 1
  calc
    chiralForm m k (chiralCompose m k left right) =
        chiralForm m k left * chiralForm m k right :=
      chiralForm_compose m k left right
    _ = 1 := by
      rw [show chiralForm m k left = 1 from hleft,
        show chiralForm m k right = 1 from hright]
      norm_num

/-- If `p` has determinant one, `chiralInverse m p` is a left inverse under
chiral composition. -/
theorem chiralCompose_inverse_left (m k : ℝ) (p : ChiralPair)
    (hp : IsChiralUnit m k p) :
    chiralCompose m k (chiralInverse m p) p = chiralIdentity := by
  rcases p with ⟨c, s⟩
  change c ^ 2 + m * c * s + k * s ^ 2 = 1 at hp
  ext
  · simp only [chiralCompose, chiralInverse, chiralIdentity]
    calc
      (c + m * s) * c - k * (-s) * s =
          c ^ 2 + m * c * s + k * s ^ 2 := by ring
      _ = 1 := hp
  · simp only [chiralCompose, chiralInverse, chiralIdentity]
    ring

/-- If `p` has determinant one, `chiralInverse m p` is a right inverse under
chiral composition. -/
theorem chiralCompose_inverse_right (m k : ℝ) (p : ChiralPair)
    (hp : IsChiralUnit m k p) :
    chiralCompose m k p (chiralInverse m p) = chiralIdentity := by
  rcases p with ⟨c, s⟩
  change c ^ 2 + m * c * s + k * s ^ 2 = 1 at hp
  ext
  · simp only [chiralCompose, chiralInverse, chiralIdentity]
    calc
      c * (c + m * s) - k * s * (-s) =
          c ^ 2 + m * c * s + k * s ^ 2 := by ring
      _ = 1 := hp
  · simp only [chiralCompose, chiralInverse, chiralIdentity]
    ring

/-- A normalized one-step generator is a chiral unit whenever the square of
its normalizer is `1 + m + k`. -/
theorem generatorPair_isUnit (m k normalizer : ℝ)
    (hScale : normalizer ^ 2 = 1 + m + k)
    (hScale_ne : normalizer ≠ 0) :
    IsChiralUnit m k (generatorPair normalizer) := by
  unfold IsChiralUnit chiralForm generatorPair
  field_simp [hScale_ne]
  nlinarith [hScale]

/-- Every natural-number iterate of a determinant-one chiral step remains a
chiral unit. -/
theorem nStep_preserves_unit (m k : ℝ) (step : ChiralPair)
    (hstep : IsChiralUnit m k step) (n : ℕ) :
    IsChiralUnit m k (nStep m k step n) := by
  induction n with
  | zero =>
      simpa [nStep] using chiralIdentity_isUnit m k
  | succ n ih =>
      simpa [nStep] using
        chiralCompose_isUnit m k (nStep m k step n) step ih hstep

/-- Natural-number iterates of the normalized UMTF generator preserve the
chiral unit identity. -/
theorem generatorIterates_areUnits (m k normalizer : ℝ)
    (hScale : normalizer ^ 2 = 1 + m + k)
    (hScale_ne : normalizer ≠ 0) (n : ℕ) :
    IsChiralUnit m k (nStep m k (generatorPair normalizer) n) := by
  exact nStep_preserves_unit m k (generatorPair normalizer)
    (generatorPair_isUnit m k normalizer hScale hScale_ne) n

/-- Every natural iterate of the normalized generator remains a chiral unit. -/
theorem chiralGeneratorIterate_isUnit (m k normalizer : ℝ)
    (hScale : normalizer ^ 2 = 1 + m + k)
    (hScale_ne : normalizer ≠ 0) (n : ℕ) :
    IsChiralUnit m k (chiralGeneratorIterate m k normalizer n) := by
  simpa [chiralGeneratorIterate] using
    generatorIterates_areUnits m k normalizer hScale hScale_ne n

/-- The normalized generator's `n`th matrix power has the pair-coordinate
iterate as its first column. -/
theorem chiralGeneratorIterate_firstColumn (m k normalizer : ℝ)
    (n : ℕ) :
    chiralMatrixFirstColumn
        ((chiralMatrix m k (generatorPair normalizer)) ^ n) =
      chiralGeneratorIterate m k normalizer n := by
  rw [← chiralMatrix_nStep_eq_pow m k (generatorPair normalizer) n]
  simpa [chiralGeneratorIterate] using
    chiralMatrix_firstColumn m k
      (nStep m k (generatorPair normalizer) n)

/-- Two chiral-Heisenberg states are equal when their turn, position, and area
coordinates are equal. -/
@[ext]
theorem chiralHeisenbergState_ext {left right : ChiralHeisenbergState}
    (hTurn : left.turn = right.turn) (hPosition : left.position = right.position)
    (hArea : left.area = right.area) : left = right := by
  rcases left with ⟨leftTurn, leftPosition, leftArea⟩
  rcases right with ⟨rightTurn, rightPosition, rightArea⟩
  change leftTurn = rightTurn at hTurn
  change leftPosition = rightPosition at hPosition
  change leftArea = rightArea at hArea
  subst rightTurn
  subst rightPosition
  subst rightArea
  rfl

/-- The chiral form is preserved by acting with a determinant-one turn. -/
theorem chiralForm_action (m k : ℝ) (turn vector : ChiralPair)
    (hTurn : IsChiralUnit m k turn) :
    chiralForm m k (chiralCompose m k turn vector) = chiralForm m k vector := by
  calc
    chiralForm m k (chiralCompose m k turn vector) =
        chiralForm m k turn * chiralForm m k vector :=
      chiralForm_compose m k turn vector
    _ = chiralForm m k vector := by
      rw [show chiralForm m k turn = 1 from hTurn]
      ring

/-- Applying a chiral turn scales oriented area by the determinant of its
template. -/
theorem chiralOmega_compose (m k : ℝ) (turn left right : ChiralPair) :
    chiralOmega (chiralCompose m k turn left) (chiralCompose m k turn right) =
      chiralForm m k turn * chiralOmega left right := by
  simp only [chiralOmega, chiralCompose, chiralForm]
  ring

/-- A determinant-one chiral turn preserves oriented symplectic area. -/
theorem chiralOmega_action (m k : ℝ) (turn left right : ChiralPair)
    (hTurn : IsChiralUnit m k turn) :
    chiralOmega (chiralCompose m k turn left) (chiralCompose m k turn right) =
      chiralOmega left right := by
  calc
    chiralOmega (chiralCompose m k turn left) (chiralCompose m k turn right) =
        chiralForm m k turn * chiralOmega left right :=
      chiralOmega_compose m k turn left right
    _ = chiralOmega left right := by
      rw [show chiralForm m k turn = 1 from hTurn]
      ring

/-- The oriented area form is additive in its left argument. -/
theorem chiralOmega_add_left (left₁ left₂ right : ChiralPair) :
    chiralOmega (chiralAdd left₁ left₂) right =
      chiralOmega left₁ right + chiralOmega left₂ right := by
  simp [chiralOmega, chiralAdd]
  ring

/-- The oriented area form is additive in its right argument. -/
theorem chiralOmega_add_right (left right₁ right₂ : ChiralPair) :
    chiralOmega left (chiralAdd right₁ right₂) =
      chiralOmega left right₁ + chiralOmega left right₂ := by
  simp [chiralOmega, chiralAdd]
  ring

/-- Chiral action is additive in the vector acted on. -/
theorem chiralCompose_add_right (m k : ℝ) (turn left right : ChiralPair) :
    chiralCompose m k turn (chiralAdd left right) =
      chiralAdd (chiralCompose m k turn left) (chiralCompose m k turn right) := by
  ext <;> simp [chiralCompose, chiralAdd] <;> ring

/-- Adding the negative of a vector on the left gives zero. -/
theorem chiralAdd_neg_left (vector : ChiralPair) :
    chiralAdd (chiralNeg vector) vector = chiralZero := by
  ext <;> simp [chiralAdd, chiralNeg, chiralZero]

/-- Adding the negative of a vector on the right gives zero. -/
theorem chiralAdd_neg_right (vector : ChiralPair) :
    chiralAdd vector (chiralNeg vector) = chiralZero := by
  ext <;> simp [chiralAdd, chiralNeg, chiralZero]

/-- Oriented area vanishes on a vector and its negative, in either order. -/
theorem chiralOmega_neg_left (vector : ChiralPair) :
    chiralOmega (chiralNeg vector) vector = 0 := by
  simp [chiralOmega, chiralNeg]
  ring

/-- Oriented area vanishes on a vector and its negative, in either order. -/
theorem chiralOmega_neg_right (vector : ChiralPair) :
    chiralOmega vector (chiralNeg vector) = 0 := by
  simp [chiralOmega, chiralNeg]
  ring

/-- Chiral action commutes with negation of the acted-on vector. -/
theorem chiralCompose_neg_right (m k : ℝ) (turn vector : ChiralPair) :
    chiralCompose m k turn (chiralNeg vector) =
      chiralNeg (chiralCompose m k turn vector) := by
  ext <;> simp [chiralCompose, chiralNeg] <;> ring

/-- The product of two pure translations records their signed area in the
central coordinate. -/
theorem chiralTranslationState_mul (m k gamma : ℝ) (left right : ChiralPair) :
    chiralHeisenbergMul m k gamma (chiralTranslationState left)
        (chiralTranslationState right) =
      ⟨chiralIdentity, chiralAdd left right, gamma / 2 * chiralOmega left right⟩ := by
  ext <;> simp [chiralHeisenbergMul, chiralTranslationState, chiralIdentity,
    chiralAdd, chiralCompose, chiralOmega] <;> ring

/-- A closed three-step translation loop has zero displacement and central
area equal to `gamma / 2 * omega(first, second)`. -/
theorem chiralTranslation_triangle_holonomy (m k gamma : ℝ)
    (first second third : ChiralPair)
    (hClosure : chiralAdd (chiralAdd first second) third = chiralZero) :
    chiralHeisenbergMul m k gamma
      (chiralHeisenbergMul m k gamma
        (chiralTranslationState first) (chiralTranslationState second))
      (chiralTranslationState third) =
      ⟨chiralIdentity, chiralZero, gamma / 2 * chiralOmega first second⟩ := by
  have hCos : (chiralAdd first second).cosine = -third.cosine := by
    have h := congrArg ChiralPair.cosine hClosure
    simp only [chiralAdd, chiralZero] at h
    change (first.cosine + second.cosine) + third.cosine = 0 at h
    change first.cosine + second.cosine = -third.cosine
    linarith
  have hSin : (chiralAdd first second).sine = -third.sine := by
    have h := congrArg ChiralPair.sine hClosure
    simp only [chiralAdd, chiralZero] at h
    change (first.sine + second.sine) + third.sine = 0 at h
    change first.sine + second.sine = -third.sine
    linarith
  have hOmega : chiralOmega (chiralAdd first second) third = 0 := by
    change (chiralAdd first second).cosine * third.sine -
      (chiralAdd first second).sine * third.cosine = 0
    rw [hCos, hSin]
    ring
  rw [chiralTranslationState_mul]
  apply chiralHeisenbergState_ext
  · simp [chiralHeisenbergMul, chiralTranslationState,
      chiralIdentity, chiralCompose]
  · simpa [chiralHeisenbergMul, chiralTranslationState,
      chiralIdentity, chiralCompose] using hClosure
  · change gamma / 2 * chiralOmega first second + 0 +
      gamma / 2 * chiralOmega (chiralAdd first second)
        (chiralCompose m k chiralIdentity third) =
      gamma / 2 * chiralOmega first second
    rw [chiralCompose_identity_left, hOmega]
    ring

/-- The area coordinate of a closed triangle path is `gamma` times its signed
coordinate area, expressed using the relative sine of the first two directions. -/
theorem chiralTriangle_translation_area_formula (m k gamma a b c : ℝ)
    (first second third : ChiralPair)
    (hClosure :
      chiralAdd (chiralAdd (chiralScale a first) (chiralScale b second))
        (chiralScale c third) = chiralZero) :
    (chiralTranslationTrianglePath m k gamma
      (chiralScale a first) (chiralScale b second) (chiralScale c third)).area =
        gamma / 2 * a * b * chiralRelativeSine m k first second := by
  unfold chiralTranslationTrianglePath
  rw [chiralTranslation_triangle_holonomy m k gamma
    (chiralScale a first) (chiralScale b second) (chiralScale c third) hClosure]
  change gamma / 2 * chiralOmega (chiralScale a first) (chiralScale b second) =
    gamma / 2 * a * b * chiralRelativeSine m k first second
  rw [chiralOmega_scale, chiralRelativeSine_eq_omega]
  ring

/-- The signed sine ratios of a closed triangle also equal its explicit
Heisenberg-area quotient when the coupling and side lengths are nonzero. -/
theorem chiralTriangle_sine_law_holonomy_quotient (m k gamma a b c : ℝ)
    (first second third : ChiralPair)
    (hFirst : IsChiralUnit m k first) (hSecond : IsChiralUnit m k second)
    (hThird : IsChiralUnit m k third)
    (hgamma : gamma ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hClosure :
      chiralAdd (chiralAdd (chiralScale a first) (chiralScale b second))
        (chiralScale c third) = chiralZero) :
    chiralRelativeSine m k first second / c =
        chiralRelativeSine m k second third / a ∧
      chiralRelativeSine m k second third / a =
        chiralRelativeSine m k third first / b ∧
      chiralRelativeSine m k first second / c =
        2 * (chiralTranslationTrianglePath m k gamma
          (chiralScale a first) (chiralScale b second)
          (chiralScale c third)).area / (gamma * a * b * c) := by
  have hRatios := chiralTriangle_sine_law_ratios m k a b c
    first second third hFirst hSecond hThird ha hb hc hClosure
  refine ⟨hRatios.1, hRatios.2, ?_⟩
  rw [chiralTriangle_translation_area_formula m k gamma a b c
    first second third hClosure]
  field_simp [hgamma, ha, hb, hc]

/-- The signed-sine area quotient for a closed triangle whose directions are
natural iterates of one normalized generator. This is a discrete-index
specialization, not a continuous real-angle theorem. -/
theorem chiralGeneratorTriangle_sine_law_holonomy_quotient
    (m k normalizer gamma a b c : ℝ) (n₁ n₂ n₃ : ℕ)
    (hScale : normalizer ^ 2 = 1 + m + k)
    (hScale_ne : normalizer ≠ 0)
    (hgamma : gamma ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hClosure :
      chiralAdd
        (chiralAdd
          (chiralScale a (chiralGeneratorIterate m k normalizer n₁))
          (chiralScale b (chiralGeneratorIterate m k normalizer n₂)))
        (chiralScale c (chiralGeneratorIterate m k normalizer n₃)) = chiralZero) :
    chiralRelativeSine m k
        (chiralGeneratorIterate m k normalizer n₁)
        (chiralGeneratorIterate m k normalizer n₂) / c =
      chiralRelativeSine m k
        (chiralGeneratorIterate m k normalizer n₂)
        (chiralGeneratorIterate m k normalizer n₃) / a ∧
    chiralRelativeSine m k
        (chiralGeneratorIterate m k normalizer n₂)
        (chiralGeneratorIterate m k normalizer n₃) / a =
      chiralRelativeSine m k
        (chiralGeneratorIterate m k normalizer n₃)
        (chiralGeneratorIterate m k normalizer n₁) / b ∧
    chiralRelativeSine m k
        (chiralGeneratorIterate m k normalizer n₁)
        (chiralGeneratorIterate m k normalizer n₂) / c =
      2 * (chiralTranslationTrianglePath m k gamma
        (chiralScale a (chiralGeneratorIterate m k normalizer n₁))
        (chiralScale b (chiralGeneratorIterate m k normalizer n₂))
        (chiralScale c (chiralGeneratorIterate m k normalizer n₃))).area /
        (gamma * a * b * c) := by
  apply chiralTriangle_sine_law_holonomy_quotient
  · exact chiralGeneratorIterate_isUnit m k normalizer
      hScale hScale_ne n₁
  · exact chiralGeneratorIterate_isUnit m k normalizer
      hScale hScale_ne n₂
  · exact chiralGeneratorIterate_isUnit m k normalizer
      hScale hScale_ne n₃
  · exact hgamma
  · exact ha
  · exact hb
  · exact hc
  · exact hClosure

/-- The commutator of two pure translations has zero displacement and central
coordinate `gamma * omega(left, right)`. -/
theorem chiralTranslation_commutator (m k gamma : ℝ) (left right : ChiralPair) :
    chiralHeisenbergMul m k gamma
      (chiralHeisenbergMul m k gamma
        (chiralHeisenbergMul m k gamma
          (chiralTranslationState left) (chiralTranslationState right))
        (chiralTranslationState (chiralNeg left)))
      (chiralTranslationState (chiralNeg right)) =
      ⟨chiralIdentity, chiralZero, gamma * chiralOmega left right⟩ := by
  ext <;> simp [chiralHeisenbergMul, chiralTranslationState,
    chiralIdentity, chiralZero, chiralAdd, chiralNeg, chiralCompose,
    chiralOmega] <;> ring

/-- Swapping two step-then-turn states gives the stated position and area
coordinate differences. -/
theorem chiralStepTurn_swap_gaps (m k gamma length₁ length₂ : ℝ)
    (turn₁ turn₂ : ChiralPair) :
    let state₁₂ := chiralHeisenbergMul m k gamma
      (chiralStepTurnState turn₁ length₁) (chiralStepTurnState turn₂ length₂)
    let state₂₁ := chiralHeisenbergMul m k gamma
      (chiralStepTurnState turn₂ length₂) (chiralStepTurnState turn₁ length₁)
    state₁₂.position.cosine - state₂₁.position.cosine =
        length₁ * (1 - turn₂.cosine) - length₂ * (1 - turn₁.cosine) ∧
      state₁₂.position.sine - state₂₁.position.sine =
        length₂ * turn₁.sine - length₁ * turn₂.sine ∧
      state₁₂.area - state₂₁.area =
        gamma / 2 * length₁ * length₂ * (turn₁.sine - turn₂.sine) := by
  dsimp [chiralStepTurnState, chiralHeisenbergMul, chiralCompose,
    chiralAdd, chiralOmega]
  constructor
  · ring
  · constructor <;> ring

/-- The identity state is a left identity for the chiral-Heisenberg product. -/
theorem chiralHeisenbergMul_identity_left (m k gamma : ℝ)
    (state : ChiralHeisenbergState) :
    chiralHeisenbergMul m k gamma chiralHeisenbergIdentity state = state := by
  ext <;> simp [chiralHeisenbergMul, chiralHeisenbergIdentity,
    chiralIdentity, chiralZero, chiralAdd, chiralOmega, chiralCompose]

/-- The identity state is a right identity for the chiral-Heisenberg product. -/
theorem chiralHeisenbergMul_identity_right (m k gamma : ℝ)
    (state : ChiralHeisenbergState) :
    chiralHeisenbergMul m k gamma state chiralHeisenbergIdentity = state := by
  ext <;> simp [chiralHeisenbergMul, chiralHeisenbergIdentity,
    chiralIdentity, chiralZero, chiralAdd, chiralOmega, chiralCompose]

/-- The inverse candidate is a left inverse when the state's turn has
determinant one. -/
theorem chiralHeisenbergMul_inverse_left (m k gamma : ℝ)
    (state : ChiralHeisenbergState)
    (hTurn : IsChiralUnit m k state.turn) :
    chiralHeisenbergMul m k gamma (chiralHeisenbergInverse m k state) state =
      chiralHeisenbergIdentity := by
  apply chiralHeisenbergState_ext
  · exact chiralCompose_inverse_left m k state.turn hTurn
  · change chiralAdd
      (chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position))
      (chiralCompose m k (chiralInverse m state.turn) state.position) = chiralZero
    exact chiralAdd_neg_left _
  · change -state.area + state.area +
      gamma / 2 * chiralOmega
        (chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position))
        (chiralCompose m k (chiralInverse m state.turn) state.position) = 0
    rw [chiralOmega_neg_left]
    ring

/-- The inverse candidate is a right inverse when the state's turn has
determinant one. -/
theorem chiralHeisenbergMul_inverse_right (m k gamma : ℝ)
    (state : ChiralHeisenbergState)
    (hTurn : IsChiralUnit m k state.turn) :
    chiralHeisenbergMul m k gamma state (chiralHeisenbergInverse m k state) =
      chiralHeisenbergIdentity := by
  have hTurnInv := chiralCompose_inverse_right m k state.turn hTurn
  have hAct :
      chiralCompose m k state.turn
          (chiralCompose m k (chiralInverse m state.turn) state.position) =
        state.position := by
    calc
      chiralCompose m k state.turn
          (chiralCompose m k (chiralInverse m state.turn) state.position) =
          chiralCompose m k
            (chiralCompose m k state.turn (chiralInverse m state.turn)) state.position :=
        (chiralCompose_assoc m k state.turn (chiralInverse m state.turn)
          state.position).symm
      _ = chiralCompose m k chiralIdentity state.position := by rw [hTurnInv]
      _ = state.position := chiralCompose_identity_left m k state.position
  have hPosition :
      chiralAdd state.position
          (chiralCompose m k state.turn
            (chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position))) =
        chiralZero := by
    rw [chiralCompose_neg_right, hAct]
    exact chiralAdd_neg_right state.position
  have hArea :
      chiralOmega state.position
        (chiralCompose m k state.turn
          (chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position))) = 0 := by
    rw [chiralCompose_neg_right, hAct]
    exact chiralOmega_neg_right state.position
  apply chiralHeisenbergState_ext
  · exact hTurnInv
  · exact hPosition
  · change state.area + -state.area + gamma / 2 *
      chiralOmega state.position
        (chiralCompose m k state.turn
          (chiralNeg (chiralCompose m k (chiralInverse m state.turn) state.position))) = 0
    rw [hArea]
    ring

/-- The semidirect Heisenberg product is associative when the first turn has
determinant one. -/
theorem chiralHeisenbergMul_assoc (m k gamma : ℝ)
    (left middle right : ChiralHeisenbergState)
    (hTurn : IsChiralUnit m k left.turn) :
    chiralHeisenbergMul m k gamma
        (chiralHeisenbergMul m k gamma left middle) right =
      chiralHeisenbergMul m k gamma left
        (chiralHeisenbergMul m k gamma middle right) := by
  apply chiralHeisenbergState_ext
  · exact chiralCompose_assoc m k left.turn middle.turn right.turn
  · ext <;> simp [chiralHeisenbergMul, chiralAdd, chiralCompose] <;> ring
  · simp only [chiralHeisenbergMul]
    rw [chiralCompose_assoc m k left.turn middle.turn right.position]
    rw [chiralOmega_add_left]
    rw [chiralCompose_add_right]
    rw [chiralOmega_add_right]
    rw [chiralOmega_action m k left.turn middle.position
      (chiralCompose m k middle.turn right.position) hTurn]
    ring

/-! ## Worked examples -/

namespace Examples

/-- The Pell solution `(2, 1)` is the fundamental positive solution for `d = 3`. -/
theorem pellFundamental_isFundamental : Pell.IsFundamental pellFundamental := by
  refine ⟨by simp [pellFundamental], by simp [pellFundamental], ?_⟩
  intro b hb
  have hb₂ : (2 : ℤ) ≤ b.x := by omega
  simpa [pellFundamental] using hb₂

/-- The substitution `u = x + y`, `v = y` turns the tilted equation into
Pell's equation `u² - 3v² = 1`. -/
theorem tilted_eq_pell (x y : ℤ) :
    x ^ 2 + 2 * x * y - 2 * y ^ 2 = (x + y) ^ 2 - 3 * y ^ 2 := by
  ring

/-- Negation of a Pell solution corresponds to negating both tilted coordinates. -/
theorem pellToChiral_neg (p : Pell.Solution₁ 3) :
    pellToChiral (-p) =
      (- (pellToChiral p).1, - (pellToChiral p).2) := by
  ext <;> simp [pellToChiral] <;> ring

/-- Every point in the Pell orbit gives a solution of the tilted equation. -/
theorem pellChiralOrbit_solves (n : ℤ) :
    (pellChiralOrbit n).1 ^ 2 + 2 * (pellChiralOrbit n).1 * (pellChiralOrbit n).2 -
      2 * (pellChiralOrbit n).2 ^ 2 = 1 := by
  let p : Pell.Solution₁ 3 := pellFundamental ^ n
  change (p.x - p.y) ^ 2 + 2 * (p.x - p.y) * p.y - 2 * p.y ^ 2 = 1
  calc
    (p.x - p.y) ^ 2 + 2 * (p.x - p.y) * p.y - 2 * p.y ^ 2 =
        p.x ^ 2 - 3 * p.y ^ 2 := by ring
    _ = 1 := p.prop

/-- Every integer solution of `x² + 2xy - 2y² = 1` is, up to a common sign,
a member of the Pell orbit transported to chiral coordinates. -/
theorem tilted_integer_solutions_classification (x y : ℤ)
    (hxy : x ^ 2 + 2 * x * y - 2 * y ^ 2 = 1) :
    ∃ n : ℤ,
      (x, y) = pellChiralOrbit n ∨
        (x, y) = (- (pellChiralOrbit n).1, - (pellChiralOrbit n).2) := by
  let solution : Pell.Solution₁ 3 := Pell.Solution₁.mk (x + y) y (by
    rw [← tilted_eq_pell x y]
    exact hxy)
  obtain ⟨n, h | h⟩ :=
      Pell.IsFundamental.eq_zpow_or_neg_zpow pellFundamental_isFundamental solution
  · refine ⟨n, Or.inl ?_⟩
    have hCoordinates := congrArg pellToChiral h
    simpa [pellChiralOrbit, pellToChiral, solution] using hCoordinates
  · refine ⟨n, Or.inr ?_⟩
    have hCoordinates := congrArg pellToChiral h
    rw [pellToChiral_neg] at hCoordinates
    simpa [pellChiralOrbit, pellToChiral, solution] using hCoordinates

/-- The negation of every Pell-orbit point is also a tilted unit solution. -/
theorem pellChiralOrbit_neg_solves (n : ℤ) :
    (-(pellChiralOrbit n).1) ^ 2 +
      2 * (-(pellChiralOrbit n).1) * (-(pellChiralOrbit n).2) -
      2 * (-(pellChiralOrbit n).2) ^ 2 = 1 := by
  calc
    (-(pellChiralOrbit n).1) ^ 2 +
        2 * (-(pellChiralOrbit n).1) * (-(pellChiralOrbit n).2) -
        2 * (-(pellChiralOrbit n).2) ^ 2 =
        (pellChiralOrbit n).1 ^ 2 +
          2 * (pellChiralOrbit n).1 * (pellChiralOrbit n).2 -
          2 * (pellChiralOrbit n).2 ^ 2 := by ring
    _ = 1 := pellChiralOrbit_solves n

/-- The Pell-orbit classification is an exact description of all integer
solutions, in both directions. -/
theorem tilted_integer_solution_iff_pell_orbit (x y : ℤ) :
    x ^ 2 + 2 * x * y - 2 * y ^ 2 = 1 ↔
      ∃ n : ℤ,
        (x, y) = pellChiralOrbit n ∨
          (x, y) = (- (pellChiralOrbit n).1, - (pellChiralOrbit n).2) := by
  constructor
  · exact tilted_integer_solutions_classification x y
  · rintro ⟨n, h | h⟩
    · have hx : x = (pellChiralOrbit n).1 := by
        simpa using congrArg Prod.fst h
      have hy : y = (pellChiralOrbit n).2 := by
        simpa using congrArg Prod.snd h
      rw [hx, hy]
      exact pellChiralOrbit_solves n
    · have hx : x = -(pellChiralOrbit n).1 := by
        simpa using congrArg Prod.fst h
      have hy : y = -(pellChiralOrbit n).2 := by
        simpa using congrArg Prod.snd h
      rw [hx, hy]
      exact pellChiralOrbit_neg_solves n

/-- The step `(1, 1)` is a determinant-one UMTF generator for `m = 2`, `k = -2`. -/
theorem pellForwardStep_isUnit : IsChiralUnit 2 (-2) pellForwardStep := by
  norm_num [IsChiralUnit, chiralForm, pellForwardStep]

/-- The inverse step `(3, -1)` is also a determinant-one UMTF generator. -/
theorem pellBackwardStep_isUnit : IsChiralUnit 2 (-2) pellBackwardStep := by
  norm_num [IsChiralUnit, chiralForm, pellBackwardStep]

/-- Every natural forward iterate in the example solves the tilted unit equation. -/
theorem pellForward_isUnit (n : ℕ) : IsChiralUnit 2 (-2) (pellForward n) := by
  exact nStep_preserves_unit 2 (-2) pellForwardStep pellForwardStep_isUnit n

/-- Every natural backward iterate in the example solves the tilted unit equation. -/
theorem pellBackward_isUnit (n : ℕ) : IsChiralUnit 2 (-2) (pellBackward n) := by
  exact nStep_preserves_unit 2 (-2) pellBackwardStep pellBackwardStep_isUnit n

/-- First forward value in the displayed Pell orbit. -/
theorem pellForward_zero : pellForward 0 = ⟨1, 0⟩ := by
  norm_num [pellForward, nStep, chiralIdentity]

/-- Second forward value in the displayed Pell orbit. -/
theorem pellForward_one : pellForward 1 = ⟨1, 1⟩ := by
  norm_num [pellForward, nStep, pellForwardStep, chiralIdentity, chiralCompose]

/-- Third forward value in the displayed Pell orbit. -/
theorem pellForward_two : pellForward 2 = ⟨3, 4⟩ := by
  norm_num [pellForward, nStep, pellForwardStep, chiralIdentity, chiralCompose]

/-- Fourth forward value in the displayed Pell orbit. -/
theorem pellForward_three : pellForward 3 = ⟨11, 15⟩ := by
  norm_num [pellForward, nStep, pellForwardStep, chiralIdentity, chiralCompose]

/-- Fifth forward value in the displayed Pell orbit. -/
theorem pellForward_four : pellForward 4 = ⟨41, 56⟩ := by
  norm_num [pellForward, nStep, pellForwardStep, chiralIdentity, chiralCompose]

/-- First backward value in the displayed Pell orbit. -/
theorem pellBackward_one : pellBackward 1 = ⟨3, -1⟩ := by
  norm_num [pellBackward, nStep, pellBackwardStep, chiralIdentity, chiralCompose]

/-- Second backward value in the displayed Pell orbit. -/
theorem pellBackward_two : pellBackward 2 = ⟨11, -4⟩ := by
  norm_num [pellBackward, nStep, pellBackwardStep, chiralIdentity, chiralCompose]

/-- Third backward value in the displayed Pell orbit. -/
theorem pellBackward_three : pellBackward 3 = ⟨41, -15⟩ := by
  norm_num [pellBackward, nStep, pellBackwardStep, chiralIdentity, chiralCompose]

/-- The fractional real example is a chiral unit. -/
theorem fractionalPellPair_isUnit : IsChiralUnit 2 (-2) fractionalPellPair := by
  unfold IsChiralUnit chiralForm fractionalPellPair
  have hsqrt : (Real.sqrt 6) ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  field_simp
  nlinarith [hsqrt]

/-- The elliptic example's turn coefficients satisfy the chiral unit identity. -/
theorem ellipticArcTurn_isUnit : IsChiralUnit (-1) 1 ellipticArcTurn := by
  norm_num [IsChiralUnit, chiralForm, ellipticArcTurn]

/-- The second return-arc vector is the first one acted on by the chiral turn. -/
theorem ellipticArcTurn_maps_first_vector :
    chiralCompose (-1) 1 ellipticArcTurn ellipticArcVector1 = ellipticArcVector2 := by
  ext <;> norm_num [chiralCompose, ellipticArcTurn, ellipticArcVector1,
    ellipticArcVector2]

/-- The centered cosine of the selected arc turn is `-1/7`. -/
theorem ellipticArcTurn_centered_cosine :
    chiralCenteredCosine (-1) ellipticArcTurn = -1 / 7 := by
  norm_num [chiralCenteredCosine, ellipticArcTurn]

/-- The selected elliptic arc turn is not a half-turn degeneracy. -/
theorem ellipticArcTurn_not_degenerate :
    chiralCenteredCosine (-1) ellipticArcTurn ≠ -1 := by
  rw [ellipticArcTurn_centered_cosine]
  norm_num

/-- The two-step arc has a nonidentity residual turn; position and area closure
alone do not return the full group element to the identity. -/
theorem ellipticArcTurnAfterTwo_ne_identity :
    ellipticArcTurnAfterTwo ≠ chiralIdentity := by
  intro h
  have hcos := congrArg ChiralPair.cosine h
  norm_num [ellipticArcTurnAfterTwo, chiralCompose, ellipticArcTurn,
    chiralIdentity] at hcos

/-- The residual two-step turn remains a chiral unit. -/
theorem ellipticArcTurnAfterTwo_isUnit :
    IsChiralUnit (-1) 1 ellipticArcTurnAfterTwo := by
  exact chiralCompose_isUnit (-1) 1 ellipticArcTurn ellipticArcTurn
    ellipticArcTurn_isUnit ellipticArcTurn_isUnit

/-- The exact outbound state has position `(6, 3)` and area coordinate `18`. -/
theorem ellipticOutboundState_exact :
    ellipticOutboundState = ⟨chiralIdentity, ⟨6, 3⟩, 18⟩ := by
  ext <;> norm_num [ellipticOutboundState, translationState,
    chiralHeisenbergMul, chiralHeisenbergIdentity, chiralIdentity,
    chiralZero, chiralAdd, chiralOmega, chiralCompose,
    ellipticOutboundVector1, ellipticOutboundVector2]

/-- The straight return chord closes position but leaves central area `18`. -/
theorem ellipticShortcutState_exact :
    ellipticShortcutState = ⟨chiralIdentity, chiralZero, 18⟩ := by
  ext <;> norm_num [ellipticShortcutState, ellipticOutboundState,
    translationState, chiralHeisenbergMul, chiralHeisenbergIdentity,
    chiralIdentity, chiralZero, chiralAdd, chiralOmega, chiralCompose,
    ellipticOutboundVector1, ellipticOutboundVector2]

/-- The two arc steps close position and area, but leave the turn `M(2 alpha)`. -/
theorem ellipticArcReturnState_exact :
    ellipticArcReturnState = ⟨ellipticArcTurnAfterTwo, chiralZero, 0⟩ := by
  ext <;> norm_num [ellipticArcReturnState, ellipticArcStepState,
    ellipticOutboundState, translationState, chiralHeisenbergMul,
    chiralIdentity, chiralZero, chiralAdd, chiralOmega, chiralCompose,
    ellipticOutboundVector1, ellipticOutboundVector2,
    ellipticArcTurnAfterTwo, ellipticArcTurn, ellipticArcVector1]

/-- Appending the inverse of the residual turn closes the full group element. -/
theorem ellipticArcClosedState_exact :
    ellipticArcClosedState = chiralHeisenbergIdentity := by
  change chiralHeisenbergMul (-1) 1 2 ellipticArcReturnState
      (chiralHeisenbergInverse (-1) 1
        ⟨ellipticArcTurnAfterTwo, chiralZero, 0⟩) = chiralHeisenbergIdentity
  rw [ellipticArcReturnState_exact]
  exact chiralHeisenbergMul_inverse_right (-1) 1 2
    ⟨ellipticArcTurnAfterTwo, chiralZero, 0⟩ ellipticArcTurnAfterTwo_isUnit

/-- Chiral squared length of either arc step. -/
theorem ellipticArcVector1_form :
    chiralForm (-1) 1 ellipticArcVector1 = 63 / 4 := by
  norm_num [chiralForm, ellipticArcVector1]

/-- Chiral squared length of the shortcut chord. -/
theorem ellipticShortcutVector_form :
    chiralForm (-1) 1 ⟨-6, -3⟩ = 27 := by
  norm_num [chiralForm]

/-- Exact Randers cost of the straight return chord for drift `(3/10, 0)`. -/
theorem ellipticShortcut_randers_cost :
    chiralRandersCost (-1) 1 (3 / 10) 0 ⟨-6, -3⟩ = Real.sqrt 27 - 9 / 5 := by
  norm_num [chiralRandersCost, chiralForm] <;> ring

/-- Exact Randers cost of the first arc leg for drift `(3/10, 0)`. -/
theorem ellipticArcVector1_randers_cost :
    chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector1 =
      Real.sqrt (63 / 4) - 9 / 10 := by
  norm_num [chiralRandersCost, chiralForm, ellipticArcVector1] <;> ring

/-- Exact Randers cost of the second arc leg for drift `(3/10, 0)`. -/
theorem ellipticArcVector2_randers_cost :
    chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector2 =
      Real.sqrt (63 / 4) - 9 / 10 := by
  norm_num [chiralRandersCost, chiralForm, ellipticArcVector2] <;> ring

/-- Exact radical simplification of the arc step length. -/
theorem sqrt_sixty_three_four : Real.sqrt (63 / 4) = 3 * Real.sqrt 7 / 2 := by
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2
  nlinarith [Real.sq_sqrt (show 0 ≤ (7 : ℝ) by norm_num)]

/-- Total forward Randers cost of the two return-arc steps. -/
theorem ellipticArc_total_randers_cost :
    chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector1 +
      chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector2 =
        3 * Real.sqrt 7 - 9 / 5 := by
  simp only [ellipticArcVector1_randers_cost, ellipticArcVector2_randers_cost,
    sqrt_sixty_three_four]
  ring

/-- A radical identity used to compare the chord and the two arc legs. -/
theorem sqrt_sixty_three : Real.sqrt 63 = 3 * Real.sqrt 7 := by
  apply (Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)).2
  nlinarith [Real.sq_sqrt (show 0 ≤ (7 : ℝ) by norm_num)]

/-- For the selected drift, the straight return chord has lower Randers cost
than the two return-arc legs taken together. -/
theorem ellipticShortcut_randers_cost_lt_arc :
    chiralRandersCost (-1) 1 (3 / 10) 0 ⟨-6, -3⟩ <
      chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector1 +
        chiralRandersCost (-1) 1 (3 / 10) 0 ellipticArcVector2 := by
  rw [ellipticShortcut_randers_cost, ellipticArc_total_randers_cost]
  have hroot : Real.sqrt 27 < Real.sqrt 63 := by
    apply (Real.sqrt_lt_sqrt_iff (by norm_num : (0 : ℝ) ≤ 27)).2
    norm_num
  rw [sqrt_sixty_three] at hroot
  linarith

/-- The tropical gauge of the straight shortcut endpoint is the area term. -/
theorem ellipticShortcut_tropical_gauge (mu : ℝ) (hmu : 0 ≤ mu) :
    chiralTropicalGauge (-1) 1 (3 / 10) 0 mu ellipticShortcutState =
      Real.sqrt (18 * mu) := by
  rw [ellipticShortcutState_exact]
  change max (chiralRandersCost (-1) 1 (3 / 10) 0 chiralZero)
    (Real.sqrt (mu * |(18 : ℝ)|)) = Real.sqrt (18 * mu)
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 18)]
  rw [show mu * 18 = 18 * mu by ring]
  simp [chiralRandersCost, chiralForm, chiralZero] <;>
    exact max_eq_right (Real.sqrt_nonneg _)

/-- The tropical gauge vanishes on the position-and-area-closed arc endpoint,
even before its residual turn is corrected. -/
theorem ellipticArcReturn_tropical_gauge (mu : ℝ) :
    chiralTropicalGauge (-1) 1 (3 / 10) 0 mu ellipticArcReturnState = 0 := by
  rw [ellipticArcReturnState_exact]
  simp [chiralTropicalGauge, chiralRandersCost, chiralForm, chiralZero]

/-- For positive area weight, the position-and-area-closed arc endpoint has a
smaller tropical gauge than the straight shortcut endpoint. -/
theorem ellipticArcReturn_tropical_gauge_lt_shortcut (mu : ℝ) (hmu : 0 < mu) :
    chiralTropicalGauge (-1) 1 (3 / 10) 0 mu ellipticArcReturnState <
      chiralTropicalGauge (-1) 1 (3 / 10) 0 mu ellipticShortcutState := by
  rw [ellipticArcReturn_tropical_gauge,
    ellipticShortcut_tropical_gauge mu hmu.le]
  exact Real.sqrt_pos.2 (mul_pos (by norm_num : (0 : ℝ) < 18) hmu)

end Examples

#print axioms chiralForm_compose
#print axioms generatorIterates_areUnits
#print axioms chiralHeisenbergMul_assoc
#print axioms Examples.tilted_integer_solution_iff_pell_orbit
#print axioms Examples.ellipticArcClosedState_exact

end Tools.UMTF
