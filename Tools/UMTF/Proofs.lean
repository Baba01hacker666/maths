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

#print axioms chiralForm_compose
#print axioms generatorIterates_areUnits
#print axioms chiralHeisenbergMul_assoc

end Tools.UMTF
