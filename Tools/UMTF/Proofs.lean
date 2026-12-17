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

#print axioms chiralForm_compose
#print axioms generatorIterates_areUnits

end Tools.UMTF
