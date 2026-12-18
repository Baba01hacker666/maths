import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs
import Tools.TetrationC2.BaseTwo
import Tools.TetrationC2.Tower

/-!
# Regularity of the pieces of the global extension

`GlobalRegularity.tetGlobal` splices together three kinds of pieces:

* the lower logarithmic branch `lowerLogExt f L` on `(-2, -1)`;
* the generator `f` on `[-1, 1]`;
* the tower pieces `tetShift f L n (y - n)` on `[n, n + 1]`.

This module proves that *each* piece is smooth — twice differentiable with a
continuous second derivative — and provides a *local* two-sided gluing lemma,
which is what is needed at the junctions: there the two adjacent pieces are
only known to agree in a neighbourhood of the junction point, not globally.

# Main results

* `GlobalRegularity.tetShift_hasDerivAt`, `tetShiftDeriv_hasDerivAt`: the
  tower pieces and their first derivatives are differentiable, with the
  derivatives `tetShiftDeriv` and `tetShiftDeriv2`.
* `GlobalRegularity.tetShift_continuous`, `tetShiftDeriv_continuous`,
  `tetShiftDeriv2_continuous`: the tower pieces and their first two
  derivatives are continuous when the seed and its derivatives are.
* `GlobalRegularity.hasDerivAt_piecewise_of_glue_local`: the local two-sided
  C¹ gluing lemma.
* `BaseTwo.tetShift_hasDerivAt_two`, `tetShiftDeriv_hasDerivAt_two`,
  `f_continuous`, `f'_continuous`, `f''_continuous`: the base-`2`
  instantiations.

The assembly of these into the global C² statement for `tetGlobal` is the
remaining step; see `README.md`.
-/

namespace Tools.TetrationC2

namespace GlobalRegularity

/-! ### The tower pieces are smooth -/

/-- The generic tower shift is differentiable everywhere, with derivative
`tetShiftDeriv`. -/
theorem tetShift_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (n : ℕ) (y : ℝ) :
    HasDerivAt (tetShift f L n) (tetShiftDeriv f f' L n y) y := by
  induction n with
  | zero => exact hf y
  | succ n ih =>
      simp only [tetShift, tetShiftDeriv]
      simpa [mul_comm] using (ih.const_mul L).exp

/-- The generic tower shift of the first derivative is differentiable
everywhere, with derivative `tetShiftDeriv2`. -/
theorem tetShiftDeriv_hasDerivAt {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (n : ℕ) (y : ℝ) :
    HasDerivAt (tetShiftDeriv f f' L n) (tetShiftDeriv2 f f' f'' L n y) y := by
  induction n with
  | zero => exact hf' y
  | succ n ih =>
      simp only [tetShiftDeriv, tetShiftDeriv2]
      have h_exp : HasDerivAt (fun t => Real.exp (L * tetShift f L n t))
          (Real.exp (L * tetShift f L n y) * (L * tetShiftDeriv f f' L n y)) y := by
        simpa [mul_comm] using ((tetShift_hasDerivAt hf n y).const_mul L).exp
      have h_lin : HasDerivAt (fun t => L * tetShiftDeriv f f' L n t)
          (L * tetShiftDeriv2 f f' f'' L n y) y := ih.const_mul L
      convert h_exp.mul h_lin using 1
      ring

/-- The generic tower shift is continuous when the seed is. -/
theorem tetShift_continuous {f : ℝ → ℝ} {L : ℝ} (hf : Continuous f) (n : ℕ) :
    Continuous (tetShift f L n) := by
  induction n with
  | zero =>
      have heq : tetShift f L 0 = f := by funext y; exact tetShift_zero f L y
      rw [heq]
      exact hf
  | succ n ih =>
      have heq : tetShift f L (n + 1) = fun y => Real.exp (L * tetShift f L n y) := by
        funext y
        exact tetShift_succ f L n y
      rw [heq]
      exact continuous_exp.comp (continuous_const.mul ih)

/-- The generic tower shift of the first derivative is continuous when the seed
and its first derivative are. -/
theorem tetShiftDeriv_continuous {f f' : ℝ → ℝ} {L : ℝ}
    (hf : Continuous f) (hf' : Continuous f') (n : ℕ) :
    Continuous (tetShiftDeriv f f' L n) := by
  induction n with
  | zero =>
      have heq : tetShiftDeriv f f' L 0 = f' := by funext y; exact tetShiftDeriv_zero f f' L y
      rw [heq]
      exact hf'
  | succ n ih =>
      have heq : tetShiftDeriv f f' L (n + 1)
          = fun y => Real.exp (L * tetShift f L n y) * (L * tetShiftDeriv f f' L n y) := by
        funext y
        exact tetShiftDeriv_succ f f' L n y
      rw [heq]
      have hshift : Continuous (tetShift f L n) := tetShift_continuous hf n
      exact (continuous_exp.comp (continuous_const.mul hshift)).mul
        (continuous_const.mul ih)

/-- The generic tower shift of the second derivative is continuous when the
seed and its first two derivatives are. -/
theorem tetShiftDeriv2_continuous {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hf : Continuous f) (hf' : Continuous f') (hf'' : Continuous f'') (n : ℕ) :
    Continuous (tetShiftDeriv2 f f' f'' L n) := by
  induction n with
  | zero =>
      have heq : tetShiftDeriv2 f f' f'' L 0 = f'' := by
        funext y
        exact tetShiftDeriv2_zero f f' f'' L y
      rw [heq]
      exact hf''
  | succ n ih =>
      have heq : tetShiftDeriv2 f f' f'' L (n + 1)
          = fun y => Real.exp (L * tetShift f L n y) *
              (L ^ 2 * (tetShiftDeriv f f' L n y) ^ 2 +
                L * tetShiftDeriv2 f f' f'' L n y) := by
        funext y
        exact tetShiftDeriv2_succ f f' f'' L n y
      rw [heq]
      have hshift : Continuous (tetShift f L n) := tetShift_continuous hf n
      have hderiv : Continuous (tetShiftDeriv f f' L n) := tetShiftDeriv_continuous hf hf' n
      have hexp : Continuous (fun y => Real.exp (L * tetShift f L n y)) :=
        continuous_exp.comp (continuous_const.mul hshift)
      have hsq : Continuous (fun y => (tetShiftDeriv f f' L n y) ^ 2) := hderiv.pow 2
      have hsum : Continuous (fun y => L ^ 2 * (tetShiftDeriv f f' L n y) ^ 2
          + L * tetShiftDeriv2 f f' f'' L n y) :=
        (continuous_const.mul hsq).add (continuous_const.mul ih)
      exact hexp.mul hsum

/-! ### A local two-sided gluing lemma -/

/-- **Local two-sided C¹ gluing.**  Suppose `F` agrees with `gL` on
`[c - ε, c]` and with `gR` on `[c, c + ε]`, and `gL` and `gR` have the same
derivative `d0` at `c`; then `F` is differentiable at `c` with derivative
`d0`.

This is the local counterpart of `hasDerivAt_piecewise_of_glue`, which
requires the two branches to agree with `F` on the whole half-lines; at the
junctions of `tetGlobal` they only agree on a neighbourhood. -/
theorem hasDerivAt_piecewise_of_glue_local {gL gR F : ℝ → ℝ} {c d0 ε : ℝ}
    (hε : 0 < ε)
    (hFL : ∀ x, c - ε ≤ x → x ≤ c → F x = gL x)
    (hFR : ∀ x, c ≤ x → x ≤ c + ε → F x = gR x)
    (hgL : HasDerivAt gL d0 c)
    (hgR : HasDerivAt gR d0 c) :
    HasDerivAt F d0 c := by
  have hleft : HasDerivWithinAt F d0 (Set.Icc (c - ε) c) c := by
    refine (hgL.hasDerivWithinAt).congr (fun x hx => ?_) ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
      exact hFL x hx1 hx2
    · exact hFL c (by linarith) le_rfl
  have hright : HasDerivWithinAt F d0 (Set.Icc c (c + ε)) c := by
    refine (hgR.hasDerivWithinAt).congr (fun x hx => ?_) ?_
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
      exact hFR x hx1 hx2
    · exact hFR c le_rfl (by linarith)
  have hunion : HasDerivWithinAt F d0 (Set.Icc (c - ε) c ∪ Set.Icc c (c + ε)) c :=
    hleft.union hright
  have hset : Set.Icc (c - ε) c ∪ Set.Icc c (c + ε) = Set.Icc (c - ε) (c + ε) := by
    apply Set.ext
    intro x
    constructor
    · rintro (hx | hx)
      · obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
        exact ⟨hx1, le_trans hx2 (by linarith)⟩
      · obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
        exact ⟨hx1, hx2⟩
    · intro hx
      obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
      by_cases hxc : x ≤ c
      · exact Or.inl ⟨hx1, hxc⟩
      · exact Or.inr ⟨le_of_lt hxc, hx2⟩
  rw [hset] at hunion
  exact hunion.hasDerivAt (Icc_mem_nhds (by linarith) (by linarith))

end GlobalRegularity

namespace BaseTwo

/-! ### The base-`2` instance -/

/-- The base-`2` generator is differentiable everywhere. -/
theorem f_hasDerivAt (y : ℝ) : HasDerivAt f (f' y) y := by
  exact tet6_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) y

/-- The base-`2` first derivative of the generator is differentiable
everywhere. -/
theorem f'_hasDerivAt (y : ℝ) : HasDerivAt f' (f'' y) y := by
  exact tet6Deriv_hasDerivAt 2 (Real.log 2) (physSlope 2 (Real.log 2)) y

/-- The base-`2` generator is continuous. -/
theorem f_continuous : Continuous f := by
  exact continuous_iff_continuousAt.mpr fun y => (f_hasDerivAt y).continuousAt

/-- The base-`2` first derivative of the generator is continuous. -/
theorem f'_continuous : Continuous f' := by
  exact continuous_iff_continuousAt.mpr fun y => (f'_hasDerivAt y).continuousAt

/-- The formal second derivative of the generator is continuous: it is a
polynomial in `y`. -/
theorem tet6Deriv2_continuous (b L a1 : ℝ) : Continuous (tet6Deriv2 b L a1) := by
  have h : Continuous (fun y : ℝ =>
      2 * a2 b L a1 + 6 * a3 b L a1 * y + 12 * a4 b L a1 * y ^ 2 +
        20 * a5 b L a1 * y ^ 3 + 30 * a6 b L a1 * y ^ 4) := by
    have hp : ∀ k : ℕ, Continuous (fun y : ℝ => y ^ k) := fun k => continuous_pow k
    have h1 : Continuous (fun y : ℝ => 6 * a3 b L a1 * y) :=
      continuous_const.mul continuous_id
    have h2 : Continuous (fun y : ℝ => 12 * a4 b L a1 * y ^ 2) :=
      continuous_const.mul (hp 2)
    have h3 : Continuous (fun y : ℝ => 20 * a5 b L a1 * y ^ 3) :=
      continuous_const.mul (hp 3)
    have h4 : Continuous (fun y : ℝ => 30 * a6 b L a1 * y ^ 4) :=
      continuous_const.mul (hp 4)
    have h0 : Continuous (fun _ : ℝ => 2 * a2 b L a1) := continuous_const
    exact h0.add (h1.add (h2.add (h3.add h4)))
  simpa only [tet6Deriv2] using h

/-- The base-`2` second derivative of the generator is continuous. -/
theorem f''_continuous : Continuous f'' := by
  exact tet6Deriv2_continuous 2 (Real.log 2) (physSlope 2 (Real.log 2))

/-- At base `2` the tower pieces are differentiable, with derivative
`tetShiftDeriv`. -/
theorem tetShift_hasDerivAt_two (n : ℕ) (y : ℝ) :
    HasDerivAt (GlobalRegularity.tetShift f (Real.log 2) n)
      (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) n y) y :=
  GlobalRegularity.tetShift_hasDerivAt f_hasDerivAt n y

/-- At base `2` the tower pieces of the first derivative are differentiable,
with derivative `tetShiftDeriv2`. -/
theorem tetShiftDeriv_hasDerivAt_two (n : ℕ) (y : ℝ) :
    HasDerivAt (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) n)
      (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) n y) y :=
  GlobalRegularity.tetShiftDeriv_hasDerivAt f_hasDerivAt f'_hasDerivAt n y

/-- At base `2` the tower pieces are continuous. -/
theorem tetShift_continuous_two (n : ℕ) :
    Continuous (GlobalRegularity.tetShift f (Real.log 2) n) :=
  GlobalRegularity.tetShift_continuous f_continuous n

/-- At base `2` the tower pieces of the first derivative are continuous. -/
theorem tetShiftDeriv_continuous_two (n : ℕ) :
    Continuous (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) n) :=
  GlobalRegularity.tetShiftDeriv_continuous f_continuous f'_continuous n

/-- At base `2` the tower pieces of the second derivative are continuous. -/
theorem tetShiftDeriv2_continuous_two (n : ℕ) :
    Continuous (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) n) :=
  GlobalRegularity.tetShiftDeriv2_continuous f_continuous f'_continuous f''_continuous n

end BaseTwo

#print axioms GlobalRegularity.tetShift_hasDerivAt
#print axioms GlobalRegularity.tetShiftDeriv_hasDerivAt
#print axioms GlobalRegularity.tetShift_continuous
#print axioms GlobalRegularity.tetShiftDeriv_continuous
#print axioms GlobalRegularity.tetShiftDeriv2_continuous
#print axioms GlobalRegularity.hasDerivAt_piecewise_of_glue_local
#print axioms BaseTwo.tetShift_hasDerivAt_two
#print axioms BaseTwo.tetShiftDeriv_hasDerivAt_two

end Tools.TetrationC2
