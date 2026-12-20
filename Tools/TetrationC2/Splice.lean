import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs
import Tools.TetrationC2.BaseTwo
import Tools.TetrationC2.Tower
import Tools.TetrationC2.Global

/-!
# Splicing the pieces of the global extension

`GlobalRegularity.tetGlobal` is the piecewise function

* the lower logarithmic branch `lowerLogExt f L` on `(-2, -1)`,
* the generator `f` on `[-1, 1]`,
* the tower piece `tetShift f L n (y - n)` on the cell `[n, n + 1]`, where
  `n = Nat.floor y`.

This module proves that the spliced function is differentiable at every point
of `(-2, ∞)`, with derivative `tetGlobalDeriv`.

The kinds of point are handled separately:

* inside a piece — the function agrees with the piece in a neighbourhood, so
  the derivative of the piece is the derivative (this uses
  `HasDerivAt.congr_of_eventuallyEq`);
* at a junction — the two adjacent pieces agree in value and in first
  derivative, so the local two-sided gluing lemma
  `GlobalRegularity.hasDerivAt_piecewise_of_glue_local` applies;
* at the seam `y = -1` — the same, with the lower logarithmic branch on the
  left and the generator on the right.

# Main results

* `GlobalRegularity.tetGlobal_of_cell`: on the cell `[n, n + 1]` the global
  extension is the tower piece of height `n`.
* `GlobalRegularity.tetGlobal_eq_eventually_lower`,
  `tetGlobal_eq_eventually_gen`, `tetGlobal_eq_eventually_cell`: the local
  agreement with each piece.
* `GlobalRegularity.tetShift_cell_hasDerivAt`: the tower piece of height `n`,
  translated to its cell, is differentiable.
* `BaseTwo.tetGlobal_hasDerivAt_two`: the spliced base-`2` function is
  differentiable on `(-2, ∞)`.
-/

namespace Tools.TetrationC2

open scoped Topology

namespace GlobalRegularity

/-! ### Unfolding the global derivatives -/

/-- The global derivative on the lower branch. -/
@[simp] theorem tetGlobalDeriv_of_lt_neg_one {f f' : ℝ → ℝ} {L y : ℝ} (h : y < -1) :
    tetGlobalDeriv f f' L y = lowerLogExtDeriv f f' L y := by
  unfold tetGlobalDeriv
  rw [ite_eq_left h]

/-- The global derivative on the fundamental interval. -/
@[simp] theorem tetGlobalDeriv_of_mem {f f' : ℝ → ℝ} {L y : ℝ} (h1 : ¬ y < -1) (h2 : y ≤ 1) :
    tetGlobalDeriv f f' L y = f' y := by
  unfold tetGlobalDeriv
  rw [ite_eq_right h1, ite_eq_left h2]

/-- The global derivative above `1`. -/
@[simp] theorem tetGlobalDeriv_of_gt_one {f f' : ℝ → ℝ} {L y : ℝ} (h : 1 < y) :
    tetGlobalDeriv f f' L y = tetShiftDeriv f f' L (Nat.floor y) (y - (Nat.floor y : ℝ)) := by
  have h1 : ¬ y < -1 := by linarith
  have h2 : ¬ y ≤ 1 := by linarith
  unfold tetGlobalDeriv
  rw [ite_eq_right h1, ite_eq_right h2]

/-- The global second derivative on the lower branch. -/
@[simp] theorem tetGlobalDeriv2_of_lt_neg_one {f f' f'' : ℝ → ℝ} {L y : ℝ} (h : y < -1) :
    tetGlobalDeriv2 f f' f'' L y = lowerLogExtDeriv2 f f' f'' L y := by
  unfold tetGlobalDeriv2
  rw [ite_eq_left h]

/-- The global second derivative on the fundamental interval. -/
@[simp] theorem tetGlobalDeriv2_of_mem {f f' f'' : ℝ → ℝ} {L y : ℝ} (h1 : ¬ y < -1)
    (h2 : y ≤ 1) : tetGlobalDeriv2 f f' f'' L y = f'' y := by
  unfold tetGlobalDeriv2
  rw [ite_eq_right h1, ite_eq_left h2]

/-- The global second derivative above `1`. -/
@[simp] theorem tetGlobalDeriv2_of_gt_one {f f' f'' : ℝ → ℝ} {L y : ℝ} (h : 1 < y) :
    tetGlobalDeriv2 f f' f'' L y =
      tetShiftDeriv2 f f' f'' L (Nat.floor y) (y - (Nat.floor y : ℝ)) := by
  have h1 : ¬ y < -1 := by linarith
  have h2 : ¬ y ≤ 1 := by linarith
  unfold tetGlobalDeriv2
  rw [ite_eq_right h1, ite_eq_right h2]

/-! ### The fundamental interval, spelled out at concrete points

The following restatements fix the point of the fundamental interval, so that
they can be used without having to supply a side condition about a
metavariable. -/

/-- On the fundamental interval the global extension is the generator. -/
theorem tetGlobal_of_mem_le {f : ℝ → ℝ} {L x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    tetGlobal f L x = f x := by
  apply tetGlobal_of_mem
  · linarith
  · exact h2

/-- At the left endpoint `-1` the global extension is the generator. -/
theorem tetGlobal_of_mem_neg_one {f : ℝ → ℝ} {L : ℝ} :
    tetGlobal f L (-1) = f (-1) := by
  apply tetGlobal_of_mem
  · linarith
  · linarith

/-- At the right endpoint `1` the global extension is the generator. -/
theorem tetGlobal_of_mem_one {f : ℝ → ℝ} {L : ℝ} :
    tetGlobal f L 1 = f 1 := by
  apply tetGlobal_of_mem
  · linarith
  · linarith

/-- On the fundamental interval the global first derivative is the
generator's. -/
theorem tetGlobalDeriv_of_mem_le {f f' : ℝ → ℝ} {L x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    tetGlobalDeriv f f' L x = f' x := by
  apply tetGlobalDeriv_of_mem
  · linarith
  · exact h2

/-- At the left endpoint `-1` the global first derivative is the generator's. -/
theorem tetGlobalDeriv_of_mem_neg_one {f f' : ℝ → ℝ} {L : ℝ} :
    tetGlobalDeriv f f' L (-1) = f' (-1) := by
  apply tetGlobalDeriv_of_mem
  · linarith
  · linarith

/-- At the right endpoint `1` the global first derivative is the generator's. -/
theorem tetGlobalDeriv_of_mem_one {f f' : ℝ → ℝ} {L : ℝ} :
    tetGlobalDeriv f f' L 1 = f' 1 := by
  apply tetGlobalDeriv_of_mem
  · linarith
  · linarith

/-! ### Locating a point in its tower cell -/

/-- Above `1`, the floor index is at least `1`, and the point lies in the
cell `[Nat.floor y, Nat.floor y + 1]`. -/
theorem natFloor_index_facts (y : ℝ) (hy : 1 < y) :
    1 ≤ Nat.floor y ∧ (Nat.floor y : ℝ) ≤ y ∧ y < (Nat.floor y : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ y := by linarith
  have hle : (Nat.floor y : ℝ) ≤ y := Nat.floor_le h0
  have hlt : y < (Nat.floor y : ℝ) + 1 := Nat.lt_floor_add_one y
  have hge : 1 ≤ Nat.floor y := by
    have h2 : ((1 : ℕ) : ℝ) ≤ y := by rw [Nat.cast_one]; linarith
    exact (Nat.le_floor_iff (n := 1) h0).mpr h2
  exact ⟨hge, hle, hlt⟩

/-- A cell of the tower part determines the floor index. -/
theorem natFloor_eq {n : ℕ} {z : ℝ} (hz : 0 ≤ z) (h1 : (n : ℝ) ≤ z)
    (h2 : z < (n : ℝ) + 1) : Nat.floor z = n :=
  (Nat.floor_eq_iff hz).mpr ⟨h1, h2⟩

/-! ### The global extension on a single cell -/

/-- On the cell `[n, n + 1]`, with `n ≥ 1`, the global extension is the tower
piece of height `n`. -/
theorem tetGlobal_of_cell {f : ℝ → ℝ} {L : ℝ} {n : ℕ} {y : ℝ}
    (h0 : f 1 = Real.exp (L * f 0))
    (hn : 1 ≤ n) (hy : (n : ℝ) ≤ y) (hy1 : y < (n : ℝ) + 1) :
    tetGlobal f L y = tetShift f L n (y - (n : ℝ)) := by
  by_cases hgt : 1 < y
  · rw [tetGlobal_of_gt_one hgt]
    have hz : (0 : ℝ) ≤ y := by linarith
    simp only [natFloor_eq hz hy hy1]
  · have hy2 : y ≤ 1 := by linarith
    have hnR : (n : ℝ) ≤ 1 := by linarith
    have hnN : n ≤ 1 := by
      have h2 : ((n : ℕ) : ℝ) ≤ ((1 : ℕ) : ℝ) := by rw [Nat.cast_one]; exact hnR
      exact Nat.cast_le.mp h2
    have hn1 : n = 1 := by omega
    have hy3 : y = 1 := by
      have h2 : ((n : ℕ) : ℝ) = 1 := by rw [hn1, Nat.cast_one]
      linarith
    subst hn1
    subst hy3
    have h2 : (1 : ℝ) - ((1 : ℕ) : ℝ) = 0 := by rw [Nat.cast_one]; ring
    rw [h2]
    rw [tetGlobal_of_mem_one]
    exact (tetShift_one_zero h0).symm

/-! ### Local agreement with each piece -/

/-- Near a point of the lower branch the global extension is the lower
logarithmic branch. -/
theorem tetGlobal_eq_eventually_lower {f : ℝ → ℝ} {L y : ℝ} (hy : y < -1) :
    tetGlobal f L =ᶠ[𝓝 y] lowerLogExt f L := by
  have hnh : Set.Ioo (y - 1) (-1) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hnh] with x hx
  obtain ⟨_, hx2⟩ := Set.mem_Ioo.mp hx
  exact tetGlobal_of_lt_neg_one hx2

/-- Near a point of the fundamental interval the global extension is the
generator. -/
theorem tetGlobal_eq_eventually_gen {f : ℝ → ℝ} {L y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    tetGlobal f L =ᶠ[𝓝 y] f := by
  filter_upwards [Icc_mem_nhds hy1 hy2] with x hx
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  exact tetGlobal_of_mem_le hx1 hx2

/-- Inside a cell of the tower part the global extension is the tower piece of
that cell. -/
theorem tetGlobal_eq_eventually_cell {f : ℝ → ℝ} {L : ℝ} {n : ℕ} {y : ℝ}
    (hn : 1 ≤ n) (hy1 : (n : ℝ) < y) (hy2 : y < (n : ℝ) + 1) :
    tetGlobal f L =ᶠ[𝓝 y] fun z => tetShift f L n (z - (n : ℝ)) := by
  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
  obtain ⟨hz1, hz2⟩ := Set.mem_Ioo.mp hz
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have h2 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rwa [Nat.cast_one] at h2
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hzf : Nat.floor z = n := natFloor_eq hz0 (le_of_lt hz1) hz2
  have hgt : 1 < z := by linarith
  rw [tetGlobal_of_gt_one hgt]
  simp only [hzf]

/-! ### Differentiability of a translated tower piece -/

/-- The tower piece of height `n`, translated to its cell `[n, n + 1]`, is
differentiable with derivative `tetShiftDeriv f f' L n (y - n)`. -/
theorem tetShift_cell_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => tetShift f L n (z - (n : ℝ)))
      (tetShiftDeriv f f' L n (y - (n : ℝ))) y :=
  HasDerivAt.comp_sub_const (𝕜 := ℝ) y (n : ℝ)
    (tetShift_hasDerivAt hf n (y - (n : ℝ)))

end GlobalRegularity

namespace BaseTwo

/-! ### The spliced base-`2` function is differentiable -/

/-- The spliced base-`2` function is differentiable on `(-2, ∞)`, with
derivative `tetGlobalDeriv f f' (log 2)`.

The proof splits into the kinds of point: inside the lower branch, at the seam
`y = -1`, inside the fundamental interval, at the junction `y = 1`, inside a
cell of the tower part, and at the integer junctions of the tower part. -/
theorem tetGlobal_hasDerivAt_two (y : ℝ) (hy : -2 < y) :
    HasDerivAt (GlobalRegularity.tetGlobal f (Real.log 2))
      (GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) y) y := by
  rcases lt_trichotomy y (-1) with hlt | heq | hgt
  · -- inside the lower branch
    have h1 : HasDerivAt (GlobalRegularity.lowerLogExt f (Real.log 2))
        (GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2) y) y :=
      lowerLogExt_hasDerivAt_two y (by linarith) (by linarith)
    have heq' : GlobalRegularity.tetGlobal f (Real.log 2)
        =ᶠ[𝓝 y] GlobalRegularity.lowerLogExt f (Real.log 2) :=
      GlobalRegularity.tetGlobal_eq_eventually_lower hlt
    have h2 := h1.congr_of_eventuallyEq heq'
    exact h2.congr_deriv (GlobalRegularity.tetGlobalDeriv_of_lt_neg_one hlt).symm
  · -- the seam at y = -1
    subst heq
    have hL0 : HasDerivAt (GlobalRegularity.lowerLogExt f (Real.log 2))
        (GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2) (-1)) (-1) :=
      lowerLogExt_hasDerivAt_two (-1) (by linarith) (by linarith)
    have hL : HasDerivAt (GlobalRegularity.lowerLogExt f (Real.log 2)) (f' (-1)) (-1) :=
      hL0.congr_deriv lower_seam_two.2.1
    have hR : HasDerivAt f (f' (-1)) (-1) := f_hasDerivAt (-1)
    have hFL : ∀ x, (-1 : ℝ) - 1 ≤ x → x ≤ -1 →
        GlobalRegularity.tetGlobal f (Real.log 2) x
          = GlobalRegularity.lowerLogExt f (Real.log 2) x := by
      intro x hx1 hx2
      by_cases hx : x < -1
      · exact GlobalRegularity.tetGlobal_of_lt_neg_one hx
      · have hx3 : x = -1 := by linarith
        subst hx3
        rw [GlobalRegularity.tetGlobal_of_mem_neg_one]
        exact lower_seam_two.1.symm
    have hFR : ∀ x, (-1 : ℝ) ≤ x → x ≤ (-1 : ℝ) + 1 →
        GlobalRegularity.tetGlobal f (Real.log 2) x = f x := by
      intro x hx1 hx2
      have hxm : -1 ≤ x := by linarith
      have hxm2 : x ≤ 1 := by linarith
      rw [GlobalRegularity.tetGlobal_of_mem_le hxm hxm2]
    have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
      (gL := GlobalRegularity.lowerLogExt f (Real.log 2))
      (gR := f)
      (F := GlobalRegularity.tetGlobal f (Real.log 2))
      (c := (-1 : ℝ)) (d0 := f' (-1)) (ε := 1)
      (by linarith : (0 : ℝ) < 1) hFL hFR hL hR
    exact hglue.congr_deriv
      (GlobalRegularity.tetGlobalDeriv_of_mem_neg_one).symm
  · -- above the seam
    rcases lt_or_ge y 1 with hlt1 | hge1
    · -- inside the fundamental interval
      have hym1 : -1 < y := by linarith
      have hym2 : -1 ≤ y := by linarith
      have hym3 : y ≤ 1 := by linarith
      have h1 : HasDerivAt f (f' y) y := f_hasDerivAt y
      have heq' : GlobalRegularity.tetGlobal f (Real.log 2) =ᶠ[𝓝 y] f :=
        GlobalRegularity.tetGlobal_eq_eventually_gen hym1 hlt1
      have h2 := h1.congr_of_eventuallyEq heq'
      exact h2.congr_deriv
        (GlobalRegularity.tetGlobalDeriv_of_mem_le hym2 hym3).symm
    · rcases eq_or_lt_of_le hge1 with heq1 | hgt1
      · -- the junction at y = 1
        subst heq1
        have hL : HasDerivAt f (f' 1) 1 := f_hasDerivAt 1
        have hderiv1 : GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1 0 = f' 1 := by
          have h := (global_tower_glue_C1_two 0).trans
            (GlobalRegularity.tetShiftDeriv_zero f f' (Real.log 2) 1)
          exact h
        have hone : (1 : ℝ) - ((1 : ℕ) : ℝ) = 0 := by rw [Nat.cast_one]; ring
        have hR0 :=
          GlobalRegularity.tetShift_cell_hasDerivAt (L := Real.log 2) f_hasDerivAt 1 1
        have hR0' : HasDerivAt
            (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) 1 (z - ((1 : ℕ) : ℝ)))
            (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1 0) 1 := by
          rw [hone] at hR0
          exact hR0
        have hR : HasDerivAt
            (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) 1 (z - ((1 : ℕ) : ℝ)))
            (f' 1) 1 :=
          hR0'.congr_deriv hderiv1
        have hFL : ∀ x, (1 : ℝ) - 1 / 2 ≤ x → x ≤ 1 →
            GlobalRegularity.tetGlobal f (Real.log 2) x = f x := by
          intro x hx1 hx2
          have hxm : -1 ≤ x := by linarith
          rw [GlobalRegularity.tetGlobal_of_mem_le hxm hx2]
        have hFR : ∀ x, (1 : ℝ) ≤ x → x ≤ (1 : ℝ) + 1 / 2 →
            GlobalRegularity.tetGlobal f (Real.log 2) x
              = GlobalRegularity.tetShift f (Real.log 2) 1 (x - ((1 : ℕ) : ℝ)) := by
          intro x hx1 hx2
          have hx1' : ((1 : ℕ) : ℝ) ≤ x := by rw [Nat.cast_one]; exact hx1
          have hx2' : x < ((1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_one]; linarith
          exact GlobalRegularity.tetGlobal_of_cell tower_glue_C0_two (by omega) hx1' hx2'
        have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
          (gL := f)
          (gR := fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) 1 (z - ((1 : ℕ) : ℝ)))
          (F := GlobalRegularity.tetGlobal f (Real.log 2))
          (c := (1 : ℝ)) (d0 := f' 1) (ε := 1 / 2)
          (by linarith : (0 : ℝ) < 1 / 2) hFL hFR hL hR
        exact hglue.congr_deriv
          (GlobalRegularity.tetGlobalDeriv_of_mem_one).symm
      · -- above 1
        obtain ⟨hn1, hfloor_le, hfloor_lt⟩ :=
          GlobalRegularity.natFloor_index_facts y hgt1
        by_cases hint : (Nat.floor y : ℝ) < y
        · -- inside a cell of the tower part
          have heq' : GlobalRegularity.tetGlobal f (Real.log 2)
              =ᶠ[𝓝 y] fun z => GlobalRegularity.tetShift f (Real.log 2) (Nat.floor y)
                (z - (Nat.floor y : ℝ)) :=
            GlobalRegularity.tetGlobal_eq_eventually_cell hn1 hint hfloor_lt
          have h1 := GlobalRegularity.tetShift_cell_hasDerivAt (L := Real.log 2)
            f_hasDerivAt (Nat.floor y) y
          have h2 := h1.congr_of_eventuallyEq heq'
          exact h2.congr_deriv (GlobalRegularity.tetGlobalDeriv_of_gt_one hgt1).symm
        · -- an integer junction of the tower part
          have hyeq : (Nat.floor y : ℝ) = y := le_antisymm hfloor_le (le_of_not_gt hint)
          have hnlt : 1 < Nat.floor y := by
            have hlt2 : (1 : ℝ) < (Nat.floor y : ℝ) := by rw [hyeq]; linarith
            have h2 : ((1 : ℕ) : ℝ) < (Nat.floor y : ℝ) := by
              rw [Nat.cast_one]
              exact hlt2
            exact Nat.cast_lt.mp h2
          have hn2 : 2 ≤ Nat.floor y := by omega
          obtain ⟨m, hm⟩ : ∃ m : ℕ, m + 1 = Nat.floor y :=
            ⟨Nat.floor y - 1, Nat.sub_add_cancel hn1⟩
          have hm1 : 1 ≤ m := by
            have h2 : 2 ≤ m + 1 := by rw [hm]; exact hn2
            omega
          have hcast : (m : ℝ) + 1 = (Nat.floor y : ℝ) := by
            have h2 : ((m + 1 : ℕ) : ℝ) = (Nat.floor y : ℝ) :=
              congrArg (fun k : ℕ => (k : ℝ)) hm
            rw [Nat.cast_add, Nat.cast_one] at h2
            exact h2
          have hmy : (m : ℝ) + 1 = y := by rw [hcast, hyeq]
          have hmy1 : y - (m : ℝ) = 1 := by linarith
          have hmc : ((m + 1 : ℕ) : ℝ) = y := by
            rw [Nat.cast_add, Nat.cast_one, hmy]
          have hmy0 : y - ((m + 1 : ℕ) : ℝ) = 0 := by
            rw [hmc]
            ring
          have hmyfloor : y - (Nat.floor y : ℝ) = 0 := by
            rw [hyeq]
            ring
          -- the left piece, of height `m`
          have hL0 : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m (y - (m : ℝ))) y :=
            GlobalRegularity.tetShift_cell_hasDerivAt (L := Real.log 2) f_hasDerivAt m y
          have hL0' : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m 1) y := by
            rw [hmy1] at hL0
            exact hL0
          have hL : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1) 0) y :=
            hL0'.congr_deriv (global_tower_glue_C1_two m).symm
          -- the right piece, of height `m + 1`
          have hR0 : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) (m + 1)
                (z - ((m + 1 : ℕ) : ℝ)))
              (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1)
                (y - ((m + 1 : ℕ) : ℝ))) y :=
            GlobalRegularity.tetShift_cell_hasDerivAt (L := Real.log 2)
              f_hasDerivAt (m + 1) y
          have hR : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) (m + 1)
                (z - ((m + 1 : ℕ) : ℝ)))
              (GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1) 0) y := by
            rw [hmy0] at hR0
            exact hR0
          have hFL : ∀ x, y - 1 / 2 ≤ x → x ≤ y →
              GlobalRegularity.tetGlobal f (Real.log 2) x
                = GlobalRegularity.tetShift f (Real.log 2) m (x - (m : ℝ)) := by
            intro x hx1 hx2
            by_cases hx : x < y
            · have hx3 : (m : ℝ) ≤ x := by linarith
              have hx4 : x < (m : ℝ) + 1 := by linarith
              exact GlobalRegularity.tetGlobal_of_cell tower_glue_C0_two hm1 hx3 hx4
            · have hx3 : x = y := by linarith
              rw [hx3]
              have hcell : GlobalRegularity.tetGlobal f (Real.log 2) y
                  = GlobalRegularity.tetShift f (Real.log 2) (m + 1)
                    (y - ((m + 1 : ℕ) : ℝ)) := by
                have h4 : y < ((m + 1 : ℕ) : ℝ) + 1 := by rw [hmc]; linarith
                exact GlobalRegularity.tetGlobal_of_cell tower_glue_C0_two (by omega) hmc.le h4
              rw [hcell]
              rw [hmy0]
              rw [hmy1]
              exact global_tower_glue_C0_two m
          have hFR : ∀ x, y ≤ x → x ≤ y + 1 / 2 →
              GlobalRegularity.tetGlobal f (Real.log 2) x
                = GlobalRegularity.tetShift f (Real.log 2) (m + 1)
                  (x - ((m + 1 : ℕ) : ℝ)) := by
            intro x hx1 hx2
            have hx3 : ((m + 1 : ℕ) : ℝ) ≤ x := by rw [hmc]; exact hx1
            have hx4 : x < ((m + 1 : ℕ) : ℝ) + 1 := by rw [hmc]; linarith
            exact GlobalRegularity.tetGlobal_of_cell tower_glue_C0_two (by omega) hx3 hx4
          have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
            (gL := fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) m (z - (m : ℝ)))
            (gR := fun z : ℝ => GlobalRegularity.tetShift f (Real.log 2) (m + 1)
              (z - ((m + 1 : ℕ) : ℝ)))
            (F := GlobalRegularity.tetGlobal f (Real.log 2))
            (c := y)
            (d0 := GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1) 0)
            (ε := 1 / 2)
            (by linarith : (0 : ℝ) < 1 / 2) hFL hFR hL hR
          have htarget : GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) y
              = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1) 0 := by
            rw [GlobalRegularity.tetGlobalDeriv_of_gt_one hgt1]
            rw [hmyfloor]
            rw [hm]
          exact hglue.congr_deriv htarget.symm

end BaseTwo

#print axioms GlobalRegularity.tetGlobal_of_cell
#print axioms GlobalRegularity.tetGlobal_eq_eventually_cell
#print axioms GlobalRegularity.tetShift_cell_hasDerivAt
#print axioms BaseTwo.tetGlobal_hasDerivAt_two

end Tools.TetrationC2
