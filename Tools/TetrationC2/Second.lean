import Mathlib
import Tools.TetrationC2.Defs
import Tools.TetrationC2.Proofs
import Tools.TetrationC2.BaseTwo
import Tools.TetrationC2.Tower
import Tools.TetrationC2.Global
import Tools.TetrationC2.Splice

/-!
# The second derivative of the global extension

`Tools.TetrationC2.Splice` proves that the spliced base-`2` function
`GlobalRegularity.tetGlobal f (log 2)` is differentiable on `(-2, ∞)`, with
derivative `GlobalRegularity.tetGlobalDeriv f f' (log 2)`.

This module continues the argument one derivative further: it proves that the
*global first derivative* `GlobalRegularity.tetGlobalDeriv f f' (log 2)` is
itself differentiable on `(-2, ∞)`, with derivative
`GlobalRegularity.tetGlobalDeriv2 f f' f'' (log 2)`.

The argument is the same as for the first derivative, with the roles of the
pieces shifted by one derivative:

* the lower logarithmic branch: `lowerLogExtDeriv` is differentiable with
  derivative `lowerLogExtDeriv2` (`lowerLogExtDeriv_hasDerivAt_two`);
* the generator: `f'` is differentiable with derivative `f''`
  (`f'_hasDerivAt`);
* the tower pieces: `tetShiftDeriv` is differentiable with derivative
  `tetShiftDeriv2` (`GlobalRegularity.tetShiftDeriv_hasDerivAt`).

At the three kinds of junction the two adjacent branches are matched with the
local two-sided gluing lemma, using the second-derivative identities
`lower_seam_two`, `global_tower_glue_C2_two` and `global_tower_glue_C1_two`.

# Main results

* `GlobalRegularity.tetGlobalDeriv2_of_mem_le`,
  `tetGlobalDeriv2_of_mem_neg_one`, `tetGlobalDeriv2_of_mem_one`: the value of
  the global second derivative at the endpoints of the fundamental interval.
* `GlobalRegularity.tetGlobalDeriv_eq_eventually_lower`,
  `tetGlobalDeriv_eq_eventually_gen`, `tetGlobalDeriv_eq_eventually_cell`:
  the local agreement of the global first derivative with each branch.
* `GlobalRegularity.tetShiftDeriv_cell_hasDerivAt`: a translated tower piece's
  first derivative is differentiable with derivative `tetShiftDeriv2`.
* `BaseTwo.tetGlobalDeriv_hasDerivAt_two`: the global first derivative is
  differentiable on `(-2, ∞)`.
-/

namespace Tools.TetrationC2

open scoped Topology

namespace GlobalRegularity

/-! ### The global second derivative at concrete points -/

/-- On the fundamental interval the global second derivative is the
generator's. -/
theorem tetGlobalDeriv2_of_mem_le {f f' f'' : ℝ → ℝ} {L x : ℝ} (h1 : -1 ≤ x) (h2 : x ≤ 1) :
    tetGlobalDeriv2 f f' f'' L x = f'' x := by
  apply tetGlobalDeriv2_of_mem
  · linarith
  · exact h2

/-- At the left endpoint `-1` the global second derivative is the generator's. -/
theorem tetGlobalDeriv2_of_mem_neg_one {f f' f'' : ℝ → ℝ} {L : ℝ} :
    tetGlobalDeriv2 f f' f'' L (-1) = f'' (-1) := by
  apply tetGlobalDeriv2_of_mem
  · linarith
  · linarith

/-- At the right endpoint `1` the global second derivative is the generator's. -/
theorem tetGlobalDeriv2_of_mem_one {f f' f'' : ℝ → ℝ} {L : ℝ} :
    tetGlobalDeriv2 f f' f'' L 1 = f'' 1 := by
  apply tetGlobalDeriv2_of_mem
  · linarith
  · linarith

/-! ### The global first derivative, locally -/

/-- Near a point of the lower branch the global first derivative is the lower
branch's first derivative. -/
theorem tetGlobalDeriv_eq_eventually_lower {f f' : ℝ → ℝ} {L y : ℝ} (hy : y < -1) :
    tetGlobalDeriv f f' L =ᶠ[𝓝 y] lowerLogExtDeriv f f' L := by
  have hnh : Set.Ioo (y - 1) (-1) ∈ 𝓝 y := Ioo_mem_nhds (by linarith) (by linarith)
  filter_upwards [hnh] with x hx
  obtain ⟨_, hx2⟩ := Set.mem_Ioo.mp hx
  exact tetGlobalDeriv_of_lt_neg_one hx2

/-- Near a point of the fundamental interval the global first derivative is the
generator's first derivative. -/
theorem tetGlobalDeriv_eq_eventually_gen {f f' : ℝ → ℝ} {L y : ℝ} (hy1 : -1 < y) (hy2 : y < 1) :
    tetGlobalDeriv f f' L =ᶠ[𝓝 y] f' := by
  filter_upwards [Icc_mem_nhds hy1 hy2] with x hx
  obtain ⟨hx1, hx2⟩ := Set.mem_Icc.mp hx
  exact tetGlobalDeriv_of_mem_le hx1 hx2

/-- Inside a cell of the tower part the global first derivative is the tower
piece's first derivative. -/
theorem tetGlobalDeriv_eq_eventually_cell {f f' : ℝ → ℝ} {L : ℝ} {n : ℕ} {y : ℝ}
    (hn : 1 ≤ n) (hy1 : (n : ℝ) < y) (hy2 : y < (n : ℝ) + 1) :
    tetGlobalDeriv f f' L =ᶠ[𝓝 y] fun z => tetShiftDeriv f f' L n (z - (n : ℝ)) := by
  filter_upwards [Ioo_mem_nhds hy1 hy2] with z hz
  obtain ⟨hz1, hz2⟩ := Set.mem_Ioo.mp hz
  have hnR : (1 : ℝ) ≤ (n : ℝ) := by
    have h2 : ((1 : ℕ) : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    rwa [Nat.cast_one] at h2
  have hz0 : (0 : ℝ) ≤ z := by linarith
  have hzf : Nat.floor z = n := natFloor_eq hz0 (le_of_lt hz1) hz2
  have hgt : 1 < z := by linarith
  rw [tetGlobalDeriv_of_gt_one hgt]
  rw [hzf]

/-! ### Differentiability of a translated tower piece's first derivative -/

/-- The first derivative of the tower piece of height `n`, translated to its
cell `[n, n + 1]`, is differentiable with derivative
`tetShiftDeriv2 f f' f'' L n (y - n)`. -/
theorem tetShiftDeriv_cell_hasDerivAt {f f' f'' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ y, HasDerivAt f (f' y) y) (hf' : ∀ y, HasDerivAt f' (f'' y) y)
    (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ => tetShiftDeriv f f' L n (z - (n : ℝ)))
      (tetShiftDeriv2 f f' f'' L n (y - (n : ℝ))) y :=
  HasDerivAt.comp_sub_const (𝕜 := ℝ) y (n : ℝ)
    (tetShiftDeriv_hasDerivAt hf hf' n (y - (n : ℝ)))

end GlobalRegularity

namespace BaseTwo

/-! ### The global first derivative is differentiable -/

/-- The global first derivative of the spliced base-`2` function is
differentiable on `(-2, ∞)`, with derivative
`tetGlobalDeriv2 f f' f'' (log 2)`.

The proof splits into the kinds of point: inside the lower branch, at the seam
`y = -1`, inside the fundamental interval, at the junction `y = 1`, inside a
cell of the tower part, and at the integer junctions of the tower part. -/
theorem tetGlobalDeriv_hasDerivAt_two (y : ℝ) (hy : -2 < y) :
    HasDerivAt (GlobalRegularity.tetGlobalDeriv f f' (Real.log 2))
      (GlobalRegularity.tetGlobalDeriv2 f f' f'' (Real.log 2) y) y := by
  rcases lt_trichotomy y (-1) with hlt | heq | hgt
  · -- inside the lower branch
    have h1 : HasDerivAt (GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2))
        (GlobalRegularity.lowerLogExtDeriv2 f f' f'' (Real.log 2) y) y :=
      lowerLogExtDeriv_hasDerivAt_two y (by linarith) (by linarith)
    have heq' : GlobalRegularity.tetGlobalDeriv f f' (Real.log 2)
        =ᶠ[𝓝 y] GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2) :=
      GlobalRegularity.tetGlobalDeriv_eq_eventually_lower hlt
    have h2 := h1.congr_of_eventuallyEq heq'
    exact h2.congr_deriv (GlobalRegularity.tetGlobalDeriv2_of_lt_neg_one hlt).symm
  · -- the seam at y = -1
    subst heq
    have hL0 : HasDerivAt (GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2))
        (GlobalRegularity.lowerLogExtDeriv2 f f' f'' (Real.log 2) (-1)) (-1) :=
      lowerLogExtDeriv_hasDerivAt_two (-1) (by linarith) (by linarith)
    have hL : HasDerivAt (GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2))
        (f'' (-1)) (-1) :=
      hL0.congr_deriv lower_seam_two.2.2
    have hR : HasDerivAt f' (f'' (-1)) (-1) := f'_hasDerivAt (-1)
    have hFL : ∀ x, (-1 : ℝ) - 1 ≤ x → x ≤ -1 →
        GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x
          = GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2) x := by
      intro x hx1 hx2
      by_cases hx : x < -1
      · exact GlobalRegularity.tetGlobalDeriv_of_lt_neg_one hx
      · have hx3 : x = -1 := by linarith
        subst hx3
        rw [GlobalRegularity.tetGlobalDeriv_of_mem_neg_one]
        exact lower_seam_two.2.1.symm
    have hFR : ∀ x, (-1 : ℝ) ≤ x → x ≤ (-1 : ℝ) + 1 →
        GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x = f' x := by
      intro x hx1 hx2
      have hxm : -1 ≤ x := by linarith
      have hxm2 : x ≤ 1 := by linarith
      rw [GlobalRegularity.tetGlobalDeriv_of_mem_le hxm hxm2]
    have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
      (gL := GlobalRegularity.lowerLogExtDeriv f f' (Real.log 2))
      (gR := f')
      (F := GlobalRegularity.tetGlobalDeriv f f' (Real.log 2))
      (c := (-1 : ℝ)) (d0 := f'' (-1)) (ε := 1)
      (by linarith : (0 : ℝ) < 1) hFL hFR hL hR
    exact hglue.congr_deriv
      (GlobalRegularity.tetGlobalDeriv2_of_mem_neg_one).symm
  · -- above the seam
    rcases lt_or_ge y 1 with hlt1 | hge1
    · -- inside the fundamental interval
      have hym1 : -1 < y := by linarith
      have hym2 : -1 ≤ y := by linarith
      have hym3 : y ≤ 1 := by linarith
      have h1 : HasDerivAt f' (f'' y) y := f'_hasDerivAt y
      have heq' : GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) =ᶠ[𝓝 y] f' :=
        GlobalRegularity.tetGlobalDeriv_eq_eventually_gen hym1 hlt1
      have h2 := h1.congr_of_eventuallyEq heq'
      exact h2.congr_deriv
        (GlobalRegularity.tetGlobalDeriv2_of_mem_le hym2 hym3).symm
    · rcases eq_or_lt_of_le hge1 with heq1 | hgt1
      · -- the junction at y = 1
        subst heq1
        have hL : HasDerivAt f' (f'' 1) 1 := f'_hasDerivAt 1
        have hderiv1 : GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1 0 = f' 1 := by
          exact (global_tower_glue_C1_two 0).trans
            (GlobalRegularity.tetShiftDeriv_zero f f' (Real.log 2) 1)
        have hderiv2 : GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) 1 0 = f'' 1 := by
          exact (global_tower_glue_C2_two 0).trans
            (GlobalRegularity.tetShiftDeriv2_zero f f' f'' (Real.log 2) 1)
        have hone : (1 : ℝ) - ((1 : ℕ) : ℝ) = 0 := by rw [Nat.cast_one]; ring
        have hR0 :=
          GlobalRegularity.tetShiftDeriv_cell_hasDerivAt (L := Real.log 2)
            f_hasDerivAt f'_hasDerivAt 1 1
        have hR0' : HasDerivAt
            (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1
              (z - ((1 : ℕ) : ℝ)))
            (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) 1 0) 1 := by
          rw [hone] at hR0
          exact hR0
        have hR : HasDerivAt
            (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1
              (z - ((1 : ℕ) : ℝ)))
            (f'' 1) 1 :=
          hR0'.congr_deriv hderiv2
        have hFL : ∀ x, (1 : ℝ) - 1 / 2 ≤ x → x ≤ 1 →
            GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x = f' x := by
          intro x hx1 hx2
          have hxm : -1 ≤ x := by linarith
          rw [GlobalRegularity.tetGlobalDeriv_of_mem_le hxm hx2]
        have hFR : ∀ x, (1 : ℝ) ≤ x → x ≤ (1 : ℝ) + 1 / 2 →
            GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x
              = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1 (x - ((1 : ℕ) : ℝ)) := by
          intro x hx1 hx2
          by_cases hx : x = 1
          · subst hx
            rw [GlobalRegularity.tetGlobalDeriv_of_mem_one]
            rw [hone]
            exact hderiv1.symm
          · have hxne : 1 ≠ x := by
              intro hcon
              exact hx hcon.symm
            have hxgt : 1 < x := lt_of_le_of_ne hx1 hxne
            have hfloor : Nat.floor x = 1 := by
              have hz : (0 : ℝ) ≤ x := by linarith
              have hxle : ((1 : ℕ) : ℝ) ≤ x := by rw [Nat.cast_one]; linarith
              have hxlt : x < ((1 : ℕ) : ℝ) + 1 := by rw [Nat.cast_one]; linarith
              exact GlobalRegularity.natFloor_eq hz hxle hxlt
            rw [GlobalRegularity.tetGlobalDeriv_of_gt_one hxgt]
            rw [hfloor]
        have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
          (gL := f')
          (gR := fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) 1
            (z - ((1 : ℕ) : ℝ)))
          (F := GlobalRegularity.tetGlobalDeriv f f' (Real.log 2))
          (c := (1 : ℝ)) (d0 := f'' 1) (ε := 1 / 2)
          (by linarith : (0 : ℝ) < 1 / 2) hFL hFR hL hR
        exact hglue.congr_deriv
          (GlobalRegularity.tetGlobalDeriv2_of_mem_one).symm
      · -- above 1
        obtain ⟨hn1, hfloor_le, hfloor_lt⟩ :=
          GlobalRegularity.natFloor_index_facts y hgt1
        by_cases hint : (Nat.floor y : ℝ) < y
        · -- inside a cell of the tower part
          have heq' : GlobalRegularity.tetGlobalDeriv f f' (Real.log 2)
              =ᶠ[𝓝 y] fun z => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (Nat.floor y)
                (z - (Nat.floor y : ℝ)) :=
            GlobalRegularity.tetGlobalDeriv_eq_eventually_cell hn1 hint hfloor_lt
          have h1 :=
            GlobalRegularity.tetShiftDeriv_cell_hasDerivAt (L := Real.log 2)
              f_hasDerivAt f'_hasDerivAt (Nat.floor y) y
          have h2 := h1.congr_of_eventuallyEq heq'
          exact h2.congr_deriv (GlobalRegularity.tetGlobalDeriv2_of_gt_one hgt1).symm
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
          have hmR : (1 : ℝ) ≤ (m : ℝ) := by
            have h2 : ((1 : ℕ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hm1
            rwa [Nat.cast_one] at h2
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
          -- the left branch, of height `m`
          have hL0 : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) m (y - (m : ℝ))) y :=
            GlobalRegularity.tetShiftDeriv_cell_hasDerivAt (L := Real.log 2)
              f_hasDerivAt f'_hasDerivAt m y
          have hL0' : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) m 1) y := by
            rw [hmy1] at hL0
            exact hL0
          have hL : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m (z - (m : ℝ)))
              (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (m + 1) 0) y :=
            hL0'.congr_deriv (global_tower_glue_C2_two m).symm
          -- the right branch, of height `m + 1`
          have hR0 : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1)
                (z - ((m + 1 : ℕ) : ℝ)))
              (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (m + 1)
                (y - ((m + 1 : ℕ) : ℝ))) y :=
            GlobalRegularity.tetShiftDeriv_cell_hasDerivAt (L := Real.log 2)
              f_hasDerivAt f'_hasDerivAt (m + 1) y
          have hR : HasDerivAt
              (fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1)
                (z - ((m + 1 : ℕ) : ℝ)))
              (GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (m + 1) 0) y := by
            rw [hmy0] at hR0
            exact hR0
          have hFL : ∀ x, y - 1 / 2 ≤ x → x ≤ y →
              GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x
                = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m (x - (m : ℝ)) := by
            intro x hx1 hx2
            by_cases hx : x < y
            · have hx3 : (m : ℝ) ≤ x := by linarith
              have hx4 : x < (m : ℝ) + 1 := by linarith
              have hxgt : 1 < x := by linarith
              have hfloor : Nat.floor x = m := by
                have hz : (0 : ℝ) ≤ x := by linarith
                exact GlobalRegularity.natFloor_eq hz hx3 hx4
              rw [GlobalRegularity.tetGlobalDeriv_of_gt_one hxgt]
              rw [hfloor]
            · have hx3 : x = y := by linarith
              rw [hx3]
              rw [GlobalRegularity.tetGlobalDeriv_of_gt_one hgt1]
              rw [hmyfloor]
              rw [← hm]
              rw [hmy1]
              exact global_tower_glue_C1_two m
          have hFR : ∀ x, y ≤ x → x ≤ y + 1 / 2 →
              GlobalRegularity.tetGlobalDeriv f f' (Real.log 2) x
                = GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1)
                  (x - ((m + 1 : ℕ) : ℝ)) := by
            intro x hx1 hx2
            have hxgt : 1 < x := by linarith
            have hfloor : Nat.floor x = m + 1 := by
              have hz : (0 : ℝ) ≤ x := by linarith
              have hxle : ((m + 1 : ℕ) : ℝ) ≤ x := by rw [hmc]; linarith
              have hxlt : x < ((m + 1 : ℕ) : ℝ) + 1 := by rw [hmc]; linarith
              exact GlobalRegularity.natFloor_eq hz hxle hxlt
            rw [GlobalRegularity.tetGlobalDeriv_of_gt_one hxgt]
            rw [hfloor]
          have hglue := GlobalRegularity.hasDerivAt_piecewise_of_glue_local
            (gL := fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) m
              (z - (m : ℝ)))
            (gR := fun z : ℝ => GlobalRegularity.tetShiftDeriv f f' (Real.log 2) (m + 1)
              (z - ((m + 1 : ℕ) : ℝ)))
            (F := GlobalRegularity.tetGlobalDeriv f f' (Real.log 2))
            (c := y)
            (d0 := GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (m + 1) 0)
            (ε := 1 / 2)
            (by linarith : (0 : ℝ) < 1 / 2) hFL hFR hL hR
          have htarget : GlobalRegularity.tetGlobalDeriv2 f f' f'' (Real.log 2) y
              = GlobalRegularity.tetShiftDeriv2 f f' f'' (Real.log 2) (m + 1) 0 := by
            rw [GlobalRegularity.tetGlobalDeriv2_of_gt_one hgt1]
            rw [hmyfloor]
            rw [← hm]
          exact hglue.congr_deriv htarget.symm

end BaseTwo

#print axioms GlobalRegularity.tetGlobalDeriv2_of_mem_le
#print axioms GlobalRegularity.tetShiftDeriv_cell_hasDerivAt
#print axioms BaseTwo.tetGlobalDeriv_hasDerivAt_two

end Tools.TetrationC2
