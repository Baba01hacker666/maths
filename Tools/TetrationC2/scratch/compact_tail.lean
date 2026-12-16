/-- `slopeQuadQ` is increasing on `[9/4, 4]`: writing `u = L - 9/4` and
`v = L0 - 9/4` the difference `Q(L) - Q(L0)` is
`(L - L0) (411 + 444 (u + v) + 96 (u² + uv + v²))`. -/
lemma slopeQuadQ_mono {L L0 : ℝ} (hL0 : (9 / 4 : ℝ) ≤ L0) (h0' : L0 ≤ L) (h1 : L ≤ 4) :
    slopeQuadQ L0 ≤ slopeQuadQ L := by
  have hid : slopeQuadQ L - slopeQuadQ L0
      = (L - L0) * (96 * (L ^ 2 + L * L0 + L0 ^ 2) - 204 * (L + L0) - 129) := by
    unfold slopeQuadQ
    ring
  have hfac : 0 ≤ 96 * (L ^ 2 + L * L0 + L0 ^ 2) - 204 * (L + L0) - 129 := by
    have hid2 : 96 * (L ^ 2 + L * L0 + L0 ^ 2) - 204 * (L + L0) - 129
        = 411 + 444 * ((L - 9 / 4) + (L0 - 9 / 4)) +
            96 * ((L - 9 / 4) ^ 2 + (L - 9 / 4) * (L0 - 9 / 4) + (L0 - 9 / 4) ^ 2) := by
      ring
    rw [hid2]
    have hu : 0 ≤ L - 9 / 4 := by linarith
    have hv : 0 ≤ L0 - 9 / 4 := by linarith
    have hsq1 : 0 ≤ (L - 9 / 4) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ (L0 - 9 / 4) ^ 2 := sq_nonneg _
    have hpr : 0 ≤ (L - 9 / 4) * (L0 - 9 / 4) := mul_nonneg hu hv
    have hsum : 0 ≤ (L - 9 / 4) + (L0 - 9 / 4) := by linarith
    linarith
  have hid3 : slopeQuadQ L - slopeQuadQ L0
      = (L - L0) * (96 * (L ^ 2 + L * L0 + L0 ^ 2) - 204 * (L + L0) - 129) := hid
  rw [hid3]
  exact mul_nonneg (by linarith) hfac

/-- `slopeQuadR` is increasing for arguments at least `9/4`. -/
lemma slopeQuadR_mono {L L0 : ℝ} (hL0 : (9 / 4 : ℝ) ≤ L0) (h0' : L0 ≤ L) :
    slopeQuadR L0 ≤ slopeQuadR L := by
  have hid : slopeQuadR L - slopeQuadR L0 = (L - L0) * (1056 * (L + L0) + 360) := by
    unfold slopeQuadR
    ring
  have hLpos : 0 ≤ L := by linarith
  have hL0pos : 0 ≤ L0 := by linarith
  have hsum : 0 ≤ L + L0 := by linarith
  rw [hid]
  exact mul_nonneg (by linarith) (by positivity)

/-- The witness `x₀ = 9 / (2 L)` gives a positive value of the slope quadratic
whenever `9/4 ≤ L ≤ 4` and `b = exp L`: the `b²` term of the quadratic
cancels, leaving `4 L quadPoly = R(L) + b L Q(L)`. -/
theorem quadPoly_pos_witness9 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : (9 / 4 : ℝ) ≤ L) (h1 : L ≤ 4) :
    0 < quadPoly b L (9 / (2 * L)) := by
  have hLpos : 0 < L := by linarith
  have hLne : L ≠ 0 := by linarith
  have h2L : (2 : ℝ) * L ≠ 0 := by
    intro h
    have h3' : L = 0 := by linarith
    exact hLne h3'
  have hid : 4 * L * quadPoly b L (9 / (2 * L)) = slopeQuadR L + b * L * slopeQuadQ L := by
    unfold quadPoly quadA quadB quadC slopeQuadR slopeQuadQ
    field_simp [h2L]
    ring
  have hmain : 0 < 4 * L * quadPoly b L (9 / (2 * L)) := by
    rw [hid]
    rcases le_total L (253 / 100) with hA | hA
    · have hb13 : b ≤ 13 := by
        have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
        rw [← hexpL]
        exact le_trans (Real.exp_le_exp.mpr (by linarith)) exp_le_two_fiftythree
      have hQmono : slopeQuadQ (9 / 4) ≤ slopeQuadQ L :=
        slopeQuadQ_mono (by linarith) (by linarith) (by linarith)
      have hRmono : slopeQuadR (9 / 4) ≤ slopeQuadR L :=
        slopeQuadR_mono (by linarith) (by linarith)
      have hQ0 : slopeQuadQ (9 / 4) = -(297 / 2) := by
        unfold slopeQuadQ
        norm_num
      have hR0 : slopeQuadR (9 / 4) = 5850 := by
        unfold slopeQuadR
        norm_num
      have hBL : 13 * (253 / 100) ≤ b * L := by
        have h1' := mul_le_mul_of_nonneg_right (by linarith : b ≤ 13) (by linarith : (0 : ℝ) ≤ L)
        have h2' := mul_le_mul_of_nonneg_right (by linarith : L ≤ 253 / 100)
          (by norm_num : (0 : ℝ) ≤ 13)
        linarith
      have hq : -(297 / 2) ≤ slopeQuadQ L := by linarith [hQmono, hQ0]
      have hstep1 : b * L * (-(297 / 2)) ≤ b * L * slopeQuadQ L :=
        mul_le_mul_of_nonneg_left hq (by positivity)
      have hstep2 : 13 * (253 / 100) * (-(297 / 2)) ≤ b * L * (-(297 / 2)) :=
        mul_le_mul_of_nonpos_right hBL (by norm_num)
      have hstep3 : 13 * (253 / 100) * (-(297 / 2)) ≤ b * L * slopeQuadQ L :=
        le_trans hstep2 hstep1
      have hRpos : 5850 ≤ slopeQuadR L := by linarith [hRmono, hR0]
      have hpos : (0 : ℝ) < 5850 + 13 * (253 / 100) * (-(297 / 2)) := by norm_num
      linarith
    · have hQmono : slopeQuadQ (253 / 100) ≤ slopeQuadQ L :=
        slopeQuadQ_mono (by linarith) (by linarith) (by linarith)
      have hRmono : slopeQuadR (253 / 100) ≤ slopeQuadR L :=
        slopeQuadR_mono (by linarith) (by linarith)
      have hQpos : 0 < slopeQuadQ L := by
        have hx : 0 < slopeQuadQ (253 / 100) := by
          unfold slopeQuadQ
          norm_num
        linarith
      have hBL : 0 ≤ b * L := by positivity
      have hQprod : 0 ≤ b * L * slopeQuadQ L := by positivity
      have hRpos : 0 < slopeQuadR L := by
        have hx : 0 < slopeQuadR (253 / 100) := by
          unfold slopeQuadR
          norm_num
        linarith
      linarith
  exact (mul_pos_iff.mp hmain).2

/-- `quadPolyTwo b L > 0` for `1/3 ≤ L ≤ 9/4` and `b = exp L`, obtained by
splitting the interval into seven rational regimes. -/
theorem quadPolyTwo_pos_of_log_small (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : (1 / 3 : ℝ) ≤ L) (h1 : L ≤ 9 / 4) :
    0 < quadPolyTwo b L := by
  rcases le_total L (3 / 4) with hA | hA
  · exact quadPolyTwo_pos_r1 b L hb hL h0 hA
  rcases le_total L (10 / 7) with hB | hB
  · exact quadPolyTwo_pos_r2 b L hb hL hA hB
  rcases le_total L (12 / 7) with hC | hC
  · exact quadPolyTwo_pos_r3 b L hb hL hB hC
  rcases le_total L (15 / 8) with hD | hD
  · exact quadPolyTwo_pos_r4 b L hb hL hC hD
  rcases le_total L 2 with hE | hE
  · exact quadPolyTwo_pos_r5 b L hb hL hD hE
  rcases le_total L (21 / 10) with hF | hF
  · exact quadPolyTwo_pos_r6 b L hb hL hE hF
  exact quadPolyTwo_pos_r7 b L hb hL hF h1

end CompactRange

/-- The discriminant of the compatibility quadratic is strictly positive for
every base `b > exp (1 / exp 1)`.

The proof splits `L = log b` into the compact range `1/3 ≤ L ≤ 9/4`, where the
witness `x₀ = 2` works, the middle range `9/4 ≤ L ≤ 4`, where the witness
`x₀ = 9 / (2 L)` works, and the large range `L ≥ 4`, where the size estimate
`quadDisc_pos_of_large` applies. -/
theorem quadDisc_pos_of_base (b : ℝ) (hbbig : Real.exp (1 / Real.exp 1) < b) :
    0 < quadDisc b (Real.log b) := by
  have hb : 0 < b := lt_trans (Real.exp_pos _) hbbig
  have hLbig : (1 / Real.exp 1 : ℝ) < Real.log b := log_gt_inv_exp_of_base b hbbig
  have hAneg : quadA b (Real.log b) < 0 := quadA_neg b (Real.log b) hb rfl hLbig
  rcases le_total (Real.log b) (9 / 4) with hA | hA
  · have hL0 : (1 / 3 : ℝ) ≤ Real.log b := by
      have h1 : (1 / 3 : ℝ) < 1 / Real.exp 1 :=
        one_div_lt_one_div_of_lt (Real.exp_pos 1) Real.exp_one_lt_three
      linarith
    have hq : 0 < quadPolyTwo b (Real.log b) :=
      quadPolyTwo_pos_of_log_small b (Real.log b) hb rfl hL0 hA
    have hid : 2 * quadPoly b (Real.log b) 2 = quadPolyTwo b (Real.log b) := by
      unfold quadPoly quadA quadB quadC quadPolyTwo slopeQuadP
      ring
    rw [hid] at hq
    have hq' : 0 < quadPoly b (Real.log b) 2 := by linarith
    exact quadDisc_pos_of_witness b (Real.log b) 2 hAneg hq'
  rcases le_total (Real.log b) 4 with hB | hB
  · have hq : 0 < quadPoly b (Real.log b) (9 / (2 * Real.log b)) :=
      quadPoly_pos_witness9 b (Real.log b) hb rfl hA hB
    exact quadDisc_pos_of_witness b (Real.log b) (9 / (2 * Real.log b)) hAneg hq
  · exact quadDisc_pos_of_large b (Real.log b) hb rfl (by linarith)

/-- For every base `b > exp (1 / exp 1)` the explicit slope `physSlope` is the
physical branch of the compatibility quadratic: this is the unconditional
version of `physSlope_is_physical_of_base`. -/
theorem physSlope_is_physical_of_all (b : ℝ) (hbbig : Real.exp (1 / Real.exp 1) < b) :
    IsPhysicalBranch b (Real.log b) (physSlope b (Real.log b)) :=
  physSlope_is_physical_of_base b hbbig (quadDisc_pos_of_base b hbbig)
