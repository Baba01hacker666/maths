/-- `quadPolyTwo b L > 0` when `L` lies in `[1/3, 3/4]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r1 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((1 : ℝ) / 3) ≤ L) (h1 : L ≤ ((3 : ℝ) / 4)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((1059 : ℝ) / 500) := by
    rw [← hexpL]
    exact exp_le_three_quarters
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((1059 : ℝ) / 500) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((1059 : ℝ) / 500) L := by
    refine quadPolyTwo_pos_of_expansion (L0 := ((1 : ℝ) / 3)) (h := ((5 : ℝ) / 12))
      ((183044479 : ℝ) / 6750000) ((35969549 : ℝ) / 450000) ((24421287 : ℝ) / 250000) ((45307903 : ℝ) / 250000) ((-3114519 : ℝ) / 62500)
      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[3/4, 10/7]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r2 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((3 : ℝ) / 4) ≤ L) (h1 : L ≤ ((10 : ℝ) / 7)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((4173 : ℝ) / 1000) := by
    rw [← hexpL]
    exact exp_le_ten_sevenths
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((4173 : ℝ) / 1000) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((4173 : ℝ) / 1000) L := by
    refine quadPolyTwo_pos_of_expansion (L0 := ((3 : ℝ) / 4)) (h := ((19 : ℝ) / 28))
      ((320911751 : ℝ) / 32000000) ((97620717 : ℝ) / 3200000) ((921047917 : ℝ) / 4000000) ((219161787 : ℝ) / 1000000) ((-15970071 : ℝ) / 250000)
      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[10/7, 12/7]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r3 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((10 : ℝ) / 7) ≤ L) (h1 : L ≤ ((12 : ℝ) / 7)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((5553 : ℝ) / 1000) := by
    rw [← hexpL]
    exact exp_le_twelve_sevenths
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((5553 : ℝ) / 1000) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((5553 : ℝ) / 1000) L := by
    refine quadPolyTwo_pos_of_expansion (L0 := ((10 : ℝ) / 7)) (h := ((2 : ℝ) / 7))
      ((18194003 : ℝ) / 2401000) ((1531099949 : ℝ) / 3430000) ((3235727059 : ℝ) / 4900000) ((1169689473 : ℝ) / 7000000) ((-13588191 : ℝ) / 250000)
      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[12/7, 15/8]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r4 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((12 : ℝ) / 7) ≤ L) (h1 : L ≤ ((15 : ℝ) / 8)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((6521 : ℝ) / 1000) := by
    rw [← hexpL]
    exact exp_le_fifteen_eighths
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((6521 : ℝ) / 1000) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((6521 : ℝ) / 1000) L := by
    refine quadPolyTwo_pos_of_expansion (L0 := ((12 : ℝ) / 7)) (h := ((9 : ℝ) / 56))
      ((392212633 : ℝ) / 15006250) ((37059840939 : ℝ) / 42875000) ((12504961977 : ℝ) / 12250000) ((1677259889 : ℝ) / 7000000) ((-9644559 : ℝ) / 250000)
      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[15/8, 2]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r5 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((15 : ℝ) / 8) ≤ L) (h1 : L ≤ ((2 : ℝ))) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((739 : ℝ) / 100) := by
    rw [← hexpL]
    exact exp_le_two
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((739 : ℝ) / 100) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((739 : ℝ) / 100) L := by
    refine quadPolyTwo_pos_of_expansion (L0 := ((15 : ℝ) / 8)) (h := ((1 : ℝ) / 8))
      ((558043 : ℝ) / 16384) ((33574803 : ℝ) / 25600) ((11708947 : ℝ) / 8000) ((3782941 : ℝ) / 10000) ((-45079 : ℝ) / 2500)
      h0 (by linarith) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[2, 21/10]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r6 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((2 : ℝ)) ≤ L) (h1 : L ≤ ((21 : ℝ) / 10)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((8167 : ℝ) / 1000) := by
    rw [← hexpL]
    exact exp_le_twentyone_tenths
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((8167 : ℝ) / 1000) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((8167 : ℝ) / 1000) L := by
    refine quadPolyTwo_pos_of_expansion_nonneg (L0 := ((2 : ℝ)))
      ((10756361 : ℝ) / 125000) ((94623939 : ℝ) / 50000) ((1006009669 : ℝ) / 500000) ((554057447 : ℝ) / 1000000) ((1363889 : ℝ) / 250000)
      h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

/-- `quadPolyTwo b L > 0` when `L` lies in `[21/10, 9/4]` and `b = exp L`. -/
theorem quadPolyTwo_pos_r7 (b L : ℝ) (hb : 0 < b) (hL : L = Real.log b)
    (h0 : ((21 : ℝ) / 10) ≤ L) (h1 : L ≤ ((9 : ℝ) / 4)) :
    0 < quadPolyTwo b L := by
  have hexpL : Real.exp L = b := exp_eq_of_log b L hb hL
  have hbB : b ≤ ((1186 : ℝ) / 125) := by
    rw [← hexpL]
    exact exp_le_nine_quarters
  have hP : 0 ≤ slopeQuadP L := slopeQuadP_nonneg (by linarith [h0]) (by linarith [h1])
  have hmono : quadPolyTwo ((1186 : ℝ) / 125) L ≤ quadPolyTwo b L :=
    quadPolyTwo_mono hbB (by linarith [h0]) hP (by nlinarith [h1])
  have hq : 0 < quadPolyTwo ((1186 : ℝ) / 125) L := by
    refine quadPolyTwo_pos_of_expansion_nonneg (L0 := ((21 : ℝ) / 10))
      ((1776324083 : ℝ) / 19531250) ((5617782147 : ℝ) / 1953125) ((1213062186 : ℝ) / 390625) ((74573308 : ℝ) / 78125) ((882384 : ℝ) / 15625)
      h0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    unfold quadPolyTwo slopeQuadP
    ring
  linarith

