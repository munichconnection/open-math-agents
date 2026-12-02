import OMAStatements.S_mo_206832

theorem OMA.solution : type_of% @OMA.S_mo_206832.main := by
  intro ε hε
  refine ⟨min (1 / 2) (ε / 8), ?_, ?_, ?_, ?_, ?_⟩
  · positivity
  · exact lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  · constructor <;> linarith [min_le_left (1 / 2) (ε / 8), lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 8)]
  · constructor <;> linarith [min_le_left (1 / 2) (ε / 8), lt_min (by norm_num : (0 : ℝ) < 1 / 2) (by positivity : 0 < ε / 8)]
  · set t := min (1 / 2) (ε / 8)
    have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
    have htε : t ≤ ε / 8 := min_le_right _ _
    have h1 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 - t, 1 + t) = 2 * t := by
      unfold OMA.S_mo_206832.euclid
      have hsq : (1 - t - (1 - t)) ^ 2 + (1 - t - (1 + t)) ^ 2 = (2 * t) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
    have h2 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 + t, 1 - t) = 2 * t := by
      unfold OMA.S_mo_206832.euclid
      have hsq : (1 - t - (1 + t)) ^ 2 + (1 - t - (1 - t)) ^ 2 = (2 * t) ^ 2 := by ring
      rw [hsq, Real.sqrt_sq (by linarith)]
    have h3 : OMA.S_mo_206832.euclid (1 - t, 1 - t) (1 + t, 1 + t) ≤ 3 * t := by
      unfold OMA.S_mo_206832.euclid
      rw [Real.sqrt_le_iff]
      refine ⟨by linarith, ?_⟩
      nlinarith
    linarith
