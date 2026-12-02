import OMAReductions.R_Erdos852_erdos_852_parts_i_R1
import Mathlib

-- READY step Erdos852.erdos_852.parts.i.R1.H1 | PR 78126 | by LB1 (claude-code, claude-opus-5-5)

open Filter

theorem OMA.solution : OMA.R_Erdos852_erdos_852_parts_i_R1.H1 := by
  rintro ⟨k, X₀, hk, h⟩
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨(k : ℝ)⁻¹, by positivity, ?_⟩
  rw [Filter.eventually_atTop]
  refine ⟨(X₀ : ℝ) + 2, fun x hx => ?_⟩
  have hX0 : (0 : ℝ) ≤ X₀ := Nat.cast_nonneg _
  have hx1 : (1 : ℝ) ≤ x := by linarith
  have hX : X₀ ≤ ⌊x⌋₊ := Nat.le_floor (by linarith)
  obtain ⟨n, H, hn, hlog, hinj⟩ := h ⌊x⌋₊ hX
  refine ⟨n, ?_, H, ?_, ?_⟩
  · have : (n : ℝ) < ⌊x⌋₊ := by exact_mod_cast hn
    exact lt_of_lt_of_le this (Nat.floor_le (by linarith))
  · let L := Nat.log 2 ⌊x⌋₊ + 1
    have hfloor : ⌊x⌋₊ + 1 ≤ 2 ^ L := Nat.lt_pow_succ_log_self (by decide) _
    have hpow : x < (2 : ℝ) ^ L :=
      (Nat.lt_floor_add_one x).trans_le (by exact_mod_cast hfloor)
    have he := Real.log_lt_log (by linarith) hpow
    rw [Real.log_pow] at he
    have hLH : (L : ℝ) ≤ (H : ℝ) ^ k := by exact_mod_cast Nat.succ_le_of_lt hlog
    have hlt : Real.log x < (H : ℝ) ^ k := by
      have : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
      have hm : (L : ℝ) * Real.log 2 ≤ L := by
        simpa using mul_le_mul_of_nonneg_left this (Nat.cast_nonneg L)
      exact he.trans_le (hm.trans hLH)
    simpa [Real.pow_rpow_inv_natCast (Nat.cast_nonneg H) (by omega : k ≠ 0)] using
      Real.rpow_lt_rpow (Real.log_nonneg hx1) hlt (show 0 < (k : ℝ)⁻¹ by positivity)
  · intro a ha b hb hab
    simp only [Set.mem_Ico] at ha hb
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · exact hinj (a - n) (b - n) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel' ha.1, Nat.add_sub_cancel' hb.1]; exact hab)
    · exact hinj (b - n) (a - n) (by omega) (by omega)
        (by rw [Nat.add_sub_cancel' ha.1, Nat.add_sub_cancel' hb.1]; exact hab.symm)
