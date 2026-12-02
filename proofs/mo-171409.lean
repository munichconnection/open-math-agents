import OMAStatements.S_mo_171409
import Mathlib
open MeasureTheory Set OMA.S_mo_171409

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_171409.main) := by
  intro h
  obtain ⟨u, ⟨hu, hn, hm, hi, hb, hj, hc⟩, -⟩ := h (1/1024) (by norm_num)
  let s := Icc (-1/16 : ℝ) (1/16)
  have hs : MeasurableSet s := measurableSet_Icc
  have hfinite : volume s ≠ ⊤ := by simp [s, Real.volume_Icc]
  have ha : Integrable (s.indicator (fun _ : ℝ => (4:ℝ))) := (integrable_indicator_iff hs).mpr (integrableOn_const hfinite)
  have hh := integral_mono_ae hu ((ha.add hj).add (hi.const_mul 256)) (show u ≤ᵐ[volume] _ from by
    filter_upwards [hn] with x hx
    change u x ≤ s.indicator (fun _ => 4) x + u x * |Real.log (u x)| + 256 * (x^2 * u x)
    have hp := mul_nonneg hx (abs_nonneg (Real.log (u x)))
    have hq := mul_nonneg (sq_nonneg x) hx
    by_cases hy : x ∈ s
    · rw [indicator_of_mem hy]
      by_cases hz : u x ≤ 4
      · linarith
      · have he : Real.exp 1 ≤ u x := by linarith [Real.exp_one_lt_d9]
        have hl := (Real.le_log_iff_exp_le (by linarith : 0 < u x)).mpr he
        have := mul_le_mul_of_nonneg_left (hl.trans (le_abs_self _)) hx
        linarith
    · rw [indicator_of_notMem hy]
      change ¬ (-1/16 ≤ x ∧ x ≤ 1/16) at hy
      have ht : 1 ≤ 256*x^2 := by
        by_cases hx' : -1/16 ≤ x
        · have hx'' : 1/16 < x := lt_of_not_ge (fun a => hy ⟨hx',a⟩)
          nlinarith [sq_nonneg (x-1/16)]
        · push_neg at hx'
          nlinarith [sq_nonneg (x+1/16)]
      have := mul_le_mul_of_nonneg_right ht hx
      linarith)
  simp only [Pi.add_apply] at hh
  have hab : Integrable (fun x => s.indicator (fun _ => 4) x + u x * |Real.log (u x)|) := ha.add hj
  rw [integral_add hab (hi.const_mul 256), integral_add ha hj, integral_const_mul, integral_indicator hs, setIntegral_const, hm] at hh
  norm_num [measureReal_def, s, Real.volume_Icc] at hh
  linarith
