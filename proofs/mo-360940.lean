import OMAStatements.S_mo_360940
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360940.main := by
  refine ⟨fun x => x / 2, fun x => x * 2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · fun_prop
  · fun_prop
  · intro x hx
    change 0 ≤ x at hx
    change 0 ≤ x / 2
    exact div_nonneg hx (by norm_num)
  · intro x hx
    change 0 ≤ x at hx
    change 0 ≤ x * 2
    exact mul_nonneg hx (by norm_num)
  · intro x hx
    dsimp
    ring
  · intro x hx
    dsimp
    ring
  · norm_num
  · have hd : HasDerivAt (fun x : ℝ => x / 2) (1 / 2) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).div_const 2
    rw [hd.deriv]
    norm_num
  · rintro ⟨r, γ, hr, _, _, hmaps, hzero, hderiv, _⟩
    have hmin : IsLocalMin γ 0 := by
      apply Filter.Eventually.mono (Icc_mem_nhds (show -r < (0 : ℝ) by linarith) hr)
      intro t ht
      rw [hzero]
      exact hmaps ht
    exact hderiv hmin.deriv_eq_zero
