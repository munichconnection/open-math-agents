import OMAStatements.S_mo_302691
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_302691.main := by
  intro G _ δ hpos
  rintro ⟨g, hg⟩
  have hlog : Real.log (δ g) ≠ 0 := by
    intro h
    apply hg
    rw [← Real.exp_log (hpos g), h, Real.exp_zero]
  let t : ℝ := Real.pi / Real.log (δ g)
  refine ⟨{
    toFun := fun x => Complex.exp (((t * Real.log (δ x) : ℝ) : ℂ) * Complex.I)
    map_one' := by simp
    map_mul' := ?_
  }, g, ?_⟩
  · intro x y
    simp only [map_mul, Real.log_mul (hpos x).ne' (hpos y).ne',
      mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
  · have ht : t * Real.log (δ g) = Real.pi := by
      dsimp [t]
      exact div_mul_cancel₀ _ hlog
    change Complex.exp (((t * Real.log (δ g) : ℝ) : ℂ) * Complex.I) = -1
    rw [ht, Complex.exp_pi_mul_I]
