import OMAStatements.S_mo_114493
import Mathlib

/-! Disproof. The hypothesis only asks the `f i` to have no common zero in the polydisc, not the
corona condition `inf_z max_i ‖f i z‖ > 0`. Take `k = 2`, `n = 1` and `f 0 z = (1 + z 0) / 2`: it is
holomorphic, bounded by `1`, and nonzero on the open polydisc. A solution `g` would satisfy
`g 0 z = 2 / (1 + z 0)`, which is unbounded: at the constant point `z = ε - 1` (inside the
polydisc for `0 < ε < 1`) it has norm `2 / ε`, exceeding any proposed bound `M`. -/

open OMA.S_mo_114493 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_114493.main) := by
  intro h
  set f : Fin 1 → (Fin 2 → ℂ) → ℂ := fun _ z => (1 + z 0) / 2 with hf
  have hball : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ‖z 0‖ < 1 := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact lt_of_le_of_lt (norm_le_pi_norm z 0) hz
  have hbdd : ∀ i, BddHol (f i) := by
    intro i
    refine ⟨?_, 1, fun z hz => ?_⟩
    · simp only [hf]
      fun_prop
    · have h0 := hball z hz
      have h1 : ‖1 + z 0‖ ≤ 1 + ‖z 0‖ := by simpa using norm_add_le (1 : ℂ) (z 0)
      simp only [hf, norm_div]
      rw [div_le_iff₀ (by norm_num)]
      norm_num
      linarith
  have hnz : ∀ z ∈ Metric.ball (0 : Fin 2 → ℂ) 1, ∃ i, f i z ≠ 0 := by
    intro z hz
    refine ⟨0, ?_⟩
    simp only [hf]
    intro h0
    have h1 : z 0 = -1 := by linear_combination 2 * h0
    have := hball z hz
    rw [h1, norm_neg, norm_one] at this
    exact lt_irrefl _ this
  obtain ⟨g, hg, hfg⟩ := h 2 le_rfl 1 f hbdd hnz
  obtain ⟨-, M, hM⟩ := hg 0
  set ε : ℝ := 1 / (2 * (|M| + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : ε < 1 := by
    rw [hε, div_lt_one (by positivity)]
    linarith [abs_nonneg M]
  set z : Fin 2 → ℂ := fun _ => ((ε - 1 : ℝ) : ℂ) with hz
  have hzb : z ∈ Metric.ball (0 : Fin 2 → ℂ) 1 := by
    rw [Metric.mem_ball, dist_zero_right, pi_norm_lt_iff one_pos]
    intro i
    simp only [hz, Complex.norm_real, Real.norm_eq_abs]
    rw [abs_lt]
    constructor <;> linarith
  have h1 := hfg z hzb
  rw [Fin.sum_univ_one] at h1
  have h2 := hM z hzb
  have e : f 0 z = (ε : ℂ) / 2 := by
    simp only [hf, hz]
    push_cast
    ring
  have h3 : (ε : ℂ) / 2 * g 0 z = 1 := by
    rw [← e]
    exact h1
  have h4 : ε / 2 * ‖g 0 z‖ = 1 := by
    have := congrArg norm h3
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε0, norm_one] at this
    norm_num at this
    linarith
  have h5 : ε * (2 * (|M| + 1)) = 1 := by
    rw [hε]
    field_simp
  have h6 := mul_le_mul_of_nonneg_left h2 hε0.le
  have h7 := mul_le_mul_of_nonneg_left (le_abs_self M) hε0.le
  nlinarith
