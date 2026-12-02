import OMAStatements.S_mo_289493
import Mathlib

open Filter MeasureTheory

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289493.main) := by
  intro H
  let μ : Measure ℝ := Measure.dirac 0
  haveI : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  let F : Filtration ℕ (inferInstance : MeasurableSpace ℝ) :=
    Filtration.const ℕ _ le_rfl
  let x : ℕ → ℝ → ℝ := fun n _ => (-2 : ℝ) ^ n
  let M : ℕ → ℝ → ℝ := fun _ => 0
  have hLip : LipschitzWith 1 (fun y : ℝ => -y) := LipschitzWith.id.neg
  have hrec : ∀ t, ∀ᵐ ω ∂μ, x (t + 1) ω = x t ω + (3 : ℝ) • (-x t ω + M (t + 1) ω) := by
    intro t
    apply ae_of_all
    intro ω
    simp [x, M, pow_succ, smul_eq_mul]
    ring
  have hc := H Unit ℝ ℝ (fun _ => ContinuousLinearMap.id ℝ ℝ) (fun _ => 1)
    (by intro i u; simp [Real.inner_apply])
    (by intro u v huv; exact congrFun huv ())
    μ F x M (fun _ => 3) (fun y => -y) ⟨1, hLip⟩ (by intro t; norm_num)
    (by intro t; change StronglyMeasurable[ F t ] (fun _ : ℝ => (-2 : ℝ)^t); exact stronglyMeasurable_const)
    (by intro t; change StronglyMeasurable[ F t ] (fun _ : ℝ => (0 : ℝ)); exact stronglyMeasurable_const)
    (by intro t; exact integrable_zero ℝ ℝ μ)
    (by intro t; change μ[(0 : ℝ → ℝ) | F t] =ᵐ[μ] 0; rw [condExp_zero]) hrec
  obtain ⟨ω, l, hl⟩ := hc.exists
  have hu : Tendsto (fun n : ℕ => ‖x n ω‖) atTop atTop := by
    simpa [x, norm_pow, Real.norm_eq_abs] using
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  exact not_tendsto_atTop_of_tendsto_nhds hl.norm hu
