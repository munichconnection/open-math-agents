import OMAStatements.S_mo_316055
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_316055.main := by
  intro f g M B c₀ c hc₀ hc hf_meas hf_cont hf_bound hg_meas hg_le hg_lim hM_cont hM_nonneg
    hM_mono hM_int
  have hB_nonneg : 0 ≤ B := le_trans (abs_nonneg (f 0)) (hf_bound 0)
  let bound : ℝ → ℝ := fun u => B * M (-c₀ * u ^ 2)
  have h_bound_int : MeasureTheory.Integrable bound := by
    have h1 : MeasureTheory.Integrable (fun u : ℝ => M (-(Real.sqrt c₀ * u) ^ 2)) :=
      hM_int.comp_mul_left' (Real.sqrt_ne_zero'.mpr hc₀)
    have h2 : (fun u : ℝ => M (-(Real.sqrt c₀ * u) ^ 2)) = fun u : ℝ => M (-c₀ * u ^ 2) := by
      ext u
      rw [mul_pow, Real.sq_sqrt hc₀.le]
      ring_nf
    rw [h2] at h1
    exact h1.const_mul B
  have h_lim_eq :
      (∫ u : ℝ, f 0 * M (-c * u ^ 2)) = (f 0 / Real.sqrt c) * ∫ u : ℝ, M (-u ^ 2) := by
    have h1 : (fun u : ℝ => M (-c * u ^ 2)) = fun u : ℝ => M (-(Real.sqrt c * u) ^ 2) := by
      ext u
      rw [mul_pow, Real.sq_sqrt hc.le]
      ring_nf
    rw [MeasureTheory.integral_const_mul, h1,
      MeasureTheory.Measure.integral_comp_mul_left (fun v => M (-v ^ 2)) (Real.sqrt c)]
    rw [abs_of_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc)), smul_eq_mul]
    ring
  have h_eq_ev :
      ∀ᶠ lam : ℝ in Filter.atTop,
        Real.sqrt lam * ∫ x : ℝ, f x * M (lam * g x) =
          ∫ u : ℝ, f ((Real.sqrt lam)⁻¹ * u) * M (lam * g ((Real.sqrt lam)⁻¹ * u)) := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
    rw [MeasureTheory.Measure.integral_comp_mul_left (fun x => f x * M (lam * g x))
      (Real.sqrt lam)⁻¹]
    rw [inv_inv, abs_of_pos hsqrt_pos, smul_eq_mul]
  rw [← h_lim_eq]
  refine Filter.Tendsto.congr' (h_eq_ev.mono fun _ h => h.symm) ?_
  refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ h_bound_int ?_
  · refine Filter.Eventually.of_forall fun lam => ?_
    exact ((hf_meas.comp (measurable_const.mul measurable_id)).mul
      (hM_cont.measurable.comp (measurable_const.mul
        (hg_meas.comp (measurable_const.mul measurable_id))))).aestronglyMeasurable
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    refine Filter.Eventually.of_forall fun u => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hM_nonneg _)]
    have h_arg : lam * g ((Real.sqrt lam)⁻¹ * u) ≤ -c₀ * u ^ 2 := by
      calc
        lam * g ((Real.sqrt lam)⁻¹ * u)
            ≤ lam * (-c₀ * ((Real.sqrt lam)⁻¹ * u) ^ 2) :=
          mul_le_mul_of_nonneg_left (hg_le _) hlam_pos.le
        _ = -c₀ * u ^ 2 := by
          rw [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le]
          field_simp [hlam_pos.ne']
    have h_neg : -c₀ * u ^ 2 ≤ 0 := by nlinarith [sq_nonneg u]
    have hM_le : M (lam * g ((Real.sqrt lam)⁻¹ * u)) ≤ M (-c₀ * u ^ 2) :=
      hM_mono _ _ h_arg h_neg
    calc
      |f ((Real.sqrt lam)⁻¹ * u)| * M (lam * g ((Real.sqrt lam)⁻¹ * u))
          ≤ B * M (lam * g ((Real.sqrt lam)⁻¹ * u)) :=
        mul_le_mul_of_nonneg_right (hf_bound _) (hM_nonneg _)
      _ ≤ B * M (-c₀ * u ^ 2) :=
        mul_le_mul_of_nonneg_left hM_le hB_nonneg
  · filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume (0 : ℝ)] with u hu
    have h_inv_sqrt : Filter.Tendsto (fun lam : ℝ => (Real.sqrt lam)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop
    have h_arg_lim :
        Filter.Tendsto (fun lam : ℝ => (Real.sqrt lam)⁻¹ * u) Filter.atTop (nhds 0) := by
      simpa using h_inv_sqrt.mul_const u
    have hf_lim :
        Filter.Tendsto (fun lam : ℝ => f ((Real.sqrt lam)⁻¹ * u)) Filter.atTop (nhds (f 0)) :=
      hf_cont.tendsto.comp h_arg_lim
    have h_arg_within :
        Filter.Tendsto (fun lam : ℝ => (Real.sqrt lam)⁻¹ * u) Filter.atTop (nhdsWithin 0 {0}ᶜ) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h_arg_lim ?_
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      exact mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr hlam_pos)) hu
    have hg_ratio_lim :
        Filter.Tendsto
          (fun lam : ℝ => g ((Real.sqrt lam)⁻¹ * u) / ((Real.sqrt lam)⁻¹ * u) ^ 2)
          Filter.atTop (nhds (-c)) :=
      hg_lim.comp h_arg_within
    have h_lam_g_eq :
        ∀ᶠ lam : ℝ in Filter.atTop,
          lam * g ((Real.sqrt lam)⁻¹ * u) =
            u ^ 2 * (g ((Real.sqrt lam)⁻¹ * u) / ((Real.sqrt lam)⁻¹ * u) ^ 2) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with lam hlam
      have hlam_pos : 0 < lam := by linarith
      have h_ne : (Real.sqrt lam)⁻¹ * u ≠ 0 :=
        mul_ne_zero (inv_ne_zero (Real.sqrt_ne_zero'.mpr hlam_pos)) hu
      rw [mul_pow, inv_pow, Real.sq_sqrt hlam_pos.le]
      field_simp [hlam_pos.ne', hu]
    have h_lam_g_lim :
        Filter.Tendsto (fun lam : ℝ => lam * g ((Real.sqrt lam)⁻¹ * u)) Filter.atTop
          (nhds (-c * u ^ 2)) := by
      refine Filter.Tendsto.congr' (h_lam_g_eq.mono fun _ h => h.symm) ?_
      simpa [mul_comm (-c) (u ^ 2)] using hg_ratio_lim.const_mul (u ^ 2)
    have hM_lim :
        Filter.Tendsto (fun lam : ℝ => M (lam * g ((Real.sqrt lam)⁻¹ * u))) Filter.atTop
          (nhds (M (-c * u ^ 2))) :=
      hM_cont.continuousAt.tendsto.comp h_lam_g_lim
    exact hf_lim.mul hM_lim
