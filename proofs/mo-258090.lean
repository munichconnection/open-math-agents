import OMAStatements.S_mo_258090
import Mathlib

namespace OMA.P_mo_258090

open OMA.S_mo_258090 (partialDeriv laplacian)

open MeasureTheory Set Filter TopologicalSpace
open scoped Topology BigOperators ENNReal

noncomputable def r2 (x : Fin 2 → ℝ) : ℝ := x 0 ^ 2 + x 1 ^ 2

def Ω : Set (Fin 2 → ℝ) := {x | r2 x < (1 / 2 : ℝ) ^ 2}

noncomputable def L (x : Fin 2 → ℝ) : ℝ := -(1 / 2 : ℝ) * Real.log (r2 x)

noncomputable def u (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else x 0 / (r2 x * L x)

noncomputable def v₁ (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else x 1 / (r2 x * L x)

noncomputable def f₀ (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else 1 / (r2 x * L x ^ 2)

noncomputable def f (i : Fin 2) (x : Fin 2 → ℝ) : ℝ :=
  if i = 0 then f₀ x else 0

lemma r2_nonneg (x : Fin 2 → ℝ) : 0 ≤ r2 x := by
  unfold r2
  positivity

lemma r2_neg (x : Fin 2 → ℝ) : r2 (-x) = r2 x := by
  simp [r2]

lemma L_neg (x : Fin 2 → ℝ) : L (-x) = L x := by
  simp [L, r2_neg]

lemma u_neg (x : Fin 2 → ℝ) : u (-x) = -u x := by
  simp only [u, r2_neg, L_neg, Pi.neg_apply]
  split_ifs <;> ring

lemma f₀_neg (x : Fin 2 → ℝ) : f₀ (-x) = f₀ x := by
  simp only [f₀, r2_neg, L_neg]

lemma r2_eq_zero_iff (x : Fin 2 → ℝ) : r2 x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have h0 : x 0 ^ 2 + x 1 ^ 2 = 0 := h
    have hx0 : x 0 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    have hx1 : x 1 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
    ext i
    fin_cases i <;> assumption
  · intro h
    subst h
    simp [r2]

lemma isOpen_Ω : IsOpen Ω := by
  have hcont : Continuous r2 := (continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)
  exact isOpen_lt hcont continuous_const

lemma measurable_r2 : Measurable r2 :=
  ((continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)).measurable

lemma measurable_L : Measurable L :=
  (Real.measurable_log.comp measurable_r2).const_mul _

lemma measurable_u : Measurable u := by
  unfold u
  refine Measurable.ite (measurableSet_eq_fun measurable_r2 measurable_const) measurable_const ?_
  exact (continuous_apply 0).measurable.div (measurable_r2.mul measurable_L)

lemma measurable_f₀ : Measurable f₀ := by
  unfold f₀
  refine Measurable.ite (measurableSet_eq_fun measurable_r2 measurable_const) measurable_const ?_
  exact measurable_const.div (measurable_r2.mul (measurable_L.pow_const 2))

lemma L_pos_of_le_quarter {x : Fin 2 → ℝ} (hx0 : 0 < r2 x) (hx1 : r2 x < 1 / 4) :
    Real.log 2 < L x := by
  unfold L
  have hlog : Real.log (r2 x) < Real.log (1 / 4) := Real.log_lt_log hx0 hx1
  have h4 : Real.log (1 / 4 : ℝ) = -2 * Real.log 2 := by
    rw [show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    push_cast; ring
  linarith

lemma L_ge_of_le_pow {x : Fin 2 → ℝ} {k : ℕ} (hx0 : 0 < r2 x)
    (hx1 : r2 x < (4⁻¹ : ℝ) ^ k) : (k : ℝ) * Real.log 2 < L x := by
  unfold L
  have hlog : Real.log (r2 x) < Real.log ((4⁻¹ : ℝ) ^ k) := Real.log_lt_log hx0 hx1
  have hpow : Real.log ((4⁻¹ : ℝ) ^ k) = -2 * (k : ℝ) * Real.log 2 := by
    rw [Real.log_pow, show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
    push_cast; ring
  linarith

lemma L_le_of_ge_pow {x : Fin 2 → ℝ} {c : ℝ} (hc : 0 < c) (hx : c ≤ r2 x) :
    L x ≤ -(1 / 2 : ℝ) * Real.log c := by
  unfold L
  have := Real.log_le_log hc hx
  linarith

private lemma shell_cover {y : ℝ} (hy0 : 0 < y) (hy1 : y < (4⁻¹ : ℝ) ^ 1) :
    ∃ k : ℕ, 1 ≤ k ∧ (4⁻¹ : ℝ) ^ (k + 1) ≤ y ∧ y < (4⁻¹ : ℝ) ^ k := by
  have htend : Tendsto (fun m : ℕ => (4⁻¹ : ℝ) ^ m) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hex : ∃ m : ℕ, (4⁻¹ : ℝ) ^ m ≤ y := by
    have hlt := htend.eventually (gt_mem_nhds hy0)
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hlt
    exact ⟨M, (hM M le_rfl).le⟩
  classical
  let m := Nat.find hex
  have hm : (4⁻¹ : ℝ) ^ m ≤ y := Nat.find_spec hex
  have hm2 : 2 ≤ m := by
    by_contra hm_lt
    interval_cases m
    · simp only [pow_zero] at hm; linarith
    · simp only [pow_one] at hy1 hm; linarith
  refine ⟨m - 1, by omega, ?_, ?_⟩
  · rwa [show m - 1 + 1 = m by omega]
  · have hlt_m : m - 1 < m := by omega
    exact lt_of_not_ge (Nat.find_min hex hlt_m)

private def shell (k : ℕ) : Set (Fin 2 → ℝ) :=
  {x | (4⁻¹ : ℝ) ^ (k + 1) ≤ r2 x ∧ r2 x < (4⁻¹ : ℝ) ^ k}

private lemma measurableSet_shell (k : ℕ) : MeasurableSet (shell k) :=
  (measurableSet_le measurable_const measurable_r2).inter
    (measurableSet_lt measurable_r2 measurable_const)

private lemma shell_subset_box (k : ℕ) :
    shell k ⊆ Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k)) := by
  intro x hx i _
  have hsq : x i ^ 2 ≤ r2 x := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hlt : x i ^ 2 < ((2⁻¹ : ℝ) ^ k) ^ 2 := by
    calc x i ^ 2 ≤ r2 x := hsq
      _ < (4⁻¹ : ℝ) ^ k := hx.2
      _ = ((2⁻¹ : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have habs : |x i| ≤ (2⁻¹ : ℝ) ^ k := by
    rw [← sq_abs (x i)] at hlt
    nlinarith [abs_nonneg (x i), pow_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹) k]
  exact abs_le.mp habs

private lemma volume_shell_le (k : ℕ) :
    volume (shell k) ≤ ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ k) := by
  calc volume (shell k)
      ≤ volume (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k))) :=
        measure_mono (shell_subset_box k)
    _ = ∏ _ : Fin 2, volume (Set.Icc (-((2⁻¹ : ℝ) ^ k)) ((2⁻¹ : ℝ) ^ k)) := by
        change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
    _ = (ENNReal.ofReal (2 * (2⁻¹ : ℝ) ^ k)) ^ 2 := by
        simp only [Real.volume_Icc, Fin.prod_univ_two, ← sq]
        congr 1; ring_nf
    _ = ENNReal.ofReal ((2 * (2⁻¹ : ℝ) ^ k) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ k) := by
        congr 1
        rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
        norm_num

private lemma lintegral_Ω_le_tsum_shells (g : (Fin 2 → ℝ) → ℝ≥0∞) :
    ∫⁻ x in Ω, g x ∂volume ≤ ∑' k : ℕ, ∫⁻ x in shell (k + 1), g x ∂volume := by
  have hsub : Ω \ {(0 : Fin 2 → ℝ)} ⊆ ⋃ k : ℕ, shell (k + 1) := by
    intro x hx
    have hx0 : x ≠ 0 := by simpa using hx.2
    have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm ((r2_eq_zero_iff x).not.mpr hx0))
    have hr1 : r2 x < (4⁻¹ : ℝ) ^ 1 := by
      have h : r2 x < (1 / 2 : ℝ) ^ 2 := hx.1
      norm_num at h ⊢; exact h
    obtain ⟨k, hk1, hk2, hk3⟩ := shell_cover hr0 hr1
    exact Set.mem_iUnion.mpr ⟨k - 1, by
      show (4⁻¹ : ℝ) ^ (k - 1 + 1 + 1) ≤ r2 x ∧ r2 x < (4⁻¹ : ℝ) ^ (k - 1 + 1)
      rw [show k - 1 + 1 = k by omega]
      exact ⟨hk2, hk3⟩⟩
  have hvol0 : volume ({(0 : Fin 2 → ℝ)} : Set (Fin 2 → ℝ)) = 0 := measure_singleton _
  calc ∫⁻ x in Ω, g x ∂volume
      ≤ ∫⁻ x in (Ω \ {(0 : Fin 2 → ℝ)}) ∪ {(0 : Fin 2 → ℝ)}, g x ∂volume :=
        lintegral_mono_set (fun x hx => by by_cases h : x = 0 <;> simp [hx, h])
    _ ≤ ∫⁻ x in Ω \ {(0 : Fin 2 → ℝ)}, g x ∂volume + ∫⁻ x in {(0 : Fin 2 → ℝ)}, g x ∂volume :=
        lintegral_union_le _ _ _
    _ = ∫⁻ x in Ω \ {(0 : Fin 2 → ℝ)}, g x ∂volume := by
        rw [setLIntegral_measure_zero _ _ hvol0, add_zero]
    _ ≤ ∫⁻ x in ⋃ k : ℕ, shell (k + 1), g x ∂volume := lintegral_mono_set hsub
    _ ≤ ∑' k : ℕ, ∫⁻ x in shell (k + 1), g x ∂volume := lintegral_iUnion_le _ _

lemma integrableOn_u_Ω : IntegrableOn u Ω := by
  refine ⟨measurable_u.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in Ω, ‖u x‖ₑ ∂volume) < ⊤
  have hbound : ∀ k : ℕ, ∫⁻ x in shell (k + 1), ‖u x‖ₑ ∂volume ≤
      ENNReal.ofReal ((16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
    intro k
    have hpt : ∀ x ∈ shell (k + 1), ‖u x‖ₑ ≤
        ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / Real.log 2) := by
      intro x hx
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hx.1
      have hL : Real.log 2 < L x := by
        have := L_ge_of_le_pow hr0 hx.2
        have hk1 : (1 : ℝ) ≤ (k + 1 : ℕ) := by exact_mod_cast Nat.succ_pos k
        nlinarith [Real.log_pos (by norm_num : (1 : ℝ) < 2)]
      have hLpos : 0 < L x := lt_trans (Real.log_pos (by norm_num)) hL
      have hx0_le : |x 0| ≤ (2⁻¹ : ℝ) ^ (k + 1) := abs_le.mpr (shell_subset_box (k + 1) hx 0 trivial)
      have hu_eq : ‖u x‖ = |x 0| / (r2 x * L x) := by
        rw [u, if_neg hr0.ne', Real.norm_eq_abs, abs_div,
          abs_of_pos (mul_pos hr0 hLpos)]
      rw [← ofReal_norm, hu_eq]
      apply ENNReal.ofReal_le_ofReal
      calc |x 0| / (r2 x * L x)
          ≤ (2⁻¹ : ℝ) ^ (k + 1) / ((4⁻¹ : ℝ) ^ (k + 2) * Real.log 2) := by
            gcongr
            exact hx.1
        _ = (4 * (2 : ℝ) ^ (k + 1)) / Real.log 2 := by
            rw [show (4⁻¹ : ℝ) ^ (k + 2) = (4⁻¹ : ℝ) * ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 by
              rw [pow_succ', ← pow_mul, mul_comm (k + 1) 2, pow_mul]; norm_num]
            have h2pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
            field_simp
            rw [show (1 / 2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (k + 1) = 1 by
              rw [← mul_pow]; norm_num]
    calc ∫⁻ x in shell (k + 1), ‖u x‖ₑ ∂volume
        ≤ ∫⁻ _ in shell (k + 1), ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / Real.log 2) ∂volume :=
          setLIntegral_mono' (measurableSet_shell _) hpt
      _ = ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / Real.log 2) * volume (shell (k + 1)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((4 * (2 : ℝ) ^ (k + 1)) / Real.log 2) *
            ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ (k + 1)) := by
          gcongr
          exact volume_shell_le (k + 1)
      _ = ENNReal.ofReal ((16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
          have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [show (4⁻¹ : ℝ) ^ (k + 1) = ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2 by
            rw [← pow_mul, mul_comm, pow_mul]; norm_num]
          have hmul : (2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1) = 1 := by
            rw [← mul_pow]; norm_num
          calc ((4 * (2 : ℝ) ^ (k + 1)) / Real.log 2) * (4 * ((2⁻¹ : ℝ) ^ (k + 1)) ^ 2)
              = (16 / Real.log 2) * ((2 : ℝ) ^ (k + 1) * (2⁻¹ : ℝ) ^ (k + 1)) * (2⁻¹ : ℝ) ^ (k + 1) := by ring
            _ = (16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1) := by rw [hmul, mul_one]
  have hsum : Summable (fun k : ℕ => (16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
    have hgeom : Summable (fun k : ℕ => (2⁻¹ : ℝ) ^ k) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    simpa [pow_succ'] using (hgeom.mul_left (2⁻¹ : ℝ)).mul_left (16 / Real.log 2)
  refine lt_of_le_of_lt (lintegral_Ω_le_tsum_shells _) ?_
  calc ∑' k : ℕ, ∫⁻ x in shell (k + 1), ‖u x‖ₑ ∂volume
      ≤ ∑' k : ℕ, ENNReal.ofReal ((16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1)) :=
        ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' k : ℕ, (16 / Real.log 2) * (2⁻¹ : ℝ) ^ (k + 1)) := by
        have hlog2 : 0 ≤ Real.log 2 := (Real.log_pos (by norm_num)).le
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    _ < ⊤ := ENNReal.ofReal_lt_top

lemma integrableOn_f₀_Ω : IntegrableOn f₀ Ω := by
  refine ⟨measurable_f₀.aestronglyMeasurable, ?_⟩
  change (∫⁻ x in Ω, ‖f₀ x‖ₑ ∂volume) < ⊤
  have hbound : ∀ k : ℕ, ∫⁻ x in shell (k + 1), ‖f₀ x‖ₑ ∂volume ≤
      ENNReal.ofReal ((16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
    intro k
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hpt : ∀ x ∈ shell (k + 1), ‖f₀ x‖ₑ ≤
        ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2)) := by
      intro x hx
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hx.1
      have hL : ((k + 1 : ℕ) : ℝ) * Real.log 2 < L x := L_ge_of_le_pow hr0 hx.2
      have hLpos : 0 < L x := lt_trans (mul_pos (by positivity) hlog2) hL
      have hf_eq : ‖f₀ x‖ = 1 / (r2 x * L x ^ 2) := by
        rw [f₀, if_neg hr0.ne', Real.norm_eq_abs, abs_div, abs_one,
          abs_of_pos (mul_pos hr0 (sq_pos_of_pos hLpos))]
      rw [← ofReal_norm, hf_eq]
      apply ENNReal.ofReal_le_ofReal
      calc 1 / (r2 x * L x ^ 2)
          ≤ 1 / ((4⁻¹ : ℝ) ^ (k + 2) * (((k + 1 : ℝ) * Real.log 2) ^ 2)) := by
            gcongr
            · exact hx.1
            · exact_mod_cast hL.le
        _ = (4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2) := by
            rw [inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
            ring
    calc ∫⁻ x in shell (k + 1), ‖f₀ x‖ₑ ∂volume
        ≤ ∫⁻ _ in shell (k + 1), ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2)) ∂volume :=
          setLIntegral_mono' (measurableSet_shell _) hpt
      _ = ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2)) * volume (shell (k + 1)) := by
          rw [setLIntegral_const]
      _ ≤ ENNReal.ofReal ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2)) *
            ENNReal.ofReal (4 * (4⁻¹ : ℝ) ^ (k + 1)) := by
          gcongr
          exact volume_shell_le (k + 1)
      _ = ENNReal.ofReal ((16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h4 : (4 : ℝ) ^ (k + 2) * (4⁻¹ : ℝ) ^ (k + 1) = 4 := by
            rw [pow_succ', mul_assoc]
            have h1 : (4 : ℝ) ^ (k + 1) * (4⁻¹ : ℝ) ^ (k + 1) = 1 := by
              rw [← mul_pow]; norm_num
            linarith
          rw [Real.rpow_neg (by positivity), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
          calc ((4 : ℝ) ^ (k + 2) / (((k + 1 : ℝ) * Real.log 2) ^ 2)) * (4 * (4⁻¹ : ℝ) ^ (k + 1))
              = (4 * ((4 : ℝ) ^ (k + 2) * (4⁻¹ : ℝ) ^ (k + 1))) / (((k + 1 : ℝ) ^ 2) * Real.log 2 ^ 2) := by ring
            _ = (16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ 2)⁻¹ := by
                rw [h4]; field_simp; ring
  have hsum : Summable (fun k : ℕ => (16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
    have hp : Summable (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
      simp
    have hp1 : Summable (fun k : ℕ => ((k + 1 : ℕ) : ℝ) ^ (-2 : ℝ)) :=
      (summable_nat_add_iff 1).mpr hp
    simpa [Nat.cast_add, Nat.cast_one] using hp1.mul_left (16 / Real.log 2 ^ 2)
  refine lt_of_le_of_lt (lintegral_Ω_le_tsum_shells _) ?_
  calc ∑' k : ℕ, ∫⁻ x in shell (k + 1), ‖f₀ x‖ₑ ∂volume
      ≤ ∑' k : ℕ, ENNReal.ofReal ((16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) :=
        ENNReal.tsum_le_tsum hbound
    _ = ENNReal.ofReal (∑' k : ℕ, (16 / Real.log 2 ^ 2) * ((k + 1 : ℝ) ^ (-2 : ℝ))) := by
        rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) hsum]
    _ < ⊤ := ENNReal.ofReal_lt_top

/-! ## Part 2: Partial derivatives, IBP, Clairaut, cutoff χ ε, and PDE on Ω \ {0} -/

lemma hasDerivAt_update {n : ℕ} (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x i s) (Pi.single i (1 : ℝ)) t := by
  rw [hasDerivAt_pi]
  intro j
  by_cases hj : j = i
  · subst hj
    simp only [Function.update_self, Pi.single_eq_same]
    exact hasDerivAt_id' t
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

lemma hasDerivAt_comp_update {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (x : Fin n → ℝ) (i : Fin n) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (Function.update x i s))
      (fderiv ℝ φ (Function.update x i t) (Pi.single i 1)) t :=
  (hφ _).hasFDerivAt.comp_hasDerivAt t (hasDerivAt_update x i t)

lemma partialDeriv_eq_fderiv {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : Differentiable ℝ φ)
    (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i φ x = fderiv ℝ φ x (Pi.single i 1) := by
  unfold partialDeriv
  have h := (hasDerivAt_comp_update hφ x i (x i)).deriv
  simpa [Function.update_eq_self] using h

lemma continuous_partialDeriv {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 1 φ)
    (i : Fin n) : Continuous (partialDeriv n i φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by simp)
  have heq : partialDeriv n i φ = fun x => fderiv ℝ φ x (Pi.single i 1) :=
    funext (partialDeriv_eq_fderiv hdiff i)
  rw [heq]
  exact (hφ.continuous_fderiv (by simp)).clm_apply continuous_const

lemma contDiff_partialDeriv {n : ℕ} {m : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (m + 1 : ℕ) φ) (i : Fin n) : ContDiff ℝ (m : ℕ) (partialDeriv n i φ) := by
  have hdiff : Differentiable ℝ φ := hφ.differentiable (by positivity)
  have heq : partialDeriv n i φ = fun x => fderiv ℝ φ x (Pi.single i 1) :=
    funext (partialDeriv_eq_fderiv hdiff i)
  rw [heq]
  have hle : ((m : ℕ) + 1 : ℕ∞) ≤ ((m + 1 : ℕ) : ℕ∞) := by push_cast; rfl
  exact (hφ.fderiv_right (m := m) (by exact_mod_cast hle)).clm_apply contDiff_const

lemma partialDeriv_comm {n : ℕ} {φ : (Fin n → ℝ) → ℝ} (hφ : ContDiff ℝ 2 φ)
    (i j : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (partialDeriv n j φ) x = partialDeriv n j (partialDeriv n i φ) x := by
  have h1 : ContDiff ℝ (1 : ℕ) (partialDeriv n j φ) := contDiff_partialDeriv (m := 1) hφ j
  have h2 : ContDiff ℝ (1 : ℕ) (partialDeriv n i φ) := contDiff_partialDeriv (m := 1) hφ i
  have hdφ : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hdf : Differentiable ℝ (fderiv ℝ φ) :=
    (hφ.fderiv_right (m := (1 : ℕ)) (by norm_num)).differentiable (by simp)
  have hsymm : IsSymmSndFDerivAt ℝ φ x := (hφ.contDiffAt).isSymmSndFDerivAt (by simp)
  have eq_j : partialDeriv n j φ = fun y => fderiv ℝ φ y (Pi.single j 1) :=
    funext (partialDeriv_eq_fderiv hdφ j)
  have eq_i : partialDeriv n i φ = fun y => fderiv ℝ φ y (Pi.single i 1) :=
    funext (partialDeriv_eq_fderiv hdφ i)
  rw [partialDeriv_eq_fderiv (h1.differentiable (by simp)) i x,
      partialDeriv_eq_fderiv (h2.differentiable (by simp)) j x]
  have hf_j : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single j 1)) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single j 1) := by
    have hclm : HasFDerivAt (fun y => (fderiv ℝ φ y) (Pi.single j 1))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single j 1)) x :=
      ((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by
        ext v; simp)
    exact hclm.fderiv
  have hf_i : fderiv ℝ (fun y => fderiv ℝ φ y (Pi.single i 1)) x =
      (fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i 1) := by
    have hclm : HasFDerivAt (fun y => (fderiv ℝ φ y) (Pi.single i 1))
        ((fderiv ℝ (fderiv ℝ φ) x).flip (Pi.single i 1)) x :=
      ((hdf x).hasFDerivAt.clm_apply (hasFDerivAt_const _ _)).congr_fderiv (by
        ext v; simp)
    exact hclm.fderiv
  rw [eq_j, eq_i, hf_j, hf_i]
  simp only [ContinuousLinearMap.flip_apply]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

lemma partialDeriv_add {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => F y + G y) x = partialDeriv n i F x + partialDeriv n i G x := by
  unfold partialDeriv
  exact deriv_add ((hasDerivAt_comp_update hF x i (x i)).differentiableAt)
    ((hasDerivAt_comp_update hG x i (x i)).differentiableAt)

lemma partialDeriv_const_mul {n : ℕ} (c : ℝ) {F : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => c * F y) x = c * partialDeriv n i F x := by
  unfold partialDeriv
  exact deriv_const_mul c ((hasDerivAt_comp_update hF x i (x i)).differentiableAt)

lemma partialDeriv_mul {n : ℕ} {F G : (Fin n → ℝ) → ℝ}
    (hF : Differentiable ℝ F) (hG : Differentiable ℝ G) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => F y * G y) x =
      partialDeriv n i F x * G x + F x * partialDeriv n i G x := by
  unfold partialDeriv
  have h := deriv_mul ((hasDerivAt_comp_update hF x i (x i)).differentiableAt)
    ((hasDerivAt_comp_update hG x i (x i)).differentiableAt)
  change deriv ((fun s => F (Function.update x i s)) * fun s => G (Function.update x i s)) (x i) = _
  simpa only [Function.update_eq_self] using h

lemma partialDeriv_eqOn_nhds {n : ℕ} {F G : (Fin n → ℝ) → ℝ} {s : Set (Fin n → ℝ)}
    (hs : IsOpen s) (hFG : ∀ y ∈ s, F y = G y) (i : Fin n) {x : Fin n → ℝ} (hx : x ∈ s) :
    partialDeriv n i F x = partialDeriv n i G x := by
  unfold partialDeriv
  refine Filter.EventuallyEq.deriv_eq ?_
  have hcont : ContinuousAt (fun t : ℝ => Function.update x i t) (x i) :=
    (hasDerivAt_update x i (x i)).continuousAt
  have hev : ∀ᶠ t in 𝓝 (x i), Function.update x i t ∈ s :=
    hcont.preimage_mem_nhds (by simpa [Function.update_eq_self] using hs.mem_nhds hx)
  exact hev.mono fun t ht => hFG _ ht

lemma partialDeriv_zero_of_not_mem_tsupport {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (i : Fin n) {x : Fin n → ℝ} (hx : x ∉ tsupport G) :
    partialDeriv n i G x = 0 := by
  have hzero : ∀ y ∈ (tsupport G)ᶜ, G y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport hy
  have h := partialDeriv_eqOn_nhds isClosed_closure.isOpen_compl hzero i hx
  simpa [partialDeriv] using h

lemma partialDeriv_comp_neg {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) :
    partialDeriv n i (fun y => φ (-y)) x = -partialDeriv n i φ (-x) := by
  unfold partialDeriv
  have hupd : (fun t : ℝ => φ (-Function.update x i t)) =
      (fun t : ℝ => φ (Function.update (-x) i (-t))) := by
    ext t
    congr 1
    ext j
    by_cases hj : j = i <;> simp [hj]
  rw [hupd]
  simpa using (deriv_comp_neg (fun s : ℝ => φ (Function.update (-x) i s)) (x i))

lemma laplacian_neg_eq_self (φ : (Fin 2 → ℝ) → ℝ) (hφ : ∀ x, φ (-x) = φ x) (x : Fin 2 → ℝ) :
    laplacian 2 φ (-x) = laplacian 2 φ x := by
  unfold laplacian
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : partialDeriv 2 i φ = fun y => -partialDeriv 2 i φ (-y) := by
    ext y
    have hcomp := partialDeriv_comp_neg φ i y
    have hfun : (fun z => φ (-z)) = φ := funext hφ
    rw [hfun] at hcomp
    linarith
  calc partialDeriv 2 i (partialDeriv 2 i φ) (-x)
      = partialDeriv 2 i (fun y => -partialDeriv 2 i φ (-y)) (-x) := by
          conv_lhs => rw [h1]
    _ = -partialDeriv 2 i (fun y => partialDeriv 2 i φ (-y)) (-x) := by
          unfold partialDeriv
          exact deriv.neg
    _ = -(-partialDeriv 2 i (partialDeriv 2 i φ) (-(-x))) := by
          rw [partialDeriv_comp_neg]
    _ = partialDeriv 2 i (partialDeriv 2 i φ) x := by simp

private lemma finTwoArrow_symm_fst_snd (a b : ℝ) :
    (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 = a ∧
      (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 = b := by
  have h : MeasurableEquiv.finTwoArrow (MeasurableEquiv.finTwoArrow.symm (a, b)) = (a, b) :=
    MeasurableEquiv.apply_symm_apply _ _
  have h0 : (MeasurableEquiv.finTwoArrow (MeasurableEquiv.finTwoArrow.symm (a, b))).1 = a :=
    congrArg Prod.fst h
  have h1 : (MeasurableEquiv.finTwoArrow (MeasurableEquiv.finTwoArrow.symm (a, b))).2 = b :=
    congrArg Prod.snd h
  simp only [MeasurableEquiv.finTwoArrow_apply] at h0 h1
  exact ⟨h0, h1⟩

private lemma update_finTwoArrow_zero (a b t : ℝ) :
    Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 t =
      MeasurableEquiv.finTwoArrow.symm (t, b) := by
  ext i
  fin_cases i <;> simp

private lemma update_finTwoArrow_one (a b t : ℝ) :
    Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 t =
      MeasurableEquiv.finTwoArrow.symm (a, t) := by
  ext i
  fin_cases i <;> simp

private lemma hasCompactSupport_partialDeriv {n : ℕ} {G : (Fin n → ℝ) → ℝ}
    (hG : HasCompactSupport G) (i : Fin n) :
    HasCompactSupport (partialDeriv n i G) := by
  refine HasCompactSupport.of_support_subset_isCompact hG ?_
  intro x hx
  by_contra hnx
  exact hx (partialDeriv_zero_of_not_mem_tsupport i hnx)

private lemma hasCompactSupport_slice_zero {H : (Fin 2 → ℝ) → ℝ}
    (hH : HasCompactSupport H) (b : ℝ) :
    HasCompactSupport (fun t : ℝ => H (MeasurableEquiv.finTwoArrow.symm (t, b))) := by
  obtain ⟨R, hR⟩ := (hH.isCompact.isBounded).subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hnorm : R < ‖MeasurableEquiv.finTwoArrow.symm (t, b)‖ := by
    have ht_le : |t| ≤ ‖MeasurableEquiv.finTwoArrow.symm (t, b)‖ := by
      have := norm_le_pi_norm (MeasurableEquiv.finTwoArrow.symm (t, b)) 0
      rwa [(finTwoArrow_symm_fst_snd t b).1, Real.norm_eq_abs] at this
    linarith
  have hnot : MeasurableEquiv.finTwoArrow.symm (t, b) ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

private lemma hasCompactSupport_slice_one {H : (Fin 2 → ℝ) → ℝ}
    (hH : HasCompactSupport H) (a : ℝ) :
    HasCompactSupport (fun t : ℝ => H (MeasurableEquiv.finTwoArrow.symm (a, t))) := by
  obtain ⟨R, hR⟩ := (hH.isCompact.isBounded).subset_closedBall 0
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -R) (b := R)) ?_
  intro t ht
  by_contra hnt
  have hgt : R < |t| := by
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnt
    rcases hnt with h | h
    · exact lt_of_lt_of_le (by linarith) (neg_le_abs t)
    · exact lt_of_lt_of_le h (le_abs_self t)
  have hnorm : R < ‖MeasurableEquiv.finTwoArrow.symm (a, t)‖ := by
    have ht_le : |t| ≤ ‖MeasurableEquiv.finTwoArrow.symm (a, t)‖ := by
      have := norm_le_pi_norm (MeasurableEquiv.finTwoArrow.symm (a, t)) 1
      rwa [(finTwoArrow_symm_fst_snd a t).2, Real.norm_eq_abs] at this
    linarith
  have hnot : MeasurableEquiv.finTwoArrow.symm (a, t) ∉ tsupport H := by
    intro hm
    have := hR hm
    simp only [Metric.mem_closedBall, dist_zero_right] at this
    linarith
  exact ht (image_eq_zero_of_notMem_tsupport hnot)

lemma integral_mul_partialDeriv_eq (i : Fin 2) {F G : (Fin 2 → ℝ) → ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hsG : HasCompactSupport G) :
    (∫ x : Fin 2 → ℝ, F x * partialDeriv 2 i G x) =
      - ∫ x : Fin 2 → ℝ, partialDeriv 2 i F x * G x := by
  have hdF : Differentiable ℝ F := hF.differentiable (by simp)
  have hdG : Differentiable ℝ G := hG.differentiable (by simp)
  have hcF : Continuous F := hF.continuous
  have hcG : Continuous G := hG.continuous
  have hcdF : Continuous (partialDeriv 2 i F) := continuous_partialDeriv hF i
  have hcdG : Continuous (partialDeriv 2 i G) := continuous_partialDeriv hG i
  have hmp : MeasurePreserving (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ → Fin 2 → ℝ)
      (volume.prod volume) volume := by
    have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
    exact hvol ▸ (volume_preserving_finTwoArrow ℝ).symm
  have hint1 : Integrable (fun x => F x * partialDeriv 2 i G x) :=
    (hcF.mul hcdG).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hasCompactSupport_partialDeriv hsG i))
  have hint2 : Integrable (fun x => partialDeriv 2 i F x * G x) :=
    (hcdF.mul hcG).integrable_of_hasCompactSupport (HasCompactSupport.mul_left hsG)
  have hint1p : Integrable (fun p : ℝ × ℝ =>
      F (MeasurableEquiv.finTwoArrow.symm p) *
        partialDeriv 2 i G (MeasurableEquiv.finTwoArrow.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hint1
  have hint2p : Integrable (fun p : ℝ × ℝ =>
      partialDeriv 2 i F (MeasurableEquiv.finTwoArrow.symm p) *
        G (MeasurableEquiv.finTwoArrow.symm p)) (volume.prod volume) :=
    (hmp.integrable_comp_emb MeasurableEquiv.finTwoArrow.symm.measurableEmbedding).mpr hint2
  rw [← hmp.integral_comp' (g := fun x => F x * partialDeriv 2 i G x),
      ← hmp.integral_comp' (g := fun x => partialDeriv 2 i F x * G x)]
  have hcont_symm : Continuous (MeasurableEquiv.finTwoArrow.symm : ℝ × ℝ → Fin 2 → ℝ) := by
    rw [continuous_pi_iff]
    intro j
    fin_cases j
    · simpa [finTwoArrow_symm_fst_snd] using continuous_fst
    · simpa [finTwoArrow_symm_fst_snd] using continuous_snd
  fin_cases i
  · rw [integral_prod_symm _ hint1p, integral_prod_symm _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun b => ?_)
    let u1 : ℝ → ℝ := fun a => F (MeasurableEquiv.finTwoArrow.symm (a, b))
    let v1 : ℝ → ℝ := fun a => G (MeasurableEquiv.finTwoArrow.symm (a, b))
    let u1' : ℝ → ℝ := fun a => partialDeriv 2 0 F (MeasurableEquiv.finTwoArrow.symm (a, b))
    let v1' : ℝ → ℝ := fun a => partialDeriv 2 0 G (MeasurableEquiv.finTwoArrow.symm (a, b))
    have hcont_slice : Continuous (fun t : ℝ => MeasurableEquiv.finTwoArrow.symm (t, b)) :=
      hcont_symm.comp (continuous_id.prodMk continuous_const)
    have hu1 : ∀ a ∈ tsupport v1, HasDerivAt u1 (u1' a) a := by
      intro a _
      have hd := hasDerivAt_comp_update hdF (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 a
      have hupd : (fun s : ℝ => F (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 s)) = u1 := by
        ext s; dsimp only [u1]; rw [update_finTwoArrow_zero]
      rw [hupd] at hd
      have hval : partialDeriv 2 0 F (MeasurableEquiv.finTwoArrow.symm (a, b)) =
          fderiv ℝ F (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 a) (Pi.single 0 1) := by
        rw [partialDeriv_eq_fderiv hdF 0, update_finTwoArrow_zero]
      rwa [← hval] at hd
    have hv1 : ∀ a ∈ tsupport u1, HasDerivAt v1 (v1' a) a := by
      intro a _
      have hd := hasDerivAt_comp_update hdG (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 a
      have hupd : (fun s : ℝ => G (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 s)) = v1 := by
        ext s; dsimp only [v1]; rw [update_finTwoArrow_zero]
      rw [hupd] at hd
      have hval : partialDeriv 2 0 G (MeasurableEquiv.finTwoArrow.symm (a, b)) =
          fderiv ℝ G (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 0 a) (Pi.single 0 1) := by
        rw [partialDeriv_eq_fderiv hdG 0, update_finTwoArrow_zero]
      rwa [← hval] at hd
    have hcs1 : HasCompactSupport (fun a => F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        partialDeriv 2 0 G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_zero
        (HasCompactSupport.mul_left (hasCompactSupport_partialDeriv hsG 0)) b
    have hcs2 : HasCompactSupport (fun a => partialDeriv 2 0 F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_zero (HasCompactSupport.mul_left hsG) b
    have hcs3 : HasCompactSupport (fun a => F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_zero (HasCompactSupport.mul_left hsG) b
    exact integral_mul_deriv_eq_deriv_mul_of_integrable hu1 hv1
      (((hcF.comp hcont_slice).mul (hcdG.comp hcont_slice)).integrable_of_hasCompactSupport hcs1)
      (((hcdF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs2)
      (((hcF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs3)
  · rw [integral_prod _ hint1p, integral_prod _ hint2p, ← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun a => ?_)
    let u1 : ℝ → ℝ := fun b => F (MeasurableEquiv.finTwoArrow.symm (a, b))
    let v1 : ℝ → ℝ := fun b => G (MeasurableEquiv.finTwoArrow.symm (a, b))
    let u1' : ℝ → ℝ := fun b => partialDeriv 2 1 F (MeasurableEquiv.finTwoArrow.symm (a, b))
    let v1' : ℝ → ℝ := fun b => partialDeriv 2 1 G (MeasurableEquiv.finTwoArrow.symm (a, b))
    have hcont_slice : Continuous (fun t : ℝ => MeasurableEquiv.finTwoArrow.symm (a, t)) :=
      hcont_symm.comp (continuous_const.prodMk continuous_id)
    have hu1 : ∀ b ∈ tsupport v1, HasDerivAt u1 (u1' b) b := by
      intro b _
      have hd := hasDerivAt_comp_update hdF (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 b
      have hupd : (fun s : ℝ => F (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 s)) = u1 := by
        ext s; dsimp only [u1]; rw [update_finTwoArrow_one]
      rw [hupd] at hd
      have hval : partialDeriv 2 1 F (MeasurableEquiv.finTwoArrow.symm (a, b)) =
          fderiv ℝ F (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 b) (Pi.single 1 1) := by
        rw [partialDeriv_eq_fderiv hdF 1, update_finTwoArrow_one]
      rwa [← hval] at hd
    have hv1 : ∀ b ∈ tsupport u1, HasDerivAt v1 (v1' b) b := by
      intro b _
      have hd := hasDerivAt_comp_update hdG (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 b
      have hupd : (fun s : ℝ => G (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 s)) = v1 := by
        ext s; dsimp only [v1]; rw [update_finTwoArrow_one]
      rw [hupd] at hd
      have hval : partialDeriv 2 1 G (MeasurableEquiv.finTwoArrow.symm (a, b)) =
          fderiv ℝ G (Function.update (MeasurableEquiv.finTwoArrow.symm (a, b)) 1 b) (Pi.single 1 1) := by
        rw [partialDeriv_eq_fderiv hdG 1, update_finTwoArrow_one]
      rwa [← hval] at hd
    have hcs1 : HasCompactSupport (fun b => F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        partialDeriv 2 1 G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_one
        (HasCompactSupport.mul_left (hasCompactSupport_partialDeriv hsG 1)) a
    have hcs2 : HasCompactSupport (fun b => partialDeriv 2 1 F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_one (HasCompactSupport.mul_left hsG) a
    have hcs3 : HasCompactSupport (fun b => F (MeasurableEquiv.finTwoArrow.symm (a, b)) *
        G (MeasurableEquiv.finTwoArrow.symm (a, b))) :=
      hasCompactSupport_slice_one (HasCompactSupport.mul_left hsG) a
    exact integral_mul_deriv_eq_deriv_mul_of_integrable hu1 hv1
      (((hcF.comp hcont_slice).mul (hcdG.comp hcont_slice)).integrable_of_hasCompactSupport hcs1)
      (((hcdF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs2)
      (((hcF.comp hcont_slice).mul (hcG.comp hcont_slice)).integrable_of_hasCompactSupport hcs3)

/-! ## Part 3: Smooth radial cutoff χ ε, PDE on Ω \ {0}, and ε → 0⁺ limit -/

lemma continuous_r2 : Continuous r2 :=
  (continuous_apply 0).pow 2 |>.add ((continuous_apply 1).pow 2)

lemma contDiff_r2 : ContDiff ℝ ⊤ r2 :=
  (contDiff_apply ℝ ℝ 0).pow 2 |>.add ((contDiff_apply ℝ ℝ 1).pow 2)

lemma partialDeriv_r2 (i : Fin 2) (x : Fin 2 → ℝ) : partialDeriv 2 i r2 x = 2 * x i := by
  unfold partialDeriv
  have hd : HasDerivAt (fun t : ℝ => r2 (Function.update x i t)) (2 * x i) (x i) := by
    fin_cases i
    · have hfn : (fun t : ℝ => r2 (Function.update x 0 t)) = fun t => t ^ 2 + x 1 ^ 2 := by
        ext t; simp [r2]
      change HasDerivAt (fun t : ℝ => r2 (Function.update x 0 t)) (2 * x 0) (x 0)
      rw [hfn]
      simpa using ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2))
    · have hfn : (fun t : ℝ => r2 (Function.update x 1 t)) = fun t => x 0 ^ 2 + t ^ 2 := by
        ext t; simp [r2]
      change HasDerivAt (fun t : ℝ => r2 (Function.update x 1 t)) (2 * x 1) (x 1)
      rw [hfn]
      simpa using ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2))
  exact hd.deriv

noncomputable def b_in : ContDiffBump (0 : ℝ) := ⟨1, 2, zero_lt_one, one_lt_two⟩

noncomputable def χ (ε : ℝ) (x : Fin 2 → ℝ) : ℝ := 1 - b_in (r2 x / ε ^ 2)

lemma contDiff_χ (ε : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (χ ε) := by
  unfold χ
  exact contDiff_const.sub ((b_in.contDiff (n := (⊤ : ℕ∞))).comp
    ((contDiff_r2.of_le (by exact_mod_cast le_top)).div_const (ε ^ 2)))

lemma χ_nonneg (ε : ℝ) (x : Fin 2 → ℝ) : 0 ≤ χ ε x := by
  unfold χ
  linarith [b_in.le_one (x := r2 x / ε ^ 2)]

lemma χ_le_one (ε : ℝ) (x : Fin 2 → ℝ) : χ ε x ≤ 1 := by
  unfold χ
  linarith [b_in.nonneg (x := r2 x / ε ^ 2)]

lemma χ_neg (ε : ℝ) (x : Fin 2 → ℝ) : χ ε (-x) = χ ε x := by
  simp [χ, r2_neg]

lemma χ_eq_zero_of_le {ε : ℝ} (hε : 0 < ε) {x : Fin 2 → ℝ} (hx : r2 x ≤ ε ^ 2) :
    χ ε x = 0 := by
  unfold χ
  have hmem : r2 x / ε ^ 2 ∈ Metric.closedBall (0 : ℝ) 1 := by
    simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (r2_nonneg x) (sq_nonneg ε))]
    exact (div_le_one (sq_pos_of_pos hε)).mpr hx
  rw [b_in.one_of_mem_closedBall hmem, sub_self]

lemma χ_eq_one_of_le {ε : ℝ} (hε : 0 < ε) {x : Fin 2 → ℝ} (hx : 2 * ε ^ 2 ≤ r2 x) :
    χ ε x = 1 := by
  unfold χ
  have hdist : (2 : ℝ) ≤ dist (r2 x / ε ^ 2) 0 := by
    simp only [dist_zero_right, Real.norm_eq_abs]
    rw [abs_of_nonneg (div_nonneg (r2_nonneg x) (sq_nonneg ε))]
    exact (le_div_iff₀ (sq_pos_of_pos hε)).mpr hx
  rw [b_in.zero_of_le_dist hdist, sub_zero]

lemma partialDeriv_χ_neg (ε : ℝ) (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv 2 i (χ ε) (-x) = -partialDeriv 2 i (χ ε) x := by
  have h := partialDeriv_comp_neg (χ ε) i (-x)
  have hfun : (fun y => χ ε (-y)) = χ ε := funext (χ_neg ε)
  rw [hfun, neg_neg] at h
  linarith

lemma laplacian_χ_neg (ε : ℝ) (x : Fin 2 → ℝ) :
    laplacian 2 (χ ε) (-x) = laplacian 2 (χ ε) x :=
  laplacian_neg_eq_self (χ ε) (χ_neg ε) x

private lemma contDiff_deriv_b_in : ContDiff ℝ 1 (deriv b_in) := by
  have h2 : ContDiff ℝ 2 b_in := b_in.contDiff
  have hd : (deriv b_in : ℝ → ℝ) = fun t => fderiv ℝ b_in t 1 := by
    ext t
    have hf := ((h2.differentiable (by simp)) t).hasFDerivAt
    exact hf.hasDerivAt.deriv
  rw [hd]
  exact (h2.fderiv_right (m := (1 : ℕ)) (by norm_num)).clm_apply contDiff_const

noncomputable def M₁ : ℝ := sSup ((fun t : ℝ => |deriv b_in t|) '' Set.Icc 0 2)
noncomputable def M₂ : ℝ := sSup ((fun t : ℝ => |deriv (deriv b_in) t|) '' Set.Icc 0 2)

private lemma deriv_b_in_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) : |deriv b_in t| ≤ M₁ := by
  have hc : Continuous (fun s : ℝ => |deriv b_in s|) :=
    ((b_in.contDiff (n := 2)).continuous_deriv (by simp)).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨t, ht, rfl⟩

private lemma deriv2_b_in_le {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 2) :
    |deriv (deriv b_in) t| ≤ M₂ := by
  have hc : Continuous (fun s : ℝ => |deriv (deriv b_in) s|) :=
    (contDiff_deriv_b_in.continuous_deriv (by simp)).abs
  exact le_csSup (isCompact_Icc.image hc).bddAbove ⟨t, ht, rfl⟩

lemma M₁_nonneg : 0 ≤ M₁ :=
  le_trans (abs_nonneg _) (deriv_b_in_le ⟨le_rfl, by norm_num⟩)

lemma M₂_nonneg : 0 ≤ M₂ :=
  le_trans (abs_nonneg _) (deriv2_b_in_le ⟨le_rfl, by norm_num⟩)

lemma partialDeriv_χ_formula {ε : ℝ} (_hε : ε ≠ 0) (i : Fin 2) (x : Fin 2 → ℝ) :
    partialDeriv 2 i (χ ε) x = -deriv b_in (r2 x / ε ^ 2) * (2 * x i / ε ^ 2) := by
  have hb_diff : Differentiable ℝ b_in := (b_in.contDiff (n := 1)).differentiable (by simp)
  have hr2_diff : Differentiable ℝ r2 := contDiff_r2.differentiable (by simp)
  have h1 : HasDerivAt (fun t : ℝ => r2 (Function.update x i t) / ε ^ 2)
      (partialDeriv 2 i r2 x / ε ^ 2) (x i) := by
    have hd := hasDerivAt_comp_update hr2_diff x i (x i)
    rw [Function.update_eq_self, ← partialDeriv_eq_fderiv hr2_diff i x] at hd
    exact hd.div_const (ε ^ 2)
  have hcomp := (hb_diff (r2 (Function.update x i (x i)) / ε ^ 2)).hasDerivAt.comp (x i) h1
  rw [Function.update_eq_self] at hcomp
  have h2 : HasDerivAt (fun t : ℝ => 1 - b_in (r2 (Function.update x i t) / ε ^ 2))
      (-deriv b_in (r2 x / ε ^ 2) * (partialDeriv 2 i r2 x / ε ^ 2)) (x i) := by
    simpa [neg_mul] using hcomp.const_sub 1
  unfold partialDeriv χ
  rw [h2.deriv, partialDeriv_r2]

lemma partialDeriv_χ_zero_of_not_annulus {ε : ℝ} (hε : 0 < ε) (i : Fin 2) {x : Fin 2 → ℝ}
    (hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x) :
    partialDeriv 2 i (χ ε) x = 0 := by
  rcases hx with hlt | hgt
  · have hs : IsOpen {y : Fin 2 → ℝ | r2 y < ε ^ 2} := isOpen_lt continuous_r2 continuous_const
    have h := partialDeriv_eqOn_nhds hs (fun y hy => χ_eq_zero_of_le hε hy.le) i hlt
    simpa [partialDeriv] using h
  · have hs : IsOpen {y : Fin 2 → ℝ | 2 * ε ^ 2 < r2 y} := isOpen_lt continuous_const continuous_r2
    have h := partialDeriv_eqOn_nhds hs (fun y hy => χ_eq_one_of_le hε hy.le) i hgt
    simpa [partialDeriv] using h

lemma laplacian_χ_zero_of_not_annulus {ε : ℝ} (hε : 0 < ε) {x : Fin 2 → ℝ}
    (hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x) :
    laplacian 2 (χ ε) x = 0 := by
  unfold laplacian
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases hx with hlt | hgt
  · have hs : IsOpen {y : Fin 2 → ℝ | r2 y < ε ^ 2} := isOpen_lt continuous_r2 continuous_const
    have h := partialDeriv_eqOn_nhds hs (fun y hy => partialDeriv_χ_zero_of_not_annulus hε i (Or.inl hy)) i hlt
    simpa [partialDeriv] using h
  · have hs : IsOpen {y : Fin 2 → ℝ | 2 * ε ^ 2 < r2 y} := isOpen_lt continuous_const continuous_r2
    have h := partialDeriv_eqOn_nhds hs (fun y hy => partialDeriv_χ_zero_of_not_annulus hε i (Or.inr hy)) i hgt
    simpa [partialDeriv] using h

lemma partialDeriv_χ_bound {ε : ℝ} (hε : 0 < ε) (i : Fin 2) (x : Fin 2 → ℝ) :
    |partialDeriv 2 i (χ ε) x| ≤ 4 * M₁ / ε := by
  by_cases hann : ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2
  · rw [partialDeriv_χ_formula hε.ne' i x]
    have ht : r2 x / ε ^ 2 ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨div_nonneg (r2_nonneg x) (sq_nonneg ε), (div_le_iff₀ (sq_pos_of_pos hε)).mpr hann.2⟩
    have hd1 : |deriv b_in (r2 x / ε ^ 2)| ≤ M₁ := deriv_b_in_le ht
    have hxi : |x i| ≤ 2 * ε := by
      have hsq : x i ^ 2 ≤ r2 x := by
        rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
        · exact le_add_of_nonneg_right (sq_nonneg _)
        · exact le_add_of_nonneg_left (sq_nonneg _)
      rw [← sq_abs (x i)] at hsq
      nlinarith [abs_nonneg (x i)]
    calc |-deriv b_in (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)|
        = |deriv b_in (r2 x / ε ^ 2)| * (2 * |x i| / ε ^ 2) := by
          rw [abs_mul, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos (sq_pos_of_pos hε)]
      _ ≤ M₁ * (2 * (2 * ε) / ε ^ 2) := by gcongr; exact M₁_nonneg
      _ = 4 * M₁ / ε := by field_simp; ring
  · have hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x := by
      rw [not_and_or, not_le, not_le] at hann; exact hann
    rw [partialDeriv_χ_zero_of_not_annulus hε i hx, abs_zero]
    exact div_nonneg (mul_nonneg (by norm_num) M₁_nonneg) hε.le

lemma laplacian_χ_bound {ε : ℝ} (hε : 0 < ε) (x : Fin 2 → ℝ) :
    |laplacian 2 (χ ε) x| ≤ (16 * M₂ + 4 * M₁) / ε ^ 2 := by
  by_cases hann : ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2
  · have hd1_diff : Differentiable ℝ (deriv b_in) := contDiff_deriv_b_in.differentiable (by simp)
    have hr2_diff : Differentiable ℝ r2 := contDiff_r2.differentiable (by simp)
    have ht : r2 x / ε ^ 2 ∈ Set.Icc (0 : ℝ) 2 :=
      ⟨div_nonneg (r2_nonneg x) (sq_nonneg ε), (div_le_iff₀ (sq_pos_of_pos hε)).mpr hann.2⟩
    have hd1 : |deriv b_in (r2 x / ε ^ 2)| ≤ M₁ := deriv_b_in_le ht
    have hd2 : |deriv (deriv b_in) (r2 x / ε ^ 2)| ≤ M₂ := deriv2_b_in_le ht
    have hterm : ∀ i : Fin 2,
        |partialDeriv 2 i (partialDeriv 2 i (χ ε)) x| ≤ (8 * M₂ + 2 * M₁) / ε ^ 2 := by
      intro i
      have hfn : partialDeriv 2 i (χ ε) =
          fun y => -deriv b_in (r2 y / ε ^ 2) * (2 * y i / ε ^ 2) :=
        funext (partialDeriv_χ_formula hε.ne' i)
      have hA : HasDerivAt (fun t : ℝ => -deriv b_in (r2 (Function.update x i t) / ε ^ 2))
          (-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) (x i) := by
        have h1 : HasDerivAt (fun t : ℝ => r2 (Function.update x i t) / ε ^ 2)
            (partialDeriv 2 i r2 x / ε ^ 2) (x i) := by
          have hd := hasDerivAt_comp_update hr2_diff x i (x i)
          rw [Function.update_eq_self, ← partialDeriv_eq_fderiv hr2_diff i x] at hd
          exact hd.div_const (ε ^ 2)
        have hcomp := (hd1_diff (r2 (Function.update x i (x i)) / ε ^ 2)).hasDerivAt.comp (x i) h1
        rw [Function.update_eq_self, partialDeriv_r2] at hcomp
        simpa [neg_mul] using hcomp.const_mul (-1)
      have hB : HasDerivAt (fun t : ℝ => 2 * (Function.update x i t i) / ε ^ 2)
          (2 / ε ^ 2) (x i) := by
        have hfnB : (fun t : ℝ => 2 * (Function.update x i t i) / ε ^ 2) =
            fun t => (2 / ε ^ 2) * t := by
          ext t; simp only [Function.update_self]; ring
        rw [hfnB]
        simpa using (hasDerivAt_id (x i)).const_mul (2 / ε ^ 2)
      have hAB := hA.mul hB
      have hpd : partialDeriv 2 i (partialDeriv 2 i (χ ε)) x =
          (-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) +
            (-deriv b_in (r2 x / ε ^ 2)) * (2 / ε ^ 2) := by
        rw [hfn]
        unfold partialDeriv
        have hfn_eq : (fun t : ℝ => -deriv b_in (r2 (Function.update x i t) / ε ^ 2) *
            (2 * Function.update x i t i / ε ^ 2)) =
            (fun t => -deriv b_in (r2 (Function.update x i t) / ε ^ 2)) *
              (fun t => 2 * Function.update x i t i / ε ^ 2) := rfl
        rw [hfn_eq]
        simpa [Function.update_eq_self] using hAB.deriv
      have hxi2 : (2 * x i) ^ 2 ≤ 8 * ε ^ 2 := by
        have hsq : x i ^ 2 ≤ r2 x := by
          rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
          · exact le_add_of_nonneg_right (sq_nonneg _)
          · exact le_add_of_nonneg_left (sq_nonneg _)
        nlinarith [hann.2]
      rw [hpd]
      calc |(-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) +
              (-deriv b_in (r2 x / ε ^ 2)) * (2 / ε ^ 2)|
          ≤ |(-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2)| +
              |(-deriv b_in (r2 x / ε ^ 2)) * (2 / ε ^ 2)| := abs_add_le _ _
        _ = |deriv (deriv b_in) (r2 x / ε ^ 2)| * ((2 * x i) ^ 2 / ε ^ 4) +
              |deriv b_in (r2 x / ε ^ 2)| * (2 / ε ^ 2) := by
            have h1 : |(-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2)| =
                |deriv (deriv b_in) (r2 x / ε ^ 2)| * ((2 * x i) ^ 2 / ε ^ 4) := by
              rw [show (-deriv (deriv b_in) (r2 x / ε ^ 2) * (2 * x i / ε ^ 2)) * (2 * x i / ε ^ 2) =
                  (-deriv (deriv b_in) (r2 x / ε ^ 2)) * ((2 * x i) ^ 2 / ε ^ 4) by ring,
                abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ (2 * x i) ^ 2 / ε ^ 4 by positivity)]
            have h2' : |(-deriv b_in (r2 x / ε ^ 2)) * (2 / ε ^ 2)| =
                |deriv b_in (r2 x / ε ^ 2)| * (2 / ε ^ 2) := by
              rw [abs_mul, abs_neg, abs_of_pos (show 0 < 2 / ε ^ 2 by positivity)]
            rw [h1, h2']
        _ ≤ M₂ * ((8 * ε ^ 2) / ε ^ 4) + M₁ * (2 / ε ^ 2) := by
            gcongr; exact M₂_nonneg
        _ = (8 * M₂ + 2 * M₁) / ε ^ 2 := by field_simp
    unfold laplacian
    calc |∑ i : Fin 2, partialDeriv 2 i (partialDeriv 2 i (χ ε)) x|
        ≤ ∑ i : Fin 2, |partialDeriv 2 i (partialDeriv 2 i (χ ε)) x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ : Fin 2, ((8 * M₂ + 2 * M₁) / ε ^ 2) := Finset.sum_le_sum fun i _ => hterm i
      _ = (16 * M₂ + 4 * M₁) / ε ^ 2 := by simp; ring
  · have hx : r2 x < ε ^ 2 ∨ 2 * ε ^ 2 < r2 x := by
      rw [not_and_or, not_le, not_le] at hann; exact hann
    rw [laplacian_χ_zero_of_not_annulus hε hx, abs_zero]
    have hm1 := M₁_nonneg; have hm2 := M₂_nonneg
    positivity

/-! ## Part 4: Smoothness & PDE on Ω \ {0}, smooth cutoff PDE, and ε → 0⁺ limit -/

private lemma contDiffAt_L {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) :
    ContDiffAt ℝ (⊤ : ℕ∞) L x := by
  unfold L
  exact (contDiffAt_const).mul ((contDiff_r2.contDiffAt.of_le (by exact_mod_cast le_top)).log hr0.ne')

private lemma contDiffAt_u {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) u x := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : u =ᶠ[𝓝 x] fun y => y 0 / (r2 y * L y) :=
    Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (((contDiff_apply ℝ ℝ 0).contDiffAt.of_le (by exact_mod_cast le_top)).div
    ((contDiff_r2.contDiffAt.of_le (by exact_mod_cast le_top)).mul (contDiffAt_L hr0)) hneq)

private lemma contDiffAt_v₁ {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    ContDiffAt ℝ (⊤ : ℕ∞) v₁ x := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : v₁ =ᶠ[𝓝 x] fun y => y 1 / (r2 y * L y) :=
    Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
  refine ContDiffAt.congr_of_eventuallyEq ?_ hev
  exact (((contDiff_apply ℝ ℝ 1).contDiffAt.of_le (by exact_mod_cast le_top)).div
    ((contDiff_r2.contDiffAt.of_le (by exact_mod_cast le_top)).mul (contDiffAt_L hr0)) hneq)

private lemma hasDerivAt_L_update (i : Fin 2) {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) :
    HasDerivAt (fun t : ℝ => L (Function.update x i t)) (-x i / r2 x) (x i) := by
  have hr2_diff : Differentiable ℝ r2 := contDiff_r2.differentiable (by simp)
  have hdr2 : HasDerivAt (fun t : ℝ => r2 (Function.update x i t)) (2 * x i) (x i) := by
    have hd := hasDerivAt_comp_update hr2_diff x i (x i)
    rw [Function.update_eq_self, ← partialDeriv_eq_fderiv hr2_diff i x, partialDeriv_r2] at hd
    exact hd
  have hlog := hdr2.log (by simpa [Function.update_eq_self] using hr0.ne')
  have hmul := hlog.const_mul (-(1 / 2 : ℝ))
  have hval : -(1 / 2 : ℝ) * (2 * x i / r2 (Function.update x i (x i))) = -x i / r2 x := by
    rw [Function.update_eq_self]; ring
  rw [hval] at hmul
  exact hmul

private lemma hasDerivAt_r2_mul_L_update (i : Fin 2) {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) :
    HasDerivAt (fun t : ℝ => r2 (Function.update x i t) * L (Function.update x i t))
      (x i * (2 * L x - 1)) (x i) := by
  have hr2_diff : Differentiable ℝ r2 := contDiff_r2.differentiable (by simp)
  have hdr2 : HasDerivAt (fun t : ℝ => r2 (Function.update x i t)) (2 * x i) (x i) := by
    have hd := hasDerivAt_comp_update hr2_diff x i (x i)
    rw [Function.update_eq_self, ← partialDeriv_eq_fderiv hr2_diff i x, partialDeriv_r2] at hd
    exact hd
  have hdL := hasDerivAt_L_update i hr0
  have hmul := hdr2.mul hdL
  have hval : 2 * x i * L (Function.update x i (x i)) +
      r2 (Function.update x i (x i)) * (-x i / r2 x) = x i * (2 * L x - 1) := by
    rw [Function.update_eq_self]
    have : r2 x ≠ 0 := hr0.ne'
    field_simp; ring
  rw [hval] at hmul
  exact hmul

private lemma partialDeriv_0_u {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 0 u x = ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => Function.update x 0 t 0) 1 (x 0) := by
    have : (fun t : ℝ => Function.update x 0 t 0) = fun t => t := by ext t; simp
    rw [this]; exact hasDerivAt_id' (x 0)
  have hden := hasDerivAt_r2_mul_L_update 0 hr0
  have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hneq)
  have hval : (1 * (r2 (Function.update x 0 (x 0)) * L (Function.update x 0 (x 0))) -
      Function.update x 0 (x 0) 0 * (x 0 * (2 * L x - 1))) /
      (r2 (Function.update x 0 (x 0)) * L (Function.update x 0 (x 0))) ^ 2 =
      ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 := by
    rw [Function.update_eq_self]
    unfold r2; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : (fun t : ℝ => u (Function.update x 0 t)) =ᶠ[𝓝 (x 0)]
      fun t => Function.update x 0 t 0 / (r2 (Function.update x 0 t) * L (Function.update x 0 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => Function.update x 0 t) (x 0) :=
      (hasDerivAt_update x 0 (x 0)).continuousAt
    have hmem : (fun t : ℝ => Function.update x 0 t) ⁻¹' {y : Fin 2 → ℝ | 0 < r2 y} ∈ 𝓝 (x 0) :=
      hcont.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (Function.update x 0 t)) => by
      simp [u, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma partialDeriv_1_u {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 u x = -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => Function.update x 1 t 0) 0 (x 1) := by
    have : (fun t : ℝ => Function.update x 1 t 0) = fun _ => x 0 := by ext t; simp
    rw [this]; exact hasDerivAt_const (x 1) (x 0)
  have hden := hasDerivAt_r2_mul_L_update 1 hr0
  have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hneq)
  have hval : (0 * (r2 (Function.update x 1 (x 1)) * L (Function.update x 1 (x 1))) -
      Function.update x 1 (x 1) 0 * (x 1 * (2 * L x - 1))) /
      (r2 (Function.update x 1 (x 1)) * L (Function.update x 1 (x 1))) ^ 2 =
      -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
    rw [Function.update_eq_self]; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : (fun t : ℝ => u (Function.update x 1 t)) =ᶠ[𝓝 (x 1)]
      fun t => Function.update x 1 t 0 / (r2 (Function.update x 1 t) * L (Function.update x 1 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => Function.update x 1 t) (x 1) :=
      (hasDerivAt_update x 1 (x 1)).continuousAt
    have hmem : (fun t : ℝ => Function.update x 1 t) ⁻¹' {y : Fin 2 → ℝ | 0 < r2 y} ∈ 𝓝 (x 1) :=
      hcont.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (Function.update x 1 t)) => by
      simp [u, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma partialDeriv_0_v₁ {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 0 v₁ x = -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => Function.update x 0 t 1) 0 (x 0) := by
    have : (fun t : ℝ => Function.update x 0 t 1) = fun _ => x 1 := by ext t; simp
    rw [this]; exact hasDerivAt_const (x 0) (x 1)
  have hden := hasDerivAt_r2_mul_L_update 0 hr0
  have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hneq)
  have hval : (0 * (r2 (Function.update x 0 (x 0)) * L (Function.update x 0 (x 0))) -
      Function.update x 0 (x 0) 1 * (x 0 * (2 * L x - 1))) /
      (r2 (Function.update x 0 (x 0)) * L (Function.update x 0 (x 0))) ^ 2 =
      -(x 0 * x 1 * (2 * L x - 1)) / (r2 x * L x) ^ 2 := by
    rw [Function.update_eq_self]; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : (fun t : ℝ => v₁ (Function.update x 0 t)) =ᶠ[𝓝 (x 0)]
      fun t => Function.update x 0 t 1 / (r2 (Function.update x 0 t) * L (Function.update x 0 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => Function.update x 0 t) (x 0) :=
      (hasDerivAt_update x 0 (x 0)).continuousAt
    have hmem : (fun t : ℝ => Function.update x 0 t) ⁻¹' {y : Fin 2 → ℝ | 0 < r2 y} ∈ 𝓝 (x 0) :=
      hcont.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (Function.update x 0 t)) => by
      simp [v₁, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma partialDeriv_1_v₁ {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 v₁ x = ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2 := by
  have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
  have hneq : r2 x * L x ≠ 0 := mul_ne_zero hr0.ne' hL.ne'
  have hnum : HasDerivAt (fun t : ℝ => Function.update x 1 t 1) 1 (x 1) := by
    have : (fun t : ℝ => Function.update x 1 t 1) = fun t => t := by ext t; simp
    rw [this]; exact hasDerivAt_id' (x 1)
  have hden := hasDerivAt_r2_mul_L_update 1 hr0
  have hdiv := hnum.div hden (by simpa [Function.update_eq_self] using hneq)
  have hval : (1 * (r2 (Function.update x 1 (x 1)) * L (Function.update x 1 (x 1))) -
      Function.update x 1 (x 1) 1 * (x 1 * (2 * L x - 1))) /
      (r2 (Function.update x 1 (x 1)) * L (Function.update x 1 (x 1))) ^ 2 =
      ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2 := by
    rw [Function.update_eq_self]
    unfold r2; ring
  rw [hval] at hdiv
  have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
  have hev : (fun t : ℝ => v₁ (Function.update x 1 t)) =ᶠ[𝓝 (x 1)]
      fun t => Function.update x 1 t 1 / (r2 (Function.update x 1 t) * L (Function.update x 1 t)) := by
    have hcont : ContinuousAt (fun t : ℝ => Function.update x 1 t) (x 1) :=
      (hasDerivAt_update x 1 (x 1)).continuousAt
    have hmem : (fun t : ℝ => Function.update x 1 t) ⁻¹' {y : Fin 2 → ℝ | 0 < r2 y} ∈ 𝓝 (x 1) :=
      hcont.preimage_mem_nhds (by simpa only [Function.update_eq_self] using hs.mem_nhds hr0)
    exact Filter.Eventually.mono hmem fun t (ht : 0 < r2 (Function.update x 1 t)) => by
      simp [v₁, ht.ne']
  unfold partialDeriv
  rw [hev.deriv_eq]
  exact hdiv.deriv

private lemma pde_away_from_zero {x : Fin 2 → ℝ} (hr0 : 0 < r2 x) (hr1 : r2 x < 1 / 4) :
    partialDeriv 2 1 u x = partialDeriv 2 0 v₁ x ∧
      partialDeriv 2 0 u x + partialDeriv 2 1 v₁ x = f₀ x := by
  constructor
  · rw [partialDeriv_1_u hr0 hr1, partialDeriv_0_v₁ hr0 hr1]
  · rw [partialDeriv_0_u hr0 hr1, partialDeriv_1_v₁ hr0 hr1, f₀, if_neg hr0.ne']
    have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
    have hr0ne : r2 x ≠ 0 := hr0.ne'
    have hLne : L x ≠ 0 := hL.ne'
    have hr2_def : x 0 ^ 2 + x 1 ^ 2 = r2 x := rfl
    calc ((x 1 ^ 2 - x 0 ^ 2) * L x + x 0 ^ 2) / (r2 x * L x) ^ 2 +
          ((x 0 ^ 2 - x 1 ^ 2) * L x + x 1 ^ 2) / (r2 x * L x) ^ 2
        = (x 0 ^ 2 + x 1 ^ 2) / (r2 x ^ 2 * L x ^ 2) := by ring
      _ = r2 x / (r2 x ^ 2 * L x ^ 2) := by rw [hr2_def]
      _ = 1 / (r2 x * L x ^ 2) := by field_simp

noncomputable def b_dom (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) : ContDiffBump (0 : ℝ) :=
  ⟨R, (R + 1 / 4) / 2, hR0, by linarith⟩

noncomputable def η_dom (R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : Fin 2 → ℝ) : ℝ :=
  b_dom R hR0 hR1 (r2 x)

private lemma η_dom_eq_one {R : ℝ} {hR0 : 0 < R} {hR1 : R < 1 / 4} {x : Fin 2 → ℝ}
    (hx : r2 x ≤ R) : η_dom R hR0 hR1 x = 1 := by
  unfold η_dom
  apply (b_dom R hR0 hR1).one_of_mem_closedBall
  simp only [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (r2_nonneg x)]
  exact hx

private lemma η_dom_eq_zero {R : ℝ} {hR0 : 0 < R} {hR1 : R < 1 / 4} {x : Fin 2 → ℝ}
    (hx : (R + 1 / 4) / 2 ≤ r2 x) : η_dom R hR0 hR1 x = 0 := by
  unfold η_dom
  apply (b_dom R hR0 hR1).zero_of_le_dist
  simp only [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (r2_nonneg x)]
  exact hx

noncomputable def u_cut (ε R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : Fin 2 → ℝ) : ℝ :=
  χ (ε / 2) x * η_dom R hR0 hR1 x * u x

noncomputable def v₁_cut (ε R : ℝ) (hR0 : 0 < R) (hR1 : R < 1 / 4) (x : Fin 2 → ℝ) : ℝ :=
  χ (ε / 2) x * η_dom R hR0 hR1 x * v₁ x

private lemma contDiff_η_dom {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (η_dom R hR0 hR1) :=
  ((b_dom R hR0 hR1).contDiff (n := (⊤ : ℕ∞))).comp (contDiff_r2.of_le (by exact_mod_cast le_top))

private lemma contDiff_u_cut {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (u_cut ε R hR0 hR1) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : r2 x < (ε / 2) ^ 2
  · have hs : IsOpen {y : Fin 2 → ℝ | r2 y < (ε / 2) ^ 2} := isOpen_lt continuous_r2 continuous_const
    have hev : u_cut ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        simp [u_cut, χ_eq_zero_of_le (by positivity : 0 < ε / 2) hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : (R + 1 / 4) / 2 < r2 x
    · have hs : IsOpen {y : Fin 2 → ℝ | (R + 1 / 4) / 2 < r2 y} :=
        isOpen_lt continuous_const continuous_r2
      have hev : u_cut ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.mono (hs.mem_nhds h2) fun y hy => by simp [u_cut, η_dom_eq_zero hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) (not_lt.mp h1)
      have hr1 : r2 x < 1 / 4 := lt_of_le_of_lt (not_lt.mp h2) (by linarith)
      exact (((contDiff_χ (ε / 2)).contDiffAt.mul (contDiff_η_dom hR0 hR1).contDiffAt).mul
        (contDiffAt_u hr0 hr1))

private lemma contDiff_v₁_cut {ε R : ℝ} (hε : 0 < ε) (hR0 : 0 < R) (hR1 : R < 1 / 4) :
    ContDiff ℝ (⊤ : ℕ∞) (v₁_cut ε R hR0 hR1) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases h1 : r2 x < (ε / 2) ^ 2
  · have hs : IsOpen {y : Fin 2 → ℝ | r2 y < (ε / 2) ^ 2} := isOpen_lt continuous_r2 continuous_const
    have hev : v₁_cut ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        simp [v₁_cut, χ_eq_zero_of_le (by positivity : 0 < ε / 2) hy.le]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · by_cases h2 : (R + 1 / 4) / 2 < r2 x
    · have hs : IsOpen {y : Fin 2 → ℝ | (R + 1 / 4) / 2 < r2 y} :=
        isOpen_lt continuous_const continuous_r2
      have hev : v₁_cut ε R hR0 hR1 =ᶠ[𝓝 x] 0 :=
        Filter.Eventually.mono (hs.mem_nhds h2) fun y hy => by simp [v₁_cut, η_dom_eq_zero hy.le]
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) (not_lt.mp h1)
      have hr1 : r2 x < 1 / 4 := lt_of_le_of_lt (not_lt.mp h2) (by linarith)
      exact (((contDiff_χ (ε / 2)).contDiffAt.mul (contDiff_η_dom hR0 hR1).contDiffAt).mul
        (contDiffAt_v₁ hr0 hr1))

private lemma u_cut_eq_on {ε R : ℝ} (hε : 0 < ε) {hR0 : 0 < R} {hR1 : R < 1 / 4} :
    let S : Set (Fin 2 → ℝ) := {y | ε ^ 2 / 2 < r2 y ∧ r2 y < R}
    IsOpen S ∧ ∀ y ∈ S, u_cut ε R hR0 hR1 y = u y ∧ v₁_cut ε R hR0 hR1 y = v₁ y := by
  refine ⟨(isOpen_lt continuous_const continuous_r2).inter (isOpen_lt continuous_r2 continuous_const),
    fun y hy => ?_⟩
  have hχ : χ (ε / 2) y = 1 := χ_eq_one_of_le (by positivity) (by linarith [hy.1])
  have hη : η_dom R hR0 hR1 y = 1 := η_dom_eq_one hy.2.le
  simp [u_cut, v₁_cut, hχ, hη]

private lemma tsupport_partialDeriv_subset {n : ℕ} (φ : (Fin n → ℝ) → ℝ) (i : Fin n) :
    tsupport (partialDeriv n i φ) ⊆ tsupport φ := by
  refine closure_minimal (fun y (hy : partialDeriv n i φ y ≠ 0) => ?_) isClosed_closure
  by_contra hny
  exact hy (partialDeriv_zero_of_not_mem_tsupport i hny)

lemma pde_for_cutoff_test {ε R : ℝ} (hε : 0 < ε) {hR0 : 0 < R} {hR1 : R < 1 / 4}
    {ψ : (Fin 2 → ℝ) → ℝ} (hψ : ContDiff ℝ (⊤ : ℕ∞) ψ) (hsψ : HasCompactSupport ψ)
    (hsupp : ∀ x ∈ tsupport ψ, ε ^ 2 ≤ r2 x ∧ r2 x < R) :
    (∫ x in Ω, u x * laplacian 2 ψ x) =
      - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i ψ x := by
  classical
  let uc := u_cut ε R hR0 hR1
  let vc := v₁_cut ε R hR0 hR1
  have hle_top : ∀ k : ℕ, ((k : ℕ) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := fun k => by
    exact_mod_cast (le_top : (k : ℕ∞) ≤ ⊤)
  have huc : ContDiff ℝ 1 uc := (contDiff_u_cut hε hR0 hR1).of_le (hle_top 1)
  have hvc : ContDiff ℝ 1 vc := (contDiff_v₁_cut hε hR0 hR1).of_le (hle_top 1)
  have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (hle_top 2)
  have hψ1 : ContDiff ℝ 1 ψ := hψ.of_le (hle_top 1)
  have hdψ0 : ContDiff ℝ 1 (partialDeriv 2 0 ψ) := contDiff_partialDeriv (m := 1) hψ2 0
  have hdψ1 : ContDiff ℝ 1 (partialDeriv 2 1 ψ) := contDiff_partialDeriv (m := 1) hψ2 1
  have hs0 : HasCompactSupport (partialDeriv 2 0 ψ) := hasCompactSupport_partialDeriv hsψ 0
  have hs1 : HasCompactSupport (partialDeriv 2 1 ψ) := hasCompactSupport_partialDeriv hsψ 1
  obtain ⟨hS_open, hS_eq⟩ := u_cut_eq_on hε (hR0 := hR0) (hR1 := hR1)
  have ht_in_S : ∀ x ∈ tsupport ψ, x ∈ {y : Fin 2 → ℝ | ε ^ 2 / 2 < r2 y ∧ r2 y < R} := by
    intro x hx
    exact ⟨by nlinarith [(hsupp x hx).1], (hsupp x hx).2⟩
  have h_eq_L : ∀ x, Ω.indicator (fun x => u x * laplacian 2 ψ x) x = uc x * laplacian 2 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hxΩ : x ∈ Ω := show r2 x < (1 / 2 : ℝ) ^ 2 by linarith [hxS.2, hR1]
      rw [Set.indicator_of_mem hxΩ]
      dsimp only [uc]
      rw [(hS_eq x hxS).1]
    · have h0 : partialDeriv 2 0 (partialDeriv 2 0 ψ) x = 0 :=
        partialDeriv_zero_of_not_mem_tsupport 0 fun hm =>
          hx (tsupport_partialDeriv_subset ψ 0 hm)
      have h1 : partialDeriv 2 1 (partialDeriv 2 1 ψ) x = 0 :=
        partialDeriv_zero_of_not_mem_tsupport 1 fun hm =>
          hx (tsupport_partialDeriv_subset ψ 1 hm)
      have hL0 : laplacian 2 ψ x = 0 := by simp [laplacian, Fin.sum_univ_two, h0, h1]
      rw [Set.indicator_apply]
      split_ifs <;> simp [hL0]
  have h_eq_R : ∀ x, Ω.indicator (fun x => f₀ x * partialDeriv 2 0 ψ x) x =
      (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hxΩ : x ∈ Ω := show r2 x < (1 / 2 : ℝ) ^ 2 by linarith [hxS.2, hR1]
      have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
      have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
      have hpde := (pde_away_from_zero hr0 hr1).2
      have hdu : partialDeriv 2 0 uc x = partialDeriv 2 0 u x :=
        partialDeriv_eqOn_nhds hS_open (fun y hy => (hS_eq y hy).1) 0 hxS
      have hdv : partialDeriv 2 1 vc x = partialDeriv 2 1 v₁ x :=
        partialDeriv_eqOn_nhds hS_open (fun y hy => (hS_eq y hy).2) 1 hxS
      rw [Set.indicator_of_mem hxΩ, hdu, hdv, hpde]
    · have h0 : partialDeriv 2 0 ψ x = 0 := partialDeriv_zero_of_not_mem_tsupport 0 hx
      rw [Set.indicator_apply]
      split_ifs <;> simp [h0]
  have h_du1_dv0 : ∀ x, partialDeriv 2 1 uc x * partialDeriv 2 1 ψ x =
      partialDeriv 2 0 vc x * partialDeriv 2 1 ψ x := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hxS := ht_in_S x hx
      have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
      have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
      have hdu : partialDeriv 2 1 uc x = partialDeriv 2 1 u x :=
        partialDeriv_eqOn_nhds hS_open (fun y hy => (hS_eq y hy).1) 1 hxS
      have hdv : partialDeriv 2 0 vc x = partialDeriv 2 0 v₁ x :=
        partialDeriv_eqOn_nhds hS_open (fun y hy => (hS_eq y hy).2) 0 hxS
      rw [hdu, hdv, (pde_away_from_zero hr0 hr1).1]
    · simp [partialDeriv_zero_of_not_mem_tsupport 1 hx]
  have hL_rew : (∫ x in Ω, u x * laplacian 2 ψ x) = ∫ x, uc x * laplacian 2 ψ x := by
    rw [← integral_indicator isOpen_Ω.measurableSet]
    exact integral_congr_ae (ae_of_all _ h_eq_L)
  have hR_rew : (∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i ψ x) =
      ∫ x, (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x := by
    rw [Fin.sum_univ_two]
    have h0 : ∫ x in Ω, f 0 x * partialDeriv 2 0 ψ x =
        ∫ x in Ω, f₀ x * partialDeriv 2 0 ψ x := by simp [f]
    have h1 : ∫ x in Ω, f 1 x * partialDeriv 2 1 ψ x = 0 := by simp [f]
    rw [h0, h1, add_zero, ← integral_indicator isOpen_Ω.measurableSet]
    exact integral_congr_ae (ae_of_all _ h_eq_R)
  rw [hL_rew, hR_rew]
  have hint0 : Integrable (fun x => uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x) :=
    (huc.continuous.mul (continuous_partialDeriv hdψ0 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hasCompactSupport_partialDeriv hs0 0))
  have hint1 : Integrable (fun x => uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) :=
    (huc.continuous.mul (continuous_partialDeriv hdψ1 1)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left (hasCompactSupport_partialDeriv hs1 1))
  have hint_du0 : Integrable (fun x => partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x) :=
    ((continuous_partialDeriv huc 0).mul (continuous_partialDeriv hψ1 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs0)
  have hint_dv1 : Integrable (fun x => partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) :=
    ((continuous_partialDeriv hvc 1).mul (continuous_partialDeriv hψ1 0)).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_left hs0)
  have hsplit_L : (∫ x, uc x * laplacian 2 ψ x) =
      (∫ x, uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x) +
        (∫ x, uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) := by
    have hfun : (fun x => uc x * laplacian 2 ψ x) =
        (fun x => uc x * partialDeriv 2 0 (partialDeriv 2 0 ψ) x +
          uc x * partialDeriv 2 1 (partialDeriv 2 1 ψ) x) := by
      ext x; simp [laplacian, Fin.sum_univ_two, mul_add]
    rw [hfun]
    exact integral_add hint0 hint1
  have hsplit_R : (∫ x, (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x) =
      (∫ x, partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x) +
        (∫ x, partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) := by
    have hfun : (fun x => (partialDeriv 2 0 uc x + partialDeriv 2 1 vc x) * partialDeriv 2 0 ψ x) =
        (fun x => partialDeriv 2 0 uc x * partialDeriv 2 0 ψ x +
          partialDeriv 2 1 vc x * partialDeriv 2 0 ψ x) := by
      ext x; ring
    rw [hfun]
    exact integral_add hint_du0 hint_dv1
  rw [hsplit_L, hsplit_R]
  have hibp0 := integral_mul_partialDeriv_eq 0 huc hdψ0 hs0
  have hibp1 := integral_mul_partialDeriv_eq 1 huc hdψ1 hs1
  have hibp2 := integral_mul_partialDeriv_eq 0 hvc hdψ1 hs1
  have hibp3 := integral_mul_partialDeriv_eq 1 hvc hdψ0 hs0
  have hclairaut : (∫ x, vc x * partialDeriv 2 0 (partialDeriv 2 1 ψ) x) =
      ∫ x, vc x * partialDeriv 2 1 (partialDeriv 2 0 ψ) x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [partialDeriv_comm hψ2 0 1 x]
  have heq_swap : (∫ x, partialDeriv 2 1 uc x * partialDeriv 2 1 ψ x) =
      ∫ x, partialDeriv 2 0 vc x * partialDeriv 2 1 ψ x :=
    integral_congr_ae (ae_of_all _ h_du1_dv0)
  linarith

/-! ## Part 5: Passage to the limit ε → 0⁺ for any φ ∈ C_c^∞(Ω) -/

private lemma integral_Ω_eq_zero_of_odd {H : (Fin 2 → ℝ) → ℝ} (hH : ∀ x, H (-x) = -H x) :
    ∫ x in Ω, H x = 0 := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure (Fin 2 → ℝ)) volume :=
    Measure.measurePreserving_neg volume
  have hind : ∀ x, Ω.indicator H (-x) = -Ω.indicator H x := by
    intro x
    by_cases hx : x ∈ Ω
    · have hnx : -x ∈ Ω := by simpa [Ω, r2_neg] using hx
      rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx, hH x]
    · have hnx : -x ∉ Ω := by simpa [Ω, r2_neg] using hx
      rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx, neg_zero]
  have heq : (∫ x in Ω, H x) = - ∫ x in Ω, H x := by
    rw [← integral_indicator isOpen_Ω.measurableSet]
    calc ∫ x, Ω.indicator H x
        = ∫ x, Ω.indicator H (-x) := (integral_neg_eq_self (Ω.indicator H) volume).symm
      _ = ∫ x, -Ω.indicator H x := integral_congr_ae (ae_of_all _ hind)
      _ = - ∫ x, Ω.indicator H x := integral_neg _
  linarith

private def ann (ε : ℝ) : Set (Fin 2 → ℝ) := {x | ε ^ 2 ≤ r2 x ∧ r2 x ≤ 2 * ε ^ 2}

private lemma measurableSet_ann (ε : ℝ) : MeasurableSet (ann ε) :=
  (measurableSet_le measurable_const measurable_r2).inter
    (measurableSet_le measurable_r2 measurable_const)

private lemma volume_ann_le {ε : ℝ} (hε : 0 ≤ ε) :
    volume (ann ε) ≤ ENNReal.ofReal (16 * ε ^ 2) := by
  have hsub : ann ε ⊆ Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(2 * ε)) (2 * ε)) := by
    intro x hx i _
    have hsq : x i ^ 2 ≤ r2 x := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hlt : x i ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [hx.2, sq_nonneg ε]
    rw [← sq_abs (x i)] at hlt
    exact abs_le.mp (by nlinarith [abs_nonneg (x i)])
  calc volume (ann ε)
      ≤ volume (Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (-(2 * ε)) (2 * ε))) :=
        measure_mono hsub
    _ = ∏ _ : Fin 2, volume (Set.Icc (-(2 * ε)) (2 * ε)) := by
        change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = _
        rw [Measure.pi_pi]
    _ = (ENNReal.ofReal (4 * ε)) ^ 2 := by
        simp only [Real.volume_Icc, Fin.prod_univ_two, ← sq]
        congr 1; ring_nf
    _ = ENNReal.ofReal ((4 * ε) ^ 2) := by
        rw [← ENNReal.ofReal_pow (by positivity)]
    _ = ENNReal.ofReal (16 * ε ^ 2) := by congr 1; ring

private lemma norm_integral_Ω_ann_le {ε C : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C)
    {H : (Fin 2 → ℝ) → ℝ} (hHint : IntegrableOn H Ω)
    (hzero : ∀ x ∈ Ω, x ∉ ann ε → H x = 0)
    (hbound : ∀ x ∈ Ω, x ∈ ann ε → |H x| ≤ C) :
    |∫ x in Ω, H x| ≤ 16 * ε ^ 2 * C := by
  classical
  have hnorm : IntegrableOn (fun x => ‖H x‖) Ω := Integrable.norm hHint
  have hint_ind : Integrable (Ω.indicator (fun x => ‖H x‖)) :=
    hnorm.integrable_indicator isOpen_Ω.measurableSet
  have hfin_ann : volume (ann ε) < ⊤ := lt_of_le_of_lt (volume_ann_le hε) ENNReal.ofReal_lt_top
  have hint_const : Integrable ((ann ε).indicator (fun _ : Fin 2 → ℝ => C)) :=
    (integrableOn_const hfin_ann.ne).integrable_indicator (measurableSet_ann ε)
  have hpt : ∀ x, Ω.indicator (fun y => ‖H y‖) x ≤ (ann ε).indicator (fun _ => C) x := by
    intro x
    by_cases hxΩ : x ∈ Ω
    · rw [Set.indicator_of_mem hxΩ]
      by_cases hxA : x ∈ ann ε
      · rw [Set.indicator_of_mem hxA, Real.norm_eq_abs]
        exact hbound x hxΩ hxA
      · rw [Set.indicator_of_notMem hxA, hzero x hxΩ hxA, norm_zero]
    · rw [Set.indicator_of_notMem hxΩ, Set.indicator_apply]
      split_ifs <;> linarith
  have hvol_real : (volume.real (ann ε)) ≤ 16 * ε ^ 2 := by
    rw [Measure.real]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) (volume_ann_le hε)
  calc |∫ x in Ω, H x|
      = ‖∫ x in Ω, H x‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ x in Ω, ‖H x‖ := norm_integral_le_integral_norm _
    _ = ∫ x, Ω.indicator (fun y => ‖H y‖) x := (integral_indicator isOpen_Ω.measurableSet).symm
    _ ≤ ∫ x, (ann ε).indicator (fun _ => C) x := integral_mono hint_ind hint_const hpt
    _ = ∫ x in ann ε, C := integral_indicator (measurableSet_ann ε)
    _ = volume.real (ann ε) * C := by simp [smul_eq_mul]
    _ ≤ (16 * ε ^ 2) * C := by gcongr

private lemma norm_le_two_mul_of_mem_ann {ε : ℝ} (hε : 0 ≤ ε) {x : Fin 2 → ℝ} (hx : x ∈ ann ε) :
    ‖x‖ ≤ 2 * ε := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  have hsq : x i ^ 2 ≤ r2 x := by
    fin_cases i
    · exact le_add_of_nonneg_right (sq_nonneg _)
    · exact le_add_of_nonneg_left (sq_nonneg _)
  have hlt : x i ^ 2 ≤ (2 * ε) ^ 2 := by nlinarith [hx.2, sq_nonneg ε]
  rw [Real.norm_eq_abs, ← sq_abs (x i)] at *
  nlinarith [abs_nonneg (x i)]

private lemma L_ge_half_log_of_mem_ann {N : ℕ} {x : Fin 2 → ℝ}
    (hx : x ∈ ann ((1 : ℝ) / (N + 8))) :
    (1 / 2 : ℝ) * Real.log (N + 8) ≤ L x := by
  have hN : (8 : ℝ) ≤ (N + 8 : ℝ) := by exact_mod_cast Nat.le_add_left 8 N
  have hε : 0 < (1 : ℝ) / (N + 8) := by positivity
  have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos hε) hx.1
  have hlog : Real.log (r2 x) ≤ Real.log (2 * ((1 : ℝ) / (N + 8)) ^ 2) :=
    Real.log_le_log hr0 hx.2
  have hcalc : Real.log (2 * ((1 : ℝ) / (N + 8)) ^ 2) =
      Real.log 2 - 2 * Real.log (N + 8) := by
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_div (by norm_num) (by positivity),
      Real.log_one, zero_sub]
    push_cast; ring
  have hlog2 : Real.log 2 ≤ Real.log (N + 8) := Real.log_le_log (by norm_num) (by linarith)
  unfold L
  rw [hcalc] at hlog
  linarith

private lemma continuous_partialDeriv_of_contDiff_top {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (i : Fin n) : Continuous (partialDeriv n i φ) :=
  continuous_partialDeriv (hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))) i

private lemma continuous_laplacian_of_contDiff_top {n : ℕ} {φ : (Fin n → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) : Continuous (laplacian n φ) := by
  unfold laplacian
  refine continuous_finsetSum _ fun i _ => ?_
  have h2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
  exact continuous_partialDeriv (contDiff_partialDeriv (m := 1) h2 i) i

private lemma exists_lipschitz_bound_of_compact_support {φ : (Fin 2 → ℝ) → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsφ : HasCompactSupport φ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x, |φ x - φ 0| ≤ K * ‖x‖ := by
  have h1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast (le_top : (1 : ℕ∞) ≤ ⊤))
  have hcf : Continuous (fun x => ‖fderiv ℝ φ x‖₊) := (h1.continuous_fderiv (by simp)).nnnorm
  obtain ⟨K0, hK0⟩ : ∃ K0 : NNReal, ∀ x, ‖fderiv ℝ φ x‖₊ ≤ K0 := by
    by_cases hne : (tsupport φ).Nonempty
    · obtain ⟨x₀, _, hx₀_max⟩ := hsφ.isCompact.exists_isMaxOn hne hcf.continuousOn
      refine ⟨‖fderiv ℝ φ x₀‖₊, fun x => ?_⟩
      by_cases hx : x ∈ tsupport φ
      · exact hx₀_max hx
      · have hev : φ =ᶠ[𝓝 x] (0 : (Fin 2 → ℝ) → ℝ) :=
          Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx)
            fun y hy => image_eq_zero_of_notMem_tsupport hy
        have hf0 : fderiv ℝ φ x = 0 := by simp [hev.fderiv_eq]
        rw [hf0, nnnorm_zero]
        exact bot_le
    · refine ⟨0, fun x => ?_⟩
      have hx : x ∉ tsupport φ := fun hm => hne ⟨x, hm⟩
      have hev : φ =ᶠ[𝓝 x] (0 : (Fin 2 → ℝ) → ℝ) :=
        Filter.Eventually.mono (isClosed_closure.isOpen_compl.mem_nhds hx)
          fun y hy => image_eq_zero_of_notMem_tsupport hy
      have hf0 : fderiv ℝ φ x = 0 := by simp [hev.fderiv_eq]
      rw [hf0, nnnorm_zero]
  have hlip := lipschitzWith_of_nnnorm_fderiv_le (h1.differentiable (by simp)) hK0
  refine ⟨(K0 : ℝ), K0.coe_nonneg, fun x => ?_⟩
  simpa [Real.dist_eq, dist_zero_right] using hlip.dist_le_mul x 0

private lemma bddAbove_of_compact_support_norm {H : (Fin 2 → ℝ) → ℝ}
    (hHc : Continuous H) (hHcs : HasCompactSupport H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x, |H x| ≤ B := by
  by_cases hne : (tsupport H).Nonempty
  · obtain ⟨x₀, _, hx₀_max⟩ := hHcs.isCompact.exists_isMaxOn hne (continuous_abs.comp hHc).continuousOn
    refine ⟨|H x₀|, abs_nonneg _, fun x => ?_⟩
    by_cases hx : x ∈ tsupport H
    · exact hx₀_max hx
    · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
      exact abs_nonneg _
  · refine ⟨0, le_rfl, fun x => ?_⟩
    have hx : x ∉ tsupport H := fun hm => hne ⟨x, hm⟩
    rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]

private lemma integrable_bounded_mul_integrableOn {G H : (Fin 2 → ℝ) → ℝ}
    (hG : IntegrableOn G Ω) (hHc : Continuous H) (hHcs : HasCompactSupport H) :
    IntegrableOn (fun x => G x * H x) Ω := by
  obtain ⟨B, _, hB⟩ := bddAbove_of_compact_support_norm hHc hHcs
  have hmul : IntegrableOn (fun x => H x * G x) Ω :=
    hG.bdd_mul (hHc.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
      (Filter.Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hB x)
  simpa only [mul_comm] using hmul

lemma pde_for_smooth_test_function (φ : (Fin 2 → ℝ) → ℝ)
    (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (hsφ : HasCompactSupport φ) (hsupp : tsupport φ ⊆ Ω) :
    (∫ x in Ω, u x * laplacian 2 φ x) =
      - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x := by
  by_cases hne : (tsupport φ).Nonempty
  · obtain ⟨x₀, hx₀, hR0_max⟩ := hsφ.isCompact.exists_isMaxOn hne continuous_r2.continuousOn
    have hR0_lt : r2 x₀ < 1 / 4 := by
      have h := hsupp hx₀
      simp only [Ω, Set.mem_ofPred_eq] at h
      norm_num at h
      exact h
    let R : ℝ := (r2 x₀ + 1 / 4) / 2
    have hR0 : 0 < R := by dsimp [R]; linarith [r2_nonneg x₀]
    have hR1 : R < 1 / 4 := by dsimp [R]; linarith
    have hφ_lt_R : ∀ x ∈ tsupport φ, r2 x < R := fun x hx => by
      have hle : r2 x ≤ r2 x₀ := hR0_max hx
      dsimp [R]; linarith [hle, hR0_lt]
    let ε : ℕ → ℝ := fun N => (1 : ℝ) / (N + 8)
    let ψ : ℕ → (Fin 2 → ℝ) → ℝ := fun N x => χ (ε N) x * φ x
    have hε_pos : ∀ N : ℕ, 0 < ε N := fun N => by simp [ε]; positivity
    have hε_le : ∀ N : ℕ, ε N ≤ 1 / 8 := fun N => by
      dsimp [ε]; rw [one_div_le_one_div (by positivity) (by norm_num)]; linarith
    have hψ_smooth : ∀ N : ℕ, ContDiff ℝ (⊤ : ℕ∞) (ψ N) := fun N =>
      (contDiff_χ (ε N)).mul hφ
    have hψ_cs : ∀ N : ℕ, HasCompactSupport (ψ N) := fun N => hsφ.mul_left
    have hψ_supp : ∀ N : ℕ, ∀ x ∈ tsupport (ψ N), ε N ^ 2 ≤ r2 x ∧ r2 x < R := by
      intro N x hx
      have hxφ : x ∈ tsupport φ := by
        refine closure_minimal (fun y (hy : χ (ε N) y * φ y ≠ 0) => ?_) isClosed_closure hx
        by_contra hny
        simp [image_eq_zero_of_notMem_tsupport hny] at hy
      refine ⟨?_, hφ_lt_R x hxφ⟩
      by_contra hlt
      rw [not_le] at hlt
      have hs : IsOpen {y : Fin 2 → ℝ | r2 y < ε N ^ 2} := isOpen_lt continuous_r2 continuous_const
      have hnot : x ∉ tsupport (ψ N) := by
        intro hm
        have hsub : tsupport (ψ N) ⊆ {y : Fin 2 → ℝ | r2 y < ε N ^ 2}ᶜ :=
          closure_minimal (fun y hy => by
            intro hmem
            simp [ψ, χ_eq_zero_of_le (hε_pos N) hmem.le] at hy)
            hs.isClosed_compl
        exact hsub hm hlt
      exact hnot hx
    have hpde_N : ∀ N : ℕ, (∫ x in Ω, u x * laplacian 2 (ψ N) x) =
        - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x :=
      fun N => pde_for_cutoff_test (hε_pos N) (hR0 := hR0) (hR1 := hR1)
        (hψ_smooth N) (hψ_cs N) (hψ_supp N)
    -- Expand LHS and RHS for ψ N
    have hχ_1 : ∀ N : ℕ, ContDiff ℝ 1 (χ (ε N)) := fun N =>
      (contDiff_χ (ε N)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hχ_2 : ∀ N : ℕ, ContDiff ℝ 2 (χ (ε N)) := fun N =>
      (contDiff_χ (ε N)).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_1 : ContDiff ℝ 1 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ_2 : ContDiff ℝ 2 φ := hφ.of_le (WithTop.coe_le_coe.mpr le_top)
    have hχ_diff : ∀ N : ℕ, Differentiable ℝ (χ (ε N)) := fun N =>
      (hχ_1 N).differentiable (by simp)
    have hφ_diff : Differentiable ℝ φ := hφ_1.differentiable (by simp)
    have hdχ_diff : ∀ N : ℕ, ∀ i : Fin 2, Differentiable ℝ (partialDeriv 2 i (χ (ε N))) := fun N i =>
      (contDiff_partialDeriv (m := 1) (hχ_2 N) i).differentiable (by simp)
    have hdφ_diff : ∀ i : Fin 2, Differentiable ℝ (partialDeriv 2 i φ) := fun i =>
      (contDiff_partialDeriv (m := 1) hφ_2 i).differentiable (by simp)
    have hpd_ψ : ∀ N : ℕ, ∀ i : Fin 2, ∀ x,
        partialDeriv 2 i (ψ N) x =
          partialDeriv 2 i (χ (ε N)) x * φ x + χ (ε N) x * partialDeriv 2 i φ x :=
      fun N i x => partialDeriv_mul (hχ_diff N) hφ_diff i x
    have hlap_ψ : ∀ N : ℕ, ∀ x,
        laplacian 2 (ψ N) x =
          laplacian 2 (χ (ε N)) x * φ x +
            2 * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x +
            2 * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x +
            χ (ε N) x * laplacian 2 φ x := by
      intro N x
      unfold laplacian
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      have hd0 : partialDeriv 2 0 (ψ N) =
          fun y => partialDeriv 2 0 (χ (ε N)) y * φ y + χ (ε N) y * partialDeriv 2 0 φ y :=
        funext (hpd_ψ N 0)
      have hd1 : partialDeriv 2 1 (ψ N) =
          fun y => partialDeriv 2 1 (χ (ε N)) y * φ y + χ (ε N) y * partialDeriv 2 1 φ y :=
        funext (hpd_ψ N 1)
      have ha0 := partialDeriv_add
        (F := fun y => partialDeriv 2 0 (χ (ε N)) y * φ y)
        (G := fun y => χ (ε N) y * partialDeriv 2 0 φ y)
        ((hdχ_diff N 0).mul hφ_diff) ((hχ_diff N).mul (hdφ_diff 0)) 0 x
      have ha1 := partialDeriv_add
        (F := fun y => partialDeriv 2 1 (χ (ε N)) y * φ y)
        (G := fun y => χ (ε N) y * partialDeriv 2 1 φ y)
        ((hdχ_diff N 1).mul hφ_diff) ((hχ_diff N).mul (hdφ_diff 1)) 1 x
      rw [hd0, hd1, ha0, ha1,
        partialDeriv_mul (hdχ_diff N 0) hφ_diff 0 x,
        partialDeriv_mul (hχ_diff N) (hdφ_diff 0) 0 x,
        partialDeriv_mul (hdχ_diff N 1) hφ_diff 1 x,
        partialDeriv_mul (hχ_diff N) (hdφ_diff 1) 1 x]
      simp [Fin.sum_univ_two]
      ring
    -- Integrability helpers
    have hcs_dφ : ∀ i : Fin 2, HasCompactSupport (partialDeriv 2 i φ) :=
      fun i => hasCompactSupport_partialDeriv hsφ i
    have hcs_lapφ : HasCompactSupport (laplacian 2 φ) := by
      refine HasCompactSupport.of_support_subset_isCompact hsφ ?_
      intro x hx
      by_contra hnx
      have h0 : partialDeriv 2 0 (partialDeriv 2 0 φ) x = 0 :=
        partialDeriv_zero_of_not_mem_tsupport 0 fun hm => hnx (tsupport_partialDeriv_subset φ 0 hm)
      have h1 : partialDeriv 2 1 (partialDeriv 2 1 φ) x = 0 :=
        partialDeriv_zero_of_not_mem_tsupport 1 fun hm => hnx (tsupport_partialDeriv_subset φ 1 hm)
      exact hx (by simp [laplacian, Fin.sum_univ_two, h0, h1])
    have hc_lapφ : Continuous (laplacian 2 φ) := continuous_laplacian_of_contDiff_top hφ
    have hc_dφ : ∀ i : Fin 2, Continuous (partialDeriv 2 i φ) :=
      fun i => continuous_partialDeriv_of_contDiff_top hφ i
    have hc_dχ : ∀ N i, Continuous (partialDeriv 2 i (χ (ε N))) :=
      fun N i => continuous_partialDeriv_of_contDiff_top (contDiff_χ (ε N)) i
    have hc_lapχ : ∀ N, Continuous (laplacian 2 (χ (ε N))) :=
      fun N => continuous_laplacian_of_contDiff_top (contDiff_χ (ε N))
    -- Dominated convergence for main terms
    have hlim_L_main : Tendsto
        (fun N : ℕ => ∫ x in Ω, u x * (χ (ε N) x * laplacian 2 φ x)) atTop
        (𝓝 (∫ x in Ω, u x * laplacian 2 φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖u x * laplacian 2 φ x‖)
        (fun N => (integrable_bounded_mul_integrableOn integrableOn_u_Ω
          ((contDiff_χ (ε N)).continuous.mul hc_lapφ) (hcs_lapφ.mul_left)).aestronglyMeasurable)
        (integrable_bounded_mul_integrableOn integrableOn_u_Ω hc_lapφ hcs_lapφ).norm
        ?_ ?_
      · intro N
        filter_upwards with x
        have hχabs : |χ (ε N) x| ≤ 1 := abs_le.mpr ⟨by linarith [χ_nonneg (ε N) x], χ_le_one (ε N) x⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |u x| * (|χ (ε N) x| * |laplacian 2 φ x|)
            ≤ |u x| * (1 * |laplacian 2 φ x|) := by gcongr
          _ = |u x| * |laplacian 2 φ x| := by rw [one_mul]
      · have hne0 : ∀ᵐ x ∂(volume.restrict Ω), x ≠ (0 : Fin 2 → ℝ) := by
          rw [ae_iff]
          have : {x : Fin 2 → ℝ | ¬x ≠ 0} = {(0 : Fin 2 → ℝ)} := by ext x; simp
          rw [this]
          exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le
        filter_upwards [hne0] with x hx0
        have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm ((r2_eq_zero_iff x).not.mpr hx0))
        have htend_ε : Tendsto (fun N : ℕ => 2 * ε N ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto ε atTop (𝓝 0) := by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 8) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 8)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hadd
            simpa only [ε, one_div] using hinv
          simpa using (tendsto_const_nhds.mul (h1.pow 2))
        have hev : ∀ᶠ N in atTop, 2 * ε N ^ 2 ≤ r2 x :=
          (htend_ε.eventually (gt_mem_nhds hr0)).mono fun N h => h.le
        refine tendsto_const_nhds.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [χ_eq_one_of_le (hε_pos N) hN, one_mul]
    have hlim_R_main : Tendsto
        (fun N : ℕ => ∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) atTop
        (𝓝 (∫ x in Ω, f₀ x * partialDeriv 2 0 φ x)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f₀ x * partialDeriv 2 0 φ x‖)
        (fun N => (integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
          ((contDiff_χ (ε N)).continuous.mul (hc_dφ 0)) ((hcs_dφ 0).mul_left)).aestronglyMeasurable)
        (integrable_bounded_mul_integrableOn integrableOn_f₀_Ω (hc_dφ 0) (hcs_dφ 0)).norm
        ?_ ?_
      · intro N
        filter_upwards with x
        have hχabs : |χ (ε N) x| ≤ 1 := abs_le.mpr ⟨by linarith [χ_nonneg (ε N) x], χ_le_one (ε N) x⟩
        rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
        calc |f₀ x| * (|χ (ε N) x| * |partialDeriv 2 0 φ x|)
            ≤ |f₀ x| * (1 * |partialDeriv 2 0 φ x|) := by gcongr
          _ = |f₀ x| * |partialDeriv 2 0 φ x| := by rw [one_mul]
      · have hne0 : ∀ᵐ x ∂(volume.restrict Ω), x ≠ (0 : Fin 2 → ℝ) := by
          rw [ae_iff]
          have : {x : Fin 2 → ℝ | ¬x ≠ 0} = {(0 : Fin 2 → ℝ)} := by ext x; simp
          rw [this]
          exact le_antisymm (le_trans (Measure.restrict_apply_le _ _) (by simp)) bot_le
        filter_upwards [hne0] with x hx0
        have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm ((r2_eq_zero_iff x).not.mpr hx0))
        have htend_ε : Tendsto (fun N : ℕ => 2 * ε N ^ 2) atTop (𝓝 0) := by
          have h1 : Tendsto ε atTop (𝓝 0) := by
            have hadd : Tendsto (fun N : ℕ => (N : ℝ) + 8) atTop atTop :=
              tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
            have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 8)⁻¹) atTop (𝓝 0) :=
              tendsto_inv_atTop_zero.comp hadd
            simpa only [ε, one_div] using hinv
          simpa using (tendsto_const_nhds.mul (h1.pow 2))
        have hev : ∀ᶠ N in atTop, 2 * ε N ^ 2 ≤ r2 x :=
          (htend_ε.eventually (gt_mem_nhds hr0)).mono fun N h => h.le
        refine tendsto_const_nhds.congr' (hev.mono fun N hN => ?_)
        dsimp only
        rw [χ_eq_one_of_le (hε_pos N) hN, one_mul]
    -- Bounds for error terms on ann (ε N)
    obtain ⟨K_φ, hK_nonneg, hK_lip⟩ := exists_lipschitz_bound_of_compact_support hφ hsφ
    obtain ⟨B₀, hB₀_nonneg, hB₀⟩ := bddAbove_of_compact_support_norm (hc_dφ 0) (hcs_dφ 0)
    obtain ⟨B₁, hB₁_nonneg, hB₁⟩ := bddAbove_of_compact_support_norm (hc_dφ 1) (hcs_dφ 1)
    have htend_inv_log : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log (N + 8)) atTop (𝓝 0) := by
      have hlog : Tendsto (fun N : ℕ => Real.log ((N : ℝ) + 8)) atTop atTop :=
        Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hinv : Tendsto (fun N : ℕ => (Real.log ((N : ℝ) + 8))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp hlog
      simpa only [one_div] using hinv
    have hlim_u_dχ : ∀ i : Fin 2, ∀ B ≥ 0, ∀ G : (Fin 2 → ℝ) → ℝ,
        Continuous G → HasCompactSupport G → (∀ x, |G x| ≤ B) →
        Tendsto (fun N : ℕ => ∫ x in Ω, u x * partialDeriv 2 i (χ (ε N)) x * G x) atTop (𝓝 0) := by
      intro i B hB G hGc hGcs hGB
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log.const_mul (256 * M₁ * B)))
      intro N
      rw [Real.norm_eq_abs]
      have hint : IntegrableOn (fun x => u x * partialDeriv 2 i (χ (ε N)) x * G x) Ω := by
        have hfn : (fun x => u x * partialDeriv 2 i (χ (ε N)) x * G x) =
            fun x => u x * (partialDeriv 2 i (χ (ε N)) x * G x) := by ext x; ring
        rw [hfn]
        exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
          ((hc_dχ N i).mul hGc) hGcs.mul_left
      have hm1 := M₁_nonneg
      have hle := norm_integral_Ω_ann_le (hε_pos N).le
        (show 0 ≤ (16 * M₁ * B) / (ε N ^ 2 * Real.log (N + 8)) by
          have : 0 < Real.log ((N : ℝ) + 8) := Real.log_pos (by
            have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
            linarith)
          positivity)
        hint
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [partialDeriv_χ_zero_of_not_annulus (hε_pos N) i hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hlog_pos : 0 < Real.log ((N : ℝ) + 8) := Real.log_pos (by
            have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
            linarith)
          have hL : (1 / 2 : ℝ) * Real.log (N + 8) ≤ L x := L_ge_half_log_of_mem_ann hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hx0_le : |x 0| ≤ 2 * ε N := by
            have := norm_le_two_mul_of_mem_ann (hε_pos N).le hxA
            exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0) this
          have hu_le : |u x| ≤ 4 / (ε N * Real.log (N + 8)) := by
            rw [u, if_neg hr0.ne', abs_div, abs_of_pos (mul_pos hr0 hLpos)]
            calc |x 0| / (r2 x * L x)
                ≤ (2 * ε N) / (ε N ^ 2 * ((1 / 2 : ℝ) * Real.log (N + 8))) := by
                  gcongr
                  exact hxA.1
              _ = 4 / (ε N * Real.log (N + 8)) := by
                  have hε0 := (hε_pos N).ne'
                  field_simp; ring
          have hdχ_le := partialDeriv_χ_bound (hε_pos N) i x
          have hG_le := hGB x
          rw [abs_mul, abs_mul]
          calc |u x| * |partialDeriv 2 i (χ (ε N)) x| * |G x|
              ≤ (4 / (ε N * Real.log (N + 8))) * (4 * M₁ / ε N) * B := by gcongr
            _ = (16 * M₁ * B) / (ε N ^ 2 * Real.log (N + 8)) := by ring)
      calc |∫ x in Ω, u x * partialDeriv 2 i (χ (ε N)) x * G x|
          ≤ 16 * ε N ^ 2 * ((16 * M₁ * B) / (ε N ^ 2 * Real.log (N + 8))) := hle
        _ = 256 * M₁ * B * (Real.log (N + 8))⁻¹ := by
            have hε0 := (hε_pos N).ne'
            field_simp; ring
    have hcs_dχ : ∀ N i, HasCompactSupport (partialDeriv 2 i (χ (ε N))) := by
      intro N i
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℝ) (2 * ε N)) ?_
      intro x hx
      by_contra hnb
      have hnot : x ∉ ann (ε N) := fun hA => hnb (by
        simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_two_mul_of_mem_ann (hε_pos N).le hA)
      have hnot' : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
        simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hnot; exact hnot
      exact hx (partialDeriv_χ_zero_of_not_annulus (hε_pos N) i hnot')
    have hcs_lapχ : ∀ N, HasCompactSupport (laplacian 2 (χ (ε N))) := by
      intro N
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin 2 → ℝ) (2 * ε N)) ?_
      intro x hx
      by_contra hnb
      have hnot : x ∉ ann (ε N) := fun hA => hnb (by
        simpa [Metric.mem_closedBall, dist_zero_right] using norm_le_two_mul_of_mem_ann (hε_pos N).le hA)
      have hnot' : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
        simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hnot; exact hnot
      exact hx (laplacian_χ_zero_of_not_annulus (hε_pos N) hnot')
    have hlim_u_lapχ : Tendsto
        (fun N : ℕ => ∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) atTop (𝓝 0) := by
      have hsplit : ∀ N : ℕ, (∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) =
          ∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0) := by
        intro N
        have hint1 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) Ω := by
          have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) =
              fun x => u x * (laplacian 2 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((hc_lapχ N).mul (hφ.continuous.sub continuous_const)) (hcs_lapχ N).mul_right
        have hint0 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * φ 0) Ω := by
          have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * φ 0) =
              fun x => u x * (laplacian 2 (χ (ε N)) x * φ 0) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((hc_lapχ N).mul continuous_const) (hcs_lapχ N).mul_right
        have hodd : (∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * φ 0) = 0 :=
          integral_Ω_eq_zero_of_odd fun x => by
            rw [u_neg, laplacian_χ_neg]; ring
        have hsum : (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x)) =
            fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0) +
              u x * laplacian 2 (χ (ε N)) x * φ 0 := by ext x; ring
        rw [hsum, integral_add hint1 hint0, hodd, add_zero]
      simp_rw [hsplit]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log.const_mul (128 * (16 * M₂ + 4 * M₁) * K_φ)))
      intro N
      rw [Real.norm_eq_abs]
      have hint1 : IntegrableOn (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) Ω := by
        have hfn : (fun x => u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)) =
            fun x => u x * (laplacian 2 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
        rw [hfn]
        exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
          ((hc_lapχ N).mul (hφ.continuous.sub continuous_const)) (hcs_lapχ N).mul_right
      have hlog_pos : 0 < Real.log ((N : ℝ) + 8) := Real.log_pos (by
        have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
        linarith)
      have hm1 := M₁_nonneg; have hm2 := M₂_nonneg
      have hle := norm_integral_Ω_ann_le (hε_pos N).le
        (show 0 ≤ (8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * Real.log (N + 8)) by positivity)
        hint1
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [laplacian_χ_zero_of_not_annulus (hε_pos N) hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hL : (1 / 2 : ℝ) * Real.log (N + 8) ≤ L x := L_ge_half_log_of_mem_ann hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hx0_le : |x 0| ≤ 2 * ε N := by
            have := norm_le_two_mul_of_mem_ann (hε_pos N).le hxA
            exact le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0) this
          have hu_le : |u x| ≤ 4 / (ε N * Real.log (N + 8)) := by
            rw [u, if_neg hr0.ne', abs_div, abs_of_pos (mul_pos hr0 hLpos)]
            calc |x 0| / (r2 x * L x)
                ≤ (2 * ε N) / (ε N ^ 2 * ((1 / 2 : ℝ) * Real.log (N + 8))) := by
                  gcongr; exact hxA.1
              _ = 4 / (ε N * Real.log (N + 8)) := by
                  have hε0 := (hε_pos N).ne'; field_simp; ring
          have hlap_le := laplacian_χ_bound (hε_pos N) x
          have hφ_le : |φ x - φ 0| ≤ K_φ * (2 * ε N) :=
            le_trans (hK_lip x) (mul_le_mul_of_nonneg_left
              (norm_le_two_mul_of_mem_ann (hε_pos N).le hxA) hK_nonneg)
          rw [abs_mul, abs_mul]
          calc |u x| * |laplacian 2 (χ (ε N)) x| * |φ x - φ 0|
              ≤ (4 / (ε N * Real.log (N + 8))) * ((16 * M₂ + 4 * M₁) / ε N ^ 2) * (K_φ * (2 * ε N)) := by
                gcongr
            _ = (8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * Real.log (N + 8)) := by
                have hε0 := (hε_pos N).ne'; field_simp; ring)
      calc |∫ x in Ω, u x * laplacian 2 (χ (ε N)) x * (φ x - φ 0)|
          ≤ 16 * ε N ^ 2 * ((8 * (16 * M₂ + 4 * M₁) * K_φ) / (ε N ^ 2 * Real.log (N + 8))) := hle
        _ = 128 * (16 * M₂ + 4 * M₁) * K_φ * (Real.log (N + 8))⁻¹ := by
            have hε0 := (hε_pos N).ne'; field_simp; ring
    have hlim_f₀_dχ : Tendsto
        (fun N : ℕ => ∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) atTop (𝓝 0) := by
      have hsplit : ∀ N : ℕ, (∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) =
          ∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0) := by
        intro N
        have hint1 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) Ω := by
          have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) =
              fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
            ((hc_dχ N 0).mul (hφ.continuous.sub continuous_const)) (hcs_dχ N 0).mul_right
        have hint0 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) Ω := by
          have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) =
              fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ 0) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
            ((hc_dχ N 0).mul continuous_const) (hcs_dχ N 0).mul_right
        have hodd : (∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0) = 0 :=
          integral_Ω_eq_zero_of_odd fun x => by
            rw [f₀_neg, partialDeriv_χ_neg]; ring
        have hsum : (fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) =
            fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0) +
              f₀ x * partialDeriv 2 0 (χ (ε N)) x * φ 0 := by ext x; ring
        rw [hsum, integral_add hint1 hint0, hodd, add_zero]
      simp_rw [hsplit]
      have htend_inv_log2 : Tendsto (fun N : ℕ => (1 : ℝ) / Real.log (N + 8) ^ 2) atTop (𝓝 0) := by
        simpa [pow_two] using htend_inv_log.mul htend_inv_log
      refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ => norm_nonneg _) ?_
        (by simpa [one_div] using htend_inv_log2.const_mul (512 * M₁ * K_φ)))
      intro N
      rw [Real.norm_eq_abs]
      have hint1 : IntegrableOn (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) Ω := by
        have hfn : (fun x => f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) =
            fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)) := by ext x; ring
        rw [hfn]
        exact integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
          ((hc_dχ N 0).mul (hφ.continuous.sub continuous_const)) (hcs_dχ N 0).mul_right
      have hlog_pos : 0 < Real.log ((N : ℝ) + 8) := Real.log_pos (by
        have : (8 : ℝ) ≤ N + 8 := by exact_mod_cast Nat.le_add_left 8 N
        linarith)
      have hm1 := M₁_nonneg
      have hle := norm_integral_Ω_ann_le (hε_pos N).le
        (show 0 ≤ (32 * M₁ * K_φ) / (ε N ^ 2 * Real.log (N + 8) ^ 2) by positivity)
        hint1
        (fun x _ hxA => by
          have hnot : r2 x < ε N ^ 2 ∨ 2 * ε N ^ 2 < r2 x := by
            simp only [ann, Set.mem_ofPred_eq, not_and_or, not_le] at hxA; exact hxA
          rw [partialDeriv_χ_zero_of_not_annulus (hε_pos N) 0 hnot, mul_zero, zero_mul])
        (fun x _ hxA => by
          have hL : (1 / 2 : ℝ) * Real.log (N + 8) ≤ L x := L_ge_half_log_of_mem_ann hxA
          have hLpos : 0 < L x := lt_of_lt_of_le (by positivity) hL
          have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos (hε_pos N)) hxA.1
          have hf_le : |f₀ x| ≤ 4 / (ε N ^ 2 * Real.log (N + 8) ^ 2) := by
            rw [f₀, if_neg hr0.ne', abs_div, abs_one, abs_of_pos (mul_pos hr0 (sq_pos_of_pos hLpos))]
            calc 1 / (r2 x * L x ^ 2)
                ≤ 1 / (ε N ^ 2 * ((1 / 2 : ℝ) * Real.log (N + 8)) ^ 2) := by
                  gcongr; exact hxA.1
              _ = 4 / (ε N ^ 2 * Real.log (N + 8) ^ 2) := by
                  have hε0 := (hε_pos N).ne'; field_simp; ring
          have hdχ_le := partialDeriv_χ_bound (hε_pos N) 0 x
          have hφ_le : |φ x - φ 0| ≤ K_φ * (2 * ε N) :=
            le_trans (hK_lip x) (mul_le_mul_of_nonneg_left
              (norm_le_two_mul_of_mem_ann (hε_pos N).le hxA) hK_nonneg)
          rw [abs_mul, abs_mul]
          calc |f₀ x| * |partialDeriv 2 0 (χ (ε N)) x| * |φ x - φ 0|
              ≤ (4 / (ε N ^ 2 * Real.log (N + 8) ^ 2)) * (4 * M₁ / ε N) * (K_φ * (2 * ε N)) := by
                gcongr
            _ = (32 * M₁ * K_φ) / (ε N ^ 2 * Real.log (N + 8) ^ 2) := by
                have hε0 := (hε_pos N).ne'; field_simp; ring)
      calc |∫ x in Ω, f₀ x * partialDeriv 2 0 (χ (ε N)) x * (φ x - φ 0)|
          ≤ 16 * ε N ^ 2 * ((32 * M₁ * K_φ) / (ε N ^ 2 * Real.log (N + 8) ^ 2)) := hle
        _ = 512 * M₁ * K_φ * (Real.log (N + 8) ^ 2)⁻¹ := by
            have hε0 := (hε_pos N).ne'; field_simp; ring
    have hL_full : Tendsto (fun N : ℕ => ∫ x in Ω, u x * laplacian 2 (ψ N) x) atTop
        (𝓝 (∫ x in Ω, u x * laplacian 2 φ x)) := by
      have hrew : ∀ N : ℕ, (∫ x in Ω, u x * laplacian 2 (ψ N) x) =
          (∫ x in Ω, u x * (laplacian 2 (χ (ε N)) x * φ x)) +
            2 * (∫ x in Ω, u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x) +
            2 * (∫ x in Ω, u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x) +
            (∫ x in Ω, u x * (χ (ε N) x * laplacian 2 φ x)) := by
        intro N
        have hi0 : IntegrableOn (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x)) Ω :=
          integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((hc_lapχ N).mul hφ.continuous) hsφ.mul_left
        have hi1 : IntegrableOn (fun x => 2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) Ω := by
          have hfn : (fun x => 2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) =
              fun x => u x * (2 * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((continuous_const.mul (hc_dχ N 0)).mul (hc_dφ 0)) (hcs_dφ 0).mul_left
        have hi2 : IntegrableOn (fun x => 2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) Ω := by
          have hfn : (fun x => 2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) =
              fun x => u x * (2 * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x) := by ext x; ring
          rw [hfn]
          exact integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((continuous_const.mul (hc_dχ N 1)).mul (hc_dφ 1)) (hcs_dφ 1).mul_left
        have hi3 : IntegrableOn (fun x => u x * (χ (ε N) x * laplacian 2 φ x)) Ω :=
          integrable_bounded_mul_integrableOn integrableOn_u_Ω
            ((contDiff_χ (ε N)).continuous.mul hc_lapφ) hcs_lapφ.mul_left
        have hi01 : IntegrableOn (fun x => u x * (laplacian 2 (χ (ε N)) x * φ x) +
            2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) Ω := hi0.add hi1
        have hi012 : IntegrableOn (fun x => (u x * (laplacian 2 (χ (ε N)) x * φ x) +
            2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) +
            2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) Ω := hi01.add hi2
        have hfun : (fun x => u x * laplacian 2 (ψ N) x) =
            fun x => ((u x * (laplacian 2 (χ (ε N)) x * φ x) +
              2 * (u x * partialDeriv 2 0 (χ (ε N)) x * partialDeriv 2 0 φ x)) +
              2 * (u x * partialDeriv 2 1 (χ (ε N)) x * partialDeriv 2 1 φ x)) +
              u x * (χ (ε N) x * laplacian 2 φ x) := by
          ext x; rw [hlap_ψ]; ring
        rw [hfun, integral_add hi012 hi3, integral_add hi01 hi2,
          integral_add hi0 hi1, integral_const_mul, integral_const_mul]
      simp_rw [hrew]
      have h0 := hlim_u_lapχ
      have h1 := (hlim_u_dχ 0 B₀ hB₀_nonneg (partialDeriv 2 0 φ) (hc_dφ 0) (hcs_dφ 0) hB₀).const_mul 2
      have h2 := (hlim_u_dχ 1 B₁ hB₁_nonneg (partialDeriv 2 1 φ) (hc_dφ 1) (hcs_dφ 1) hB₁).const_mul 2
      simpa using ((h0.add h1).add h2).add hlim_L_main
    have hR_full : Tendsto (fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x)
        atTop (𝓝 (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x)) := by
      have hrew : ∀ N : ℕ, (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x) =
          -((∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) +
            (∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x))) := by
        intro N
        rw [Fin.sum_univ_two]
        have hf1 : (∫ x in Ω, f 1 x * partialDeriv 2 1 (ψ N) x) = 0 := by simp [f]
        have hf0 : (∫ x in Ω, f 0 x * partialDeriv 2 0 (ψ N) x) =
            ∫ x in Ω, (f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x) +
              f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) := by
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only; rw [hpd_ψ]; simp [f]; ring
        have hi_a : IntegrableOn (fun x => f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) Ω :=
          integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
            ((hc_dχ N 0).mul hφ.continuous) hsφ.mul_left
        have hi_b : IntegrableOn (fun x => f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x)) Ω :=
          integrable_bounded_mul_integrableOn integrableOn_f₀_Ω
            ((contDiff_χ (ε N)).continuous.mul (hc_dφ 0)) (hcs_dφ 0).mul_left
        rw [hf1, add_zero, hf0, integral_add hi_a hi_b]
      have htarget : (- ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i φ x) =
          -(0 + (∫ x in Ω, f₀ x * partialDeriv 2 0 φ x)) := by
        rw [Fin.sum_univ_two]
        have hf1 : (∫ x in Ω, f 1 x * partialDeriv 2 1 φ x) = 0 := by simp [f]
        have hf0 : (∫ x in Ω, f 0 x * partialDeriv 2 0 φ x) =
            ∫ x in Ω, f₀ x * partialDeriv 2 0 φ x := by simp [f]
        rw [hf1, add_zero, hf0, zero_add]
      have hconv : (fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x) =
          fun N => -((∫ x in Ω, f₀ x * (partialDeriv 2 0 (χ (ε N)) x * φ x)) +
            (∫ x in Ω, f₀ x * (χ (ε N) x * partialDeriv 2 0 φ x))) := funext hrew
      rw [hconv, htarget]
      exact (hlim_f₀_dχ.add hlim_R_main).neg
    have hL_eq : (fun N : ℕ => ∫ x in Ω, u x * laplacian 2 (ψ N) x) =
        fun N : ℕ => - ∑ i : Fin 2, ∫ x in Ω, f i x * partialDeriv 2 i (ψ N) x := funext hpde_N
    rw [hL_eq] at hL_full
    exact tendsto_nhds_unique hL_full hR_full
  · -- Empty tsupport means φ = 0 everywhere
    have h0 : φ = 0 := by
      ext x
      by_contra h
      exact hne ⟨x, subset_tsupport φ h⟩
    subst h0
    have hd0 : ∀ i : Fin 2, partialDeriv 2 i (0 : (Fin 2 → ℝ) → ℝ) = 0 := fun i => by
      ext x; simp [partialDeriv]
    have hl0 : laplacian 2 (0 : (Fin 2 → ℝ) → ℝ) = 0 := by
      ext x; simp [laplacian, hd0]
    simp [hl0, hd0]

/-! ## Part 6: Disproof via harmonic divergence on dyadic boxes -/

noncomputable def b_out : ContDiffBump (0 : ℝ) :=
  ⟨(1 / 4 : ℝ) ^ 2, (3 / 8 : ℝ) ^ 2, by positivity, by norm_num⟩

noncomputable def η_out (x : Fin 2 → ℝ) : ℝ := b_out (r2 x)

lemma η_out_nonneg (x : Fin 2 → ℝ) : 0 ≤ η_out x := b_out.nonneg
lemma η_out_le_one (x : Fin 2 → ℝ) : η_out x ≤ 1 := b_out.le_one

lemma η_out_eq_one {x : Fin 2 → ℝ} (hx : r2 x ≤ (1 / 4 : ℝ) ^ 2) : η_out x = 1 := by
  unfold η_out
  apply b_out.one_of_mem_closedBall
  simpa [b_out, Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (r2_nonneg x)] using hx

lemma η_out_eq_zero {x : Fin 2 → ℝ} (hx : (3 / 8 : ℝ) ^ 2 ≤ r2 x) : η_out x = 0 := by
  unfold η_out
  apply b_out.zero_of_le_dist
  simpa [b_out, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (r2_nonneg x)] using hx

private lemma contDiff_η_out : ContDiff ℝ (⊤ : ℕ∞) η_out :=
  (b_out.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_r2.of_le le_top)

noncomputable def φ_test (N : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * η_out x * ((x 1 ^ 2 - x 0 ^ 2) / r2 x)

private lemma contDiff_φ_test (N : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (φ_test N) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  let ε : ℝ := (1 : ℝ) / (N + 8)
  have hε : 0 < ε := by positivity
  by_cases h1 : r2 x < ε ^ 2
  · have hs : IsOpen {y : Fin 2 → ℝ | r2 y < ε ^ 2} := isOpen_lt continuous_r2 continuous_const
    have hev : φ_test N =ᶠ[𝓝 x] 0 :=
      Filter.Eventually.mono (hs.mem_nhds h1) fun y hy => by
        by_cases hy0 : r2 y = 0
        · simp [φ_test, hy0]
        · rw [Pi.zero_apply, φ_test, if_neg hy0]
          change χ ε y * η_out y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) = 0
          rw [χ_eq_zero_of_le hε hy.le, zero_mul, zero_mul]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hr0 : 0 < r2 x := lt_of_lt_of_le (sq_pos_of_pos hε) (not_lt.mp h1)
    have hs : IsOpen {y : Fin 2 → ℝ | 0 < r2 y} := isOpen_lt continuous_const continuous_r2
    have hev : φ_test N =ᶠ[𝓝 x]
        fun y => χ ε y * η_out y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) :=
      Filter.Eventually.mono (hs.mem_nhds hr0) fun y hy => if_neg hy.ne'
    refine ContDiffAt.congr_of_eventuallyEq ?_ hev
    have hnum : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Fin 2 → ℝ => y 1 ^ 2 - y 0 ^ 2) x :=
      ((contDiff_apply ℝ ℝ 1).contDiffAt.of_le le_top |>.pow 2).sub
        ((contDiff_apply ℝ ℝ 0).contDiffAt.of_le le_top |>.pow 2)
    have hden : ContDiffAt ℝ (⊤ : ℕ∞) r2 x :=
      (contDiff_r2.of_le le_top).contDiffAt
    exact (((contDiff_χ ε).contDiffAt.mul contDiff_η_out.contDiffAt).mul (hnum.div hden hr0.ne'))

def K_out : Set (Fin 2 → ℝ) := {x | r2 x ≤ (3 / 8 : ℝ) ^ 2}

private lemma isCompact_K_out : IsCompact K_out := by
  have hclosed : IsClosed K_out := isClosed_le continuous_r2 continuous_const
  have hsub : K_out ⊆ Metric.closedBall (0 : Fin 2 → ℝ) (3 / 8) := by
    intro x hx
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by norm_num)]
    intro i
    have hsq : x i ^ 2 ≤ r2 x := by
      fin_cases i
      · exact le_add_of_nonneg_right (sq_nonneg _)
      · exact le_add_of_nonneg_left (sq_nonneg _)
    have hle : x i ^ 2 ≤ (3 / 8 : ℝ) ^ 2 := le_trans hsq hx
    rw [Real.norm_eq_abs, ← sq_abs (x i)] at *
    nlinarith [abs_nonneg (x i)]
  exact (isCompact_closedBall (0 : Fin 2 → ℝ) (3 / 8)).of_isClosed_subset hclosed hsub

private lemma K_out_subset_Ω : K_out ⊆ Ω := fun x hx => by
  simp only [K_out, Ω, Set.mem_ofPred_eq] at hx ⊢
  linarith

private lemma φ_test_support (N : ℕ) :
    HasCompactSupport (φ_test N) ∧ tsupport (φ_test N) ⊆ K_out ∧
      ∀ x ∈ tsupport (φ_test N), ((1 : ℝ) / (N + 8)) ^ 2 ≤ r2 x ∧ r2 x < (13 / 64 : ℝ) := by
  let ε : ℝ := (1 : ℝ) / (N + 8)
  have hε : 0 < ε := by positivity
  have hts_K : tsupport (φ_test N) ⊆ K_out := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_r2 continuous_const)
    by_contra hnot
    have hgt : (3 / 8 : ℝ) ^ 2 ≤ r2 y := (not_le.mp hnot).le
    by_cases hy0 : r2 y = 0
    · exact hy (by simp [φ_test, hy0])
    · exact hy (by simp [φ_test, hy0, η_out_eq_zero hgt])
  have hcs : HasCompactSupport (φ_test N) :=
    HasCompactSupport.of_support_subset_isCompact isCompact_K_out fun x hx =>
      hts_K (subset_tsupport _ hx)
  refine ⟨hcs, hts_K, fun x hx => ⟨?_, ?_⟩⟩
  · by_contra hlt
    rw [not_le] at hlt
    have hs : IsOpen {y : Fin 2 → ℝ | r2 y < ε ^ 2} := isOpen_lt continuous_r2 continuous_const
    have hsub : tsupport (φ_test N) ⊆ {y : Fin 2 → ℝ | r2 y < ε ^ 2}ᶜ :=
      closure_minimal (fun y hy hmem => by
        by_cases hy0 : r2 y = 0
        · simp [φ_test, hy0] at hy
        · apply hy
          rw [φ_test, if_neg hy0]
          change χ ε y * η_out y * ((y 1 ^ 2 - y 0 ^ 2) / r2 y) = 0
          rw [χ_eq_zero_of_le hε hmem.le, zero_mul, zero_mul])
        hs.isClosed_compl
    exact hsub hx hlt
  · have hle : r2 x ≤ (3 / 8 : ℝ) ^ 2 := hts_K hx
    linarith

private lemma φ_test_abs_le_one (N : ℕ) (x : Fin 2 → ℝ) : |φ_test N x| ≤ 1 := by
  by_cases hx0 : r2 x = 0
  · simp [φ_test, hx0]
  · have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm hx0)
    have hχ : |χ ((1 : ℝ) / (N + 8)) x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [χ_nonneg ((1 : ℝ) / (N + 8)) x], χ_le_one _ _⟩
    have hη : |η_out x| ≤ 1 :=
      abs_le.mpr ⟨by linarith [η_out_nonneg x], η_out_le_one x⟩
    have hang : |(x 1 ^ 2 - x 0 ^ 2) / r2 x| ≤ 1 := by
      rw [abs_div, abs_of_pos hr0, div_le_one hr0]
      calc |x 1 ^ 2 - x 0 ^ 2|
          ≤ |x 1 ^ 2| + |x 0 ^ 2| := abs_sub _ _
        _ = x 1 ^ 2 + x 0 ^ 2 := by rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]
        _ = r2 x := by unfold r2; ring
    rw [φ_test, if_neg hx0, abs_mul, abs_mul]
    calc |χ (1 / (↑N + 8)) x| * |η_out x| * |(x 1 ^ 2 - x 0 ^ 2) / r2 x|
        ≤ 1 * 1 * 1 := by gcongr
      _ = 1 := by norm_num

private noncomputable def term1 (N : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * η_out x * ((x 1 ^ 2 - x 0 ^ 2) ^ 2 / (r2 x ^ 3 * L x))

private noncomputable def term2 (N : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  if r2 x = 0 then 0 else χ ((1 : ℝ) / (N + 8)) x * η_out x * ((x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2)) / (r2 x ^ 3 * L x ^ 2))

private lemma measurable_term2 (N : ℕ) : Measurable (term2 N) := by
  unfold term2
  refine Measurable.ite (measurableSet_eq_fun measurable_r2 measurable_const) measurable_const ?_
  have hc1 : Measurable (χ ((1 : ℝ) / (N + 8))) := (contDiff_χ _).continuous.measurable
  have hc2 : Measurable η_out := contDiff_η_out.continuous.measurable
  have hnum : Measurable (fun x : Fin 2 → ℝ => x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2)) :=
    ((continuous_apply 0).pow 2 |>.mul (((continuous_apply 1).pow 2).sub ((continuous_apply 0).pow 2))).measurable
  exact (hc1.mul hc2).mul (hnum.div ((measurable_r2.pow_const 3).mul (measurable_L.pow_const 2)))

private def dyBox (k : ℕ) : Set (Fin 2 → ℝ) :=
  {x | (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k ≤ x 0 ∧ x 0 ≤ (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k ∧
       0 ≤ x 1 ∧ x 1 ≤ (1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k}

private lemma measurableSet_dyBox (k : ℕ) : MeasurableSet (dyBox k) := by
  have hc0 : Continuous (fun x : Fin 2 → ℝ => x 0) := continuous_apply 0
  have hc1 : Continuous (fun x : Fin 2 → ℝ => x 1) := continuous_apply 1
  unfold dyBox
  exact (measurableSet_le measurable_const hc0.measurable).inter
    ((measurableSet_le hc0.measurable measurable_const).inter
    ((measurableSet_le measurable_const hc1.measurable).inter
    (measurableSet_le hc1.measurable measurable_const)))

private lemma volume_dyBox (k : ℕ) :
    volume (dyBox k) = ENNReal.ofReal ((1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) := by
  let S : Fin 2 → Set ℝ := fun i =>
    if i = 0 then Set.Icc ((1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)
    else Set.Icc (0 : ℝ) ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k)
  have heq : dyBox k = Set.pi Set.univ S := by
    ext x
    simp [dyBox, S, Fin.forall_fin_two, Set.mem_Icc, and_assoc]
  rw [heq]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) (Set.pi Set.univ S) = _
  rw [Measure.pi_pi, Fin.prod_univ_two]
  simp only [S, ↓reduceIte, one_ne_zero, Real.volume_Icc, sub_zero]
  have hdiff : 0 ≤ (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k - (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by
    have : (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k := by positivity
    linarith
  rw [← ENNReal.ofReal_mul hdiff]
  congr 1
  rw [show (4⁻¹ : ℝ) ^ k = ((2⁻¹ : ℝ) ^ k) ^ 2 by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num]
  ring

private lemma dyBox_pairwiseDisjoint : (Set.Ici (3 : ℕ)).PairwiseDisjoint dyBox := by
  intro j hj k hk hjk
  rw [Function.onFun, Set.disjoint_left]
  intro x hxj hxk
  wlog hlt : j < k generalizing j k
  · have hkj : k < j := lt_of_le_of_ne (not_lt.mp hlt) hjk.symm
    exact this hk hj hjk.symm hxk hxj hkj
  have hpow : (2⁻¹ : ℝ) ^ k ≤ (2⁻¹ : ℝ) ^ (j + 1) :=
    pow_le_pow_of_le_one (by positivity) (by norm_num) hlt
  have hpos : (0 : ℝ) < (2⁻¹ : ℝ) ^ j := by positivity
  rw [pow_succ'] at hpow
  linarith [hxj.1, hxk.2.1, hpow, hpos]

theorem main_disproof :
    ¬ (∀ (n : ℕ) (_hn : 2 ≤ n) (Ω : Set (Fin n → ℝ)), IsOpen Ω →
      ∀ (u : (Fin n → ℝ) → ℝ) (f : Fin n → (Fin n → ℝ) → ℝ),
        LocallyIntegrableOn u Ω →
        (∀ i : Fin n, LocallyIntegrableOn (f i) Ω) →
        (∀ φ : (Fin n → ℝ) → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          (∫ x in Ω, u x * laplacian n φ x) =
            - ∑ i : Fin n, ∫ x in Ω, f i x * partialDeriv n i φ x) →
        ∃ g : Fin n → (Fin n → ℝ) → ℝ,
          (∀ i : Fin n, LocallyIntegrableOn (g i) Ω) ∧
          ∀ (i : Fin n) (φ : (Fin n → ℝ) → ℝ),
            ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
            (∫ x in Ω, u x * partialDeriv n i φ x) = - ∫ x in Ω, g i x * φ x) := by
  intro hmain
  have hf_loc : ∀ i : Fin 2, LocallyIntegrableOn (f i) Ω := by
    intro i
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · have h0 : f 0 = f₀ := funext fun x => by simp [f]
      rw [h0]
      exact integrableOn_f₀_Ω.locallyIntegrableOn
    · have h1 : f 1 = 0 := funext fun x => by simp [f]
      rw [h1]
      exact (integrableOn_zero : IntegrableOn (fun _ : Fin 2 → ℝ => (0 : ℝ)) Ω).locallyIntegrableOn
  obtain ⟨g, hg_loc, hg_ibp⟩ := hmain 2 (by norm_num) Ω isOpen_Ω u f
    integrableOn_u_Ω.locallyIntegrableOn hf_loc pde_for_smooth_test_function
  have hg0_K : IntegrableOn (g 0) K_out :=
    ((hg_loc 0).mono_set K_out_subset_Ω).integrableOn_isCompact isCompact_K_out
  let C_g : ℝ := ∫ x in K_out, |g 0 x|
  let C_f : ℝ := ∫ x in Ω, |f₀ x|
  have hCg_nonneg : 0 ≤ C_g := integral_nonneg fun _ => abs_nonneg _
  have hCf_nonneg : 0 ≤ C_f := integral_nonneg fun _ => abs_nonneg _
  have hterm1_bound : ∀ N : ℕ,
      IntegrableOn (term1 N) Ω ∧ (∀ x ∈ Ω, 0 ≤ term1 N x) ∧ (∫ x in Ω, term1 N x) ≤ C_g + C_f := by
    intro N
    classical
    let ε : ℝ := (1 : ℝ) / (N + 8)
    have hε : 0 < ε := by positivity
    obtain ⟨hφ_cs, hφ_sub_K, hφ_supp⟩ := φ_test_support N
    have hφ_sub_Ω : tsupport (φ_test N) ⊆ Ω := hφ_sub_K.trans K_out_subset_Ω
    have hg_eq_K : (∫ x in Ω, g 0 x * φ_test N x) = ∫ x in K_out, g 0 x * φ_test N x := by
      rw [← integral_indicator isOpen_Ω.measurableSet, ← integral_indicator isCompact_K_out.measurableSet]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      by_cases hxK : x ∈ K_out
      · rw [Set.indicator_of_mem (K_out_subset_Ω hxK), Set.indicator_of_mem hxK]
      · have hnot : x ∉ tsupport (φ_test N) := fun hm => hxK (hφ_sub_K hm)
        rw [Set.indicator_apply, Set.indicator_apply]
        simp only [image_eq_zero_of_notMem_tsupport hnot, mul_zero, ite_self]
    have hg_le : |∫ x in Ω, g 0 x * φ_test N x| ≤ C_g := by
      rw [hg_eq_K]
      have hint_mul : IntegrableOn (fun x => g 0 x * φ_test N x) K_out := by
        have hmul : IntegrableOn (fun x => φ_test N x * g 0 x) K_out :=
          hg0_K.bdd_mul ((contDiff_φ_test N).continuous.aestronglyMeasurable.mono_measure
            Measure.restrict_le_self) (Filter.Eventually.of_forall fun x => by
              simpa [Real.norm_eq_abs] using φ_test_abs_le_one N x)
        simpa only [mul_comm] using hmul
      calc |∫ x in K_out, g 0 x * φ_test N x|
          = ‖∫ x in K_out, g 0 x * φ_test N x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in K_out, ‖g 0 x * φ_test N x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in K_out, |g 0 x| := by
            refine setIntegral_mono hint_mul.norm hg0_K.abs fun x => ?_
            rw [Real.norm_eq_abs, abs_mul]
            calc |g 0 x| * |φ_test N x| ≤ |g 0 x| * 1 := by
                  exact mul_le_mul_of_nonneg_left (φ_test_abs_le_one N x) (abs_nonneg _)
              _ = |g 0 x| := mul_one _
    -- IBP with uc
    let R : ℝ := 13 / 64
    have hR0 : 0 < R := by norm_num
    have hR1 : R < 1 / 4 := by norm_num
    let uc := u_cut ε R hR0 hR1
    have huc : ContDiff ℝ 1 uc := (contDiff_u_cut hε hR0 hR1).of_le (WithTop.coe_le_coe.mpr le_top)
    have hφ1 : ContDiff ℝ 1 (φ_test N) := (contDiff_φ_test N).of_le (WithTop.coe_le_coe.mpr le_top)
    obtain ⟨hS_open, hS_eq⟩ := u_cut_eq_on hε (hR0 := hR0) (hR1 := hR1)
    have ht_in_S : ∀ x ∈ tsupport (φ_test N), x ∈ {y : Fin 2 → ℝ | ε ^ 2 / 2 < r2 y ∧ r2 y < R} :=
      fun x hx => ⟨by nlinarith [(hφ_supp x hx).1], (hφ_supp x hx).2⟩
    have hibp_g : (∫ x in Ω, g 0 x * φ_test N x) = ∫ x in Ω, partialDeriv 2 0 uc x * φ_test N x := by
      have h1 := hg_ibp 0 (φ_test N) (contDiff_φ_test N) hφ_cs hφ_sub_Ω
      have h2 : (∫ x in Ω, u x * partialDeriv 2 0 (φ_test N) x) =
          ∫ x, uc x * partialDeriv 2 0 (φ_test N) x := by
        rw [← integral_indicator isOpen_Ω.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport (φ_test N)
        · have hxS := ht_in_S x hx
          rw [Set.indicator_of_mem (hφ_sub_Ω hx)]
          dsimp only [uc]
          rw [(hS_eq x hxS).1]
        · have hpd0 : partialDeriv 2 0 (φ_test N) x = 0 := partialDeriv_zero_of_not_mem_tsupport 0 hx
          rw [Set.indicator_apply]; split_ifs <;> simp [hpd0]
      have h3 := integral_mul_partialDeriv_eq 0 huc hφ1 hφ_cs
      have h4 : (∫ x, partialDeriv 2 0 uc x * φ_test N x) =
          ∫ x in Ω, partialDeriv 2 0 uc x * φ_test N x := by
        rw [← integral_indicator isOpen_Ω.measurableSet]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport (φ_test N)
        · rw [Set.indicator_of_mem (hφ_sub_Ω hx)]
        · rw [Set.indicator_apply]
          simp [image_eq_zero_of_notMem_tsupport hx]
      linarith
    have hint_uc : IntegrableOn (fun x => partialDeriv 2 0 uc x * φ_test N x) Ω :=
      ((continuous_partialDeriv huc 0).mul (contDiff_φ_test N).continuous).integrable_of_hasCompactSupport
        (HasCompactSupport.mul_left hφ_cs) |>.integrableOn
    have hint_t2_bound : ∀ᵐ x ∂(volume.restrict Ω), ‖term2 N x‖ ≤ |f₀ x| := by
      rw [ae_restrict_iff' isOpen_Ω.measurableSet]
      refine ae_of_all _ fun x hxΩ => ?_
      by_cases hx0 : r2 x = 0
      · simp [term2, f₀, hx0]
      · have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm hx0)
        have hr1 : r2 x < 1 / 4 := by
          simp only [Ω, Set.mem_ofPred_eq] at hxΩ; norm_num at hxΩ; exact hxΩ
        have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
        have hχ : |χ ε x| ≤ 1 := abs_le.mpr ⟨by linarith [χ_nonneg ε x], χ_le_one ε x⟩
        have hη : |η_out x| ≤ 1 := abs_le.mpr ⟨by linarith [η_out_nonneg x], η_out_le_one x⟩
        have hx0sq : x 0 ^ 2 ≤ r2 x := le_add_of_nonneg_right (sq_nonneg _)
        have hdiff_le : |x 1 ^ 2 - x 0 ^ 2| ≤ r2 x := by
          calc |x 1 ^ 2 - x 0 ^ 2| ≤ |x 1 ^ 2| + |x 0 ^ 2| := abs_sub _ _
            _ = r2 x := by
                rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)]; unfold r2; ring
        have hfrac : |x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2) / (r2 x ^ 3 * L x ^ 2)| ≤ 1 / (r2 x * L x ^ 2) := by
          rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg _),
            abs_of_pos (mul_pos (pow_pos hr0 3) (sq_pos_of_pos hL))]
          calc x 0 ^ 2 * |x 1 ^ 2 - x 0 ^ 2| / (r2 x ^ 3 * L x ^ 2)
              ≤ r2 x * r2 x / (r2 x ^ 3 * L x ^ 2) := by gcongr
            _ = 1 / (r2 x * L x ^ 2) := by have := hr0.ne'; field_simp
        rw [term2, if_neg hx0, f₀, if_neg hx0, Real.norm_eq_abs, abs_mul, abs_mul]
        calc |χ ε x| * |η_out x| * |x 0 ^ 2 * (x 1 ^ 2 - x 0 ^ 2) / (r2 x ^ 3 * L x ^ 2)|
            ≤ 1 * 1 * (1 / (r2 x * L x ^ 2)) := by gcongr
          _ = 1 / (r2 x * L x ^ 2) := by ring
          _ ≤ |1 / (r2 x * L x ^ 2)| := le_abs_self _
    have hint_t2 : IntegrableOn (term2 N) Ω :=
      integrableOn_f₀_Ω.mono' (measurable_term2 N).aestronglyMeasurable
        (hint_t2_bound.mono fun x hx => by
          by_cases hx0 : r2 x = 0
          · simpa [f₀, hx0] using hx
          · have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm hx0)
            have hL0 : 0 ≤ f₀ x := by
              rw [f₀, if_neg hx0]
              exact div_nonneg one_pos.le (mul_nonneg hr0.le (sq_nonneg _))
            rwa [abs_of_nonneg hL0] at hx)
    have hsplit_uc : ∀ x ∈ Ω, partialDeriv 2 0 uc x * φ_test N x = term1 N x + term2 N x := by
      intro x hxΩ
      by_cases hx : x ∈ tsupport (φ_test N)
      · have hxS := ht_in_S x hx
        have hr0 : 0 < r2 x := lt_trans (by positivity) hxS.1
        have hr1 : r2 x < 1 / 4 := lt_trans hxS.2 hR1
        have hdu : partialDeriv 2 0 uc x = partialDeriv 2 0 u x :=
          partialDeriv_eqOn_nhds hS_open (fun y hy => (hS_eq y hy).1) 0 hxS
        have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
        have hLne : L x ≠ 0 := hL.ne'
        have hrne : r2 x ≠ 0 := hr0.ne'
        rw [hdu, partialDeriv_0_u hr0 hr1, φ_test, if_neg hrne, term1, if_neg hrne, term2, if_neg hrne]
        field_simp
      · have hzero : φ_test N x = 0 := image_eq_zero_of_notMem_tsupport hx
        by_cases hx0 : r2 x = 0
        · simp [hzero, term1, term2, hx0]
        · have hzero' : χ ((1 : ℝ) / (N + 8)) x * η_out x * ((x 1 ^ 2 - x 0 ^ 2) / r2 x) = 0 := by
            simpa [φ_test, hx0] using hzero
          rcases mul_eq_zero.mp hzero' with hxy | hdiv
          · rcases mul_eq_zero.mp hxy with hχ0 | hη0
            · simp only [hzero, term1, term2, if_neg hx0]
              rw [hχ0]; ring
            · simp only [hzero, term1, term2, if_neg hx0]
              rw [hη0]; ring
          · have hsq : x 1 ^ 2 - x 0 ^ 2 = 0 := by
              have := div_eq_zero_iff.mp hdiv
              exact this.resolve_right hx0
            simp only [hzero, term1, term2, if_neg hx0]
            rw [hsq]; ring
    have hterm1_eq : ∀ x ∈ Ω, term1 N x = partialDeriv 2 0 uc x * φ_test N x - term2 N x :=
      fun x hxΩ => by linarith [hsplit_uc x hxΩ]
    have hint_t1 : IntegrableOn (term1 N) Ω := by
      refine (hint_uc.sub hint_t2).congr_fun (fun x hx => (hterm1_eq x hx).symm) isOpen_Ω.measurableSet
    have hterm1_nonneg : ∀ x ∈ Ω, 0 ≤ term1 N x := by
      intro x hxΩ
      by_cases hx0 : r2 x = 0
      · simp [term1, hx0]
      · have hr0 : 0 < r2 x := lt_of_le_of_ne (r2_nonneg x) (Ne.symm hx0)
        have hr1 : r2 x < 1 / 4 := by
          simp only [Ω, Set.mem_ofPred_eq] at hxΩ; norm_num at hxΩ; exact hxΩ
        have hL : 0 < L x := lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 hr1)
        rw [term1, if_neg hx0]
        have hχ := χ_nonneg ((1 : ℝ) / (N + 8)) x
        have hη := η_out_nonneg x
        positivity
    have ht2_le : |∫ x in Ω, term2 N x| ≤ C_f := by
      calc |∫ x in Ω, term2 N x|
          = ‖∫ x in Ω, term2 N x‖ := (Real.norm_eq_abs _).symm
        _ ≤ ∫ x in Ω, ‖term2 N x‖ := norm_integral_le_integral_norm _
        _ ≤ ∫ x in Ω, |f₀ x| := integral_mono_ae hint_t2.norm integrableOn_f₀_Ω.abs hint_t2_bound
    have hsum_int : (∫ x in Ω, term1 N x) = (∫ x in Ω, g 0 x * φ_test N x) - ∫ x in Ω, term2 N x := by
      rw [hibp_g]
      have hsub : (∫ x in Ω, partialDeriv 2 0 uc x * φ_test N x - term2 N x) =
          (∫ x in Ω, partialDeriv 2 0 uc x * φ_test N x) - ∫ x in Ω, term2 N x :=
        integral_sub hint_uc hint_t2
      rw [← hsub]
      exact setIntegral_congr_fun isOpen_Ω.measurableSet fun x hx => hterm1_eq x hx
    refine ⟨hint_t1, hterm1_nonneg, ?_⟩
    linarith [abs_le.mp hg_le, abs_le.mp ht2_le]
  -- Now choose M large so harmonic sum exceeds C_g + C_f
  have hnot_sum : ¬ Summable (fun k : ℕ => (1 : ℝ) / (k + 1)) := by
    intro hsum
    have hnat : Summable (fun n : ℕ => (n : ℝ)⁻¹) := by
      rw [← summable_nat_add_iff (k := 1)]
      simpa [Nat.cast_add, Nat.cast_one, one_div] using hsum
    exact Real.not_summable_natCast_inv hnat
  have htend_harm : Tendsto (fun M : ℕ => ∑ k ∈ Finset.range M, (1 : ℝ) / (k + 1)) atTop atTop :=
    not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k => by positivity) |>.mp hnot_sum
  let c0 : ℝ := 9 / (4096 * Real.log 2)
  have hc0_pos : 0 < c0 := by
    have : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have htarget_div : ∃ M : ℕ, C_g + C_f < c0 * ∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1) := by
    let B0 : ℝ := ∑ k ∈ Finset.range 3, (1 : ℝ) / (k + 1)
    have hgt := (htend_harm.eventually_gt_atTop ((C_g + C_f) / c0 + B0)).exists
    obtain ⟨M0, hM0⟩ := hgt
    refine ⟨M0, ?_⟩
    have hsum_split : ∑ k ∈ Finset.range (M0 + 4), (1 : ℝ) / (k + 1) =
        B0 + ∑ k ∈ Finset.Icc 3 (M0 + 3), (1 : ℝ) / (k + 1) := by
      have hdisj : Disjoint (Finset.range 3) (Finset.Icc 3 (M0 + 3)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        rw [Finset.mem_range] at hx1; rw [Finset.mem_Icc] at hx2; omega
      have hunion : Finset.range 3 ∪ Finset.Icc 3 (M0 + 3) = Finset.range (M0 + 4) := by
        ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
      rw [← hunion, Finset.sum_union hdisj]
    have hmono : ∑ k ∈ Finset.range M0, (1 : ℝ) / (k + 1) ≤
        ∑ k ∈ Finset.range (M0 + 4), (1 : ℝ) / (k + 1) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega)) fun _ _ _ => by positivity
    have hlt : (C_g + C_f) / c0 < ∑ k ∈ Finset.Icc 3 (M0 + 3), (1 : ℝ) / (k + 1) := by linarith
    exact (div_lt_iff₀' hc0_pos).mp hlt
  obtain ⟨M, hM⟩ := htarget_div
  let N : ℕ := Nat.ceil ((2 : ℝ) ^ (M + 3) * 4)
  have hN_ge : (2 : ℝ) ^ (M + 3) * 4 ≤ (N + 8 : ℝ) := by
    have := Nat.le_ceil ((2 : ℝ) ^ (M + 3) * 4)
    linarith
  obtain ⟨hint_t1, hterm1_nonneg, hterm1_le⟩ := hterm1_bound N
  have hbox_sub : ∀ k ∈ Finset.Icc 3 (M + 3), dyBox k ⊆ Ω := by
    intro k hk x hx
    rw [Finset.mem_Icc] at hk
    have hx0 : x 0 ^ 2 ≤ (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      calc x 0 ^ 2 ≤ ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
            nlinarith [hx.1, hx.2.1, show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
        _ = (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hx1 : x 1 ^ 2 ≤ (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      calc x 1 ^ 2 ≤ ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by nlinarith [hx.2.2.1, hx.2.2.2]
        _ = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
            rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
    have hr2_le : r2 x ≤ (10 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by unfold r2; linarith
    have h4_le : (4⁻¹ : ℝ) ^ k ≤ (4⁻¹ : ℝ) ^ 3 :=
      pow_le_pow_of_le_one (by positivity) (by norm_num) hk.1
    simp only [Ω, Set.mem_ofPred_eq]
    linarith
  have hbox_lower : ∀ k ∈ Finset.Icc 3 (M + 3),
      c0 / (k + 1 : ℝ) ≤ ∫ x in dyBox k, term1 N x := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    have hpt : ∀ x ∈ dyBox k,
        (9 / (256 * Real.log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ)) ≤ term1 N x := by
      intro x hx
      have hx0_sq_ge : (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ x 0 ^ 2 := by
        have hpos : (0 : ℝ) ≤ (1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k := by positivity
        calc (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k
            = ((1 / 2 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
          _ ≤ x 0 ^ 2 := by nlinarith [hx.1]
      have hx0_sq_le : x 0 ^ 2 ≤ (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
        calc x 0 ^ 2 ≤ ((3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by
              nlinarith [hx.1, hx.2.1, show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
          _ = (9 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hx1_sq_le : x 1 ^ 2 ≤ (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
        calc x 1 ^ 2 ≤ ((1 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k) ^ 2 := by nlinarith [hx.2.2.1, hx.2.2.2]
          _ = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
              rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul]; norm_num
      have hr2_ge : (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ r2 x := by
        unfold r2; linarith [sq_nonneg (x 1)]
      have hr2_le : r2 x ≤ (10 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by unfold r2; linarith
      have hr0 : 0 < r2 x := lt_of_lt_of_le (by positivity) hr2_ge
      have h4_le : (4⁻¹ : ℝ) ^ k ≤ (4⁻¹ : ℝ) ^ 3 :=
        pow_le_pow_of_le_one (by positivity) (by norm_num) hk.1
      have hη : η_out x = 1 := η_out_eq_one (by linarith)
      have hε_le_k : 4 * ((1 : ℝ) / (N + 8)) ≤ (2⁻¹ : ℝ) ^ k := by
        have h2k : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ (M + 3) :=
          pow_le_pow_right₀ (by norm_num) hk.2
        have hmul : (2 : ℝ) ^ k * 4 ≤ (N + 8 : ℝ) := by linarith
        rw [inv_pow]
        have hdiv : 4 / (N + 8 : ℝ) ≤ ((2 : ℝ) ^ k)⁻¹ := by
          rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ (by positivity)]
          linarith
        calc 4 * ((1 : ℝ) / (N + 8)) = 4 / (N + 8 : ℝ) := by ring
          _ ≤ ((2 : ℝ) ^ k)⁻¹ := hdiv
      have hχ : χ ((1 : ℝ) / (N + 8)) x = 1 := by
        apply χ_eq_one_of_le (by positivity)
        have hsq : 16 * ((1 : ℝ) / (N + 8)) ^ 2 ≤ (4⁻¹ : ℝ) ^ k := by
          calc 16 * ((1 : ℝ) / (N + 8)) ^ 2 = (4 * ((1 : ℝ) / (N + 8))) ^ 2 := by ring
            _ ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 := by
                nlinarith [hε_le_k, show (0 : ℝ) ≤ (1 : ℝ) / (N + 8) by positivity,
                  show (0 : ℝ) ≤ (2⁻¹ : ℝ) ^ k by positivity]
            _ = (4⁻¹ : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      have hdiff_ge : (3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ x 0 ^ 2 - x 1 ^ 2 := by linarith
      have hsq_diff : (9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k) ≤ (x 1 ^ 2 - x 0 ^ 2) ^ 2 := by
        have h1 : (3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k ≤ -(x 1 ^ 2 - x 0 ^ 2) := by linarith
        calc (9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k)
            = ((3 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) ^ 2 := by rw [mul_pow, ← pow_mul, mul_comm k 2]; norm_num
          _ ≤ (-(x 1 ^ 2 - x 0 ^ 2)) ^ 2 := by nlinarith
          _ = (x 1 ^ 2 - x 0 ^ 2) ^ 2 := neg_sq _
      have hr3_le : r2 x ^ 3 ≤ (4⁻¹ : ℝ) ^ (3 * k) := by
        have hle1 : r2 x ≤ (4⁻¹ : ℝ) ^ k := by linarith
        calc r2 x ^ 3 ≤ ((4⁻¹ : ℝ) ^ k) ^ 3 := pow_le_pow_left₀ hr0.le hle1 3
          _ = (4⁻¹ : ℝ) ^ (3 * k) := by rw [← pow_mul, mul_comm]
      have hL_pos : 0 < L x :=
        lt_trans (Real.log_pos (by norm_num)) (L_pos_of_le_quarter hr0 (by linarith))
      have hL_le : L x ≤ (k + 1 : ℝ) * Real.log 2 := by
        have hlog := L_le_of_ge_pow (by positivity : (0 : ℝ) < (1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k) hr2_ge
        have hpow_log : -(1 / 2 : ℝ) * Real.log ((1 / 4 : ℝ) * (4⁻¹ : ℝ) ^ k) =
            (k + 1 : ℝ) * Real.log 2 := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
            show (1 / 4 : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow,
            show (4⁻¹ : ℝ) = (2 : ℝ) ^ (-2 : ℤ) by norm_num, Real.log_zpow]
          push_cast; ring
        linarith
      rw [term1, if_neg hr0.ne', hχ, hη, one_mul, one_mul]
      calc (9 / (256 * Real.log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
          = ((9 / 256 : ℝ) * (4⁻¹ : ℝ) ^ (2 * k)) / ((4⁻¹ : ℝ) ^ (3 * k) * ((k + 1 : ℝ) * Real.log 2)) := by
            have hinv : (4⁻¹ : ℝ) ^ (2 * k) / (4⁻¹ : ℝ) ^ (3 * k) = (4 : ℝ) ^ k := by
              rw [inv_pow, inv_pow, div_eq_mul_inv, inv_inv, show 3 * k = 2 * k + k by omega, pow_add]
              have h4ne : ((4 : ℝ) ^ (2 * k)) ≠ 0 := by positivity
              field_simp
            have h43 : ((4⁻¹ : ℝ) ^ (3 * k)) ≠ 0 := by positivity
            have hlog2ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            have hk1ne : (k + 1 : ℝ) ≠ 0 := by positivity
            calc (9 / (256 * Real.log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
                = (9 / (256 * Real.log 2)) * (((4⁻¹ : ℝ) ^ (2 * k) / (4⁻¹ : ℝ) ^ (3 * k)) / (k + 1 : ℝ)) := by
                  rw [hinv]
              _ = _ := by field_simp
        _ ≤ (x 1 ^ 2 - x 0 ^ 2) ^ 2 / (r2 x ^ 3 * L x) := by gcongr
    let mval : ℝ := (9 / (256 * Real.log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ))
    have hfin : volume (dyBox k) < ⊤ := by rw [volume_dyBox]; exact ENNReal.ofReal_lt_top
    have hint_c : IntegrableOn (fun _ : Fin 2 → ℝ => mval) (dyBox k) := integrableOn_const hfin.ne
    have hmono_int : (∫ _ in dyBox k, mval) ≤ ∫ x in dyBox k, term1 N x :=
      setIntegral_mono_on hint_c (hint_t1.mono_set (hbox_sub k (Finset.mem_Icc.mpr hk)))
        (measurableSet_dyBox k) hpt
    have hvol_real : volume.real (dyBox k) = (1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k := by
      rw [Measure.real, volume_dyBox, ENNReal.toReal_ofReal (by positivity)]
    have hconst_eq : (∫ _ in dyBox k, mval) = c0 / (k + 1 : ℝ) := by
      simp only [setIntegral_const, smul_eq_mul, hvol_real]
      dsimp only [mval, c0]
      have h41 : (4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((1 / 16 : ℝ) * (4⁻¹ : ℝ) ^ k) * ((9 / (256 * Real.log 2)) * ((4 : ℝ) ^ k / (k + 1 : ℝ)))
          = (9 / (4096 * Real.log 2)) * (((4⁻¹ : ℝ) ^ k * (4 : ℝ) ^ k) / (k + 1 : ℝ)) := by ring
        _ = (9 / (4096 * Real.log 2)) / (k + 1 : ℝ) := by rw [h41]; ring
    linarith
  have hsum_box : c0 * (∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1)) ≤
      ∫ x in Ω, term1 N x := by
    have hunion_sub : (⋃ k ∈ Finset.Icc 3 (M + 3), dyBox k) ⊆ Ω := by
      intro x hx
      rw [Set.mem_iUnion₂] at hx
      obtain ⟨k, hk, hxk⟩ := hx
      exact hbox_sub k hk hxk
    have hmono : (∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), dyBox k, term1 N x) ≤
        ∫ x in Ω, term1 N x :=
      setIntegral_mono_set hint_t1
        ((ae_restrict_iff' isOpen_Ω.measurableSet).mpr (ae_of_all _ hterm1_nonneg))
        hunion_sub.eventuallyLE
    have hbi : (∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), dyBox k, term1 N x) =
        ∑ k ∈ Finset.Icc 3 (M + 3), ∫ x in dyBox k, term1 N x :=
      integral_biUnion_finset (Finset.Icc 3 (M + 3))
        (fun k _ => measurableSet_dyBox k)
        (dyBox_pairwiseDisjoint.subset (fun k hk => by simp only [Finset.coe_Icc, Set.mem_Icc] at hk; exact hk.1))
        (fun k hk => hint_t1.mono_set (hbox_sub k hk))
    calc c0 * (∑ k ∈ Finset.Icc 3 (M + 3), (1 : ℝ) / (k + 1))
        = ∑ k ∈ Finset.Icc 3 (M + 3), c0 / (k + 1 : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ ∑ k ∈ Finset.Icc 3 (M + 3), ∫ x in dyBox k, term1 N x :=
          Finset.sum_le_sum fun k hk => hbox_lower k hk
      _ = ∫ x in ⋃ k ∈ Finset.Icc 3 (M + 3), dyBox k, term1 N x := hbi.symm
      _ ≤ ∫ x in Ω, term1 N x := hmono
  linarith

end OMA.P_mo_258090

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258090.main) :=
  OMA.P_mo_258090.main_disproof
