import OMAStatements.S_mo_65911
import Mathlib

namespace MO65911Disproof

open Set Filter Topology MeasureTheory
open scoped Real

/-- Surjection `ℕ → ℚ` used to enumerate a dense subset of the unit circle. -/
private noncomputable def ratSeq : ℕ → ℚ :=
  Classical.choose (exists_surjective_nat ℚ)

private lemma ratSeq_surjective : Function.Surjective ratSeq :=
  Classical.choose_spec (exists_surjective_nat ℚ)

/-- Angle in `[0, 2π)` corresponding to `ratSeq n`. -/
private noncomputable def theta (n : ℕ) : ℝ :=
  Int.fract (ratSeq n : ℝ) * (2 * Real.pi)

/-- Radius of the `n`-th open ball covering the dense set on the unit circle. -/
private noncomputable def rad (n : ℕ) : ℝ :=
  (1 / 12 : ℝ) * (1 / 2 : ℝ) ^ n

/-- Parameterization `t ↦ exp (i * t)` of the unit circle in `ℂ`. -/
private noncomputable def unitCirclePt (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * Complex.I)

/-- Open subset of `ℂ` whose intersection with the unit circle is dense yet omits a set of
positive angular measure. -/
private def openCover : Set ℂ :=
  ⋃ n : ℕ, Metric.ball (unitCirclePt (theta n)) (rad n)

/-- Compact set of angles in `[0, 2π]` whose image on the unit circle lies outside `openCover`. -/
private def K : Set ℝ :=
  Set.Icc (0 : ℝ) (2 * Real.pi) ∩ unitCirclePt ⁻¹' openCoverᶜ

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  positivity

private lemma theta_mem_Icc (n : ℕ) : theta n ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
  unfold theta
  have h0 : 0 ≤ Int.fract (ratSeq n : ℝ) := Int.fract_nonneg _
  have h1 : Int.fract (ratSeq n : ℝ) ≤ 1 := le_of_lt (Int.fract_lt_one _)
  have hpi : 0 ≤ 2 * Real.pi := by positivity
  constructor
  · exact mul_nonneg h0 hpi
  · nlinarith

private lemma norm_unitCirclePt (t : ℝ) : ‖unitCirclePt t‖ = 1 := by
  unfold unitCirclePt
  exact Complex.norm_exp_ofReal_mul_I t

private lemma unitCirclePt_ne_zero (t : ℝ) : unitCirclePt t ≠ 0 := by
  unfold unitCirclePt
  exact Complex.exp_ne_zero _

private lemma continuous_unitCirclePt : Continuous unitCirclePt := by
  unfold unitCirclePt
  fun_prop

private lemma isOpen_openCover : IsOpen openCover :=
  isOpen_iUnion fun _ => Metric.isOpen_ball

private lemma isClosed_K : IsClosed K :=
  isClosed_Icc.inter (isOpen_openCover.isClosed_compl.preimage continuous_unitCirclePt)

private lemma measurableSet_K : MeasurableSet K :=
  isClosed_K.measurableSet

private lemma K_subset_Icc : K ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
  inter_subset_left

private lemma norm_unitCirclePt_sub (t θ : ℝ) :
    ‖unitCirclePt t - unitCirclePt θ‖ = 2 * |Real.sin ((t - θ) / 2)| := by
  have hfac :
      unitCirclePt t - unitCirclePt θ =
        unitCirclePt ((t + θ) / 2) *
          (unitCirclePt ((t - θ) / 2) - unitCirclePt (-((t - θ) / 2))) := by
    unfold unitCirclePt
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 1 <;> congr 1 <;> push_cast <;> ring
  rw [hfac, norm_mul, norm_unitCirclePt, one_mul]
  have hdiff :
      unitCirclePt ((t - θ) / 2) - unitCirclePt (-((t - θ) / 2)) =
        (2 : ℂ) * ((Real.sin ((t - θ) / 2) : ℝ) : ℂ) * Complex.I := by
    unfold unitCirclePt
    rw [Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  rw [hdiff, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_eq_abs]

private lemma preimage_ball_subset_three_Ioo {θ r : ℝ}
    (hθ : θ ∈ Set.Icc (0 : ℝ) (2 * Real.pi)) (hr : 0 < r) :
    {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) | unitCirclePt t ∈ Metric.ball (unitCirclePt θ) r} ⊆
      Set.Ioo (θ - (Real.pi / 2) * r) (θ + (Real.pi / 2) * r) ∪
      Set.Ioo (θ + 2 * Real.pi - (Real.pi / 2) * r) (θ + 2 * Real.pi + (Real.pi / 2) * r) ∪
      Set.Ioo (θ - 2 * Real.pi - (Real.pi / 2) * r) (θ - 2 * Real.pi + (Real.pi / 2) * r) := by
  intro t ⟨ht, hball⟩
  rw [Metric.mem_ball, dist_eq_norm, norm_unitCirclePt_sub] at hball
  set x := (t - θ) / 2 with hx_def
  have hx_lo : -Real.pi ≤ x := by
    have := ht.1; have := hθ.2; linarith
  have hx_hi : x ≤ Real.pi := by
    have := ht.2; have := hθ.1; linarith
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpr_pos : 0 < (Real.pi / 2) * r := by positivity
  by_cases h1 : |x| ≤ Real.pi / 2
  · left; left
    have hsin_abs : Real.sin |x| = |Real.sin x| := by
      rcases le_or_gt 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 hx_hi)]
      · rw [abs_of_neg hx0, Real.sin_neg]
        have hsn : Real.sin x ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -x) (by linarith : -x ≤ Real.pi)
          rw [Real.sin_neg] at this
          linarith
        rw [abs_of_nonpos hsn]
    have hmul : 2 / Real.pi * |x| ≤ |Real.sin x| := by
      rw [← hsin_abs]
      exact Real.mul_le_sin (abs_nonneg x) h1
    have hbound : 2 * |x| < (Real.pi / 2) * r := by
      have h1' : 2 * (2 / Real.pi * |x|) < r := by linarith
      have h2' : 4 * |x| < Real.pi * r := by
        have := mul_lt_mul_of_pos_left h1' hpi_pos
        field_simp at this
        linarith
      linarith
    have habs_t : |t - θ| < (Real.pi / 2) * r := by
      have htx : t - θ = 2 * x := by linarith
      rw [htx, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact hbound
    rw [abs_lt] at habs_t
    exact ⟨by linarith, by linarith⟩
  · push Not at h1
    rcases lt_or_gt_of_ne (show x ≠ 0 by intro hx0; rw [hx0, abs_zero] at h1; linarith) with hxneg | hxpos
    · right
      have hxlt : x < -(Real.pi / 2) := by
        rw [abs_of_neg hxneg] at h1; linarith
      set y := Real.pi + x
      have hy0 : 0 ≤ y := by linarith
      have hy1 : y ≤ Real.pi / 2 := by linarith
      have hsin_y : Real.sin y = |Real.sin x| := by
        have : Real.sin y = -Real.sin x := by
          dsimp [y]
          rw [add_comm, Real.sin_add_pi]
        rw [this]
        have hsn : Real.sin x ≤ 0 := by
          have := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith : 0 ≤ -x) (by linarith : -x ≤ Real.pi)
          rw [Real.sin_neg] at this
          linarith
        rw [abs_of_nonpos hsn]
      have hmul : 2 / Real.pi * y ≤ |Real.sin x| := by
        rw [← hsin_y]
        exact Real.mul_le_sin hy0 hy1
      have hy_lt : 2 * y < (Real.pi / 2) * r := by
        have h1' : 2 * (2 / Real.pi * y) < r := by linarith
        have h2' : 4 * y < Real.pi * r := by
          have := mul_lt_mul_of_pos_left h1' hpi_pos
          field_simp at this
          linarith
        linarith
      exact ⟨by linarith, by linarith⟩
    · left; right
      have hxgt : Real.pi / 2 < x := by
        rw [abs_of_pos hxpos] at h1; linarith
      set y := Real.pi - x
      have hy0 : 0 ≤ y := by linarith
      have hy1 : y ≤ Real.pi / 2 := by linarith
      have hsin_y : Real.sin y = |Real.sin x| := by
        rw [Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hxpos) hx_hi)]
      have hmul : 2 / Real.pi * y ≤ |Real.sin x| := by
        rw [← hsin_y]
        exact Real.mul_le_sin hy0 hy1
      have hy_lt : 2 * y < (Real.pi / 2) * r := by
        have h1' : 2 * (2 / Real.pi * y) < r := by linarith
        have h2' : 4 * y < Real.pi * r := by
          have := mul_lt_mul_of_pos_left h1' hpi_pos
          field_simp at this
          linarith
        linarith
      exact ⟨by linarith, by linarith⟩

private lemma volume_preimage_ball_le (n : ℕ) :
    volume {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
      unitCirclePt t ∈ Metric.ball (unitCirclePt (theta n)) (rad n)} ≤
      ENNReal.ofReal (3 * Real.pi * rad n) := by
  have hr : 0 < rad n := rad_pos n
  calc
    volume {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
        unitCirclePt t ∈ Metric.ball (unitCirclePt (theta n)) (rad n)}
      ≤ volume
          (Set.Ioo (theta n - (Real.pi / 2) * rad n) (theta n + (Real.pi / 2) * rad n) ∪
           Set.Ioo (theta n + 2 * Real.pi - (Real.pi / 2) * rad n)
             (theta n + 2 * Real.pi + (Real.pi / 2) * rad n) ∪
           Set.Ioo (theta n - 2 * Real.pi - (Real.pi / 2) * rad n)
             (theta n - 2 * Real.pi + (Real.pi / 2) * rad n)) :=
        measure_mono (preimage_ball_subset_three_Ioo (theta_mem_Icc n) hr)
    _ ≤ volume (Set.Ioo (theta n - (Real.pi / 2) * rad n) (theta n + (Real.pi / 2) * rad n)) +
        volume (Set.Ioo (theta n + 2 * Real.pi - (Real.pi / 2) * rad n)
          (theta n + 2 * Real.pi + (Real.pi / 2) * rad n)) +
        volume (Set.Ioo (theta n - 2 * Real.pi - (Real.pi / 2) * rad n)
          (theta n - 2 * Real.pi + (Real.pi / 2) * rad n)) := by
        exact le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) le_rfl)
    _ = ENNReal.ofReal (Real.pi * rad n) + ENNReal.ofReal (Real.pi * rad n) +
        ENNReal.ofReal (Real.pi * rad n) := by
        simp only [Real.volume_Ioo]
        have h1 : theta n + Real.pi / 2 * rad n - (theta n - Real.pi / 2 * rad n) =
            Real.pi * rad n := by ring
        have h2 : theta n + 2 * Real.pi + Real.pi / 2 * rad n -
            (theta n + 2 * Real.pi - Real.pi / 2 * rad n) = Real.pi * rad n := by ring
        have h3 : theta n - 2 * Real.pi + Real.pi / 2 * rad n -
            (theta n - 2 * Real.pi - Real.pi / 2 * rad n) = Real.pi * rad n := by ring
        rw [h1, h2, h3]
    _ = ENNReal.ofReal (3 * Real.pi * rad n) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

private lemma volume_K_pos : 0 < (volume K).toReal := by
  have hdiff :
      Set.Icc (0 : ℝ) (2 * Real.pi) \ K ⊆
        ⋃ n : ℕ, {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
          unitCirclePt t ∈ Metric.ball (unitCirclePt (theta n)) (rad n)} := by
    intro t ⟨ht, htK⟩
    have hmem : unitCirclePt t ∈ openCover := by
      by_contra hnot
      exact htK ⟨ht, hnot⟩
    rcases mem_iUnion.mp hmem with ⟨n, hn⟩
    exact mem_iUnion.mpr ⟨n, ht, hn⟩
  have hvol_diff :
      volume (Set.Icc (0 : ℝ) (2 * Real.pi) \ K) ≤ ENNReal.ofReal (Real.pi / 2) := by
    have hsum :
        HasSum (fun n : ℕ => 3 * Real.pi * rad n) (Real.pi / 2) := by
      have hgeom : HasSum (fun n : ℕ => (1 / 2 : ℝ) ^ n) 2 := by
        have h0 := hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num : (1 / 2 : ℝ) < 1)
        have h2 : (1 - (1 / 2 : ℝ))⁻¹ = 2 := by norm_num
        rwa [h2] at h0
      have hmul := hgeom.mul_left (Real.pi / 4)
      have heq : (fun n : ℕ => (Real.pi / 4) * (1 / 2 : ℝ) ^ n) =
          (fun n : ℕ => 3 * Real.pi * rad n) := by
        funext n
        unfold rad
        ring
      rw [heq] at hmul
      have hval : (Real.pi / 4) * 2 = Real.pi / 2 := by ring
      rwa [hval] at hmul
    calc
      volume (Set.Icc (0 : ℝ) (2 * Real.pi) \ K)
        ≤ volume (⋃ n : ℕ, {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
            unitCirclePt t ∈ Metric.ball (unitCirclePt (theta n)) (rad n)}) :=
          measure_mono hdiff
      _ ≤ ∑' n : ℕ, volume {t ∈ Set.Icc (0 : ℝ) (2 * Real.pi) |
            unitCirclePt t ∈ Metric.ball (unitCirclePt (theta n)) (rad n)} :=
          measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (3 * Real.pi * rad n) :=
          ENNReal.tsum_le_tsum volume_preimage_ball_le
      _ = ENNReal.ofReal (∑' n : ℕ, 3 * Real.pi * rad n) := by
          rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by have := rad_pos n; positivity) hsum.summable]
      _ = ENNReal.ofReal (Real.pi / 2) := by
          rw [hsum.tsum_eq]
  have hIcc_vol : volume (Set.Icc (0 : ℝ) (2 * Real.pi)) = ENNReal.ofReal (2 * Real.pi) := by
    rw [Real.volume_Icc, sub_zero]
  have hK_le : volume K ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [← hIcc_vol]
    exact measure_mono K_subset_Icc
  have hK_ne_top : volume K ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK_le
  have hsub : Set.Icc (0 : ℝ) (2 * Real.pi) ⊆ K ∪ (Set.Icc (0 : ℝ) (2 * Real.pi) \ K) := by
    intro t ht
    by_cases h : t ∈ K
    · exact Or.inl h
    · exact Or.inr ⟨ht, h⟩
  have hineq :
      ENNReal.ofReal (2 * Real.pi) ≤ volume K + ENNReal.ofReal (Real.pi / 2) := by
    calc
      ENNReal.ofReal (2 * Real.pi) = volume (Set.Icc (0 : ℝ) (2 * Real.pi)) := hIcc_vol.symm
      _ ≤ volume (K ∪ (Set.Icc (0 : ℝ) (2 * Real.pi) \ K)) := measure_mono hsub
      _ ≤ volume K + volume (Set.Icc (0 : ℝ) (2 * Real.pi) \ K) := measure_union_le _ _
      _ ≤ volume K + ENNReal.ofReal (Real.pi / 2) := add_le_add le_rfl hvol_diff
  have hreal :
      2 * Real.pi ≤ (volume K).toReal + Real.pi / 2 := by
    have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hK_ne_top, ENNReal.ofReal_ne_top⟩) hineq
    rw [ENNReal.toReal_add hK_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h1
    exact h1
  linarith [Real.pi_pos]

private lemma volume_K_toReal_le : (volume K).toReal ≤ 2 * Real.pi := by
  have hK_le : volume K ≤ ENNReal.ofReal (2 * Real.pi) := by
    rw [← sub_zero (2 * Real.pi), ← Real.volume_Icc]
    exact measure_mono K_subset_Icc
  have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK_le
  rwa [ENNReal.toReal_ofReal (by positivity)] at this

/-- Fourier-like orthogonality on `[0, 2π]`: `∫_0^{2π} exp (n * i * t) dt = 0` for nonzero `n : ℤ`. -/
private lemma setIntegral_exp_int_mul_I_eq_zero {n : ℤ} (hn : n ≠ 0) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I) = 0 := by
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  set c : ℂ := (n : ℂ) * Complex.I
  have hc : c ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hn) Complex.I_ne_zero
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)) / c)
        (Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I)) t := by
    intro t _
    have h1 : HasDerivAt (fun x : ℝ => c * (x : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 : HasDerivAt (fun x : ℝ => Complex.exp (c * (x : ℂ)))
        (Complex.exp (c * (t : ℂ)) * c) t := h1.cexp
    have h3 := h2.div_const c
    rw [mul_div_cancel_right₀ _ hc] at h3
    have hmul : c * (t : ℂ) = (n : ℂ) * (t : ℂ) * Complex.I := by
      dsimp [c]; ring
    rwa [hmul] at h3
  have hint : IntervalIntegrable (fun t : ℝ => Complex.exp ((n : ℂ) * (t : ℂ) * Complex.I))
      volume 0 (2 * Real.pi) :=
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have hmul : c * ((2 * Real.pi : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      dsimp [c]; push_cast; ring
    rw [hmul, Complex.exp_int_mul_two_pi_mul_I]
  rw [h2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

/-- Power-series coefficients of the Herglotz integral associated to `K`. -/
private noncomputable def coeff (k : ℕ) : ℂ :=
  if k = 0 then
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ _ in K, (1 : ℂ)
  else
    ((1 / Real.pi : ℝ) : ℂ) * ∫ t in K, (unitCirclePt t)⁻¹ ^ k

private lemma norm_coeff_le (k : ℕ) : ‖coeff k‖ ≤ 2 := by
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hvol : (volume K).toReal ≤ 2 * Real.pi := volume_K_toReal_le
  by_cases hk : k = 0
  · subst hk
    simp only [coeff, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / (2 * Real.pi))]
    rw [MeasureTheory.setIntegral_const, Complex.real_smul, mul_one,
      Measure.real, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg]
    have hle : (1 / (2 * Real.pi)) * (volume K).toReal ≤ 1 := by
      rw [one_div_mul_eq_div, div_le_one (by positivity)]
      exact hvol
    linarith
  · simp only [coeff, hk, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.pi)]
    have hint_le : ‖∫ t in K, (unitCirclePt t)⁻¹ ^ k‖ ≤ (volume K).toReal := by
      calc
        ‖∫ t in K, (unitCirclePt t)⁻¹ ^ k‖
          ≤ ∫ t in K, ‖(unitCirclePt t)⁻¹ ^ k‖ := norm_integral_le_integral_norm _
        _ = ∫ _ in K, (1 : ℝ) := by
            refine setIntegral_congr_fun measurableSet_K fun t _ => ?_
            rw [norm_pow, norm_inv, norm_unitCirclePt, inv_one, one_pow]
        _ = (volume K).toReal := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one, Measure.real]
    have hmul : (1 / Real.pi) * ‖∫ t in K, (unitCirclePt t)⁻¹ ^ k‖ ≤
        (1 / Real.pi) * (2 * Real.pi) :=
      mul_le_mul_of_nonneg_left (le_trans hint_le hvol) (by positivity)
    have h2 : (1 / Real.pi) * (2 * Real.pi) = 2 := by
      field_simp
    linarith

/-- Formal power series of the Herglotz function `g`. -/
private noncomputable def herglotzSeries : FormalMultilinearSeries ℂ ℂ ℂ :=
  FormalMultilinearSeries.ofScalars ℂ coeff

private lemma one_le_herglotzSeries_radius : 1 ≤ herglotzSeries.radius := by
  have h := herglotzSeries.le_radius_of_bound (r := (1 : NNReal)) 2 (fun n => by
    unfold herglotzSeries
    rw [FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
    exact norm_coeff_le n)
  simpa using h

/-- Holomorphic Herglotz function `g(z) = ∑ c_k z^k` on the unit disk. -/
private noncomputable def g : ℂ → ℂ :=
  herglotzSeries.sum

/-- Harmonic counterexample `u(z) = Re(g(z))`. -/
private noncomputable def u : ℂ → ℝ :=
  fun z => (g z).re

private lemma g_eq_tsum (z : ℂ) : g z = ∑' k : ℕ, coeff k * z ^ k := by
  unfold g herglotzSeries
  change FormalMultilinearSeries.ofScalarsSum coeff z = _
  rw [FormalMultilinearSeries.ofScalars_sum_eq]
  rfl

private lemma harmonicOnNhd_u :
    InnerProductSpace.HarmonicOnNhd u (Metric.ball (0 : ℂ) 1) := by
  intro z hz
  have hmem : z ∈ Metric.eball (0 : ℂ) herglotzSeries.radius := by
    rw [Metric.mem_eball, edist_zero_right]
    rw [Metric.mem_ball, dist_zero_right] at hz
    calc
      ‖z‖ₑ < ENNReal.ofReal 1 := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz
      _ = 1 := ENNReal.ofReal_one
      _ ≤ herglotzSeries.radius := one_le_herglotzSeries_radius
  exact (herglotzSeries.analyticOnNhd z hmem).harmonicAt_re

/-- Algebraic identity for the Herglotz kernel as a geometric series. -/
private lemma herglotz_kernel_eq_tsum {w z : ℂ} (hw : ‖w‖ = 1) (hz : ‖z‖ < 1) :
    (w + z) / (w - z) =
      (1 : ℂ) + 2 * ∑' k : ℕ, (z * w⁻¹) ^ (k + 1) := by
  have hw0 : w ≠ 0 := by
    intro h; rw [h, norm_zero] at hw; norm_num at hw
  have hzw : ‖z * w⁻¹‖ < 1 := by
    rw [norm_mul, norm_inv, hw, inv_one, mul_one]
    exact hz
  have hwz : w - z ≠ 0 := by
    intro h
    have heq : w = z := sub_eq_zero.mp h
    rw [heq] at hw
    linarith
  have h1sub : 1 - z * w⁻¹ ≠ 0 := by
    intro h
    have : z * w⁻¹ = 1 := (sub_eq_zero.mp h).symm
    rw [this, norm_one] at hzw
    exact lt_irrefl 1 hzw
  have hgeom : ∑' k : ℕ, (z * w⁻¹) ^ k = (1 - z * w⁻¹)⁻¹ :=
    tsum_geometric_of_norm_lt_one hzw
  have hshift : ∑' k : ℕ, (z * w⁻¹) ^ (k + 1) = (z * w⁻¹) * (1 - z * w⁻¹)⁻¹ := by
    have : (fun k : ℕ => (z * w⁻¹) ^ (k + 1)) = (fun k : ℕ => (z * w⁻¹) * (z * w⁻¹) ^ k) := by
      funext k; rw [pow_succ']
    rw [this, tsum_mul_left, hgeom]
  rw [hshift]
  field_simp [hw0, hwz, h1sub]
  ring

/-- Real part of the Herglotz kernel equals the Poisson kernel. -/
private lemma herglotz_kernel_re {w z : ℂ} (hw : ‖w‖ = 1) :
    ((w + z) / (w - z)).re = (1 - ‖z‖ ^ 2) / ‖w - z‖ ^ 2 := by
  rw [Complex.div_re, Complex.normSq_eq_norm_sq]
  have hwsq : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, one_pow, Complex.normSq_apply] at this
    linarith
  have hzsq : z.re ^ 2 + z.im ^ 2 = ‖z‖ ^ 2 := by
    have := Complex.sq_norm z
    rw [Complex.normSq_apply] at this
    linarith
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im]
  have hnum :
      (w.re + z.re) * (w.re - z.re) + (w.im + z.im) * (w.im - z.im) = 1 - ‖z‖ ^ 2 := by
    linarith [hwsq, hzsq]
  rw [← add_div, hnum]

/-- General Herglotz-series to integral identity on any measurable subset of `[0, 2π]`. -/
private lemma integral_herglotz_eq_tsum (S : Set ℝ) (hS : MeasurableSet S)
    (hS_sub : S ⊆ Set.Icc (0 : ℝ) (2 * Real.pi)) {z : ℂ} (hz : ‖z‖ < 1) :
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ t in S, (unitCirclePt t + z) / (unitCirclePt t - z) =
      ∑' k : ℕ,
        ((if k = 0 then ((1 / (2 * Real.pi) : ℝ) : ℂ) else ((1 / Real.pi : ℝ) : ℂ)) *
          ∫ t in S, (unitCirclePt t)⁻¹ ^ k) * z ^ k := by
  have hS_vol : (volume S).toReal ≤ 2 * Real.pi := by
    have hle : volume S ≤ ENNReal.ofReal (2 * Real.pi) := by
      rw [← sub_zero (2 * Real.pi), ← Real.volume_Icc]
      exact measure_mono hS_sub
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
    rwa [ENNReal.toReal_ofReal (by positivity)] at this
  have hS_fin : volume S < ⊤ :=
    lt_of_le_of_lt (measure_mono hS_sub) (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  let c : ℕ → ℂ := fun k =>
    if k = 0 then ((1 / (2 * Real.pi) : ℝ) : ℂ) else ((1 / Real.pi : ℝ) : ℂ)
  let F : ℕ → ℝ → ℂ := fun k t => c k * ((unitCirclePt t)⁻¹ ^ k * z ^ k)
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) S volume := by
    intro k
    have hcont : Continuous (F k) := by
      dsimp [F]
      refine continuous_const.mul (Continuous.mul ?_ continuous_const)
      exact (continuous_unitCirclePt.inv₀ unitCirclePt_ne_zero).pow k
    have hcomp : IsCompact (Set.Icc (0 : ℝ) (2 * Real.pi)) := isCompact_Icc
    exact (hcont.continuousOn.integrableOn_compact hcomp).mono_set hS_sub
  have hF_sum : Summable (fun k : ℕ => ∫ t in S, ‖F k t‖) := by
    have hbound : ∀ k : ℕ, ∫ t in S, ‖F k t‖ ≤ 2 * ‖z‖ ^ k := by
      intro k
      have hpt : ∀ t, ‖F k t‖ ≤ (1 / Real.pi) * ‖z‖ ^ k := by
        intro t
        dsimp [F, c]
        rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_unitCirclePt, inv_one, one_pow,
          one_mul, norm_pow]
        split_ifs
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
          have h1 : 1 / (2 * Real.pi) ≤ 1 / Real.pi := by
            have := Real.pi_pos
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            linarith
          exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) k)
        · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc
        ∫ t in S, ‖F k t‖ ≤ ∫ _ in S, ((1 / Real.pi) * ‖z‖ ^ k) :=
          setIntegral_mono_on (hF_int k).norm (integrableOn_const hS_fin.ne) hS (fun t _ => hpt t)
        _ = (volume S).toReal * ((1 / Real.pi) * ‖z‖ ^ k) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
        _ ≤ (2 * Real.pi) * ((1 / Real.pi) * ‖z‖ ^ k) :=
            mul_le_mul_of_nonneg_right hS_vol (by positivity)
        _ = 2 * ‖z‖ ^ k := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            field_simp
    exact Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg hS fun t _ => norm_nonneg _)
      hbound
      ((summable_geometric_of_lt_one (norm_nonneg z) hz).mul_left 2)
  have htsum_eq := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hterm : ∀ k : ℕ,
      ∫ t in S, F k t = (c k * ∫ t in S, (unitCirclePt t)⁻¹ ^ k) * z ^ k := by
    intro k
    dsimp [F]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_mul_const, mul_assoc]
  have hpointwise : ∀ t : ℝ,
      ∑' k : ℕ, F k t = ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((unitCirclePt t + z) / (unitCirclePt t - z)) := by
    intro t
    have hsumm : Summable (fun k : ℕ => F k t) := by
      have hgeom := summable_geometric_of_lt_one (norm_nonneg z) hz
      refine Summable.of_norm_bounded (g := fun k : ℕ => (1 / Real.pi) * ‖z‖ ^ k) (hgeom.mul_left _) ?_
      intro k
      dsimp [F, c]
      rw [norm_mul, norm_mul, norm_pow, norm_inv, norm_unitCirclePt, inv_one, one_pow,
        one_mul, norm_pow]
      split_ifs
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
        have h1 : 1 / (2 * Real.pi) ≤ 1 / Real.pi := by
          have := Real.pi_pos
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        exact mul_le_mul_of_nonneg_right h1 (pow_nonneg (norm_nonneg z) k)
      · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hsumm.tsum_eq_zero_add]
    have h0 : F 0 t = ((1 / (2 * Real.pi) : ℝ) : ℂ) := by
      simp [F, c]
    have hsucc : (fun k : ℕ => F (k + 1) t) =
        fun k : ℕ => ((1 / Real.pi : ℝ) : ℂ) * (z * (unitCirclePt t)⁻¹) ^ (k + 1) := by
      funext k
      dsimp [F, c]
      rw [mul_pow, mul_comm (z ^ (k + 1))]
    rw [h0, hsucc, tsum_mul_left, herglotz_kernel_eq_tsum (norm_unitCirclePt t) hz]
    push_cast
    ring
  rw [← MeasureTheory.integral_const_mul]
  calc
    ∫ t in S, ((1 / (2 * Real.pi) : ℝ) : ℂ) * ((unitCirclePt t + z) / (unitCirclePt t - z))
      = ∫ t in S, ∑' k : ℕ, F k t :=
        setIntegral_congr_fun hS fun t _ => (hpointwise t).symm
    _ = ∑' k : ℕ, ∫ t in S, F k t := htsum_eq.symm
    _ = ∑' k : ℕ, (c k * ∫ t in S, (unitCirclePt t)⁻¹ ^ k) * z ^ k := by
        congr 1; funext k; exact hterm k

/-- Integral representation of `u` as the Poisson integral of `1_K`. -/
private lemma u_eq_poisson_integral {z : ℂ} (hz : ‖z‖ < 1) :
    u z = (1 / (2 * Real.pi)) * ∫ t in K, (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 := by
  have hg : g z = ((1 / (2 * Real.pi) : ℝ) : ℂ) *
      ∫ t in K, (unitCirclePt t + z) / (unitCirclePt t - z) := by
    rw [g_eq_tsum, integral_herglotz_eq_tsum K measurableSet_K K_subset_Icc hz]
    congr 1; funext k
    unfold coeff
    by_cases hk : k = 0
    · subst hk
      simp only [↓reduceIte, pow_zero, mul_one]
    · simp only [hk, ↓reduceIte]
  have hcont : Continuous (fun t : ℝ => (unitCirclePt t + z) / (unitCirclePt t - z)) := by
    refine Continuous.div (continuous_unitCirclePt.add continuous_const)
      (continuous_unitCirclePt.sub continuous_const) fun t => ?_
    intro h
    have heq : unitCirclePt t = z := sub_eq_zero.mp h
    have h1 := norm_unitCirclePt t
    rw [heq] at h1
    linarith
  have hint : IntegrableOn (fun t : ℝ => (unitCirclePt t + z) / (unitCirclePt t - z)) K volume :=
    (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set K_subset_Icc
  unfold u
  rw [hg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hre : (∫ t in K, (unitCirclePt t + z) / (unitCirclePt t - z)).re =
      ∫ t in K, ((unitCirclePt t + z) / (unitCirclePt t - z)).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre]
  congr 1
  refine setIntegral_congr_fun measurableSet_K fun t _ => ?_
  exact herglotz_kernel_re (norm_unitCirclePt t)

/-- Full integral of the Poisson kernel on `[0, 2π]` equals `1`. -/
private lemma poisson_integral_full {z : ℂ} (hz : ‖z‖ < 1) :
    (1 / (2 * Real.pi)) *
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 = 1 := by
  have htsum := integral_herglotz_eq_tsum (Set.Icc (0 : ℝ) (2 * Real.pi)) measurableSet_Icc
    Subset.rfl hz
  have hvanish : ∀ k : ℕ, k ≠ 0 →
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), (unitCirclePt t)⁻¹ ^ k = 0 := by
    intro k hk
    have heq : (fun t : ℝ => (unitCirclePt t)⁻¹ ^ k) =
        fun t : ℝ => Complex.exp (((-(k : ℤ) : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
      funext t
      unfold unitCirclePt
      rw [← Complex.exp_neg, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [heq]
    exact setIntegral_exp_int_mul_I_eq_zero (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr hk))
  have hsum_one :
      ((1 / (2 * Real.pi) : ℝ) : ℂ) *
        ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), (unitCirclePt t + z) / (unitCirclePt t - z) = 1 := by
    rw [htsum, tsum_eq_single 0]
    · simp only [↓reduceIte, pow_zero, mul_one, MeasureTheory.setIntegral_const, Complex.real_smul,
        Measure.real, Real.volume_Icc, sub_zero,
        ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
      push_cast
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      field_simp
    · intro k hk
      rw [if_neg hk, hvanish k hk, mul_zero, zero_mul]
  have hcont : Continuous (fun t : ℝ => (unitCirclePt t + z) / (unitCirclePt t - z)) := by
    refine Continuous.div (continuous_unitCirclePt.add continuous_const)
      (continuous_unitCirclePt.sub continuous_const) fun t => ?_
    intro h
    have heq : unitCirclePt t = z := sub_eq_zero.mp h
    have h1 := norm_unitCirclePt t
    rw [heq] at h1
    linarith
  have hint : IntegrableOn (fun t : ℝ => (unitCirclePt t + z) / (unitCirclePt t - z))
      (Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hre := congr_arg Complex.re hsum_one
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.one_re] at hre
  have hre2 : (∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
        (unitCirclePt t + z) / (unitCirclePt t - z)).re =
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi),
        ((unitCirclePt t + z) / (unitCirclePt t - z)).re :=
    (Complex.reCLM.integral_comp_comm hint).symm
  rw [hre2] at hre
  refine Eq.trans ?_ hre
  congr 1
  refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
  exact (herglotz_kernel_re (norm_unitCirclePt t)).symm

private lemma u_nonneg {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ u z := by
  rw [u_eq_poisson_integral hz]
  refine mul_nonneg (by positivity) ?_
  refine setIntegral_nonneg measurableSet_K fun t _ => ?_
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  exact div_nonneg h1 (sq_nonneg _)

private lemma u_le_one {z : ℂ} (hz : ‖z‖ < 1) : u z ≤ 1 := by
  have hcont : Continuous (fun t : ℝ => (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2) := by
    refine Continuous.div continuous_const
      ((continuous_unitCirclePt.sub continuous_const).norm.pow 2) fun t => ?_
    refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
    intro h
    have heq : unitCirclePt t = z := sub_eq_zero.mp h
    have h1 := norm_unitCirclePt t
    rw [heq] at h1
    linarith
  have hint : IntegrableOn (fun t : ℝ => (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2)
      (Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hcont.continuousOn.integrableOn_compact isCompact_Icc
  calc
    u z = (1 / (2 * Real.pi)) * ∫ t in K, (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 :=
      u_eq_poisson_integral hz
    _ ≤ (1 / (2 * Real.pi)) *
        ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 :=
      mul_le_mul_of_nonneg_left
        (setIntegral_mono_set hint
          (ae_of_all _ fun t => div_nonneg (by nlinarith [norm_nonneg z]) (sq_nonneg _))
          (Eventually.of_forall K_subset_Icc))
        (by positivity)
    _ = 1 := poisson_integral_full hz

private lemma isBounded_u_image : Bornology.IsBounded (u '' Metric.ball (0 : ℂ) 1) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  rw [Metric.mem_ball, dist_zero_right] at hz
  rw [abs_of_nonneg (u_nonneg hz)]
  exact u_le_one hz

/-- Mean value property of `u` on concentric circles `|z| = r < 1`. -/
private lemma integral_u_circle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), u ((r : ℂ) * unitCirclePt t) = (volume K).toReal := by
  let F : ℕ → ℝ → ℂ := fun k t => (coeff k * (r : ℂ) ^ k) * (unitCirclePt t) ^ k
  have hF_int : ∀ k : ℕ, IntegrableOn (F k) (Set.Icc (0 : ℝ) (2 * Real.pi)) volume := by
    intro k
    have hcont : Continuous (F k) := by
      dsimp [F]
      exact continuous_const.mul (continuous_unitCirclePt.pow k)
    exact hcont.continuousOn.integrableOn_compact isCompact_Icc
  have hF_sum : Summable (fun k : ℕ => ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ‖F k t‖) := by
    have hbound : ∀ k : ℕ,
        ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ‖F k t‖ ≤ (4 * Real.pi) * r ^ k := by
      intro k
      have hpt : ∀ t, ‖F k t‖ ≤ 2 * r ^ k := by
        intro t
        dsimp [F]
        rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_unitCirclePt, one_pow, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0]
        exact mul_le_mul_of_nonneg_right (norm_coeff_le k) (pow_nonneg hr0 k)
      calc
        ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ‖F k t‖
          ≤ ∫ _ in Set.Icc (0 : ℝ) (2 * Real.pi), (2 * r ^ k) :=
            setIntegral_mono_on (hF_int k).norm
              (integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
              measurableSet_Icc (fun t _ => hpt t)
        _ = (2 * Real.pi) * (2 * r ^ k) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real,
              Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal (by positivity)]
        _ = (4 * Real.pi) * r ^ k := by ring
    exact Summable.of_nonneg_of_le
      (fun k => setIntegral_nonneg measurableSet_Icc fun t _ => norm_nonneg _)
      hbound
      ((summable_geometric_of_lt_one hr0 hr1).mul_left (4 * Real.pi))
  have htsum := MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum
  have hg_circle : ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), g ((r : ℂ) * unitCirclePt t) =
      ((volume K).toReal : ℂ) := by
    have hpt : ∀ t, g ((r : ℂ) * unitCirclePt t) = ∑' k : ℕ, F k t := by
      intro t
      rw [g_eq_tsum]
      congr 1; funext k
      dsimp [F]
      rw [mul_pow, mul_assoc]
    have hvanish : ∀ k : ℕ, k ≠ 0 →
        ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), F k t = 0 := by
      intro k hk
      dsimp [F]
      rw [MeasureTheory.integral_const_mul]
      have heq : (fun t : ℝ => (unitCirclePt t) ^ k) =
          fun t : ℝ => Complex.exp (((k : ℤ) : ℂ) * (t : ℂ) * Complex.I) := by
        funext t
        unfold unitCirclePt
        rw [← Complex.exp_nat_mul]
        congr 1
        push_cast
        ring
      rw [heq, setIntegral_exp_int_mul_I_eq_zero (Nat.cast_ne_zero.mpr hk), mul_zero]
    calc
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), g ((r : ℂ) * unitCirclePt t)
        = ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), ∑' k : ℕ, F k t :=
          setIntegral_congr_fun measurableSet_Icc fun t _ => hpt t
      _ = ∑' k : ℕ, ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), F k t := htsum.symm
      _ = ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), F 0 t :=
          tsum_eq_single 0 hvanish
      _ = ((volume K).toReal : ℂ) := by
          simp only [F, coeff, ↓reduceIte, pow_zero, mul_one,
            MeasureTheory.setIntegral_const, Complex.real_smul, Measure.real,
            Real.volume_Icc, sub_zero,
            ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
          push_cast
          have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
          field_simp
  have hcont_g : Continuous (fun t : ℝ => g ((r : ℂ) * unitCirclePt t)) := by
    have hcont_on : ContinuousOn g (Metric.ball (0 : ℂ) 1) := by
      intro z hz
      have hmem : z ∈ Metric.eball (0 : ℂ) herglotzSeries.radius := by
        rw [Metric.mem_eball, edist_zero_right]
        rw [Metric.mem_ball, dist_zero_right] at hz
        calc
          ‖z‖ₑ < ENNReal.ofReal 1 := by
            rw [← ofReal_norm]
            exact ENNReal.ofReal_lt_ofReal_iff zero_lt_one |>.mpr hz
          _ = 1 := ENNReal.ofReal_one
          _ ≤ herglotzSeries.radius := one_le_herglotzSeries_radius
      exact (herglotzSeries.analyticOnNhd z hmem).continuousAt.continuousWithinAt
    refine hcont_on.comp_continuous (continuous_const.mul continuous_unitCirclePt) fun t => ?_
    rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr0, norm_unitCirclePt, mul_one]
    exact hr1
  have hint_g : IntegrableOn (fun t : ℝ => g ((r : ℂ) * unitCirclePt t))
      (Set.Icc (0 : ℝ) (2 * Real.pi)) volume :=
    hcont_g.continuousOn.integrableOn_compact isCompact_Icc
  have hre := congr_arg Complex.re hg_circle
  rw [Complex.ofReal_re] at hre
  have hcomm : (∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), g ((r : ℂ) * unitCirclePt t)).re =
      ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), u ((r : ℂ) * unitCirclePt t) :=
    (Complex.reCLM.integral_comp_comm hint_g).symm
  rw [← hcomm, hre]

/-- At every point `a ∈ openCover ∩ S^1`, `u(z) → 0` as `z → a` within the unit disk. -/
private lemma tendsto_u_zero_of_mem_openCover {a : ℂ} (ha_norm : ‖a‖ = 1) (ha_open : a ∈ openCover) :
    Tendsto u (nhdsWithin a (Metric.ball (0 : ℂ) 1)) (nhds 0) := by
  rcases Metric.isOpen_iff.mp isOpen_openCover a ha_open with ⟨δ, hδ_pos, hball_sub⟩
  have hupper : Tendsto (fun z : ℂ => (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2)
      (nhdsWithin a (Metric.ball (0 : ℂ) 1)) (nhds 0) := by
    have hcont : Continuous (fun z : ℂ => (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2) := by fun_prop
    have h0 : (1 - ‖a‖ ^ 2) / (δ / 2) ^ 2 = 0 := by rw [ha_norm]; norm_num
    rw [← h0]
    exact (hcont.tendsto a).mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    exact u_nonneg hz
  · have hmem : Metric.ball (0 : ℂ) 1 ∩ Metric.ball a (δ / 2) ∈
        nhdsWithin a (Metric.ball (0 : ℂ) 1) :=
      inter_mem_nhdsWithin _ (Metric.ball_mem_nhds a (half_pos hδ_pos))
    filter_upwards [hmem] with z ⟨hz, hza⟩
    rw [Metric.mem_ball, dist_eq_norm] at hza
    rw [Metric.mem_ball, dist_zero_right] at hz
    rw [u_eq_poisson_integral hz]
    have hpt : ∀ t ∈ K,
        (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 ≤ (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 := by
      intro t ht
      have hnot : unitCirclePt t ∉ Metric.ball a δ := fun h => ht.2 (hball_sub h)
      rw [Metric.mem_ball, dist_eq_norm, not_lt] at hnot
      have htri : δ / 2 ≤ ‖unitCirclePt t - z‖ := by
        have h1 : ‖unitCirclePt t - a‖ ≤ ‖unitCirclePt t - z‖ + ‖z - a‖ := by
          simpa [sub_add_sub_cancel] using norm_add_le (unitCirclePt t - z) (z - a)
        linarith
      have hsq : (δ / 2) ^ 2 ≤ ‖unitCirclePt t - z‖ ^ 2 :=
        pow_le_pow_left₀ (by positivity) htri 2
      exact div_le_div_of_nonneg_left (by nlinarith [norm_nonneg z]) (by positivity) hsq
    have hcont : Continuous (fun t : ℝ => (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2) := by
      refine Continuous.div continuous_const
        ((continuous_unitCirclePt.sub continuous_const).norm.pow 2) fun t => ?_
      refine pow_ne_zero 2 (norm_ne_zero_iff.mpr ?_)
      intro h
      have heq : unitCirclePt t = z := sub_eq_zero.mp h
      have h1 := norm_unitCirclePt t
      rw [heq] at h1
      linarith
    have hint : IntegrableOn (fun t : ℝ => (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2) K volume :=
      (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set K_subset_Icc
    have hK_fin : volume K ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.ofReal_ne_top (r := 2 * Real.pi))
        (by rw [← sub_zero (2 * Real.pi), ← Real.volume_Icc]; exact measure_mono K_subset_Icc)
    have hint_le :
        ∫ t in K, (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2 ≤
          (volume K).toReal * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2) := by
      calc
        ∫ t in K, (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2
          ≤ ∫ _ in K, ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2) :=
            setIntegral_mono_on hint (integrableOn_const hK_fin) measurableSet_K hpt
        _ = (volume K).toReal * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2) := by
            rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real]
    have hnonneg : 0 ≤ (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 :=
      div_nonneg (by nlinarith [norm_nonneg z]) (by positivity)
    calc
      (1 / (2 * Real.pi)) * ∫ t in K, (1 - ‖z‖ ^ 2) / ‖unitCirclePt t - z‖ ^ 2
        ≤ (1 / (2 * Real.pi)) * ((volume K).toReal * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ ≤ (1 / (2 * Real.pi)) * ((2 * Real.pi) * ((1 - ‖z‖ ^ 2) / (δ / 2) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right volume_K_toReal_le hnonneg) (by positivity)
      _ = (1 - ‖z‖ ^ 2) / (δ / 2) ^ 2 := by
          have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
          field_simp

/-- The boundary in `OnePoint ℂ` of the open unit disk equals `OnePoint.some '' S^1`. -/
private lemma frontier_ball_onePoint :
    frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 := by
  have hopen_img : IsOpen ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1) :=
    OnePoint.isOpenEmbedding_coe.isOpenMap _ Metric.isOpen_ball
  have hint : interior ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1 :=
    hopen_img.interior_eq
  have hcl : closure ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1) =
      (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1 := by
    apply Subset.antisymm
    · have hclosed : IsClosed ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.closedBall (0 : ℂ) 1) :=
        ((isCompact_closedBall (0 : ℂ) 1).image OnePoint.continuous_coe).isClosed
      exact closure_minimal (image_mono Metric.ball_subset_closedBall) hclosed
    · rw [← closure_ball (0 : ℂ) one_ne_zero]
      exact image_closure_subset_closure_image OnePoint.continuous_coe
  rw [frontier, hcl, hint, ← image_sdiff OnePoint.coe_injective, Metric.closedBall_sdiff_ball]

/-- On finite boundary points `OnePoint.some w`, the `OnePoint` approach filter equals `nhdsWithin w U`. -/
private lemma comap_some_nhdsWithin (w : ℂ) (U : Set ℂ) :
    Filter.comap (OnePoint.some : ℂ → OnePoint ℂ)
      (nhdsWithin (OnePoint.some w) ((OnePoint.some : ℂ → OnePoint ℂ) '' U)) =
      nhdsWithin w U := by
  rw [nhdsWithin, Filter.comap_inf, Filter.comap_principal,
    OnePoint.coe_injective.preimage_image,
    ← OnePoint.isOpenEmbedding_coe.isInducing.nhds_eq_comap]
  rfl

/-- Density of `{unitCirclePt (theta n)}` (hence of `openCover ∩ S^1`) in the unit circle. -/
private lemma dense_theta_sphere (w : ℂ) (hw : w ∈ Metric.sphere (0 : ℂ) 1) :
    ∀ ε > 0, ∃ n : ℕ, ‖unitCirclePt (theta n) - w‖ < ε := by
  intro ε hε
  have hw_norm : ‖w‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hw
  have hw_eq : unitCirclePt (Complex.arg w) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw_norm, Complex.ofReal_one, one_mul] at h
    exact h
  set φ : ℝ := Int.fract (Complex.arg w / (2 * Real.pi)) * (2 * Real.pi)
  have hφ_eq : unitCirclePt φ = w := by
    rw [← hw_eq]
    unfold unitCirclePt φ
    have hfract : Int.fract (Complex.arg w / (2 * Real.pi)) =
        Complex.arg w / (2 * Real.pi) - ⌊Complex.arg w / (2 * Real.pi)⌋ := rfl
    rw [hfract]
    have hexp :
        (((Complex.arg w / (2 * Real.pi) - ⌊Complex.arg w / (2 * Real.pi)⌋) *
          (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (Complex.arg w : ℂ) * Complex.I +
          ((-(⌊Complex.arg w / (2 * Real.pi)⌋ : ℤ) : ℂ) * (2 * Real.pi * Complex.I)) := by
      have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      push_cast
      field_simp
      ring
    rw [hexp, Complex.exp_add, ← Int.cast_neg, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hcont_at : ContinuousAt unitCirclePt φ := continuous_unitCirclePt.continuousAt
  rcases Metric.continuousAt_iff.mp hcont_at ε hε with ⟨δ, hδ_pos, hδ⟩
  have hφ0 : 0 ≤ Int.fract (Complex.arg w / (2 * Real.pi)) := Int.fract_nonneg _
  have hφ1 : Int.fract (Complex.arg w / (2 * Real.pi)) < 1 := Int.fract_lt_one _
  set a : ℝ := Int.fract (Complex.arg w / (2 * Real.pi))
  set b : ℝ := min 1 (a + δ / (2 * Real.pi))
  have hab : a < b := lt_min hφ1 (by linarith [show 0 < δ / (2 * Real.pi) by positivity])
  rcases exists_rat_btwn hab with ⟨q, hqa, hqb⟩
  rcases ratSeq_surjective q with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hq0 : 0 ≤ (q : ℝ) := le_trans hφ0 (le_of_lt hqa)
  have hq1 : (q : ℝ) < 1 := lt_of_lt_of_le hqb (min_le_left _ _)
  have hfract_q : Int.fract (q : ℝ) = (q : ℝ) := Int.fract_eq_self.mpr ⟨hq0, hq1⟩
  have htheta_n : theta n = (q : ℝ) * (2 * Real.pi) := by
    unfold theta
    rw [hn, hfract_q]
  have hdist : dist (theta n) φ < δ := by
    rw [htheta_n, Real.dist_eq]
    have hdiff : (q : ℝ) * (2 * Real.pi) - φ = ((q : ℝ) - a) * (2 * Real.pi) := by
      dsimp [φ, a]; ring
    rw [hdiff, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
      abs_of_pos (by linarith : 0 < (q : ℝ) - a)]
    have hqb2 : (q : ℝ) < a + δ / (2 * Real.pi) := lt_of_lt_of_le hqb (min_le_right _ _)
    have hpi : 0 < 2 * Real.pi := by positivity
    calc
      ((q : ℝ) - a) * (2 * Real.pi) < (δ / (2 * Real.pi)) * (2 * Real.pi) :=
        mul_lt_mul_of_pos_right (by linarith) hpi
      _ = δ := div_mul_cancel₀ δ (ne_of_gt hpi)
  have := hδ hdist
  rwa [hφ_eq, dist_eq_norm] at this

end MO65911Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_65911.main) := by
  intro hmain
  open Set Filter Topology MeasureTheory MO65911Disproof in
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsConnected U :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  let B := frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' U)
  let f : B → ℝ := fun _ => 0
  have hf : Continuous f := continuous_const
  let D : Set B := {a : B | a.1 ∈ (OnePoint.some : ℂ → OnePoint ℂ) '' openCover}
  have hD_dense : Dense D := by
    rw [dense_iff_inter_open]
    intro s hs_open ⟨x, hxs⟩
    rcases isOpen_induced_iff.mp hs_open with ⟨V, hV_open, rfl⟩
    have hxB : x.1 ∈ (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 := by
      rw [← frontier_ball_onePoint]
      exact x.2
    rcases hxB with ⟨w, hw_sph, hwx⟩
    have hw_pre : w ∈ (OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' V := by
      change OnePoint.some w ∈ V
      rw [hwx]
      exact hxs
    have hpre_open : IsOpen ((OnePoint.some : ℂ → OnePoint ℂ) ⁻¹' V) :=
      hV_open.preimage OnePoint.continuous_coe
    rcases Metric.isOpen_iff.mp hpre_open w hw_pre with ⟨ε, hε_pos, hball_sub⟩
    rcases dense_theta_sphere w hw_sph ε hε_pos with ⟨n, hn⟩
    have hpt_sph : unitCirclePt (theta n) ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_unitCirclePt (theta n)
    have hpt_B : OnePoint.some (unitCirclePt (theta n)) ∈ B := by
      change OnePoint.some (unitCirclePt (theta n)) ∈
        frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1)
      rw [frontier_ball_onePoint]
      exact ⟨unitCirclePt (theta n), hpt_sph, rfl⟩
    have hpt_V : OnePoint.some (unitCirclePt (theta n)) ∈ V := by
      have hmem_ball : unitCirclePt (theta n) ∈ Metric.ball w ε := by
        rw [Metric.mem_ball, dist_eq_norm]
        exact hn
      exact hball_sub hmem_ball
    have hpt_open : unitCirclePt (theta n) ∈ openCover :=
      mem_iUnion.mpr ⟨n, Metric.mem_ball_self (rad_pos n)⟩
    refine ⟨⟨OnePoint.some (unitCirclePt (theta n)), hpt_B⟩, hpt_V, ?_⟩
    exact ⟨unitCirclePt (theta n), hpt_open, rfl⟩
  have hD_lim :
      ∀ a ∈ D,
        Filter.Tendsto u
          (Filter.comap OnePoint.some
            (nhdsWithin a.1 ((OnePoint.some : ℂ → OnePoint ℂ) '' U)))
          (nhds (f a)) := by
    intro a haD
    rcases haD with ⟨w, hw_open, hwa⟩
    have hw_sph : w ∈ Metric.sphere (0 : ℂ) 1 := by
      have haB : a.1 ∈ (OnePoint.some : ℂ → OnePoint ℂ) '' Metric.sphere (0 : ℂ) 1 := by
        rw [← frontier_ball_onePoint]
        exact a.2
      rcases haB with ⟨w', hw', hw'a⟩
      have heq : w = w' := OnePoint.coe_injective (hwa.trans hw'a.symm)
      rwa [heq]
    have hw_norm : ‖w‖ = 1 := by
      simpa [Metric.mem_sphere, dist_zero_right] using hw_sph
    rw [← hwa, comap_some_nhdsWithin w U]
    exact tendsto_u_zero_of_mem_openCover hw_norm hw_open
  have hall := hmain U hU_open hU_conn u harmonicOnNhd_u isBounded_u_image f hf D hD_dense hD_lim
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 2)
  have hr0 : ∀ n : ℕ, 0 ≤ r n := by
    intro n
    dsimp [r]
    have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hle : 1 / ((n : ℝ) + 2) ≤ 1 := div_le_one_of_le₀ h2 (by positivity)
    linarith
  have hr1 : ∀ n : ℕ, r n < 1 := by
    intro n
    dsimp [r]
    have : 0 < 1 / ((n : ℝ) + 2) := by positivity
    linarith
  have hr_lim : Tendsto r atTop (nhds 1) := by
    have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (nhds 0) := by
      have hadd : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      simpa [one_div, Function.comp_def] using tendsto_inv_atTop_zero.comp hadd
    simpa [r] using tendsto_const_nhds.sub hinv
  let F : ℕ → ℝ → ℝ := fun n t => u ((r n : ℂ) * unitCirclePt t)
  have hF_meas : ∀ n : ℕ,
      AEStronglyMeasurable (F n) (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) := by
    intro n
    have hcont : Continuous (F n) := by
      refine harmonicOnNhd_u.continuousOn.comp_continuous
        (continuous_const.mul continuous_unitCirclePt) fun t => ?_
      rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (hr0 n), norm_unitCirclePt, mul_one]
      exact hr1 n
    exact hcont.aestronglyMeasurable
  have hF_bound : ∀ n : ℕ,
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))), ‖F n t‖ ≤ (1 : ℝ) := by
    intro n
    refine ae_of_all _ fun t => ?_
    have hz : ‖(r n : ℂ) * unitCirclePt t‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 n),
        norm_unitCirclePt, mul_one]
      exact hr1 n
    rw [Real.norm_eq_abs, abs_of_nonneg (u_nonneg hz)]
    exact u_le_one hz
  have hF_lim :
      ∀ᵐ t ∂(volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))),
        Tendsto (fun n : ℕ => F n t) atTop (nhds 0) := by
    refine ae_of_all _ fun t => ?_
    have hw_sph : unitCirclePt t ∈ Metric.sphere (0 : ℂ) 1 := by
      rw [Metric.mem_sphere, dist_zero_right]
      exact norm_unitCirclePt t
    have haB : OnePoint.some (unitCirclePt t) ∈ B := by
      change OnePoint.some (unitCirclePt t) ∈
        frontier ((OnePoint.some : ℂ → OnePoint ℂ) '' Metric.ball (0 : ℂ) 1)
      rw [frontier_ball_onePoint]
      exact ⟨unitCirclePt t, hw_sph, rfl⟩
    have hlim_a := hall ⟨OnePoint.some (unitCirclePt t), haB⟩
    rw [comap_some_nhdsWithin (unitCirclePt t) U] at hlim_a
    have hseq : Tendsto (fun n : ℕ => (r n : ℂ) * unitCirclePt t) atTop
        (nhdsWithin (unitCirclePt t) U) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun n => ?_⟩
      · have h1 : Tendsto (fun n : ℕ => (r n : ℂ)) atTop (nhds (1 : ℂ)) := by
          simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hr_lim
        simpa using h1.mul_const (unitCirclePt t)
      · rw [Metric.mem_ball, dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (hr0 n), norm_unitCirclePt, mul_one]
        exact hr1 n
    exact hlim_a.comp hseq
  have hbound_int :
      Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Icc (0 : ℝ) (2 * Real.pi))) :=
    integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
  have hint_lim :=
    MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ : ℝ => (1 : ℝ))
      hF_meas hbound_int hF_bound hF_lim
  simp only [integral_zero] at hint_lim
  have hconst : (fun n : ℕ => ∫ t in Set.Icc (0 : ℝ) (2 * Real.pi), F n t) =
      fun _ => (volume K).toReal := by
    funext n
    exact integral_u_circle (hr0 n) (hr1 n)
  rw [hconst] at hint_lim
  have hzero : (volume K).toReal = 0 := tendsto_nhds_unique tendsto_const_nhds hint_lim
  linarith [volume_K_pos]
