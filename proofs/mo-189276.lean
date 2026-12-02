import OMAStatements.S_mo_189276

open MeasureTheory Filter
open scoped Topology

section Proof

private lemma hasDerivAt_abs_rpow_mul_self {p t : ℝ} (hp : 2 < p) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 2) * y) ((p - 1) * |t| ^ (p - 2)) t := by
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hfn : (fun y : ℝ => |y| ^ (p - 2) * y) =ᶠ[𝓝 t] fun y => -((-y) ^ (p - 1)) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      have hny : 0 < -y := neg_pos.mpr hy
      rw [abs_of_neg hy]
      calc (-y) ^ (p - 2) * y
          = -((-y) ^ (p - 2) * (-y)) := by ring
        _ = -((-y) ^ ((p - 2) + 1)) := by rw [← Real.rpow_add_one hny.ne']
        _ = -((-y) ^ (p - 1)) := by ring_nf
    have hd : HasDerivAt (fun y : ℝ => -((-y) ^ (p - 1))) ((p - 1) * |t| ^ (p - 2)) t := by
      have hneg : HasDerivAt (fun y : ℝ => -y) (-1) t := (hasDerivAt_id t).neg
      have hpow : HasDerivAt (fun y : ℝ => (-y) ^ (p - 1))
          (-1 * (p - 1) * (-t) ^ ((p - 1) - 1)) t :=
        hneg.rpow_const (Or.inl (neg_pos.mpr hlt).ne')
      have hval : -(-1 * (p - 1) * (-t) ^ ((p - 1) - 1)) = (p - 1) * |t| ^ (p - 2) := by
        rw [abs_of_neg hlt]
        have heq : (p - 1) - 1 = p - 2 := by ring
        rw [heq]
        ring
      exact hval ▸ hpow.neg
    exact hd.congr_of_eventuallyEq hfn
  · have hp2 : p - 2 ≠ 0 := by linarith
    have hzero : (p - 1) * |(0 : ℝ)| ^ (p - 2) = 0 := by
      rw [abs_zero, Real.zero_rpow hp2, mul_zero]
    rw [hzero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous (fun y : ℝ => |y| ^ (p - 2)) :=
      continuous_abs.rpow_const (fun _ => Or.inr (by linarith))
    have htend0 : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp2] using hcont.tendsto (0 : ℝ)
    have htend : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝[≠] 0) (𝓝 0) :=
      htend0.mono_left nhdsWithin_le_nhds
    refine htend.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hy
    simp only [slope_def_module, sub_zero, abs_zero, Real.zero_rpow hp2, mul_zero, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ hy, mul_one]
  · have hfn : (fun y : ℝ => |y| ^ (p - 2) * y) =ᶠ[𝓝 t] fun y => y ^ (p - 1) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      rw [abs_of_pos hy, ← Real.rpow_add_one hy.ne']
      ring_nf
    have hd : HasDerivAt (fun y : ℝ => y ^ (p - 1)) ((p - 1) * |t| ^ (p - 2)) t := by
      have hpow := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl hgt.ne')
      have hval : (p - 1) * t ^ ((p - 1) - 1) = (p - 1) * |t| ^ (p - 2) := by
        rw [abs_of_pos hgt]
        have heq : (p - 1) - 1 = p - 2 := by ring
        rw [heq]
      exact hval ▸ hpow
    exact hd.congr_of_eventuallyEq hfn

private lemma intervalIntegral_abs_sin_mul_rpow (k : ℕ) (hk : 1 ≤ k) {p : ℝ} (hp : 0 ≤ p) :
    (∫ x in (0 : ℝ)..1, |Real.sin ((k : ℝ) * Real.pi * x)| ^ p) =
      ∫ y in (0 : ℝ)..1, |Real.sin (Real.pi * y)| ^ p := by
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hsub : (∫ x in (0 : ℝ)..1, |Real.sin ((k : ℝ) * Real.pi * x)| ^ p) =
      (k : ℝ)⁻¹ * ∫ y in (0 : ℝ)..(k : ℝ), |Real.sin (Real.pi * y)| ^ p := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun y : ℝ => |Real.sin (Real.pi * y)| ^ p) hkpos.ne' (a := (0 : ℝ)) (b := 1)
    simp only [smul_eq_mul, mul_zero, mul_one] at hcomp
    convert hcomp using 1
    refine intervalIntegral.integral_congr fun x _ => ?_
    ring_nf
  have hper : ∀ m : ℕ, (∫ y in (0 : ℝ)..(m : ℝ), |Real.sin (Real.pi * y)| ^ p) =
      (m : ℝ) * ∫ y in (0 : ℝ)..1, |Real.sin (Real.pi * y)| ^ p := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hint1 : IntervalIntegrable (fun y : ℝ => |Real.sin (Real.pi * y)| ^ p) volume 0 (m : ℝ) :=
        ((continuous_abs.comp (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).rpow_const
            (fun _ => Or.inr hp)).continuousOn.intervalIntegrable
      have hint2 : IntervalIntegrable (fun y : ℝ => |Real.sin (Real.pi * y)| ^ p) volume
          (m : ℝ) ((m : ℝ) + 1) :=
        ((continuous_abs.comp (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))).rpow_const
            (fun _ => Or.inr hp)).continuousOn.intervalIntegrable
      have hsplit : (∫ y in (0 : ℝ)..((m + 1 : ℕ) : ℝ), |Real.sin (Real.pi * y)| ^ p) =
          (∫ y in (0 : ℝ)..(m : ℝ), |Real.sin (Real.pi * y)| ^ p) +
            ∫ y in (m : ℝ)..((m : ℝ) + 1), |Real.sin (Real.pi * y)| ^ p := by
        rw [Nat.cast_add, Nat.cast_one]
        exact (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
      have hshift : (∫ y in (m : ℝ)..((m : ℝ) + 1), |Real.sin (Real.pi * y)| ^ p) =
          ∫ y in (0 : ℝ)..1, |Real.sin (Real.pi * y)| ^ p := by
        have hcomp := intervalIntegral.integral_comp_add_right
          (fun y : ℝ => |Real.sin (Real.pi * y)| ^ p) (m : ℝ) (a := (0 : ℝ)) (b := 1)
        rw [zero_add, add_comm 1 (m : ℝ)] at hcomp
        rw [← hcomp]
        refine intervalIntegral.integral_congr fun y _ => ?_
        have hsin : |Real.sin (Real.pi * (y + (m : ℝ)))| = |Real.sin (Real.pi * y)| := by
          have hexp : Real.pi * (y + (m : ℝ)) = Real.pi * y + m * Real.pi := by ring
          rw [hexp, Real.sin_add_nat_mul_pi, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
        rw [hsin]
      rw [hsplit, ih, hshift]
      push_cast
      ring
  rw [hsub, hper k, ← mul_assoc, inv_mul_cancel₀ hkpos.ne', one_mul]

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_189276.main := by
  intro p s hp hs M ε hM hε
  let α : ℝ := (p - 2) / (2 * (p - 1))
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hα_pos : 0 < α := div_pos hp2 (mul_pos (by norm_num) hp1)
  have hα_lt_half : α < 1 / 2 := by
    have hlt : p - 2 < p - 1 := by linarith
    calc α = (p - 2) / (2 * (p - 1)) := rfl
      _ < (p - 1) / (2 * (p - 1)) := div_lt_div_of_pos_right hlt (mul_pos (by norm_num) hp1)
      _ = 1 / 2 := by field_simp [hp1.ne']
  have hα_neg2 : 0 < 2 - α := by linarith
  let c₀ : ℝ := ∫ y in (0 : ℝ)..1, |Real.sin (Real.pi * y)| ^ p
  have hc₀_pos : 0 < c₀ := by
    refine intervalIntegral.integral_pos (a := (0 : ℝ)) (b := 1) zero_lt_one ?_ ?_ ?_
    · exact ((continuous_abs.comp (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).rpow_const
          (fun _ => Or.inr (by linarith))).continuousOn
    · intro y _
      exact Real.rpow_nonneg (abs_nonneg _) _
    · refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_⟩
      have harg : Real.pi * (1 / 2 : ℝ) = Real.pi / 2 := by ring
      rw [harg, Real.sin_pi_div_two, abs_one, Real.one_rpow]
      norm_num
  let CΔ : ℝ := (p - 1) * Real.pi ^ (p - 2) * Real.pi ^ 2
  have hCΔ_pos : 0 < CΔ :=
    mul_pos (mul_pos hp1 (Real.rpow_pos_of_pos Real.pi_pos _)) (sq_pos_of_pos Real.pi_pos)
  have htend_Δ : Tendsto (fun k : ℕ => CΔ * (k : ℝ) ^ (-((p - 2) / 2))) atTop (nhds 0) := by
    have hpow := (tendsto_rpow_neg_atTop (half_pos hp2)).comp tendsto_natCast_atTop_atTop
    simpa using hpow.const_mul CΔ
  have htend_u : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(2 - α))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hα_neg2).comp tendsto_natCast_atTop_atTop
  have htend_u'' : Tendsto
      (fun k : ℕ => Real.pi ^ 2 * (k : ℝ) ^ α * c₀ ^ (1 / p)) atTop atTop := by
    have hpow := (tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop
    have hc : 0 < Real.pi ^ 2 * c₀ ^ (1 / p) :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hc₀_pos _)
    have hmul := hpow.const_mul_atTop hc
    refine hmul.congr fun k => ?_
    dsimp only [Function.comp_apply]
    ring
  have hev1 : ∀ᶠ k : ℕ in atTop, CΔ * (k : ℝ) ^ (-((p - 2) / 2)) < ε :=
    htend_Δ.eventually (Iio_mem_nhds hε)
  have hev2 : ∀ᶠ k : ℕ in atTop, (k : ℝ) ^ (-(2 - α)) < ε :=
    htend_u.eventually (Iio_mem_nhds hε)
  have hev3 : ∀ᶠ k : ℕ in atTop, M < Real.pi ^ 2 * (k : ℝ) ^ α * c₀ ^ (1 / p) :=
    htend_u''.eventually (eventually_gt_atTop M)
  have hev4 : ∀ᶠ k : ℕ in atTop, 1 ≤ k := eventually_ge_atTop 1
  obtain ⟨k, hk1, hk2, hk3, hk4⟩ := (hev1.and (hev2.and (hev3.and hev4))).exists
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk4
  let u : ℝ → ℝ := fun x => (k : ℝ) ^ (α - 2) * Real.sin ((k : ℝ) * Real.pi * x)
  have hu_cd : ContDiff ℝ ⊤ u :=
    contDiff_const.mul ((contDiff_const.mul contDiff_id).sin)
  have hu0 : u 0 = 0 := by simp [u]
  have hu1 : u 1 = 0 := by
    have harg : (k : ℝ) * Real.pi * 1 = k * Real.pi := by ring
    simp [u, harg, Real.sin_nat_mul_pi]
  have hderiv1 : ∀ x : ℝ,
      deriv u x = Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x) := by
    intro x
    have harg : HasDerivAt (fun y : ℝ => (k : ℝ) * Real.pi * y) ((k : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
    have hsin : HasDerivAt u ((k : ℝ) ^ (α - 2) * (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))) x :=
      (harg.sin).const_mul ((k : ℝ) ^ (α - 2))
    have hval : (k : ℝ) ^ (α - 2) * (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi)) =
        Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x) := by
      have hkpow : (k : ℝ) ^ (α - 2) * (k : ℝ) = (k : ℝ) ^ (α - 1) := by
        rw [← Real.rpow_add_one hkpos.ne']
        ring_nf
      calc (k : ℝ) ^ (α - 2) * (Real.cos ((k : ℝ) * Real.pi * x) * ((k : ℝ) * Real.pi))
          = Real.pi * ((k : ℝ) ^ (α - 2) * (k : ℝ)) * Real.cos ((k : ℝ) * Real.pi * x) := by ring
        _ = Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x) := by rw [hkpow]
    exact (hval ▸ hsin).deriv
  have hderiv2 : ∀ x : ℝ,
      deriv (deriv u) x = -(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x) := by
    intro x
    have hfn : deriv u = fun y => Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * y) :=
      funext hderiv1
    rw [hfn]
    have harg : HasDerivAt (fun y : ℝ => (k : ℝ) * Real.pi * y) ((k : ℝ) * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul ((k : ℝ) * Real.pi)
    have hcos := (harg.cos).const_mul (Real.pi * (k : ℝ) ^ (α - 1))
    have hval : Real.pi * (k : ℝ) ^ (α - 1) * (-(Real.sin ((k : ℝ) * Real.pi * x)) * ((k : ℝ) * Real.pi)) =
        -(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x) := by
      have hkpow : (k : ℝ) ^ (α - 1) * (k : ℝ) = (k : ℝ) ^ α := by
        rw [← Real.rpow_add_one hkpos.ne']
        ring_nf
      calc Real.pi * (k : ℝ) ^ (α - 1) * (-(Real.sin ((k : ℝ) * Real.pi * x)) * ((k : ℝ) * Real.pi))
          = -(Real.pi ^ 2 * ((k : ℝ) ^ (α - 1) * (k : ℝ))) * Real.sin ((k : ℝ) * Real.pi * x) := by ring
        _ = -(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x) := by rw [hkpow]
    exact (hval ▸ hcos).deriv
  have hΔp : ∀ x : ℝ,
      deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x =
        (p - 1) * |deriv u x| ^ (p - 2) * deriv (deriv u) x := by
    intro x
    have hd1 : HasDerivAt (deriv u) (deriv (deriv u) x) x := by
      have hfn : deriv u = fun y => Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * y) :=
        funext hderiv1
      have hcd1 : ContDiff ℝ 1 (deriv u) := by
        rw [hfn]
        exact contDiff_const.mul ((contDiff_const.mul contDiff_id).cos)
      exact (hcd1.differentiable (by norm_num)).differentiableAt.hasDerivAt
    have hcomp := (hasDerivAt_abs_rpow_mul_self (t := deriv u x) hp).comp x hd1
    simpa [Function.comp_def, mul_assoc] using hcomp.deriv
  refine ⟨u, hu_cd, hu0, hu1, ?_, ?_, ?_⟩
  · have hbound : ∀ x : ℝ,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ≤
          CΔ * (k : ℝ) ^ (-((p - 2) / 2)) := by
      intro x
      rw [hΔp x, hderiv1 x, hderiv2 x]
      have h1 : |Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x)| ≤
          Real.pi * (k : ℝ) ^ (α - 1) := by
        rw [abs_mul, abs_of_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hkpos _))]
        exact mul_le_of_le_one_right (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hkpos _)).le
          (Real.abs_cos_le_one _)
      have h2 : |-(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x)| ≤
          Real.pi ^ 2 * (k : ℝ) ^ α := by
        rw [abs_mul, abs_neg, abs_of_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _))]
        exact mul_le_of_le_one_right
          (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _)).le
          (Real.abs_sin_le_one _)
      have h3 : |Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x)| ^ (p - 2) ≤
          (Real.pi * (k : ℝ) ^ (α - 1)) ^ (p - 2) :=
        Real.rpow_le_rpow (abs_nonneg _) h1 hp2.le
      calc |(p - 1) * |Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x)| ^ (p - 2) *
            (-(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x))|
          = (p - 1) * |Real.pi * (k : ℝ) ^ (α - 1) * Real.cos ((k : ℝ) * Real.pi * x)| ^ (p - 2) *
              |-(Real.pi ^ 2 * (k : ℝ) ^ α) * Real.sin ((k : ℝ) * Real.pi * x)| := by
            rw [abs_mul, abs_mul, abs_of_pos hp1,
              abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        _ ≤ (p - 1) * (Real.pi * (k : ℝ) ^ (α - 1)) ^ (p - 2) * (Real.pi ^ 2 * (k : ℝ) ^ α) := by
            gcongr
        _ = CΔ * (k : ℝ) ^ (-((p - 2) / 2)) := by
            rw [Real.mul_rpow Real.pi_pos.le (Real.rpow_pos_of_pos hkpos _).le,
              ← Real.rpow_mul hkpos.le]
            have hexp : (α - 1) * (p - 2) + α = -((p - 2) / 2) := by
              dsimp only [α]
              field_simp [hp1.ne']
              ring
            calc (p - 1) * (Real.pi ^ (p - 2) * (k : ℝ) ^ ((α - 1) * (p - 2))) *
                  (Real.pi ^ 2 * (k : ℝ) ^ α)
                = CΔ * ((k : ℝ) ^ ((α - 1) * (p - 2)) * (k : ℝ) ^ α) := by
                  simp only [CΔ]
                  ring
              _ = CΔ * (k : ℝ) ^ ((α - 1) * (p - 2) + α) := by
                  rw [← Real.rpow_add hkpos]
              _ = CΔ * (k : ℝ) ^ (-((p - 2) / 2)) := by rw [hexp]
    let B : ℝ := CΔ * (k : ℝ) ^ (-((p - 2) / 2))
    have hB_pos : 0 ≤ B := (mul_pos hCΔ_pos (Real.rpow_pos_of_pos hkpos _)).le
    have hint1 : IntervalIntegrable
        (fun x => |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) volume 0 1 := by
      have hcont : Continuous (fun x => |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) := by
        simp_rw [hΔp, hderiv1, hderiv2]
        exact (continuous_abs.comp ((continuous_const.mul ((continuous_abs.comp
          (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).rpow_const
            (fun _ => Or.inr hp2.le))).mul
          (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))).rpow_const
          (fun _ => Or.inr (by norm_num))
      exact hcont.continuousOn.intervalIntegrable
    have hmono : (∫ x in (0 : ℝ)..1,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) ≤ B ^ (2 : ℝ) := by
      have hle := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one hint1
        intervalIntegrable_const (fun x _ => Real.rpow_le_rpow (abs_nonneg _) (hbound x) (by norm_num))
      simpa using hle
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ) :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hrpow : (∫ x in (0 : ℝ)..1,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ B := by
      calc (∫ x in (0 : ℝ)..1,
            |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
          ≤ (B ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow hnonneg hmono (by norm_num)
        _ = B ^ ((2 : ℝ) * (1 / 2 : ℝ)) := (Real.rpow_mul hB_pos 2 (1 / 2)).symm
        _ = B := by norm_num
    exact lt_of_le_of_lt hrpow hk1
  · let Bu : ℝ := (k : ℝ) ^ (-(2 - α))
    have hBu_pos : 0 ≤ Bu := (Real.rpow_pos_of_pos hkpos _).le
    have hbu : ∀ x : ℝ, |u x| ≤ Bu := by
      intro x
      have hexp : α - 2 = -(2 - α) := by ring
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hkpos _)]
      calc (k : ℝ) ^ (α - 2) * |Real.sin ((k : ℝ) * Real.pi * x)|
          ≤ (k : ℝ) ^ (α - 2) := mul_le_of_le_one_right (Real.rpow_pos_of_pos hkpos _).le
            (Real.abs_sin_le_one _)
        _ = Bu := by rw [hexp]
    have hint_u : IntervalIntegrable (fun x => |u x| ^ s) volume 0 1 :=
      ((continuous_abs.comp (hu_cd.continuous)).rpow_const
        (fun _ => Or.inr (by linarith))).continuousOn.intervalIntegrable
    have hmono : (∫ x in (0 : ℝ)..1, |u x| ^ s) ≤ Bu ^ s := by
      have hle := intervalIntegral.integral_mono_on (a := (0 : ℝ)) (b := 1) zero_le_one hint_u
        intervalIntegrable_const (fun x _ => Real.rpow_le_rpow (abs_nonneg _) (hbu x) (by linarith))
      simpa using hle
    have hnonneg : 0 ≤ ∫ x in (0 : ℝ)..1, |u x| ^ s :=
      intervalIntegral.integral_nonneg zero_le_one (fun x _ => Real.rpow_nonneg (abs_nonneg _) _)
    have hs0 : s ≠ 0 := by linarith
    have hrpow : (∫ x in (0 : ℝ)..1, |u x| ^ s) ^ (1 / s) ≤ Bu := by
      calc (∫ x in (0 : ℝ)..1, |u x| ^ s) ^ (1 / s)
          ≤ (Bu ^ s) ^ (1 / s) := Real.rpow_le_rpow hnonneg hmono (div_nonneg zero_le_one (by linarith))
        _ = Bu ^ (s * (1 / s)) := (Real.rpow_mul hBu_pos s (1 / s)).symm
        _ = Bu := by simp [hs0]
    exact lt_of_le_of_lt hrpow hk2
  · have heq : (∫ x in (0 : ℝ)..1, |deriv (deriv u) x| ^ p) =
        (Real.pi ^ 2 * (k : ℝ) ^ α) ^ p * c₀ := by
      have hfn : (fun x : ℝ => |deriv (deriv u) x| ^ p) =
          fun x => (Real.pi ^ 2 * (k : ℝ) ^ α) ^ p * |Real.sin ((k : ℝ) * Real.pi * x)| ^ p := by
        ext x
        rw [hderiv2 x, abs_mul, abs_neg,
          abs_of_pos (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _)),
          Real.mul_rpow (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _)).le
            (abs_nonneg _)]
      rw [hfn, intervalIntegral.integral_const_mul, intervalIntegral_abs_sin_mul_rpow k hk4 (by linarith)]
    rw [heq, Real.mul_rpow (Real.rpow_nonneg
        (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _)).le _) hc₀_pos.le,
      ← Real.rpow_mul (mul_pos (sq_pos_of_pos Real.pi_pos) (Real.rpow_pos_of_pos hkpos _)).le]
    have hp0 : p ≠ 0 := by linarith
    simpa [hp0] using hk3
