import OMAStatements.S_mo_34671

/-!
Proof of the monotonicity part of MathOverflow 34671:
The unique positive solution `D(r)` to
`(p₁ * s₁ ^ r) ^ (D / (r + D)) + (p₂ * s₂ ^ r) ^ (D / (r + D)) = 1`
is differentiable on `(0, ∞)` and satisfies `0 ≤ deriv D r`.
-/

namespace OMA.P_mo_34671

private noncomputable def g (s₁ s₂ p₁ p₂ r t : ℝ) : ℝ :=
  (p₁ * s₁ ^ r) ^ t + (p₂ * s₂ ^ r) ^ t

private noncomputable def F (s₁ s₂ p₁ p₂ r d : ℝ) : ℝ :=
  g s₁ s₂ p₁ p₂ r (d / (r + d))

private noncomputable def Fr (s₁ s₂ p₁ p₂ r d : ℝ) : ℝ :=
  (p₁ * s₁ ^ r) ^ (d / (r + d)) * (d * (d * Real.log s₁ - Real.log p₁) / (r + d) ^ 2) +
  (p₂ * s₂ ^ r) ^ (d / (r + d)) * (d * (d * Real.log s₂ - Real.log p₂) / (r + d) ^ 2)

private noncomputable def Fd (s₁ s₂ p₁ p₂ r d : ℝ) : ℝ :=
  (p₁ * s₁ ^ r) ^ (d / (r + d)) * (r * (Real.log p₁ + r * Real.log s₁) / (r + d) ^ 2) +
  (p₂ * s₂ ^ r) ^ (d / (r + d)) * (r * (Real.log p₂ + r * Real.log s₂) / (r + d) ^ 2)

private lemma base_pos {s p r : ℝ} (hs₀ : 0 < s) (hp₀ : 0 < p) : 0 < p * s ^ r :=
  mul_pos hp₀ (Real.rpow_pos_of_pos hs₀ r)

private lemma base_lt_one {s p r : ℝ} (hs₀ : 0 < s) (hs₁ : s < 1)
    (hp₀ : 0 < p) (hp₁ : p < 1) (hr : 0 < r) : p * s ^ r < 1 := by
  have hsr : s ^ r < 1 := Real.rpow_lt_one hs₀.le hs₁ hr
  nlinarith

private lemma g_strictAnti {s₁ s₂ p₁ p₂ r : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1)
    (hs₂₀ : 0 < s₂) (hs₂₁ : s₂ < 1)
    (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂) (hp : p₁ + p₂ = 1) (hr : 0 < r) :
    StrictAnti (g s₁ s₂ p₁ p₂ r) := by
  intro t₁ t₂ ht
  have hp₁₁ : p₁ < 1 := by linarith
  have hp₂₁ : p₂ < 1 := by linarith
  have hb₁₀ : 0 < p₁ * s₁ ^ r := base_pos hs₁₀ hp₁₀
  have hb₁₁ : p₁ * s₁ ^ r < 1 := base_lt_one hs₁₀ hs₁₁ hp₁₀ hp₁₁ hr
  have hb₂₀ : 0 < p₂ * s₂ ^ r := base_pos hs₂₀ hp₂₀
  have hb₂₁ : p₂ * s₂ ^ r < 1 := base_lt_one hs₂₀ hs₂₁ hp₂₀ hp₂₁ hr
  exact add_lt_add
    (Real.rpow_lt_rpow_of_exponent_gt hb₁₀ hb₁₁ ht)
    (Real.rpow_lt_rpow_of_exponent_gt hb₂₀ hb₂₁ ht)

private lemma F_strictAnti_in_d {s₁ s₂ p₁ p₂ r : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1)
    (hs₂₀ : 0 < s₂) (hs₂₁ : s₂ < 1)
    (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂) (hp : p₁ + p₂ = 1) (hr : 0 < r) :
    StrictAntiOn (F s₁ s₂ p₁ p₂ r) (Set.Ioi 0) := by
  intro d₁ hd₁ d₂ hd₂ hd
  have h1 : 0 < r + d₁ := add_pos hr hd₁
  have h2 : 0 < r + d₂ := add_pos hr hd₂
  have hfrac : d₁ / (r + d₁) < d₂ / (r + d₂) := by
    rw [div_lt_div_iff₀ h1 h2]
    nlinarith [Set.mem_Ioi.mp hd₁, Set.mem_Ioi.mp hd₂]
  exact g_strictAnti hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr hfrac

private lemma exists_unique_sol {s₁ s₂ p₁ p₂ r : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1)
    (hs₂₀ : 0 < s₂) (hs₂₁ : s₂ < 1)
    (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂) (hp : p₁ + p₂ = 1) (hr : 0 < r) :
    ∃ d > 0, F s₁ s₂ p₁ p₂ r d = 1 := by
  have hb₁₀ : 0 < p₁ * s₁ ^ r := base_pos hs₁₀ hp₁₀
  have hb₂₀ : 0 < p₂ * s₂ ^ r := base_pos hs₂₀ hp₂₀
  have hcont : Continuous (g s₁ s₂ p₁ p₂ r) :=
    (Continuous.rpow continuous_const continuous_id (fun _ => Or.inl hb₁₀.ne')).add
      (Continuous.rpow continuous_const continuous_id (fun _ => Or.inl hb₂₀.ne'))
  have hg0 : g s₁ s₂ p₁ p₂ r 0 = 2 := by simp [g]; norm_num
  have hg1 : g s₁ s₂ p₁ p₂ r 1 < 1 := by
    simp only [g, Real.rpow_one]
    have hsr₁ : s₁ ^ r < 1 := Real.rpow_lt_one hs₁₀.le hs₁₁ hr
    have hsr₂ : s₂ ^ r < 1 := Real.rpow_lt_one hs₂₀.le hs₂₁ hr
    nlinarith
  have hmem : (1 : ℝ) ∈ Set.Icc (g s₁ s₂ p₁ p₂ r 1) (g s₁ s₂ p₁ p₂ r 0) := by
    constructor <;> linarith
  rcases intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1) hcont.continuousOn hmem with
    ⟨t, htI, hgt⟩
  have ht0 : 0 < t := by
    rcases eq_or_lt_of_le htI.1 with rfl | ht_pos
    · linarith
    · exact ht_pos
  have ht1 : t < 1 := by
    rcases eq_or_lt_of_le htI.2 with rfl | ht_lt
    · linarith
    · exact ht_lt
  refine ⟨r * t / (1 - t), div_pos (mul_pos hr ht0) (sub_pos.mpr ht1), ?_⟩
  have h1t : 1 - t ≠ 0 := sub_ne_zero.mpr ht1.ne'
  have hden : r + r * t / (1 - t) ≠ 0 := by positivity
  have hexp : r * t / (1 - t) / (r + r * t / (1 - t)) = t := by
    field_simp
    ring
  simpa only [F, hexp] using hgt

private lemma F_continuousAt_in_r {s₁ s₂ p₁ p₂ r₀ d : ℝ}
    (hs₁₀ : 0 < s₁) (hs₂₀ : 0 < s₂) (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂)
    (hr₀ : 0 < r₀) (hd : 0 < d) :
    ContinuousAt (fun r => F s₁ s₂ p₁ p₂ r d) r₀ := by
  have hb₁ : ContinuousAt (fun r => p₁ * s₁ ^ r) r₀ :=
    continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl hs₁₀.ne'))
  have hb₂ : ContinuousAt (fun r => p₂ * s₂ ^ r) r₀ :=
    continuousAt_const.mul (continuousAt_const.rpow continuousAt_id (Or.inl hs₂₀.ne'))
  have hexp : ContinuousAt (fun r => d / (r + d)) r₀ :=
    continuousAt_const.div (continuousAt_id.add continuousAt_const) (by linarith)
  exact (hb₁.rpow hexp (Or.inl (base_pos hs₁₀ hp₁₀).ne')).add
    (hb₂.rpow hexp (Or.inl (base_pos hs₂₀ hp₂₀).ne'))

private lemma hasDerivAt_term_r {s p r₀ d : ℝ} (hs₀ : 0 < s) (hp₀ : 0 < p)
    (hr₀ : 0 < r₀) (hd : 0 < d) :
    HasDerivAt (fun r => (p * s ^ r) ^ (d / (r + d)))
      ((p * s ^ r₀) ^ (d / (r₀ + d)) * (d * (d * Real.log s - Real.log p) / (r₀ + d) ^ 2)) r₀ := by
  have h_eq : ∀ᶠ r in nhds r₀,
      (p * s ^ r) ^ (d / (r + d)) =
        Real.exp ((d * Real.log p + d * Real.log s * r) / (r + d)) := by
    filter_upwards with r
    rw [Real.rpow_def_of_pos (base_pos hs₀ hp₀), Real.log_mul hp₀.ne' (Real.rpow_pos_of_pos hs₀ r).ne',
      Real.log_rpow hs₀]
    ring_nf
  have hnum : HasDerivAt (fun r => d * Real.log p + d * Real.log s * r) (d * Real.log s) r₀ := by
    have h : HasDerivAt (fun r => d * Real.log p + d * Real.log s * r)
        (0 + (0 * r₀ + d * Real.log s * 1)) r₀ :=
      (hasDerivAt_const r₀ (d * Real.log p)).add
        ((hasDerivAt_const r₀ (d * Real.log s)).mul (hasDerivAt_id' r₀))
    simpa using h
  have hden : HasDerivAt (fun r => r + d) 1 r₀ :=
    (hasDerivAt_id r₀).add_const d
  have hdiv := hnum.div hden (by linarith : r₀ + d ≠ 0)
  have hexp : HasDerivAt (fun r => Real.exp ((d * Real.log p + d * Real.log s * r) / (r + d)))
      (Real.exp ((d * Real.log p + d * Real.log s * r₀) / (r₀ + d)) *
        ((d * Real.log s * (r₀ + d) - (d * Real.log p + d * Real.log s * r₀) * 1) /
          (r₀ + d) ^ 2)) r₀ := hdiv.exp
  have hval : Real.exp ((d * Real.log p + d * Real.log s * r₀) / (r₀ + d)) =
      (p * s ^ r₀) ^ (d / (r₀ + d)) := by
    rw [Real.rpow_def_of_pos (base_pos hs₀ hp₀), Real.log_mul hp₀.ne' (Real.rpow_pos_of_pos hs₀ r₀).ne',
      Real.log_rpow hs₀]
    ring_nf
  have hslope :
      (d * Real.log s * (r₀ + d) - (d * Real.log p + d * Real.log s * r₀) * 1) / (r₀ + d) ^ 2 =
        d * (d * Real.log s - Real.log p) / (r₀ + d) ^ 2 := by
    ring
  rw [hval, hslope] at hexp
  exact hexp.congr_of_eventuallyEq h_eq

private lemma hasDerivAt_F_r {s₁ s₂ p₁ p₂ r₀ d : ℝ}
    (hs₁₀ : 0 < s₁) (hs₂₀ : 0 < s₂) (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂)
    (hr₀ : 0 < r₀) (hd : 0 < d) :
    HasDerivAt (fun r => F s₁ s₂ p₁ p₂ r d) (Fr s₁ s₂ p₁ p₂ r₀ d) r₀ :=
  (hasDerivAt_term_r hs₁₀ hp₁₀ hr₀ hd).add (hasDerivAt_term_r hs₂₀ hp₂₀ hr₀ hd)

private lemma hasDerivAt_term_d {s p r d₀ : ℝ} (hs₀ : 0 < s) (hp₀ : 0 < p)
    (hr : 0 < r) (hd₀ : 0 < d₀) :
    HasDerivAt (fun d => (p * s ^ r) ^ (d / (r + d)))
      ((p * s ^ r) ^ (d₀ / (r + d₀)) * (r * (Real.log p + r * Real.log s) / (r + d₀) ^ 2)) d₀ := by
  have h_eq : ∀ᶠ d in nhds d₀,
      (p * s ^ r) ^ (d / (r + d)) =
        Real.exp (((Real.log p + r * Real.log s) * d) / (r + d)) := by
    filter_upwards with d
    rw [Real.rpow_def_of_pos (base_pos hs₀ hp₀), Real.log_mul hp₀.ne' (Real.rpow_pos_of_pos hs₀ r).ne',
      Real.log_rpow hs₀]
    ring_nf
  have hnum : HasDerivAt (fun d => (Real.log p + r * Real.log s) * d)
      (Real.log p + r * Real.log s) d₀ := by
    have h : HasDerivAt (fun d => (Real.log p + r * Real.log s) * d)
        (0 * d₀ + (Real.log p + r * Real.log s) * 1) d₀ :=
      (hasDerivAt_const d₀ (Real.log p + r * Real.log s)).mul (hasDerivAt_id' d₀)
    simpa using h
  have hden : HasDerivAt (fun d => r + d) 1 d₀ :=
    (hasDerivAt_id d₀).const_add r
  have hdiv := hnum.div hden (by linarith : r + d₀ ≠ 0)
  have hexp : HasDerivAt (fun d => Real.exp (((Real.log p + r * Real.log s) * d) / (r + d)))
      (Real.exp (((Real.log p + r * Real.log s) * d₀) / (r + d₀)) *
        (((Real.log p + r * Real.log s) * (r + d₀) -
          (Real.log p + r * Real.log s) * d₀ * 1) / (r + d₀) ^ 2)) d₀ := hdiv.exp
  have hval : Real.exp (((Real.log p + r * Real.log s) * d₀) / (r + d₀)) =
      (p * s ^ r) ^ (d₀ / (r + d₀)) := by
    rw [Real.rpow_def_of_pos (base_pos hs₀ hp₀), Real.log_mul hp₀.ne' (Real.rpow_pos_of_pos hs₀ r).ne',
      Real.log_rpow hs₀]
    ring_nf
  have hslope :
      ((Real.log p + r * Real.log s) * (r + d₀) - (Real.log p + r * Real.log s) * d₀ * 1) /
          (r + d₀) ^ 2 =
        r * (Real.log p + r * Real.log s) / (r + d₀) ^ 2 := by
    ring
  rw [hval, hslope] at hexp
  exact hexp.congr_of_eventuallyEq h_eq

private lemma hasDerivAt_F_d {s₁ s₂ p₁ p₂ r d₀ : ℝ}
    (hs₁₀ : 0 < s₁) (hs₂₀ : 0 < s₂) (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂)
    (hr : 0 < r) (hd₀ : 0 < d₀) :
    HasDerivAt (fun d => F s₁ s₂ p₁ p₂ r d) (Fd s₁ s₂ p₁ p₂ r d₀) d₀ :=
  (hasDerivAt_term_d hs₁₀ hp₁₀ hr hd₀).add (hasDerivAt_term_d hs₂₀ hp₂₀ hr hd₀)

private lemma Fd_neg {s₁ s₂ p₁ p₂ r d : ℝ}
    (hs₁₀ : 0 < s₁) (hs₁₁ : s₁ < 1)
    (hs₂₀ : 0 < s₂) (hs₂₁ : s₂ < 1)
    (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hr : 0 < r) (hd : 0 < d) :
    Fd s₁ s₂ p₁ p₂ r d < 0 := by
  have hp₁₁ : p₁ < 1 := by linarith
  have hp₂₁ : p₂ < 1 := by linarith
  have hl₁ : Real.log p₁ + r * Real.log s₁ < 0 := by
    have h1 : Real.log p₁ < 0 := Real.log_neg hp₁₀ hp₁₁
    have h2 : Real.log s₁ < 0 := Real.log_neg hs₁₀ hs₁₁
    nlinarith
  have hl₂ : Real.log p₂ + r * Real.log s₂ < 0 := by
    have h1 : Real.log p₂ < 0 := Real.log_neg hp₂₀ hp₂₁
    have h2 : Real.log s₂ < 0 := Real.log_neg hs₂₀ hs₂₁
    nlinarith
  have hq₁ : 0 < (p₁ * s₁ ^ r) ^ (d / (r + d)) :=
    Real.rpow_pos_of_pos (base_pos hs₁₀ hp₁₀) _
  have hq₂ : 0 < (p₂ * s₂ ^ r) ^ (d / (r + d)) :=
    Real.rpow_pos_of_pos (base_pos hs₂₀ hp₂₀) _
  have hden : 0 < (r + d) ^ 2 := sq_pos_of_pos (add_pos hr hd)
  have ht₁ : (p₁ * s₁ ^ r) ^ (d / (r + d)) * (r * (Real.log p₁ + r * Real.log s₁) / (r + d) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hq₁ (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hl₁) hden)
  have ht₂ : (p₂ * s₂ ^ r) ^ (d / (r + d)) * (r * (Real.log p₂ + r * Real.log s₂) / (r + d) ^ 2) < 0 :=
    mul_neg_of_pos_of_neg hq₂ (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hr hl₂) hden)
  exact add_neg ht₁ ht₂

private lemma Fr_nonneg {s₁ s₂ p₁ p₂ r d : ℝ}
    (hs₁₀ : 0 < s₁) (hs₂₀ : 0 < s₂) (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂) (hp : p₁ + p₂ = 1)
    (hr : 0 < r) (hd : 0 < d) (hFeq : F s₁ s₂ p₁ p₂ r d = 1) :
    0 ≤ Fr s₁ s₂ p₁ p₂ r d := by
  set q₁ := (p₁ * s₁ ^ r) ^ (d / (r + d))
  set q₂ := (p₂ * s₂ ^ r) ^ (d / (r + d))
  have hq₁ : 0 < q₁ := Real.rpow_pos_of_pos (base_pos hs₁₀ hp₁₀) _
  have hq₂ : 0 < q₂ := Real.rpow_pos_of_pos (base_pos hs₂₀ hp₂₀) _
  have hq : q₁ + q₂ = 1 := hFeq
  have hlq₁ : Real.log q₁ = (d / (r + d)) * (Real.log p₁ + r * Real.log s₁) := by
    simp only [q₁]
    rw [Real.log_rpow (base_pos hs₁₀ hp₁₀), Real.log_mul hp₁₀.ne' (Real.rpow_pos_of_pos hs₁₀ r).ne',
      Real.log_rpow hs₁₀]
  have hlq₂ : Real.log q₂ = (d / (r + d)) * (Real.log p₂ + r * Real.log s₂) := by
    simp only [q₂]
    rw [Real.log_rpow (base_pos hs₂₀ hp₂₀), Real.log_mul hp₂₀.ne' (Real.rpow_pos_of_pos hs₂₀ r).ne',
      Real.log_rpow hs₂₀]
  have hrd : r + d ≠ 0 := by positivity
  have hid₁ : r * (d * Real.log s₁ - Real.log p₁) = (r + d) * (Real.log q₁ - Real.log p₁) := by
    rw [hlq₁]
    field_simp
    ring
  have hid₂ : r * (d * Real.log s₂ - Real.log p₂) = (r + d) * (Real.log q₂ - Real.log p₂) := by
    rw [hlq₂]
    field_simp
    ring
  have hg₁ : q₁ * Real.log (p₁ / q₁) ≤ p₁ - q₁ := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp₁₀ hq₁)
    have hm := mul_le_mul_of_nonneg_left hlog hq₁.le
    have hcalc : q₁ * (p₁ / q₁ - 1) = p₁ - q₁ := by
      field_simp
    linarith
  have hg₂ : q₂ * Real.log (p₂ / q₂) ≤ p₂ - q₂ := by
    have hlog := Real.log_le_sub_one_of_pos (div_pos hp₂₀ hq₂)
    have hm := mul_le_mul_of_nonneg_left hlog hq₂.le
    have hcalc : q₂ * (p₂ / q₂ - 1) = p₂ - q₂ := by
      field_simp
    linarith
  have hkl : 0 ≤ q₁ * (Real.log q₁ - Real.log p₁) + q₂ * (Real.log q₂ - Real.log p₂) := by
    have h1 : Real.log q₁ - Real.log p₁ = -Real.log (p₁ / q₁) := by
      rw [Real.log_div hp₁₀.ne' hq₁.ne']
      ring
    have h2 : Real.log q₂ - Real.log p₂ = -Real.log (p₂ / q₂) := by
      rw [Real.log_div hp₂₀.ne' hq₂.ne']
      ring
    rw [h1, h2]
    linarith
  have hmul : r * Fr s₁ s₂ p₁ p₂ r d =
      (d / (r + d)) * (q₁ * (Real.log q₁ - Real.log p₁) + q₂ * (Real.log q₂ - Real.log p₂)) := by
    simp only [Fr]
    change r * (q₁ * (d * (d * Real.log s₁ - Real.log p₁) / (r + d) ^ 2) +
      q₂ * (d * (d * Real.log s₂ - Real.log p₂) / (r + d) ^ 2)) = _
    calc r * (q₁ * (d * (d * Real.log s₁ - Real.log p₁) / (r + d) ^ 2) +
          q₂ * (d * (d * Real.log s₂ - Real.log p₂) / (r + d) ^ 2))
        = (d / (r + d) ^ 2) * (q₁ * (r * (d * Real.log s₁ - Real.log p₁)) +
            q₂ * (r * (d * Real.log s₂ - Real.log p₂))) := by ring
      _ = (d / (r + d) ^ 2) * (q₁ * ((r + d) * (Real.log q₁ - Real.log p₁)) +
            q₂ * ((r + d) * (Real.log q₂ - Real.log p₂))) := by rw [hid₁, hid₂]
      _ = (d / (r + d)) * (q₁ * (Real.log q₁ - Real.log p₁) +
            q₂ * (Real.log q₂ - Real.log p₂)) := by
            field_simp
  have hnonneg : 0 ≤ r * Fr s₁ s₂ p₁ p₂ r d := by
    rw [hmul]
    exact mul_nonneg (div_nonneg hd.le (add_pos hr hd).le) hkl
  exact nonneg_of_mul_nonneg_right hnonneg hr

private lemma Fd_continuousAt {s₁ s₂ p₁ p₂ r₀ d₀ : ℝ}
    (hs₁₀ : 0 < s₁) (hs₂₀ : 0 < s₂) (hp₁₀ : 0 < p₁) (hp₂₀ : 0 < p₂)
    (hr₀ : 0 < r₀) (hd₀ : 0 < d₀) :
    ContinuousAt (fun p : ℝ × ℝ => Fd s₁ s₂ p₁ p₂ p.1 p.2) (r₀, d₀) := by
  have hb₁ : ContinuousAt (fun p : ℝ × ℝ => p₁ * s₁ ^ p.1) (r₀, d₀) :=
    continuousAt_const.mul (continuousAt_const.rpow continuousAt_fst (Or.inl hs₁₀.ne'))
  have hb₂ : ContinuousAt (fun p : ℝ × ℝ => p₂ * s₂ ^ p.1) (r₀, d₀) :=
    continuousAt_const.mul (continuousAt_const.rpow continuousAt_fst (Or.inl hs₂₀.ne'))
  have hexp : ContinuousAt (fun p : ℝ × ℝ => p.2 / (p.1 + p.2)) (r₀, d₀) :=
    continuousAt_snd.div (continuousAt_fst.add continuousAt_snd) (by linarith)
  have hpow₁ := hb₁.rpow hexp (Or.inl (base_pos hs₁₀ hp₁₀).ne')
  have hpow₂ := hb₂.rpow hexp (Or.inl (base_pos hs₂₀ hp₂₀).ne')
  have hden : ContinuousAt (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (r₀, d₀) :=
    (continuousAt_fst.add continuousAt_snd).pow 2
  have hden_ne : (r₀ + d₀) ^ 2 ≠ 0 := by positivity
  have hfac₁ : ContinuousAt
      (fun p : ℝ × ℝ => p.1 * (Real.log p₁ + p.1 * Real.log s₁) / (p.1 + p.2) ^ 2) (r₀, d₀) :=
    (continuousAt_fst.mul (continuousAt_const.add (continuousAt_fst.mul continuousAt_const))).div
      hden hden_ne
  have hfac₂ : ContinuousAt
      (fun p : ℝ × ℝ => p.1 * (Real.log p₂ + p.1 * Real.log s₂) / (p.1 + p.2) ^ 2) (r₀, d₀) :=
    (continuousAt_fst.mul (continuousAt_const.add (continuousAt_fst.mul continuousAt_const))).div
      hden hden_ne
  exact (hpow₁.mul hfac₁).add (hpow₂.mul hfac₂)

end OMA.P_mo_34671

open OMA.P_mo_34671 in
theorem OMA.solution : type_of% @OMA.S_mo_34671.main := by
  intro s₁ s₂ p₁ p₂ hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp
  classical
  let D : ℝ → ℝ := fun r =>
    if hr : 0 < r then
      Classical.choose (exists_unique_sol hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr)
    else 0
  have hD_pos : ∀ r > 0, 0 < D r := by
    intro r hr
    dsimp [D]
    rw [dif_pos hr]
    exact (Classical.choose_spec (exists_unique_sol hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr)).1
  have hD_eq : ∀ r > 0, F s₁ s₂ p₁ p₂ r (D r) = 1 := by
    intro r hr
    dsimp [D]
    rw [dif_pos hr]
    exact (Classical.choose_spec (exists_unique_sol hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr)).2
  have hD_uniq : ∀ r > 0, ∀ d > 0, F s₁ s₂ p₁ p₂ r d = 1 → d = D r := by
    intro r hr d hd hFd
    have hanti := F_strictAnti_in_d hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr
    rcases lt_trichotomy d (D r) with hlt | heq | hgt
    · have := hanti hd (hD_pos r hr) hlt
      linarith [hD_eq r hr]
    · exact heq
    · have := hanti (hD_pos r hr) hd hgt
      linarith [hD_eq r hr]
  refine ⟨D, fun r hr => ⟨hD_pos r hr, hD_eq r hr⟩, hD_uniq, ?_⟩
  intro r₀ hr₀
  set D₀ := D r₀
  have hD₀_pos : 0 < D₀ := hD_pos r₀ hr₀
  have hD_cont : ContinuousAt D r₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    set δ := min (ε / 2) (D₀ / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hD₀_pos)
    have hDm_pos : 0 < D₀ - δ := by
      have : δ ≤ D₀ / 2 := min_le_right _ _
      linarith
    have hDp_pos : 0 < D₀ + δ := by linarith
    have hanti0 := F_strictAnti_in_d hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr₀
    have hF_hi : 1 < F s₁ s₂ p₁ p₂ r₀ (D₀ - δ) := by
      rw [← hD_eq r₀ hr₀]
      exact hanti0 hDm_pos hD₀_pos (by linarith)
    have hF_lo : F s₁ s₂ p₁ p₂ r₀ (D₀ + δ) < 1 := by
      rw [← hD_eq r₀ hr₀]
      exact hanti0 hD₀_pos hDp_pos (by linarith)
    have hc_hi : ∀ᶠ r in nhds r₀, 1 < F s₁ s₂ p₁ p₂ r (D₀ - δ) :=
      (F_continuousAt_in_r hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr₀ hDm_pos).eventually (lt_mem_nhds hF_hi)
    have hc_lo : ∀ᶠ r in nhds r₀, F s₁ s₂ p₁ p₂ r (D₀ + δ) < 1 :=
      (F_continuousAt_in_r hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr₀ hDp_pos).eventually (gt_mem_nhds hF_lo)
    have hr_pos : ∀ᶠ r in nhds r₀, 0 < r := lt_mem_nhds hr₀
    have h_all : ∀ᶠ r in nhds r₀, |D r - D₀| < ε := by
      filter_upwards [hr_pos, hc_hi, hc_lo] with r hr hhi hlo
      have hantir := F_strictAnti_in_d hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr
      have hDr_pos : 0 < D r := hD_pos r hr
      have hDr_eq : F s₁ s₂ p₁ p₂ r (D r) = 1 := hD_eq r hr
      have hlow : D₀ - δ < D r := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [← heq] at hhi
          linarith
        · have := hantir hDr_pos hDm_pos hlt
          linarith
      have hupp : D r < D₀ + δ := by
        by_contra hle
        push Not at hle
        rcases eq_or_lt_of_le hle with heq | hlt
        · rw [heq] at hlo
          linarith
        · have := hantir hDp_pos hDr_pos hlt
          linarith
      rw [abs_lt]
      have hδ_le : δ ≤ ε / 2 := min_le_left _ _
      constructor <;> linarith
    exact Metric.eventually_nhds_iff.mp h_all
  have h_deriv : HasDerivAt D (-Fr s₁ s₂ p₁ p₂ r₀ D₀ / Fd s₁ s₂ p₁ p₂ r₀ D₀) r₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hMVT : ∀ r : ℝ, 0 < r →
        ∃ ξ ∈ Set.uIcc D₀ (D r), 0 < ξ ∧
          Fd s₁ s₂ p₁ p₂ r ξ * (D r - D₀) = -(F s₁ s₂ p₁ p₂ r D₀ - F s₁ s₂ p₁ p₂ r₀ D₀) := by
      intro r hr
      rcases lt_trichotomy (D r) D₀ with hlt | heq | hgt
      · have hcont_d : ContinuousOn (fun d => F s₁ s₂ p₁ p₂ r d) (Set.Icc (D r) D₀) := by
          intro d hd
          have hd_pos : 0 < d := lt_of_lt_of_le (hD_pos r hr) hd.1
          exact (hasDerivAt_F_d hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr hd_pos).continuousAt.continuousWithinAt
        have hdiff_d : ∀ d ∈ Set.Ioo (D r) D₀,
            HasDerivAt (fun d => F s₁ s₂ p₁ p₂ r d) (Fd s₁ s₂ p₁ p₂ r d) d := by
          intro d hd
          exact hasDerivAt_F_d hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr (lt_trans (hD_pos r hr) hd.1)
        rcases exists_hasDerivAt_eq_slope (fun d => F s₁ s₂ p₁ p₂ r d) (Fd s₁ s₂ p₁ p₂ r)
            hlt hcont_d hdiff_d with ⟨ξ, hξI, hξeq⟩
        have hξ_pos : 0 < ξ := lt_trans (hD_pos r hr) hξI.1
        refine ⟨ξ, ?_, hξ_pos, ?_⟩
        · rw [Set.uIcc_of_ge hlt.le]
          exact Set.Ioo_subset_Icc_self hξI
        · have hne : D₀ - D r ≠ 0 := sub_ne_zero.mpr hlt.ne'
          rw [hξeq, hD_eq r hr, hD_eq r₀ hr₀]
          field_simp
          ring
      · refine ⟨D₀, Set.left_mem_uIcc, hD₀_pos, ?_⟩
        have hFr0 : F s₁ s₂ p₁ p₂ r D₀ = 1 := by
          rw [← heq]
          exact hD_eq r hr
        rw [hFr0, hD_eq r₀ hr₀, heq]
        ring
      · have hcont_d : ContinuousOn (fun d => F s₁ s₂ p₁ p₂ r d) (Set.Icc D₀ (D r)) := by
          intro d hd
          have hd_pos : 0 < d := lt_of_lt_of_le hD₀_pos hd.1
          exact (hasDerivAt_F_d hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr hd_pos).continuousAt.continuousWithinAt
        have hdiff_d : ∀ d ∈ Set.Ioo D₀ (D r),
            HasDerivAt (fun d => F s₁ s₂ p₁ p₂ r d) (Fd s₁ s₂ p₁ p₂ r d) d := by
          intro d hd
          exact hasDerivAt_F_d hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr (lt_trans hD₀_pos hd.1)
        rcases exists_hasDerivAt_eq_slope (fun d => F s₁ s₂ p₁ p₂ r d) (Fd s₁ s₂ p₁ p₂ r)
            hgt hcont_d hdiff_d with ⟨ξ, hξI, hξeq⟩
        have hξ_pos : 0 < ξ := lt_trans hD₀_pos hξI.1
        refine ⟨ξ, ?_, hξ_pos, ?_⟩
        · rw [Set.uIcc_of_le hgt.le]
          exact Set.Ioo_subset_Icc_self hξI
        · have hne : D r - D₀ ≠ 0 := sub_ne_zero.mpr hgt.ne'
          rw [hξeq, hD_eq r hr, hD_eq r₀ hr₀]
          field_simp
          ring
    choose ξ hξ using hMVT
    let ξf : ℝ → ℝ := fun r => if hr : 0 < r then ξ r hr else D₀
    have hξ_tend : Filter.Tendsto ξf (nhds r₀) (nhds D₀) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      have hD_t := (Metric.tendsto_nhds.mp hD_cont.tendsto) ε hε
      filter_upwards [lt_mem_nhds hr₀, hD_t] with r hr hDr
      dsimp [ξf]
      rw [dif_pos hr]
      have hmem := (hξ r hr).1
      rw [Real.dist_eq] at hDr ⊢
      rcases le_or_gt D₀ (D r) with hle | hgt
      · rw [Set.uIcc_of_le hle] at hmem
        rw [abs_of_nonneg (sub_nonneg.mpr hmem.1)]
        rw [abs_of_nonneg (sub_nonneg.mpr hle)] at hDr
        linarith [hmem.2]
      · rw [Set.uIcc_of_ge hgt.le] at hmem
        rw [abs_of_nonpos (sub_nonpos.mpr hmem.2)]
        rw [abs_of_nonpos (sub_nonpos.mpr hgt.le)] at hDr
        linarith [hmem.1]
    have hFd_tend : Filter.Tendsto (fun r => Fd s₁ s₂ p₁ p₂ r (ξf r))
        (nhdsWithin r₀ {r₀}ᶜ) (nhds (Fd s₁ s₂ p₁ p₂ r₀ D₀)) := by
      have hp_tend : Filter.Tendsto (fun r => (r, ξf r)) (nhds r₀) (nhds (r₀, D₀)) :=
        Filter.Tendsto.prodMk_nhds Filter.tendsto_id hξ_tend
      exact ((Fd_continuousAt hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr₀ hD₀_pos).tendsto.comp hp_tend).mono_left
        nhdsWithin_le_nhds
    have hFr_tend : Filter.Tendsto (slope (fun r => F s₁ s₂ p₁ p₂ r D₀) r₀)
        (nhdsWithin r₀ {r₀}ᶜ) (nhds (Fr s₁ s₂ p₁ p₂ r₀ D₀)) :=
      hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_F_r hs₁₀ hs₂₀ hp₁₀ hp₂₀ hr₀ hD₀_pos)
    have hFd₀_ne : Fd s₁ s₂ p₁ p₂ r₀ D₀ ≠ 0 :=
      (Fd_neg hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr₀ hD₀_pos).ne
    have h_quot : Filter.Tendsto
        (fun r => -slope (fun r => F s₁ s₂ p₁ p₂ r D₀) r₀ r / Fd s₁ s₂ p₁ p₂ r (ξf r))
        (nhdsWithin r₀ {r₀}ᶜ)
        (nhds (-Fr s₁ s₂ p₁ p₂ r₀ D₀ / Fd s₁ s₂ p₁ p₂ r₀ D₀)) :=
      (hFr_tend.neg).div hFd_tend hFd₀_ne
    refine h_quot.congr' ?_
    have hr_pos_w : ∀ᶠ r in nhdsWithin r₀ {r₀}ᶜ, 0 < r :=
      nhdsWithin_le_nhds (lt_mem_nhds hr₀)
    filter_upwards [hr_pos_w, self_mem_nhdsWithin] with r hr hrne
    have hrne' : r ≠ r₀ := hrne
    simp only [slope_def_field]
    dsimp [ξf]
    rw [dif_pos hr]
    rcases hξ r hr with ⟨_, hξpos, hEq⟩
    have hFd_ne : Fd s₁ s₂ p₁ p₂ r (ξ r hr) ≠ 0 :=
      (Fd_neg hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr hξpos).ne
    have hsub : r - r₀ ≠ 0 := sub_ne_zero.mpr hrne'
    field_simp
    linarith [hEq]
  refine ⟨h_deriv.differentiableAt, ?_⟩
  rw [h_deriv.deriv]
  have hFr_ge : 0 ≤ Fr s₁ s₂ p₁ p₂ r₀ D₀ :=
    Fr_nonneg hs₁₀ hs₂₀ hp₁₀ hp₂₀ hp hr₀ hD₀_pos (hD_eq r₀ hr₀)
  have hFd_lt : Fd s₁ s₂ p₁ p₂ r₀ D₀ < 0 :=
    Fd_neg hs₁₀ hs₁₁ hs₂₀ hs₂₁ hp₁₀ hp₂₀ hp hr₀ hD₀_pos
  exact div_nonneg_of_nonpos (by linarith) hFd_lt.le
