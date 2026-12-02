import OMAStatements.S_mo_219014

/-!
Negative answer to MathOverflow 219014 on `(0, π)` for both Dirichlet and Neumann Laplacian
eigenbases and both weights `(1 + λ_k^2)^s` and `(1 + λ_k)^s`.
-/

namespace OMA.P_mo_219014

open OMA.S_mo_219014

private lemma not_summable_of_even_harmonic_lb {f : ℕ → ℝ} {c : ℝ}
    (hc : 0 < c) (hlb : ∀ m : ℕ, c / ((m : ℝ) + 1) ≤ f (2 * m)) :
    ¬ Summable f := by
  intro hf
  have h_even : Summable (fun m : ℕ => f (2 * m)) :=
    hf.comp_injective (fun a b hab => by omega)
  have h_div : Summable (fun m : ℕ => c / ((m : ℝ) + 1)) :=
    Summable.of_nonneg_of_le (fun m => by positivity) hlb h_even
  have h_one : Summable (fun m : ℕ => 1 / ((m : ℝ) + 1)) := by
    refine (h_div.mul_left c⁻¹).congr (fun m => ?_)
    field_simp [hc.ne']
  have h_shift : Summable (fun n : ℕ => 1 / (n : ℝ)) :=
    (summable_nat_add_iff (f := fun n : ℕ => 1 / (n : ℝ)) 1).1
      (by simpa [Nat.cast_add, Nat.cast_one] using h_one)
  exact Real.not_summable_one_div_natCast h_shift

private lemma one_add_pow_rpow_ge {c : ℝ} (hc : 1 ≤ c) (p q : ℕ) {s : ℝ}
    (hp : 0 < p) (hqs : (q : ℝ) ≤ (p : ℝ) * s) :
    c ^ q ≤ (1 + c ^ p) ^ s := by
  have hc0 : 0 ≤ c := by linarith
  have hcp1 : 1 ≤ c ^ p := one_le_pow₀ hc
  have hs0 : 0 ≤ s := by
    have hq0 : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
    have hp0 : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp
    nlinarith
  calc c ^ q
      = c ^ (q : ℝ) := (Real.rpow_natCast c q).symm
    _ ≤ c ^ ((p : ℝ) * s) := Real.rpow_le_rpow_of_exponent_le hc hqs
    _ = (c ^ (p : ℝ)) ^ s := Real.rpow_mul hc0 (p : ℝ) s
    _ = (c ^ p) ^ s := by rw [Real.rpow_natCast]
    _ ≤ (1 + c ^ p) ^ s := Real.rpow_le_rpow (by linarith) (by linarith) hs0

private lemma dirichlet_coeff_sq_even (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D (2 * m) x) ^ 2 =
      8 / (Real.pi * (((2 * m : ℕ) : ℝ) + 1) ^ 2) := by
  set n : ℕ := 2 * m + 1
  have hn_cast : ((2 * m : ℕ) : ℝ) + 1 = (n : ℝ) := by
    simp [n, Nat.cast_add, Nat.cast_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hint_sin : ∫ x in (0 : ℝ)..Real.pi, Real.sin ((n : ℝ) * x) = 2 / (n : ℝ) := by
    rw [intervalIntegral.integral_comp_mul_left Real.sin hn_pos.ne', mul_zero,
      integral_sin, Real.cos_zero, Real.cos_nat_mul_pi]
    have hpow : (-1 : ℝ) ^ n = -1 := by
      simp [n, pow_add, pow_mul]
    rw [hpow, smul_eq_mul]
    ring
  have hint_psi :
      ∫ x in (0 : ℝ)..Real.pi, (1 : ℝ) * ψ_D (2 * m) x =
        Real.sqrt (2 / Real.pi) * (2 / (n : ℝ)) := by
    have hfun : (fun x : ℝ => (1 : ℝ) * ψ_D (2 * m) x) =
        fun x => Real.sqrt (2 / Real.pi) * Real.sin ((n : ℝ) * x) := by
      ext x
      simp only [one_mul, ψ_D]
      congr 2
      push_cast [n]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hint_sin]
  rw [hint_psi, mul_pow, Real.sq_sqrt (by positivity), hn_cast]
  ring

private lemma neumann_coeff_sq_even (m : ℕ) :
    (∫ x in (0 : ℝ)..Real.pi, x * ψ_N (2 * m) x) ^ 2 =
      8 / (Real.pi * (((2 * m : ℕ) : ℝ) + 1) ^ 4) := by
  set n : ℕ := 2 * m + 1
  have hn_cast : ((2 * m : ℕ) : ℝ) + 1 = (n : ℝ) := by
    simp [n, Nat.cast_add, Nat.cast_mul]
  have hc_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let F : ℝ → ℝ := fun x =>
    x * Real.sin ((n : ℝ) * x) / (n : ℝ) + Real.cos ((n : ℝ) * x) / (n : ℝ) ^ 2
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt F (x * Real.cos ((n : ℝ) * x)) x := by
    intro x _
    have harg : HasDerivAt (fun t : ℝ => (n : ℝ) * t) (n : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (n : ℝ)
    have h1 : HasDerivAt (fun t : ℝ => t * Real.sin ((n : ℝ) * t))
        (1 * Real.sin ((n : ℝ) * x) + x * (Real.cos ((n : ℝ) * x) * (n : ℝ))) x :=
      (hasDerivAt_id x).mul ((Real.hasDerivAt_sin ((n : ℝ) * x)).comp x harg)
    have h2 : HasDerivAt (fun t : ℝ => Real.cos ((n : ℝ) * t))
        (-Real.sin ((n : ℝ) * x) * (n : ℝ)) x :=
      (Real.hasDerivAt_cos ((n : ℝ) * x)).comp x harg
    have hsum := (h1.div_const (n : ℝ)).add (h2.div_const ((n : ℝ) ^ 2))
    refine hsum.congr_deriv ?_
    field_simp [hc_pos.ne']
    ring
  have hint_cos :
      ∫ x in (0 : ℝ)..Real.pi, x * Real.cos ((n : ℝ) * x) = -2 / (n : ℝ) ^ 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ => x * Real.cos ((n : ℝ) * x)).intervalIntegrable _ _)]
    have hpow : (-1 : ℝ) ^ n = -1 := by
      simp [n, pow_add, pow_mul]
    simp only [F, mul_zero, Real.sin_zero, Real.cos_zero, Real.sin_nat_mul_pi,
      Real.cos_nat_mul_pi, hpow]
    ring
  have hint_psi :
      ∫ x in (0 : ℝ)..Real.pi, x * ψ_N (2 * m) x =
        Real.sqrt (2 / Real.pi) * (-2 / (n : ℝ) ^ 2) := by
    have hfun : (fun x : ℝ => x * ψ_N (2 * m) x) =
        fun x => Real.sqrt (2 / Real.pi) * (x * Real.cos ((n : ℝ) * x)) := by
      ext x
      simp only [ψ_N]
      have harg : (((2 * m : ℕ) : ℝ) + 1) * x = (n : ℝ) * x := by
        push_cast [n]
        ring
      rw [harg]
      ring
    rw [hfun, intervalIntegral.integral_const_mul, hint_cos]
  rw [hint_psi, mul_pow, Real.sq_sqrt (by positivity), hn_cast]
  ring

private lemma four_div_pi_pos : (0 : ℝ) < 4 / Real.pi :=
  div_pos (by norm_num) Real.pi_pos

private lemma harmonic_step_bound {m : ℕ} {c : ℝ} (hc : 1 ≤ c) (hm : c ≤ 2 * ((m : ℝ) + 1)) :
    (4 / Real.pi) / ((m : ℝ) + 1) ≤ 8 / (Real.pi * c) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hc0 : 0 < c := by linarith
  calc (4 / Real.pi) / ((m : ℝ) + 1)
      = 8 / (Real.pi * (2 * ((m : ℝ) + 1))) := by field_simp [hpi.ne']; ring
    _ ≤ 8 / (Real.pi * c) := by gcongr

end OMA.P_mo_219014

open OMA.S_mo_219014 OMA.P_mo_219014 in
theorem OMA.solution : type_of% @OMA.S_mo_219014.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    refine not_summable_of_even_harmonic_lb four_div_pi_pos (fun m => ?_)
    set c : ℝ := (((2 * m : ℕ) : ℝ) + 1)
    have hc1 : 1 ≤ c := by simp [c]
    have hcm : c ≤ 2 * ((m : ℝ) + 1) := by simp [c, Nat.cast_mul]; linarith
    have hpow : c ^ 1 ≤ (1 + c ^ 4) ^ s :=
      one_add_pow_rpow_ge hc1 4 1 (by decide) (by norm_num; linarith)
    have hlam : (1 + (lam_D (2 * m)) ^ 2) ^ s = (1 + c ^ 4) ^ s := by
      simp [lam_D, c]; ring_nf
    rw [dirichlet_coeff_sq_even m, hlam]
    calc (4 / Real.pi) / ((m : ℝ) + 1)
        ≤ 8 / (Real.pi * c) := harmonic_step_bound hc1 hcm
      _ = c ^ 1 * (8 / (Real.pi * c ^ 2)) := by
          have hc0 : c ≠ 0 := by linarith
          field_simp [hc0]
      _ ≤ (1 + c ^ 4) ^ s * (8 / (Real.pi * c ^ 2)) := by
          gcongr
  · intro s hs
    refine not_summable_of_even_harmonic_lb four_div_pi_pos (fun m => ?_)
    set c : ℝ := (((2 * m : ℕ) : ℝ) + 1)
    have hc1 : 1 ≤ c := by simp [c]
    have hcm : c ≤ 2 * ((m : ℝ) + 1) := by simp [c, Nat.cast_mul]; linarith
    have hpow : c ^ 1 ≤ (1 + c ^ 2) ^ s :=
      one_add_pow_rpow_ge hc1 2 1 (by decide) (by norm_num; linarith)
    have hlam : (1 + lam_D (2 * m)) ^ s = (1 + c ^ 2) ^ s := by
      simp [lam_D, c]
    rw [dirichlet_coeff_sq_even m, hlam]
    calc (4 / Real.pi) / ((m : ℝ) + 1)
        ≤ 8 / (Real.pi * c) := harmonic_step_bound hc1 hcm
      _ = c ^ 1 * (8 / (Real.pi * c ^ 2)) := by
          have hc0 : c ≠ 0 := by linarith
          field_simp [hc0]
      _ ≤ (1 + c ^ 2) ^ s * (8 / (Real.pi * c ^ 2)) := by
          gcongr
  · intro s hs
    refine not_summable_of_even_harmonic_lb four_div_pi_pos (fun m => ?_)
    set c : ℝ := (((2 * m : ℕ) : ℝ) + 1)
    have hc1 : 1 ≤ c := by simp [c]
    have hcm : c ≤ 2 * ((m : ℝ) + 1) := by simp [c, Nat.cast_mul]; linarith
    have hpow : c ^ 3 ≤ (1 + c ^ 4) ^ s :=
      one_add_pow_rpow_ge hc1 4 3 (by decide) (by norm_num; linarith)
    have hlam : (1 + (lam_N (2 * m)) ^ 2) ^ s = (1 + c ^ 4) ^ s := by
      simp [lam_N, c]; ring_nf
    rw [neumann_coeff_sq_even m, hlam]
    calc (4 / Real.pi) / ((m : ℝ) + 1)
        ≤ 8 / (Real.pi * c) := harmonic_step_bound hc1 hcm
      _ = c ^ 3 * (8 / (Real.pi * c ^ 4)) := by
          have hc0 : c ≠ 0 := by linarith
          field_simp [hc0]
      _ ≤ (1 + c ^ 4) ^ s * (8 / (Real.pi * c ^ 4)) := by
          gcongr
  · intro s hs
    refine not_summable_of_even_harmonic_lb four_div_pi_pos (fun m => ?_)
    set c : ℝ := (((2 * m : ℕ) : ℝ) + 1)
    have hc1 : 1 ≤ c := by simp [c]
    have hcm : c ≤ 2 * ((m : ℝ) + 1) := by simp [c, Nat.cast_mul]; linarith
    have hpow : c ^ 3 ≤ (1 + c ^ 2) ^ s :=
      one_add_pow_rpow_ge hc1 2 3 (by decide) (by norm_num; linarith)
    have hlam : (1 + lam_N (2 * m)) ^ s = (1 + c ^ 2) ^ s := by
      simp [lam_N, c]
    rw [neumann_coeff_sq_even m, hlam]
    calc (4 / Real.pi) / ((m : ℝ) + 1)
        ≤ 8 / (Real.pi * c) := harmonic_step_bound hc1 hcm
      _ = c ^ 3 * (8 / (Real.pi * c ^ 4)) := by
          have hc0 : c ≠ 0 := by linarith
          field_simp [hc0]
      _ ≤ (1 + c ^ 2) ^ s * (8 / (Real.pi * c ^ 4)) := by
          gcongr
