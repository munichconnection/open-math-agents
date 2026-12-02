import OMAStatements.S_mo_442830
import Mathlib

/-! Proof (of the negated claim). The composition law `U (t₁ + t₂) = U t₂ * U t₁` holds for
time-independent Hamiltonians but fails in general. Take `d = 1`, `J = univ`, the Hermitian
`H r = (r)` and `U s = (exp (-i s² / 2))`: `U` is unitary, `U 0 = 1`, and
`U' (r) = -i r U (r) = -i (H r U r)`. But `U 2 = exp (-2i)` while `U 1 * U 1 = exp (-i)`; equality would
force `exp (-i) = 1`, whose imaginary part is `-sin 1 ≠ 0`. -/

open Complex in
theorem OMA.solution : type_of% @OMA.S_mo_442830.main := by
  intro h
  let H : ℝ → Matrix (Fin 1) (Fin 1) ℂ := fun r => Matrix.of fun _ _ => (r : ℂ)
  let U : ℝ → Matrix (Fin 1) (Fin 1) ℂ :=
    fun s => Matrix.of fun _ _ => exp (((-(s ^ 2 / 2) : ℝ) : ℂ) * I)
  have hU : ∀ s i j, U s i j = exp (((-(s ^ 2 / 2) : ℝ) : ℂ) * I) := fun _ _ _ => rfl
  have hc : ∀ s : ℝ, star (exp (((-(s ^ 2 / 2) : ℝ) : ℂ) * I)) *
      exp (((-(s ^ 2 / 2) : ℝ) : ℂ) * I) = 1 := by
    intro s
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    norm_num
  have hherm : ∀ r, (H r).IsHermitian := by
    intro r
    show (H r).conjTranspose = H r
    ext i j
    simp [H, Matrix.conjTranspose_apply]
  have hunit : ∀ t ∈ (Set.univ : Set ℝ),
      (U t).conjTranspose * U t = 1 ∧ U t * (U t).conjTranspose = 1 := by
    intro t _
    constructor
    · ext i j
      have hi : i = j := Subsingleton.elim _ _
      subst hi
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, hU,
        Matrix.one_apply_eq]
      exact hc t
    · ext i j
      have hi : i = j := Subsingleton.elim _ _
      subst hi
      rw [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, hU,
        Matrix.one_apply_eq, mul_comm]
      exact hc t
  have hU0 : U 0 = 1 := by
    ext i j
    have hi : i = j := Subsingleton.elim _ _
    subst hi
    rw [hU, Matrix.one_apply_eq]
    simp
  have hderiv : ∀ t ∈ (Set.univ : Set ℝ), ∀ r ∈ Set.uIcc (0 : ℝ) t, ∀ i j : Fin 1,
      HasDerivWithinAt (fun s : ℝ => U s i j) (-I * (H r * U r) i j) (Set.uIcc (0 : ℝ) t) r := by
    intro t _ r _ i j
    apply HasDerivAt.hasDerivWithinAt
    have h1 : HasDerivAt (fun s : ℝ => -(s ^ 2 / 2)) (-r) r := by
      exact ((hasDerivAt_pow 2 r).div_const 2).fun_neg.congr_deriv (by norm_num)
    have h2 := ((h1.ofReal_comp).mul_const I).cexp
    show HasDerivAt (fun s : ℝ => exp (((-(s ^ 2 / 2) : ℝ) : ℂ) * I)) _ r
    refine h2.congr_deriv ?_
    rw [Matrix.mul_apply, Fin.sum_univ_one, hU]
    simp only [H, Matrix.of_apply]
    push_cast
    ring
  obtain ⟨-, hadd⟩ := h 1 Set.univ H U (Set.mem_univ 0) hherm hunit hU0 hderiv
  have hfail := hadd 1 (Set.mem_univ _) 1 (Set.mem_univ _) (Set.mem_univ _)
  set E := exp (((-1 : ℝ) : ℂ) * I) with hE
  have hl : U (1 + 1) 0 0 = E * E := by
    rw [hU, hE, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hr : (U 1 * U 1) 0 0 = E := by
    rw [Matrix.mul_apply, Fin.sum_univ_one, hU, hE, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have e : E * E = E * 1 := by
    rw [← hl, mul_one, ← hr, hfail]
  have hE1 : E = 1 := mul_left_cancel₀ (Complex.exp_ne_zero _) e
  have him := congrArg Complex.im hE1
  rw [hE, Complex.exp_ofReal_mul_I_im, Complex.one_im, Real.sin_neg, neg_eq_zero] at him
  have := Real.sin_pos_of_pos_of_lt_pi one_pos (by linarith [Real.pi_gt_three])
  linarith
