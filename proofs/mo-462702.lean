import OMAStatements.S_mo_462702
import Mathlib

open Matrix MvPolynomial OMA.S_mo_462702

theorem OMA.solution : type_of% @OMA.S_mo_462702.main := by
  let poly := fun e : Fin 2 → Four =>
    (X (e 0, e 0) * X (e 1, e 1) - X (e 0, e 1) * X (e 1, e 0) :
      MvPolynomial (Four × Four) ℚ)
  let p := poly Sum.inl
  let q := poly Sum.inr
  have hh (e : Fin 2 → Four) : IsHomogeneous (poly e) 2 :=
    ((isHomogeneous_X ℚ (e 0, e 0)).mul (isHomogeneous_X ℚ (e 1, e 1))).sub
      ((isHomogeneous_X ℚ (e 0, e 1)).mul (isHomogeneous_X ℚ (e 1, e 0)))
  refine ⟨Matrix.diagonal ![p, q], ?_, ?_⟩
  · intro i j
    by_cases he : i = j
    · subst j
      rw [diagonal_apply_eq]
      fin_cases i
      · exact hh Sum.inl
      · exact hh Sum.inr
    · rw [diagonal_apply_ne _ he]
      exact isHomogeneous_zero _ _ _
  · intro A B D
    let M := fromBlocks A B 0 D
    let ev : MvPolynomial (Four × Four) ℚ →+* ℚ := eval fun z => M z.1 z.2
    have hp : ev p = det A := by simp [ev, p, poly, M, det_fin_two]
    have hq : ev q = det D := by simp [ev, q, poly, M, det_fin_two]
    change det ((diagonal ![p, q]).map ev) = det M
    rw [show (diagonal ![p, q]).map ev = diagonal ![ev p, ev q] by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.map_apply]]
    rw [det_diagonal, Fin.prod_univ_two, hp, hq, det_fromBlocks_zero₂₁]
    rfl
