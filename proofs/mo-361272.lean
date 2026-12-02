import OMAStatements.S_mo_361272
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped ComplexOrder Matrix
open OMA.S_mo_361272

private noncomputable def W : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 2 / 3; 0, 1, 2 / 3; 2 / 3, 2 / 3, 1]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_361272.main) := by
  intro h
  let F : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 1, 0; 2 / 3, 2 / 3, 1 / 3]
  have hWF : W = F * Fᴴ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [W, F, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.conjTranspose_apply, map_ofNat]
  have hw : W ∈ psdSquared 3 := by
    rw [h 3]
    exact ⟨hWF ▸ Matrix.posSemidef_self_mul_conjTranspose F, fun i j => by fin_cases i <;> fin_cases j <;> norm_num [W]⟩
  obtain ⟨X, hX, hEq⟩ := hw
  have he (i j) : X i j * star (X i j) = W i j := (congrFun (congrFun hEq i) j).symm
  have hd (i) : X i i = 1 := by
    have hs := he i i
    rw [show W i i = 1 by fin_cases i <;> norm_num [W], hX.isHermitian.apply i i] at hs
    refine (mul_self_eq_one_iff.1 hs).resolve_right fun hm => ?_
    have hn : 0 ≤ X i i := hX.diag_nonneg
    rw [hm] at hn; norm_num [Complex.nonneg_iff] at hn
  have h01 : X 0 1 = 0 := by
    rcases mul_eq_zero.1 (show X 0 1 * star (X 0 1) = 0 by simpa [W] using he 0 1) with h0 | h0
    · exact h0
    · simpa using h0
  have hdet : X.det = -1 / 3 := by
    rw [Matrix.det_fin_three, hd 0, hd 1, hd 2, h01, show X 1 0 = 0 by simpa [h01] using (hX.isHermitian.apply 1 0).symm,
      (hX.isHermitian.apply 2 0).symm, (hX.isHermitian.apply 2 1).symm]
    simp only [zero_mul, one_mul, mul_zero, mul_one, add_zero, sub_zero]
    rw [show X 0 2 * star (X 0 2) = 2 / 3 by simpa [W] using he 0 2, show X 1 2 * star (X 1 2) = 2 / 3 by simpa [W] using he 1 2]
    norm_num
  have hp := hX.det_nonneg
  rw [hdet] at hp
  norm_num [Complex.le_def, Complex.div_re, Complex.div_im] at hp
