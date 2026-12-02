import OMAStatements.S_mo_9907
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
The counterexample is the rational rotation \((x,y) \mapsto (-y,x)\) of order four.
Over its splitting field \(\mathbb Q(i)\), rescaling the eigenvector rows by \(1+i\)
changes the Gram matrix from \(2I\) to \(4I\).
-/

open Matrix IntermediateField
open scoped Matrix

namespace OMA.S_mo_9907
noncomputable section

private abbrev splittingField : IntermediateField ℚ ℂ :=
  adjoin ℚ {Complex.I}

private theorem I_mem_splittingField : Complex.I ∈ splittingField :=
  mem_adjoin_simple_self ℚ Complex.I

private theorem rational_coordinates {z : ℂ} (hz : z ∈ splittingField) :
    ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ) := by
  refine IntermediateField.adjoin_induction ℚ
    (p := fun z _ => ∃ a b : ℚ, z.re = (a : ℝ) ∧ z.im = (b : ℝ)) ?_ ?_ ?_ ?_ ?_ hz
  · intro x hx
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact ⟨0, 1, by simp, by simp⟩
  · intro a
    exact ⟨a, 0, by simp, by simp⟩
  · rintro x y _ _ ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a + c, b + d, by simp [Complex.add_re, ha, hc], by simp [Complex.add_im, hb, hd]⟩
  · rintro x _ ⟨a, b, ha, hb⟩
    refine ⟨a / (a * a + b * b), -b / (a * a + b * b), ?_, ?_⟩
    · simp [Complex.inv_re, Complex.normSq_apply, ha, hb]
    · simp [Complex.inv_im, Complex.normSq_apply, ha, hb]
  · rintro x y _ _ ⟨a, b, ha, hb⟩ ⟨c, d, hc, hd⟩
    exact ⟨a * c - b * d, a * d + b * c,
      by simp [Complex.mul_re, ha, hb, hc, hd], by simp [Complex.mul_im, ha, hb, hc, hd]⟩

private theorem sqrt_two_not_mem : (Real.sqrt 2 : ℂ) ∉ splittingField := by
  intro hz
  obtain ⟨a, _, ha, _⟩ := rational_coordinates hz
  exact irrational_sqrt_two.ne_rat a (by simpa using ha)

private abbrev rotation : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -1; 1, 0]

private abbrev eigenRows : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.I; 1, -Complex.I]

private abbrev scale : ℂ := 1 + Complex.I

private theorem rotation_entries : HasEntriesIn (⊥ : IntermediateField ℚ ℂ) rotation := by
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation]

private theorem rotation_unitary : rotationᴴ * rotation = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotation, Matrix.mul_apply, Fin.sum_univ_two]

private theorem eigenRows_diagonalizes : DiagonalizesOver splittingField rotation eigenRows := by
  refine ⟨?_, ?_, ![Complex.I, -Complex.I], ?_, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;>
      simp [eigenRows, I_mem_splittingField]
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, Matrix.det_fin_two]
    simp only [eigenRows, of_apply, cons_val_zero, cons_val_one, one_mul]
    intro h
    have him := congrArg Complex.im h
    norm_num [Complex.sub_im] at him
  · intro i
    fin_cases i <;> simp [I_mem_splittingField]
  · simp [eigenRows, rotation, diagonal_vec2, Complex.I_mul_I]

private theorem scaled_diagonalizes : DiagonalizesOver splittingField rotation (scale • eigenRows) := by
  obtain ⟨hentries, hunit, d, hd, hdiag⟩ := eigenRows_diagonalizes
  have hscale : scale ∈ splittingField := add_mem (one_mem _) I_mem_splittingField
  have hscale_ne : scale ≠ 0 := by
    intro h
    have h' := congrArg Complex.re h
    norm_num [scale] at h'
  refine ⟨fun i j => mul_mem hscale (hentries i j), ?_, d, hd, ?_⟩
  · rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (isUnit_iff_ne_zero.mpr hscale_ne).pow _ |>.mul
      ((Matrix.isUnit_iff_isUnit_det _).mp hunit)
  · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, hdiag]

private theorem eigenRows_gram :
    eigenRowsᴴ * eigenRows = diagonal (fun _ => (2 : ℂ)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [eigenRows, Matrix.mul_apply, Fin.sum_univ_two, Complex.star_def, Complex.I_mul_I]

private theorem scaled_gram :
    (scale • eigenRows)ᴴ * (scale • eigenRows) = diagonal (fun _ => (4 : ℂ)) := by
  have hnorm : star scale * scale = (2 : ℂ) := by
    simp only [scale, star_add, star_one, Complex.star_def, Complex.conj_I]
    norm_num [add_mul, mul_add, Complex.I_mul_I]
  rw [Matrix.conjTranspose_smul, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul,
    hnorm, eigenRows_gram]
  ext i j
  simp [Matrix.smul_apply, Matrix.diagonal_apply]
  split <;> norm_num

private theorem root_iff {c z : ℂ} :
    (diagonal (fun _ : Fin 2 => c)).charpoly.IsRoot (z ^ 2) ↔ z ^ 2 = c := by
  simp [Polynomial.IsRoot, charpoly_diagonal, sub_eq_zero]

private theorem adjoin_square_roots (E : IntermediateField ℚ ℂ) (s : ℂ) :
    adjoin E {z : ℂ | z ^ 2 = s ^ 2} = adjoin E {s} := by
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    intro z hz
    change z ^ 2 = s ^ 2 at hz
    have hfactor : (z - s) * (z + s) = 0 := by linear_combination hz
    rcases mul_eq_zero.mp hfactor with h | h
    · rw [sub_eq_zero.mp h]
      exact mem_adjoin_simple_self E s
    · rw [eq_neg_of_add_eq_zero_left h]
      exact neg_mem (mem_adjoin_simple_self E s)
  · apply adjoin_simple_le_iff.mpr
    exact IntermediateField.subset_adjoin E _ rfl

private theorem eigenRows_field :
    normalizationField splittingField eigenRows =
      adjoin splittingField {(Real.sqrt 2 : ℂ)} := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  simpa only [normalizationField, eigenRows_gram, root_iff, hs] using
    adjoin_square_roots splittingField (Real.sqrt 2 : ℂ)

private theorem scaled_field : normalizationField splittingField (scale • eigenRows) = ⊥ := by
  have h : normalizationField splittingField (scale • eigenRows) =
      adjoin splittingField {(2 : ℂ)} := by
    have hs : (2 : ℂ) ^ 2 = 4 := by norm_num
    simpa only [normalizationField, scaled_gram, root_iff, hs] using
      adjoin_square_roots splittingField (2 : ℂ)
  rw [h]
  apply eq_bot_iff.mpr
  exact adjoin_simple_le_iff.mpr (ofNat_mem _ _)

end

end OMA.S_mo_9907

open OMA.S_mo_9907 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_9907.main) := by
  intro intrinsic
  have hconj : ∀ z : ℂ, z ∈ (⊥ : IntermediateField ℚ ℂ) →
      star z ∈ (⊥ : IntermediateField ℚ ℂ) := by
    intro z hz
    obtain ⟨a, rfl⟩ := IntermediateField.mem_bot.mp hz
    exact IntermediateField.mem_bot.mpr ⟨a, by simp⟩
  have hfinite : FiniteDimensional ℚ (⊥ : IntermediateField ℚ ℂ) :=
    FiniteDimensional.of_injective (botEquiv ℚ ℂ).toLinearMap (botEquiv ℚ ℂ).injective
  obtain ⟨L, hL⟩ := intrinsic ⊥ splittingField hfinite bot_le hconj 2 rotation
    rotation_entries rotation_unitary ⟨eigenRows, eigenRows_diagonalizes⟩
  have hfield := (hL eigenRows eigenRows_diagonalizes).trans
    (hL (scale • eigenRows) scaled_diagonalizes).symm
  have hz : (Real.sqrt 2 : ℂ) ∈ normalizationField splittingField eigenRows := by
    rw [eigenRows_field]
    exact mem_adjoin_simple_self _ _
  rw [hfield, scaled_field, IntermediateField.mem_bot] at hz
  obtain ⟨a, ha⟩ := hz
  exact sqrt_two_not_mem (ha ▸ a.property)
