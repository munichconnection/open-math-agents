import OMAStatements.S_mo_398568
import Mathlib

/-!
# MO 398568 (as formalized) is false: `Γ(2) ⊂ SL(2, ℤ)` has torsion

`-I ∈ Γ(2)`, since `-1 ≡ 1 (mod 2)`, and `(-I)² = I ≠ -I`. A free group is torsion-free
(`IsMulTorsionFree (FreeGroup α)`). So an isomorphism `F₂ ≃* Γ(2)` would pull `-I` back to an element
`x` with `x² = 1 = 1²`, hence `x = 1`, hence `-I = I`, which is false. (`Γ(2)` is `F₂ × {±I}`; it is
its image in `PSL(2, ℤ)` that is free.)
-/

namespace OMA.P398568

open Matrix
open scoped MatrixGroups

lemma neg_one_mem : (-1 : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma 2 := by
  rw [CongruenceSubgroup.Gamma_mem]
  simp only [SpecialLinearGroup.coe_neg, neg_apply]
  decide

lemma neg_one_sq' : ((-1 : SL(2, ℤ)) ^ 2) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [sq]

lemma neg_one_ne : (-1 : SL(2, ℤ)) ≠ 1 := by
  intro h
  have := congrArg (fun A : SL(2, ℤ) => (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) h
  simp at this

end OMA.P398568

open OMA.P398568 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_398568.main) := by
  rintro ⟨e⟩
  let g : CongruenceSubgroup.Gamma 2 := ⟨-1, neg_one_mem⟩
  have hg2 : g ^ 2 = 1 := Subtype.ext (by simp only [g, Subgroup.coe_pow, neg_one_sq',
    OneMemClass.coe_one])
  have hg1 : g ≠ 1 := fun h => neg_one_ne (congrArg Subtype.val h)
  have hx : (e.symm g) ^ 2 = 1 ^ 2 := by rw [← map_pow, hg2, map_one, one_pow]
  have hx1 : e.symm g = 1 := IsMulTorsionFree.pow_left_injective two_ne_zero hx
  apply hg1
  simpa using congrArg e hx1
