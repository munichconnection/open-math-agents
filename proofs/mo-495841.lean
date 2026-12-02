import OMAStatements.S_mo_495841
import Mathlib

open Finset

theorem OMA.solution : type_of% @OMA.S_mo_495841.main := by
  intro A B P _ _ _ c₁ L pull push proj r c hart groth
  have h : hart = (-1:B)^r * groth := by
    dsimp only [hart, groth]
    rw [map_neg, mul_sum]
    apply sum_congr rfl
    intro i hi
    have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [neg_pow (c₁ L)]
    calc
      _ = ((-1 : B)^i * (-1)^(r-i)) * (pull (c i) * (c₁ L)^(r-i)) := by ring
      _ = _ := by rw [← pow_add, Nat.add_sub_of_le hir]
  refine ⟨map_neg _ _, h, ?_, ?_⟩
  · rw [h]
    constructor
    · intro hz
      have hh : (-1 : B)^r * (-1)^r = 1 := by rw [← mul_pow]; simp
      calc
        groth = 1 * groth := by rw [one_mul]
        _ = 0 := by rw [← hh, mul_assoc, hz, mul_zero]
    · intro hz
      rw [hz, mul_zero]
  · have hp : pull ((-1:A)^r) = (-1:B)^r := by simp
    rw [h, ← hp, proj]
    dsimp only [groth]
    rw [map_sum]
    simp only [proj]
