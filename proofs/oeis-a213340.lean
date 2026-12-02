import OMAStatements.S_oeis_a213340
import Mathlib

open OMA.S_oeis_a213340

theorem OMA.solution : type_of% @OMA.S_oeis_a213340.main := by
  intro k t
  have hpNat : 0 < esValue k t := by
    unfold esValue
    omega
  have hmNat : 0 < middleFactor k t := by
    unfold middleFactor
    omega
  refine ⟨hpNat, hmNat, ?_⟩
  have hkNat : 0 < 2 * k + 1 := by omega
  have hp : ((esValue k t : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hpNat)
  have hm : ((middleFactor k t : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hmNat)
  have hk : ((2 * k + 1 : ℚ)) ≠ 0 := by exact_mod_cast (ne_of_gt hkNat)
  field_simp [hp, hm, hk]
  unfold esValue middleFactor
  push_cast
  ring
