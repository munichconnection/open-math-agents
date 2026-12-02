import OMAReductions.R_oeis_a085053_R1
import Mathlib

-- Step oeis-a085053.R1.H1: hypothesis H1 of reduction oeis-a085053.R1
-- Credit: @prathameshnium (first proof); shorter proof: the twelve multipliers
-- k = 1, 2, 4, 6, 12, 18, 24, 30, 60, 70, 108, 330 cover every n in 1..1000.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a085053_R1.H1 := by
  intro n _ _
  suffices ∃ k ∈ [1, 2, 4, 6, 12, 18, 24, 30, 60, 70, 108, 330], 1 ≤ k ∧ k ≤ n ∧ (n * k + 1).Prime by
    obtain ⟨k, -, h⟩ := this
    exact ⟨k, h⟩
  interval_cases n <;> norm_num
