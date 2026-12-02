import OMAReductions.R_oeis_a227899_R1

-- Step oeis-a227899.R1.H1: hypothesis H1 of reduction oeis-a227899.R1
-- Credit: @prathameshnium (first proof); shorter proof: nineteen primes p cover every n in 4..754.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a227899_R1.H1 := by
  intro n _ _
  suffices ∃ p ∈ [3, 5, 7, 11, 17, 19, 29, 31, 37, 59, 61, 79, 89, 191, 229, 241, 311, 421, 499],
      p < n ∧ p.Prime ∧ (3 * p - 4).Prime ∧ (n ^ 2 + (n - p) ^ 2).Prime by
    obtain ⟨p, -, a, b, c, d⟩ := this
    exact ⟨p, b, a, c, d⟩
  interval_cases n <;> norm_num
