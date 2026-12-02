import OMAReductions.R_oeis_a124867_R1

-- Step oeis-a124867.R1.H1: hypothesis H1 of reduction oeis-a124867.R1
-- Credit: @prathameshnium (first proof); shorter proof: r = n - p - q is forced, and nineteen prime pairs (p, q) cover every
-- n in 18..1017.

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_oeis_a124867_R1.H1 := by
  intro n _ _
  suffices ∃ x ∈ [(2, 3), (2, 5), (2, 7), (2, 11), (2, 13), (2, 19), (2, 31), (2, 107), (2, 109),
      (2, 149), (3, 5), (3, 7), (3, 11), (3, 17), (5, 7), (5, 11), (7, 11), (7, 17), (13, 19)],
      x.1.Prime ∧ x.2.Prime ∧ x.1 < x.2 ∧ x.2 < n - x.1 - x.2 ∧ (n - x.1 - x.2).Prime by
    obtain ⟨⟨p, q⟩, -, a, b, c, d, e⟩ := this
    exact ⟨p, q, _, a, b, e, c, d, by omega⟩
  interval_cases n <;> norm_num
