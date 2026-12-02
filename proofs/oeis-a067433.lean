import OMAStatements.S_oeis_a067433

open OMA.S_oeis_a067433 in
theorem OMA.solution : type_of% @OMA.S_oeis_a067433.main := by
  have multiple (k : ℕ) : step (3*k) = k := by simp [step]
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    by_cases e : n = 1
    · exact ⟨0, e⟩
    by_cases h : n % 3 = 0
    · obtain ⟨t, ht⟩ := ih (n/3) (by omega) (by omega)
      exact ⟨t+1, by simpa [Function.iterate_succ_apply, step, h] using ht⟩
    · obtain ⟨t, ht⟩ := ih (n/3+1) (by omega) (by omega)
      refine ⟨t+2, ?_⟩
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
        show step n = 3*(n/3+1) by simp [step,h], multiple, ht]
