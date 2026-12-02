import FormalConjectures.OpenQuantumProblems.«23»

/-!
The original proof is by @iskan-ai, with earlier shortenings by @jacklarmer and @suii00.
The previous shortening by @AlfredMelson unfolded the amplitudes and cube root.
This version combines the case simplification and uses grind for the power identities.
-/

open OpenQuantumProblem23 in
theorem OMA.solution : type_of% @OpenQuantumProblem23.qubitSICFamily_pairwise := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp_all [overlapSq, qubitSICFamily, vec2, Complex.normSq_apply, pow_two, ω, sicOverlapSq] <;>
    ring_nf <;>
    norm_num [tetraA, tetraB, div_pow, mul_pow,
      show ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 ∧ x ^ 6 = (x ^ 2) ^ 3 by grind] <;>
    ring_nf <;> norm_num [Real.sq_sqrt]
