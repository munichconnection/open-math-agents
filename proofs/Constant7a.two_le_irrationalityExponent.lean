import FormalConjectures.OptimizationConstants.«7a»

/-! Replace the bounded numerator argument with neighborhood separation for irrational
numbers and a strictly closer Dirichlet approximation. Earlier proofs by
@DasPechCodeWeg, @GuillaumeBAUD-coder, @konradsiebor and @jacklarmer. -/

open Filter Set

theorem OMA.solution : type_of% @Constant7a.two_le_irrationalityExponent := by
  intro x hx
  refine le_sSup ⟨2, ?_, by norm_num⟩
  norm_num
  refine ⟨1, frequently_atTop.mpr fun N => ?_⟩
  obtain ⟨ε, hε, hsep⟩ :=
    (hx.eventually_forall_le_dist_cast_rat_of_den_le N).exists_gt
  obtain ⟨r, hr⟩ := Rat.denseRange_cast.exists_dist_lt x hε
  obtain ⟨q, hq, hqr⟩ := Real.exists_rat_abs_sub_lt_and_lt_of_irrational hx r
  refine ⟨q.den, le_of_not_ge fun h => ?_, q.num, ?_, ?_⟩
  · exact (hsep q h).not_gt (hqr.trans (by simpa [Real.dist_eq] using hr))
  · rw [← Rat.cast_def]
    exact hx.ne_rat q
  · simpa [← Rat.cast_def] using hq

