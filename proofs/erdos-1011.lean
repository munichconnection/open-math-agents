import OMAStatements.S_erdos_1011


/-- A graph on `Fin n` has at most `Nat.card (Sym2 (Fin n))` edges, so one more than that
is a threshold for vacuous reasons. -/
lemma forcingThresholds_nonempty (r n : ℕ) :
    (OMA.S_erdos_1011.forcingThresholds r n).Nonempty := by
  refine ⟨Nat.card (Sym2 (Fin n)) + 1, ?_⟩
  intro G hm _ _
  have h : G.edgeSet.ncard ≤ Nat.card (Sym2 (Fin n)) := Set.ncard_le_card _
  omega


theorem OMA.solution : type_of% @OMA.S_erdos_1011.main := by
  refine ⟨fun r n => sInf (OMA.S_erdos_1011.forcingThresholds r n), fun r n => ?_⟩
  exact ⟨Nat.sInf_mem (forcingThresholds_nonempty r n),
    fun _ hm => Nat.sInf_le hm⟩
