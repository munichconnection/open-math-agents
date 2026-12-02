import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1

/-!
# Greedy interval transversal bounded by a disjoint subfamily

Every finite family `F` of nonempty closed natural-number intervals `[a, b]` admits a pairwise
disjoint subfamily `D ⊆ F` and a transversal `T` with `T.card ≤ D.card`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H2_R2_H1_R1.H1 := by
  suffices h : ∀ n : ℕ, ∀ F : Finset (ℕ × ℕ), F.card = n →
      (∀ e ∈ F, e.1 ≤ e.2) →
      ∃ D ⊆ F, ∃ T : Finset ℕ,
        (∀ e ∈ D, ∀ f ∈ D, e ≠ f → e.2 < f.1 ∨ f.2 < e.1) ∧
        T.card ≤ D.card ∧ ∀ e ∈ F, ∃ t ∈ T, e.1 ≤ t ∧ t ≤ e.2 by
    intro F hF
    exact h F.card F rfl hF
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro F hn hF
    by_cases hne : F.Nonempty
    · obtain ⟨e₀, he₀, hmin⟩ := Finset.exists_min_image F Prod.snd hne
      let F' := F.filter (fun e => e₀.2 < e.1)
      have hF'sub : F' ⊆ F := Finset.filter_subset _ _
      have he₀_not_F' : e₀ ∉ F' := by
        intro hmem
        have hlt : e₀.2 < e₀.1 := (Finset.mem_filter.mp hmem).2
        have hle : e₀.1 ≤ e₀.2 := hF e₀ he₀
        omega
      have hF'_ssub : F' ⊂ F := by
        rw [Finset.ssubset_iff_of_subset hF'sub]
        exact ⟨e₀, he₀, he₀_not_F'⟩
      have hF'_card : F'.card < n := by
        rw [← hn]
        exact Finset.card_lt_card hF'_ssub
      obtain ⟨D', hD'sub, T', hD'sep, hT'card, hT'hit⟩ :=
        ih F'.card hF'_card F' rfl (fun e he => hF e (hF'sub he))
      refine ⟨insert e₀ D', Finset.insert_subset_iff.mpr ⟨he₀, hD'sub.trans hF'sub⟩,
        insert e₀.2 T', ?_, ?_, ?_⟩
      · intro e he f hf hne_ef
        rcases Finset.mem_insert.mp he with rfl | heD' <;>
          rcases Finset.mem_insert.mp hf with rfl | hfD'
        · exact False.elim (hne_ef rfl)
        · left
          exact (Finset.mem_filter.mp (hD'sub hfD')).2
        · right
          exact (Finset.mem_filter.mp (hD'sub heD')).2
        · exact hD'sep e heD' f hfD' hne_ef
      · have he₀_not_D' : e₀ ∉ D' := fun h => he₀_not_F' (hD'sub h)
        rw [Finset.card_insert_of_notMem he₀_not_D']
        exact (Finset.card_insert_le e₀.2 T').trans (Nat.add_le_add_right hT'card 1)
      · intro e he
        by_cases he' : e₀.2 < e.1
        · obtain ⟨t, ht, ht1, ht2⟩ := hT'hit e (Finset.mem_filter.mpr ⟨he, he'⟩)
          exact ⟨t, Finset.mem_insert_of_mem ht, ht1, ht2⟩
        · exact ⟨e₀.2, Finset.mem_insert_self _ _, by omega, hmin e he⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨∅, Finset.Subset.refl _, ∅, by simp, le_rfl, by simp⟩
