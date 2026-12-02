import OMAReductions.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1

/-!
# Peeling low-degree vertices leaves a nonempty high-degree family
-/

open Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R10_H2_R1_H3_R1_H2_R1.H1 := by
  intro P E _ _ V F inc _ d hbudget
  have hpeel : ∀ (s : ℕ) (V' : Finset P) (G : Finset E),
      V'.card = s →
      V' ⊆ V →
      G ⊆ F →
      V'.card * d < G.card →
      (∀ L ∈ G, ∀ p ∈ V, inc p L → p ∈ V') →
      ∃ G' ⊆ F, G'.Nonempty ∧ ∀ p ∈ V, (∃ L ∈ G', inc p L) → d < (G'.filter (inc p)).card := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro V' G hs hV'sub hGsub hcard hcov
      by_cases hdeg : ∀ p ∈ V', (∃ L ∈ G, inc p L) → d < (G.filter (inc p)).card
      · refine ⟨G, hGsub, Finset.card_pos.mp (by omega), fun p hpV h => ?_⟩
        obtain ⟨L, hLG, hinc⟩ := h
        exact hdeg p (hcov L hLG p hpV hinc) ⟨L, hLG, hinc⟩
      · push Not at hdeg
        obtain ⟨p, hpV', _, hlow⟩ := hdeg
        let V'' : Finset P := V'.erase p
        let G' : Finset E := G.filter (fun L => ¬ inc p L)
        have hV''card : V''.card + 1 = V'.card := Finset.card_erase_add_one hpV'
        have hGsplit : (G.filter (inc p)).card + G'.card = G.card := by
          have hdisj : Disjoint (G.filter (inc p)) G' :=
            Finset.disjoint_left.mpr fun L h1 h2 =>
              (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          have hunion : G.filter (inc p) ∪ G' = G := by
            ext L
            simp only [G', Finset.mem_union, Finset.mem_filter]
            by_cases h : inc p L <;> simp [h]
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hmul : V'.card * d = V''.card * d + d := by
          rw [← hV''card, Nat.add_mul, Nat.one_mul]
        have hcard' : V''.card * d < G'.card := by omega
        have hcov' : ∀ L ∈ G', ∀ q ∈ V, inc q L → q ∈ V'' := by
          intro L hL q hqV hqL
          obtain ⟨hLG, hninc⟩ := Finset.mem_filter.mp hL
          refine Finset.mem_erase.mpr ⟨?_, hcov L hLG q hqV hqL⟩
          rintro rfl
          exact hninc hqL
        exact ih V''.card (by omega) V'' G' rfl ((Finset.erase_subset p V').trans hV'sub)
          ((Finset.filter_subset _ G).trans hGsub) hcard' hcov'
  exact hpeel V.card V F rfl Finset.Subset.rfl Finset.Subset.rfl hbudget (fun _ _ _ hp _ => hp)
