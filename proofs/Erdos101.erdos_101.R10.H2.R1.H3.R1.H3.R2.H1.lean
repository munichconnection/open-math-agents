import OMAReductions.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2

/-!
# Iterative minimum-degree core peeling on strictly ordered four-block transversal families
-/

open Finset
open scoped Classical BigOperators

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R10_H2_R1_H3_R1_H3_R2.H1 := by
  intro η hη P Q D hQP _hord hDcard hDcov
  have hQsum : ∑ i : Fin 4, (Q i).card ≤ 4 * P.card := by
    calc
      ∑ i : Fin 4, (Q i).card ≤ ∑ _i : Fin 4, P.card :=
        Finset.sum_le_sum fun i _ => Finset.card_le_card (hQP i)
      _ = 4 * P.card := by simp
  have hpeel : ∀ (s : ℕ) (Q' : Fin 4 → Finset (ℝ × ℝ)) (D' : Finset (ℝ × ℝ)),
      ∑ i : Fin 4, (Q' i).card = s →
      (∀ i, Q' i ⊆ Q i) →
      D' ⊆ D →
      (∀ l ∈ D', ∀ i : Fin 4, ∃ v ∈ Q' i, v.2 = l.1 * v.1 + l.2) →
      (D.card : ℝ) + (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q' i).card : ℕ) : ℝ) ≤
        (D'.card : ℝ) + (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) →
      ∃ (Q'' : Fin 4 → Finset (ℝ × ℝ)) (D'' : Finset (ℝ × ℝ)),
        (∀ i, Q'' i ⊆ Q i) ∧ D'' ⊆ D ∧
        (η / 2) * (P.card : ℝ) ^ 2 ≤ (D''.card : ℝ) ∧
        (∀ l ∈ D'', ∀ i : Fin 4, ∃ v ∈ Q'' i, v.2 = l.1 * v.1 + l.2) ∧
        (∀ i : Fin 4, ∀ v ∈ Q'' i,
          (η / 8) * (P.card : ℝ) ≤ ((D''.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)) := by
    intro s
    induction s using Nat.strong_induction_on with
    | h s ih =>
      intro Q' D' hs hQ'sub hD'sub hD'cov hinv
      by_cases hdeg : ∀ i : Fin 4, ∀ v ∈ Q' i,
          (η / 8) * (P.card : ℝ) ≤ ((D'.filter (fun l => v.2 = l.1 * v.1 + l.2)).card : ℝ)
      · refine ⟨Q', D', hQ'sub, hD'sub, ?_, hD'cov, hdeg⟩
        have hQsum_r : ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤ 4 * (P.card : ℝ) := by
          exact_mod_cast hQsum
        have hcoef : 0 ≤ (η / 8) * (P.card : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
        have hterm1 : 0 ≤ (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q' i).card : ℕ) : ℝ) :=
          mul_nonneg hcoef (Nat.cast_nonneg _)
        have hterm2 : (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) ≤
            (η / 8) * (P.card : ℝ) * (4 * (P.card : ℝ)) :=
          mul_le_mul_of_nonneg_left hQsum_r hcoef
        have hident : (η / 8) * (P.card : ℝ) * (4 * (P.card : ℝ)) = (η / 2) * (P.card : ℝ) ^ 2 := by
          ring
        linarith
      · push Not at hdeg
        obtain ⟨i₀, v₀, hv₀, hlow⟩ := hdeg
        let Q'' : Fin 4 → Finset (ℝ × ℝ) := fun i => if i = i₀ then (Q' i).erase v₀ else Q' i
        let D'' : Finset (ℝ × ℝ) := D'.filter (fun l => ¬ (v₀.2 = l.1 * v₀.1 + l.2))
        have hQ''sub : ∀ i, Q'' i ⊆ Q i := by
          intro i
          dsimp [Q'']
          split_ifs
          · exact (Finset.erase_subset v₀ (Q' i)).trans (hQ'sub i)
          · exact hQ'sub i
        have hD''sub : D'' ⊆ D := (Finset.filter_subset _ D').trans hD'sub
        have hD''cov : ∀ l ∈ D'', ∀ i : Fin 4, ∃ v ∈ Q'' i, v.2 = l.1 * v.1 + l.2 := by
          intro l hl i
          obtain ⟨hl', hneq⟩ := Finset.mem_filter.mp hl
          obtain ⟨v, hv, hveq⟩ := hD'cov l hl' i
          dsimp [Q'']
          split_ifs with h
          · refine ⟨v, Finset.mem_erase.mpr ⟨?_, hv⟩, hveq⟩
            rintro rfl
            exact hneq hveq
          · exact ⟨v, hv, hveq⟩
        have hhead : ((Q' i₀).erase v₀).card + 1 = (Q' i₀).card := Finset.card_erase_add_one hv₀
        have hsum_drop : (∑ i : Fin 4, (Q'' i).card) + 1 = ∑ i : Fin 4, (Q' i).card := by
          dsimp [Q'']
          fin_cases i₀ <;> simp [Fin.sum_univ_four] at hhead ⊢ <;> omega
        have hcard_split :
            (D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2)).card + D''.card = D'.card := by
          have hdisj : Disjoint (D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2)) D'' :=
            Finset.disjoint_left.mpr fun l hl1 hl2 =>
              (Finset.mem_filter.mp hl2).2 (Finset.mem_filter.mp hl1).2
          have hunion : D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2) ∪ D'' = D' := by
            ext l
            simp only [D'', Finset.mem_union, Finset.mem_filter]
            tauto
          rw [← Finset.card_union_of_disjoint hdisj, hunion]
        have hinv'' : (D.card : ℝ) + (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q'' i).card : ℕ) : ℝ) ≤
            (D''.card : ℝ) + (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q i).card : ℕ) : ℝ) := by
          have hcs : ((D'.filter (fun l => v₀.2 = l.1 * v₀.1 + l.2)).card : ℝ) + (D''.card : ℝ) =
              (D'.card : ℝ) := by
            exact_mod_cast hcard_split
          have hsd : ((∑ i : Fin 4, (Q'' i).card : ℕ) : ℝ) + 1 =
              ((∑ i : Fin 4, (Q' i).card : ℕ) : ℝ) := by
            exact_mod_cast hsum_drop
          have hmul : (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q' i).card : ℕ) : ℝ) =
              (η / 8) * (P.card : ℝ) * ((∑ i : Fin 4, (Q'' i).card : ℕ) : ℝ) + (η / 8) * (P.card : ℝ) := by
            rw [← hsd]
            ring
          linarith
        exact ih (∑ i : Fin 4, (Q'' i).card) (by omega) Q'' D'' rfl hQ''sub hD''sub hD''cov hinv''
  exact hpeel (∑ i : Fin 4, (Q i).card) Q D rfl (fun _ => Subset.rfl) Subset.rfl hDcov le_rfl
