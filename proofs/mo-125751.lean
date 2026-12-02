import OMAStatements.S_mo_125751
import Mathlib

namespace OMA.P_mo_125751

open OMA.S_mo_125751

private structure Witness where
  upper : List ℕ
  lower : List ℕ
  satisfied : Finset (Fin 5)
  violated : Finset (Fin 5)

private def witnesses : Fin 8 → Witness := ![
  ⟨[1, 0, 5, 8, 9, 2, 7, 6, 3, 4], [6, 5, 7, 8, 9, 1, 0, 2, 3, 4], {0, 1, 2, 3}, {3}⟩,
  ⟨[5, 7, 6, 8, 9, 0, 2, 1, 3, 4], [1, 0, 5, 8, 9, 2, 7, 6, 3, 4], {0, 1, 2, 3}, {2}⟩,
  ⟨[1, 0, 3, 2, 9, 6, 5, 8, 7, 4], [1, 0, 5, 7, 9, 2, 8, 3, 6, 4], {0, 1, 2, 4}, {1}⟩,
  ⟨[1, 0, 5, 6, 9, 2, 3, 8, 7, 4], [2, 5, 0, 6, 9, 1, 3, 8, 7, 4], {0, 1, 3, 4}, {4}⟩,
  ⟨[1, 0, 5, 7, 9, 2, 8, 3, 6, 4], [1, 0, 5, 6, 9, 2, 3, 8, 7, 4], {0, 1, 2, 4}, {4}⟩,
  ⟨[2, 5, 0, 6, 9, 1, 3, 8, 7, 4], [1, 0, 3, 2, 9, 6, 5, 8, 7, 4], {0, 1, 3, 4}, {0}⟩,
  ⟨[1, 0, 3, 2, 5, 4, 8, 9, 6, 7], [1, 0, 5, 6, 7, 2, 3, 4, 9, 8], {0, 2, 3, 4}, {3}⟩,
  ⟨[1, 0, 5, 6, 7, 2, 3, 4, 9, 8], [2, 3, 0, 1, 5, 4, 7, 6, 9, 8], {1, 2, 3, 4}, {2}⟩
]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem witness_valid (i : Fin 8) :
    let w := witnesses i
    IsMatching 5 w.upper = true ∧ IsMatching 5 w.lower = true ∧
      (∀ c ∈ w.satisfied, Holds 5 w.upper c = true ∧ Holds 5 w.lower c = true) ∧
      (∀ c ∈ w.violated, Holds 5 (compose 5 w.upper w.lower) c = false) := by
  fin_cases i <;> decide

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem witness_for (selected : Finset (Fin 5)) (h₁ : selected.Nonempty)
    (h₂ : selected ≠ Finset.univ) :
    ∃ i : Fin 8, selected ⊆ (witnesses i).satisfied ∧
      ∃ c ∈ selected, c ∈ (witnesses i).violated := by
  have all :
      ∀ s : Finset (Fin 5), s.Nonempty → s ≠ Finset.univ →
        ∃ i : Fin 8, s ⊆ (witnesses i).satisfied ∧
          ∃ c ∈ s, c ∈ (witnesses i).violated := by decide
  exact all selected h₁ h₂

end OMA.P_mo_125751

open OMA.P_mo_125751 OMA.S_mo_125751

theorem OMA.solution : type_of% @OMA.S_mo_125751.main := by
  intro selected h₁ h₂
  obtain ⟨i, hs, c, hc, hv⟩ := witness_for selected h₁ h₂
  obtain ⟨hu, hl, hholds, hfails⟩ := witness_valid i
  exact ⟨5, (witnesses i).upper, (witnesses i).lower, hu, hl,
    fun a ha => hholds a (hs ha), c, hc, hfails c hv⟩
