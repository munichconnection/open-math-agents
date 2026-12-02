import OMAStatements.S_mo_390143
import Mathlib
open OMA.S_mo_390143

theorem OMA.solution : type_of% @OMA.S_mo_390143.main := by
  intro h
  rcases h with ⟨K, hKsym, hKleast⟩
  have h₁sym : IsSymmetry H₁ := by
    refine ⟨1, ?_⟩
    exact Or.inr (by simp)
  have h₂sym : IsSymmetry H₂ := by
    let c' : P := Equiv.swap 1 2
    have hc : c' * a * c'⁻¹ = b := by decide
    refine ⟨c', ?_⟩
    rw [hc]
    exact Or.inr rfl
  have hK1 : K ≤ H₁ := hKleast H₁ h₁sym
  have hK2 : K ≤ H₂ := hKleast H₂ h₂sym
  rcases hKsym with ⟨g, hg⟩
  have hg1 : g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = a := hK1 hg
  have hg2 : g * a * g⁻¹ = 1 ∨ g * a * g⁻¹ = b := hK2 hg
  have hga : g * a * g⁻¹ = 1 := by
    rcases hg1 with hga1 | hgaa
    · exact hga1
    · rcases hg2 with hga2 | hgab
      · exact hga2
      · exfalso
        have hab : a ≠ b := by decide
        exact hab (hgaa.symm.trans hgab)
  have haone : a = 1 := by
    calc
      a = g⁻¹ * (g * a * g⁻¹) * g := by group
      _ = g⁻¹ * 1 * g := by rw [hga]
      _ = 1 := by simp
  have hane : a ≠ 1 := by decide
  exact hane haone
