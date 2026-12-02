import OMAStatements.S_mo_459347
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_459347.main := by
  intro h
  obtain ⟨y, hy⟩ := h
  have h0 := hy (0 : Fin 2) (by norm_num [OMA.S_mo_459347.labelCompatible])
  have h1 := hy (1 : Fin 2) (by norm_num [OMA.S_mo_459347.labelCompatible])
  have heq : false = true := by
    simpa [OMA.S_mo_459347.labelCompatible] using h0.symm.trans h1
  exact Bool.noConfusion heq
