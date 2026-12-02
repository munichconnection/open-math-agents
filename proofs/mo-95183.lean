import OMAStatements.S_mo_95183
import Mathlib

open Polynomial
open scoped BigOperators

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_95183.main) := by
  intro h
  let π : Representation ℂ (Equiv.Perm (Fin 2)) ℂ := 1
  obtain ⟨p, hp, he⟩ := h 1 π (fun _ => 0) (-1)
  letI : Unique {i : Fin 2 // i ≠ 0} := ⟨⟨⟨1, by decide⟩, by decide⟩, by
    rintro ⟨i, hi⟩
    apply Subtype.ext
    change i = 1
    have hi' : i = 0 ∨ i = 1 := by fin_cases i <;> decide
    exact hi'.resolve_left hi⟩
  let q := X * p.derivative + C 2 * p
  have hq (z : ℂ) (hz : z ≠ 0) : q.eval z = 0 := by
    have hh := he z (fun _ => hz)
    simp [π, Fintype.sum_unique] at hh
    simp [q]
    rw [hh]
    field_simp
    ring
  have hzero : q = 0 := by
    apply eq_zero_of_infinite_isRoot
    apply (Set.Finite.infinite_compl (Set.finite_singleton (0 : ℂ))).mono
    intro z hz
    exact hq z hz
  have hcoeff (k : ℕ) : p.coeff k = 0 := by
    have hh := congrArg (fun r : ℂ[X] => r.coeff k) hzero
    cases k with
    | zero => simpa [q, coeff_X_mul_zero, coeff_C_mul] using hh
    | succ k =>
      simp [q, coeff_X_mul, coeff_C_mul, coeff_derivative] at hh
      exact (mul_eq_zero.mp (show ((k : ℂ) + 3) * p.coeff (k + 1) = 0 by linear_combination hh)).resolve_left (by exact_mod_cast (show k + 3 ≠ 0 by omega))
  apply hp
  ext k
  exact hcoeff k
