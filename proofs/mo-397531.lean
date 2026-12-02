import OMAStatements.S_mo_397531
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_397531.main := by
  intro n a b c t h x v f K X V
  have expand (w : Fin n → ℝ) : x + h * (∑ i, w i * (v + h * ∑ j, a i j * K j)) = x + h * (∑ i, w i) * v + h^2 * ∑ j, (∑ i, w i * a i j) * K j := by
    have aux : (∑ i, w i * (v + h * ∑ j, a i j * K j)) = v * (∑ i, w i) + h * ∑ j, (∑ i, w i * a i j) * K j := by
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (f := fun i j => w i * (h * (a i j * K j)))]
      simp only [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    rw [aux]
    ring
  constructor
  · rintro ⟨U, hu, hs, hx, hv⟩
    simp_rw [hu, expand] at hs hx
    exact ⟨hs, hx, hv⟩
  · rintro ⟨hs, hx, hv⟩
    refine ⟨fun i => v + h * ∑ j, a i j * K j, fun _ => rfl, ?_, ?_, hv⟩
    · simpa only [expand] using hs
    · simpa only [expand] using hx
