import OMAStatements.S_mo_441508
import Mathlib

open Polynomial
open OMA.S_mo_441508

theorem OMA.solution : type_of% @OMA.S_mo_441508.main := by
  intro K _ _ n A _ _ _ _ π hinj hfin hdense I hI
  obtain ⟨a, haI, ha⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨p, hp, he⟩ := hfin a
  have aux : ∀ q : Polynomial (P K n), q ≠ 0 → q.eval₂ π.toRingHom a = 0 →
      ∃ f : P K n, f ≠ 0 ∧ π f ∈ I := by
    intro q
    induction h : q.natDegree using Nat.strong_induction_on generalizing q with
    | h d ih =>
      intro hq heq
      by_cases hc : q.coeff 0 = 0
      · obtain ⟨r, hr⟩ := (X_dvd_iff.mpr hc)
        have hr0 : r ≠ 0 := by rintro rfl; simp_all
        have hd : r.natDegree < d := by rw [← h, hr, natDegree_mul X_ne_zero hr0, natDegree_X]; omega
        apply ih _ hd r rfl hr0
        rw [hr, eval₂_mul, eval₂_X] at heq
        exact (mul_eq_zero.mp heq).resolve_left ha
      · refine ⟨q.coeff 0, hc, ?_⟩
        have he' := congrArg (fun u : Polynomial (P K n) => u.eval₂ π.toRingHom a) q.divX_mul_X_add
        change (q.divX * X + C (q.coeff 0)).eval₂ π.toRingHom a = _ at he'
        simp only [eval₂_add, eval₂_mul, eval₂_X, eval₂_C, heq] at he'
        apply I.neg_mem_iff.mp
        change -π.toRingHom (q.coeff 0) ∈ I
        rw [← eq_neg_of_add_eq_zero_left he']
        exact I.mul_mem_left _ haI
  obtain ⟨f, hf, hm⟩ := aux p hp.ne_zero he
  obtain ⟨x, hx⟩ := hdense f hf
  exact ⟨x, fun h => hx (h _ hm)⟩
