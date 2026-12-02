import OMAStatements.S_mo_141030
import Mathlib
open Polynomial
open OMA.S_mo_141030
noncomputable section
private abbrev A := PowerSeries ℂ
private abbrev pi : A := PowerSeries.X
private abbrev p : A[X] := X
private abbrev q : A[X] := X + C pi * X^2
private lemma disc : p.discr = 1 := by
  letI : Unique (Fin (p.natDegree - 1 + p.natDegree)) := by
    simp only [p, natDegree_X]
    exact (inferInstance : Unique (Fin 1))
  rw [Polynomial.discr, Matrix.det_unique]
  have hv : ∀ j : Fin (p.natDegree - 1 + p.natDegree), j.val = 0 := by
    intro j
    have hj := j.isLt
    simp [p] at hj
    omega
  simp [Polynomial.sylvesterDeriv, p, hv, Matrix.updateRow, Function.update]
  split_ifs with h
  · rfl
  · exact (h (Subsingleton.elim _ _)).elim
private lemma qdeg : q.natDegree = 2 := by
  have h : (C pi * (X : A[X])^2).natDegree = 2 := by
    simp [natDegree_mul, PowerSeries.X_ne_zero]
  rw [q, natDegree_add_eq_right_of_natDegree_lt]
  · exact h
  · simp [h]
private lemma noiso : ¬ Nonempty (Q p ≃+* Q q) := by
  rintro ⟨e⟩
  have ep := quotientSpanXSubCAlgEquiv (0 : A)
  rw [map_zero, sub_zero] at ep
  let f : Q q ≃+* A := e.symm.trans ep.toRingEquiv
  let m := Ideal.Quotient.mk (Ideal.span {q})
  have hz : m (X : A[X]) * m (1 + C pi * X) = 0 := by
    rw [← map_mul]
    have he : (X : A[X]) * (1 + C pi * X) = q := by dsimp [q]; ring
    rw [he, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span (by simp)
  have hz' : f (m X) * f (m (1 + C pi * X)) = 0 := by
    rw [← map_mul, hz, map_zero]
  rcases mul_eq_zero.mp hz' with h | h
  · have hm : m X = 0 := f.injective (by simpa using h)
    have hd : q ∣ (X : A[X]) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    have := natDegree_le_of_dvd hd (X_ne_zero : (X : A[X]) ≠ 0)
    simp [qdeg] at this
  · have hm : m (1 + C pi * X) = 0 := f.injective (by simpa using h)
    have hd : q ∣ (1 + C pi * X : A[X]) := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hm)
    have hh : (1 + C pi * (X : A[X])).natDegree = 1 := by
      rw [natDegree_add_eq_right_of_natDegree_lt]
      · simp [natDegree_mul, PowerSeries.X_ne_zero]
      · simp [natDegree_mul, PowerSeries.X_ne_zero]
    have hn : (1 + C pi * (X : A[X])) ≠ 0 := by intro h; simp [h] at hh
    have hle := natDegree_le_of_dvd hd hn
    rw [qdeg, hh] at hle
    omega
private lemma cong : C pi ∣ q - p := by
  refine ⟨X^2, ?_⟩
  simp [q, p]
theorem OMA.both_fail : ¬ FieldClaim ∧ ¬ ArtinianClaim := by
  constructor
  · intro h
    apply noiso
    apply h ℂ p q 0
    · simp [disc]
    · simpa using cong
  · intro h
    apply noiso
    apply h ℂ p q
    simpa [disc] using cong
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_141030.main) := by
  exact fun h => OMA.both_fail.1 h.1
