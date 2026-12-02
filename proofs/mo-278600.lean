import OMAStatements.S_mo_278600
import Mathlib

namespace OMA.S_mo_278600.Proof

open OMA.S_mo_278600

private lemma totalChernPoly_coeff_two (k l : ℤ) :
    (totalChernPoly k l).coeff 2 = k * l := by
  have h :
      totalChernPoly k l =
        1 + Polynomial.C (k + l) * Polynomial.X + Polynomial.C (k * l) * Polynomial.X ^ 2 := by
    simp only [totalChernPoly, lineBundleChernPoly, map_add, map_mul]
    ring
  rw [h]
  simp only [Polynomial.coeff_add, Polynomial.coeff_one, Polynomial.coeff_C_mul,
    Polynomial.coeff_X, Polynomial.coeff_X_pow]
  simp

private lemma eulerClass_eq (n : ℕ) (k l : ℤ) :
    eulerClass n k l = (k * l) • (hyperplaneClass n) ^ 2 := by
  rw [eulerClass, totalChernPoly_coeff_two]

private noncomputable def canonicalDifferential (n : ℕ) (k l : ℤ) :
    SerreDifferential n k l where
  toAddMonoidHom :=
    { toFun := fun x => TrivSqZeroExt.inl (TrivSqZeroExt.snd x * eulerClass n k l)
      map_zero' := by simp
      map_add' := fun x y => by simp [add_mul] }
  leibniz := fun x y => by
    apply TrivSqZeroExt.ext
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, signGrad, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_sub,
        TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_mul, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, sub_zero]
      ring
    · simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, signGrad, TrivSqZeroExt.snd_inl,
        TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl,
        TrivSqZeroExt.fst_sub, TrivSqZeroExt.fst_inr, TrivSqZeroExt.snd_sub,
        TrivSqZeroExt.snd_inr, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
        MulOpposite.unop_op, sub_zero, zero_sub, mul_zero, zero_add]
      ring
  map_base := fun a => by
    simp
  transgression := by
    simp

private lemma map_inr (n : ℕ) (k l : ℤ) (d : SerreDifferential n k l) (a : CohomologyCP n) :
    d.toAddMonoidHom (TrivSqZeroExt.inr a) =
      TrivSqZeroExt.inl (a * eulerClass n k l) := by
  have hprod :
      TrivSqZeroExt.inr a =
        (TrivSqZeroExt.inl a : E4Page n) * TrivSqZeroExt.inr 1 := by
    apply TrivSqZeroExt.ext <;> simp
  rw [hprod, d.leibniz, d.map_base, d.transgression]
  apply TrivSqZeroExt.ext
  · simp [signGrad]
  · simp [signGrad]

private lemma map_eq (n : ℕ) (k l : ℤ) (d : SerreDifferential n k l) (x : E4Page n) :
    d.toAddMonoidHom x =
      TrivSqZeroExt.inl (TrivSqZeroExt.snd x * eulerClass n k l) := by
  have hx : x = TrivSqZeroExt.inl (TrivSqZeroExt.fst x) + TrivSqZeroExt.inr (TrivSqZeroExt.snd x) := by
    apply TrivSqZeroExt.ext <;> simp
  conv_lhs => rw [hx]
  rw [map_add, d.map_base, zero_add, map_inr]

private lemma hyperplaneClass_pow_eq_zero {n m : ℕ} (hm : n < m) :
    hyperplaneClass n ^ m = 0 := by
  have hstep : hyperplaneClass n ^ (n + 1) = 0 := by
    rw [hyperplaneClass, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hle : n + 1 ≤ m := hm
  rw [← Nat.add_sub_of_le hle, pow_add, hstep, zero_mul]

private lemma zsmul_hyperplaneClass_pow_eq_zero_iff {n m : ℕ} (hm : m ≤ n) (z : ℤ) :
    z • hyperplaneClass n ^ m = 0 ↔ z = 0 := by
  constructor
  · intro hz
    have hq :
        Ideal.Quotient.mk (Ideal.span {(Polynomial.X : Polynomial ℤ) ^ (n + 1)})
            (Polynomial.C z * Polynomial.X ^ m) = 0 := by
      have hCz : Polynomial.C z = (z : Polynomial ℤ) := by simp
      rw [map_mul, map_pow, hCz, map_intCast]
      simpa [hyperplaneClass, zsmul_eq_mul] using hz
    rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hq
    rcases hq with ⟨q, hq⟩
    have hcoeff := congr_arg (fun p : Polynomial ℤ => p.coeff m) hq
    simp only [Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_X_pow_mul'] at hcoeff
    have hnotle : ¬ n + 1 ≤ m := by omega
    simp only [hnotle, ↓reduceIte] at hcoeff
    exact hcoeff
  · rintro rfl
    simp

end OMA.S_mo_278600.Proof

theorem OMA.solution : type_of% @OMA.S_mo_278600.main := by
  intro n k l
  refine ⟨⟨OMA.S_mo_278600.Proof.canonicalDifferential n k l⟩, fun d => ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    rw [OMA.S_mo_278600.Proof.map_eq n k l d x, d.map_base]
  · intro j
    rw [OMA.S_mo_278600.Proof.map_inr, OMA.S_mo_278600.Proof.eulerClass_eq,
      mul_smul_comm, ← pow_add]
  · intro j hj
    rw [OMA.S_mo_278600.Proof.map_inr, OMA.S_mo_278600.Proof.eulerClass_eq,
      mul_smul_comm, ← pow_add, OMA.S_mo_278600.Proof.hyperplaneClass_pow_eq_zero hj,
      smul_zero, TrivSqZeroExt.inl_zero]
  · intro j hj c
    rw [OMA.S_mo_278600.Proof.map_inr, OMA.S_mo_278600.Proof.eulerClass_eq,
      smul_mul_assoc, mul_smul_comm, ← pow_add, smul_smul,
      show TrivSqZeroExt.inl ((c * (k * l)) • OMA.S_mo_278600.hyperplaneClass n ^ (j + 2)) = 0 ↔
        (c * (k * l)) • OMA.S_mo_278600.hyperplaneClass n ^ (j + 2) = 0 from
        by
          constructor
          · intro h
            have h' := congr_arg TrivSqZeroExt.fst h
            simpa using h'
          · intro h
            rw [h, TrivSqZeroExt.inl_zero]]
    exact OMA.S_mo_278600.Proof.zsmul_hyperplaneClass_pow_eq_zero_iff hj (c * (k * l))
