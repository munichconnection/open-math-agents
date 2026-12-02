import OMAStatements.S_mo_83766
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Ring.ULift
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace

private abbrev DualNumbers := TrivSqZeroExt (ZMod 2) (ZMod 2)
private abbrev PolynomialRing := MvPolynomial (Fin 2 × Fin 2) ℤ

/-- The trace of a square has zero coefficient of the square-zero variable. -/
private theorem snd_trace_square (M : Matrix (Fin 2) (Fin 2) DualNumbers) :
    (Matrix.trace (M ^ 2)).snd = 0 := by
  have snd_square (x : DualNumbers) : (x * x).snd = 0 := by
    rw [TrivSqZeroExt.snd_mul, op_smul_eq_smul]
    exact CharTwo.add_self_eq_zero _
  simp only [pow_two, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    TrivSqZeroExt.snd_add, snd_square, zero_add, add_zero]
  rw [mul_comm (M 1 0) (M 0 1)]
  exact CharTwo.add_self_eq_zero _

/-- This matrix has determinant minus one and trace equal to a polynomial variable. -/
private noncomputable def counterexample : Matrix (Fin 2) (Fin 2) PolynomialRing :=
  !![MvPolynomial.X (0, 0), 1; 1, 0]

private theorem no_square_decomposition {ι : Type*} [Fintype ι]
    (B : ι → Matrix (Fin 2) (Fin 2) PolynomialRing) :
    counterexample ≠ ∑ b, (B b) ^ 2 := by
  intro h
  let ε : DualNumbers := TrivSqZeroExt.inr 1
  let specialize : PolynomialRing →+* DualNumbers :=
    MvPolynomial.eval₂Hom (Int.castRingHom _) fun _ => ε
  let mapped : Matrix (Fin 2) (Fin 2) PolynomialRing →+*
      Matrix (Fin 2) (Fin 2) DualNumbers := specialize.mapMatrix
  have lhs : (Matrix.trace (mapped counterexample)).snd = 1 := by
    simp [mapped, counterexample, Matrix.trace, Fin.sum_univ_two, specialize, ε]
  have rhs : (Matrix.trace (mapped (∑ b, (B b) ^ 2))).snd = 0 := by
    simp only [map_sum, map_pow, Matrix.trace_sum, TrivSqZeroExt.snd_sum, snd_trace_square,
      Finset.sum_const_zero]
  have htrace := congrArg (fun M => (Matrix.trace (mapped M)).snd) h
  exact one_ne_zero (lhs.symm.trans (htrace.trans rhs))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_83766.main) := by
  rintro ⟨_, _, correct⟩
  let lift : Matrix (Fin 2) (Fin 2) PolynomialRing ≃+*
      Matrix (Fin 2) (Fin 2) (ULift PolynomialRing) := ULift.ringEquiv.symm.mapMatrix
  have result := correct 2 2 (by decide) le_rfl _ (lift counterexample)
  have lowered := congrArg lift.symm result
  simp only [RingEquiv.symm_apply_apply, map_sum, map_pow] at lowered
  exact no_square_decomposition _ lowered
