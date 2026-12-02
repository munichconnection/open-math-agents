import OMAStatements.S_mo_462730
import Mathlib
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_462730.main := by
  intro n K A _ _ _ _ hn f
  have ht (X : Matrix (Fin n) (Fin n) K) :
      Matrix.trace (X - (Matrix.trace X / (n : K)) • 1) = 0 := by
    simp [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, hn]
  have hf (X : Matrix (Fin n) (Fin n) K) :
      f X = f (X - (Matrix.trace X / (n : K)) • 1) + (Matrix.trace X / (n : K)) • f 1 := by
    simp
  refine ⟨⟨?_, ?_⟩, fun X => ⟨ht X, hf X⟩⟩
  · intro h
    refine ⟨fun X Y _ _ => h X Y, ?_⟩
    intro X _
    apply sub_eq_zero.mp
    have hh := h X 1
    simpa using hh.symm
  · rintro ⟨h, hc⟩ X Y
    let c := Matrix.trace X / (n : K)
    let d := Matrix.trace Y / (n : K)
    let U := X - c • (1 : Matrix (Fin n) (Fin n) K)
    let W := Y - d • (1 : Matrix (Fin n) (Fin n) K)
    have hu : Matrix.trace U = 0 := ht X
    have hw : Matrix.trace W = 0 := ht Y
    have hb : U * W - W * U = X * Y - Y * X := by
      dsimp [U, W]
      simp only [sub_mul, mul_sub, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul]
      simp only [smul_sub, smul_smul]
      rw [mul_comm d c]
      abel
    have hh := h U W hu hw
    rw [hb] at hh
    rw [hh, hf X, hf Y]
    change f U * f W - f W * f U =
      (f U + c • f 1) * (f W + d • f 1) - (f W + d • f 1) * (f U + c • f 1)
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, smul_smul]
    rw [hc U hu, hc W hw, mul_comm d c]
    abel
