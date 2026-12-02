import OMAStatements.S_mo_232843
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_232843.main := by
  intro R A M _ _ _ _ _ _ _ _ _ _ _ _ _ n
  letI := Module.compHom (⋀[A]^n M) (algebraMap R A)
  obtain ⟨k, s, hs⟩ := Module.Finite.exists_fin (R := A) (M := M)
  have : Module.Free A M := Module.free_of_finite_type_torsion_free hs
  have : Module.Free A (⋀[A]^n M) := by infer_instance
  have : IsScalarTower R A (⋀[A]^n M) := ⟨fun r a x => by
    change (r • a) • x = algebraMap R A r • (a • x)
    rw [Algebra.smul_def, mul_smul]⟩
  exact Module.Flat.trans R A _
