import OMAStatements.S_mo_478120
import Mathlib
open Module
open OMA.S_mo_478120
noncomputable section
theorem OMA.solution : type_of% @OMA.S_mo_478120.main := by
  intro k A M N _ _ _ _ _ _ _ _ _ ι _ b r s
  have hk : (constraints b r s).ker = Intertwiner r s := by
    ext f
    change (constraints b r s f = 0) ↔ (∀ a x, f (r a x) = s a (f x))
    constructor
    · intro h a x
      have hb : ∀ i, f (r (b i) x) = s (b i) (f x) := by
        intro i
        have hi := congrArg (fun z => z i x) h
        exact sub_eq_zero.mp hi
      let u : A →ₗ[k] N :=
        { toFun := fun a => f (r a x)
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      let v : A →ₗ[k] N :=
        { toFun := fun a => s a (f x)
          map_add' := by intros; simp
          map_smul' := by intros; simp }
      have huv : u = v := b.ext (fun i => hb i)
      exact congrArg (fun t : A →ₗ[k] N => t a) huv
    · intro h
      ext i x
      exact sub_eq_zero.mpr (h (b i) x)
  have hr := (constraints b r s).finrank_range_add_finrank_ker
  rw [hk, Module.finrank_linearMap] at hr
  omega
end
