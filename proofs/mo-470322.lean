import OMAStatements.S_mo_470322
import Mathlib

open OMA.S_mo_470322

private theorem overlap_identity {R : Type} [Ring R] (x y : R) :
    x*(x*y) - (x*x-y)*y = y*y := by noncomm_ring

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_470322.main) := by
  intro h
  let K := ZMod 2
  let R := FreeAlgebra K Bool
  let x : R := FreeAlgebra.ι K false
  let y : R := FreeAlgebra.ι K true
  let q : Bool → R := fun t => if t then x*y else x*x
  let l : Bool → R := fun t => if t then 0 else -y
  have hw (w : List Bool) : (w.map (FreeAlgebra.ι K)).prod ∈ words K Bool (· = w.length) :=
    Submodule.subset_span ⟨w, rfl, rfl⟩
  have hy : y ∈ words K Bool (· = 1) := by simpa [y] using hw [true]
  have hyy : y*y ∈ words K Bool (· = 2) := by simpa [y] using hw [true,true]
  have hxy : x*y ∈ words K Bool (· = 2) := by simpa [x,y] using hw [false,true]
  have hxx : x*x ∈ words K Bool (· = 2) := by simpa [x] using hw [false,false]
  let I : TwoSidedIdeal R := TwoSidedIdeal.span (Set.range (fun t => q t + l t))
  have hr : gradedRelations K Bool I = TwoSidedIdeal.span (Set.range q) :=
    h K Bool Bool l q (by intro t; cases t; exact (words K Bool (· = 1)).neg_mem hy; exact (words K Bool (· = 1)).zero_mem) (by intro t; cases t; exact hxx; exact hxy)
  have gen (t : Bool) : q t + l t ∈ I := TwoSidedIdeal.subset_span ⟨t,rfl⟩
  have ha : x*x-y ∈ I := by simpa [q,l,sub_eq_add_neg] using gen false
  have hb : x*y ∈ I := by simpa [q,l] using gen true
  have hc := I.sub_mem (I.mul_mem_left x (x*y) hb) (I.mul_mem_right (x*x-y) y ha)
  rw [overlap_identity] at hc
  have hg : y*y ∈ gradedRelations K Bool I := TwoSidedIdeal.subset_span ⟨2,hyy,0,(words K Bool (· < 2)).zero_mem,by simpa using hc⟩
  rw [hr] at hg
  let f : R →ₐ[K] K := FreeAlgebra.lift K (fun t : Bool => if t then 1 else 0)
  have fx : f x = 0 := by
    rw [show x = FreeAlgebra.ι K false by rfl, FreeAlgebra.lift_ι_apply]
    simp
  have fy : f y = 1 := by
    rw [show y = FreeAlgebra.ι K true by rfl, FreeAlgebra.lift_ι_apply]
    simp
  have hk : TwoSidedIdeal.span (Set.range q) ≤ TwoSidedIdeal.ker f := TwoSidedIdeal.span_le.mpr (by
    rintro _ ⟨t,rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    cases t <;> simp [q, fx, fy])
  have hz := (TwoSidedIdeal.mem_ker f).mp (hk hg)
  simpa [fy] using hz
