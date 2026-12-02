import OMAStatements.S_mo_425071
import Mathlib

open Cardinal Function Set OMA.S_mo_425071

namespace OMA.P_mo_425071

universe u

private theorem exists_superset_mk {B : Type u} (R : Set B) (k : Cardinal.{u})
    (hR : Cardinal.mk R ≤ k) (hB : k ≤ Cardinal.mk B) :
    ∃ C : Set B, R ⊆ C ∧ Cardinal.mk C = k := by
  rcases lt_or_ge k ℵ₀ with hk | hk
  · have hR' : R.encard ≤ Cardinal.toENat k := Cardinal.toENat.monotone' hR
    have hB' : Cardinal.toENat k ≤ (Set.univ : Set B).encard := by
      change Cardinal.toENat k ≤ Cardinal.toENat (Cardinal.mk (Set.univ : Set B))
      rw [Cardinal.mk_univ]
      exact Cardinal.toENat.monotone' hB
    obtain ⟨C, hRC, _, hC⟩ :=
      Set.exists_superset_subset_encard_eq (Set.subset_univ R) hR' hB'
    have he : Cardinal.toENat (Cardinal.mk C) = Cardinal.toENat k := hC
    have hCfin : Cardinal.mk C < ℵ₀ := by
      rw [← Cardinal.toENat_lt_top, he]
      exact Cardinal.toENat_lt_top.mpr hk
    exact ⟨C, hRC, (Cardinal.toENat_eq_iff_of_le_aleph0 hCfin.le hk.le).mp he⟩
  · obtain ⟨D, hD⟩ := Cardinal.le_mk_iff_exists_set.mp hB
    refine ⟨R ∪ D, Set.subset_union_left, le_antisymm ?_ ?_⟩
    · calc
        Cardinal.mk (R ∪ D : Set B) ≤ Cardinal.mk R + Cardinal.mk D := Cardinal.mk_union_le R D
        _ = k := by rw [hD, Cardinal.add_eq_max' hk, max_eq_right hR]
    · rw [← hD]
      exact Cardinal.mk_le_mk_of_subset Set.subset_union_right

private theorem exists_refinement {A B V : Type u} (p : B → V)
    (hA : Cardinal.mk (Set.range p) ≤ Cardinal.mk A) (hB : Cardinal.mk A ≤ Cardinal.mk B) :
    ∃ (f : B → A), Surjective f ∧ ∀ ⦃a b⦄, f a = f b → p a = p b := by
  classical
  obtain ⟨r, hr⟩ := (Set.rangeFactorization_surjective (f := p)).hasRightInverse
  have hR : Cardinal.mk (Set.range r) ≤ Cardinal.mk A := Cardinal.mk_range_le.trans hA
  obtain ⟨C, hRC, hC⟩ := exists_superset_mk (Set.range r) (Cardinal.mk A) hR hB
  obtain ⟨e⟩ : Nonempty (C ≃ A) := Cardinal.eq.mp hC
  -- Keep every chosen representative fixed. Send points outside C to their representatives.
  let c (b : B) : C :=
    if hb : b ∈ C then ⟨b, hb⟩
    else ⟨r (Set.rangeFactorization p b), hRC ⟨Set.rangeFactorization p b, rfl⟩⟩
  have hc : Surjective c := by
    intro x
    exact ⟨x.val, by simp [c, x.property]⟩
  have hcp (b : B) : p (c b).val = p b := by
    unfold c
    split
    · rfl
    · exact congrArg (fun x : Set.range p => x.val) (hr (Set.rangeFactorization p b))
  refine ⟨e ∘ c, e.surjective.comp hc, ?_⟩
  intro a b hab
  exact (hcp a).symm.trans ((congrArg (fun x : C => p x.val) (e.injective hab)).trans (hcp b))

end OMA.P_mo_425071

open OMA.P_mo_425071

theorem OMA.solution : type_of% @OMA.S_mo_425071.main := by
  intro A B T hT
  constructor
  · rintro ⟨f, S, hf, _, hST⟩
    refine ⟨?_, Cardinal.mk_le_of_surjective hf⟩
    obtain ⟨g, hg⟩ := hf.hasRightInverse
    let q : A → Set.range (profile T) := fun a =>
      ⟨profile T (g a), ⟨g a, rfl⟩⟩
    apply Cardinal.mk_le_of_surjective (f := q)
    rintro ⟨U, b, rfl⟩
    refine ⟨f b, Subtype.ext ?_⟩
    ext V
    change (V ∈ T ∧ g (f b) ∈ V) ↔ (V ∈ T ∧ b ∈ V)
    by_cases hV : V ∈ T
    · obtain ⟨W, _, rfl⟩ := hST.symm ▸ hV
      change (_ ∧ f (g (f b)) ∈ W) ↔ (_ ∧ f b ∈ W)
      rw [hg (f b)]
    · simp [hV]
  · rintro ⟨hA, hB⟩
    obtain ⟨f, hf, hker⟩ := exists_refinement (profile T) hA hB
    let S : Set (Set A) := (fun U => f '' U) '' T
    have hsat (U : Set B) (hU : U ∈ T) : f ⁻¹' (f '' U) = U := by
      ext b
      constructor
      · rintro ⟨a, ha, hab⟩
        have hm : U ∈ profile T a := ⟨hU, ha⟩
        rw [hker hab] at hm
        exact hm.2
      · intro hb
        exact ⟨b, hb, rfl⟩
    have hST : (fun U => f ⁻¹' U) '' S = T := by
      ext U
      constructor
      · rintro ⟨V, ⟨W, hW, rfl⟩, rfl⟩
        change f ⁻¹' (f '' W) ∈ T
        rwa [hsat W hW]
      · intro hU
        exact ⟨f '' U, ⟨U, hU, rfl⟩, hsat U hU⟩
    refine ⟨f, S, hf, ?_, hST⟩
    intro U hU V hV hne hUV
    apply hne
    apply hf.preimage_injective
    apply hT.eq
    · rw [← hST]
      exact ⟨U, hU, rfl⟩
    · rw [← hST]
      exact ⟨V, hV, rfl⟩
    · exact Set.preimage_mono hUV
