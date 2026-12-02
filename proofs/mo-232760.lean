import OMAStatements.S_mo_232760
import Mathlib


open OMA.S_mo_232760

theorem OMA.solution : type_of% @OMA.S_mo_232760.main := by
  intro D hD X Y φ hφ
  let E : Y → Y → Prop := fun y₁ y₂ => ∀ x : X, φ x y₁ ↔ φ x y₂
  have hE : Equivalence E := by
    refine ⟨?_, ?_, ?_⟩
    · intro y x
      exact Iff.rfl
    · intro y₁ y₂ h x
      exact (h x).symm
    · intro y₁ y₂ y₃ h12 h23 x
      exact (h12 x).trans (h23 x)
  have hEdef : D.IsDefinableRel E := by
    change D.IsDefinableRel (fun y₁ y₂ => ∀ x : X, φ x y₁ ↔ φ x y₂)
    exact D.definable_kernel φ hφ
  obtain ⟨Z, f, hf, hker⟩ := hD E hE hEdef
  refine ⟨Z, Set.range f, fun x z => ∃ y : Y, f y = z ∧ φ x y, ?_, ?_, ?_⟩
  · exact D.definable_range f hf
  · exact D.definable_exists_preimage f φ hf hφ
  · intro y
    refine ⟨f y, ?_, ?_⟩
    · constructor
      · exact ⟨y, rfl⟩
      · intro x
        constructor
        · intro h
          exact ⟨y, rfl, h⟩
        · rintro ⟨y', hy', hxy'⟩
          have hEyy' : E y' y := (hker y' y).2 hy'
          exact (hEyy' x).1 hxy'
    · intro z hz
      rcases hz with ⟨hzrange, hzprop⟩
      rcases hzrange with ⟨y', rfl⟩
      apply (hker y' y).1
      intro x
      constructor
      · intro hxy'
        have hθ : (fun x z => ∃ y : Y, f y = z ∧ φ x y) x (f y') := ⟨y', rfl, hxy'⟩
        exact (hzprop x).2 hθ
      · intro hxy
        have hθ : (fun x z => ∃ y : Y, f y = z ∧ φ x y) x (f y') := (hzprop x).1 hxy
        rcases hθ with ⟨y'', hy'', hxy''⟩
        have hEy''y' : E y'' y' := (hker y'' y').2 hy''
        exact (hEy''y' x).1 hxy''
