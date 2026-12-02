import OMAReductions.R_mse_4941096_R2

/-!
Split the remaining minimum-degree case by the actual width of the arcs.
For width at most four, degree at least four forces a saturated tail:
for every pair of vertices of distance one through four, exactly one
orientation is present on that tail. This leads to a finite obstruction.
The other hypothesis concerns graphs with an arc of length at least five.
-/

namespace OMA.R_mse_4941096_R2_H2_R1

open OMA.S_mse_4941096

def H1 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out →
    (∀ v w, w ∈ out v → v - 4 ≤ w ∧ w ≤ v + 4) →
    (∀ v, 4 ≤ (out v).card) → False

def H2 : Prop :=
  ∀ out : ℤ → Finset ℤ, exampleGraph out →
    (∃ x y, y ∈ out x ∧ (y < x - 4 ∨ x + 4 < y)) →
    ∀ v : ℤ, (∀ u : ℤ, (out v).card ≤ (out u).card) →
      (∀ w ∈ out v, ∃ u ∈ out v, u ∈ out w) → (out v).card ≤ 3

theorem main : H1 → H2 → OMA.R_mse_4941096_R2.H2 := by
  intro smallWidth largeWidth out graph v minimum cyclic
  by_cases width : ∀ x y, y ∈ out x → x - 4 ≤ y ∧ y ≤ x + 4
  · by_contra bound
    exact smallWidth out graph width (fun u => by have := minimum u; omega)
  · apply largeWidth out graph _ v minimum cyclic
    by_contra noLongArc
    apply width
    intro x y edge
    constructor
    · by_contra h
      exact noLongArc ⟨x, y, edge, Or.inl (by omega)⟩
    · by_contra h
      exact noLongArc ⟨x, y, edge, Or.inr (by omega)⟩

end OMA.R_mse_4941096_R2_H2_R1
