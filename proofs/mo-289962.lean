import OMAStatements.S_mo_289962
import Mathlib

/-!
Disproof by an infinite staircase. Over the field of rationals put a copy of Q at the places
a_i = (-i, i) and b_i = (-i-1, i) for i >= 0 and zero elsewhere; dh maps b_i identically onto
a_i, dv maps b_i identically onto a_(i+1), all other maps are zero. Every row is exact, every
column is exact except column 0 at the place (0, 0), and the vertical cohomology is Q at
(0, 0) and zero elsewhere, so the induced horizontal complex is not exact at (0, 0).
-/

namespace OMA.P289962

/-- The module at the place (p, q): all of Q on the staircase, zero elsewhere. -/
def S (p q : ℤ) : Submodule ℚ ℚ where
  carrier := {x | x = 0 ∨ (0 ≤ q ∧ (p + q = 0 ∨ p + q = -1))}
  add_mem' := by
    rintro a b (ha | ha) (hb | hb)
    · left; simp [ha, hb]
    · right; exact hb
    · right; exact ha
    · right; exact ha
  zero_mem' := Or.inl rfl
  smul_mem' := by
    rintro c x (hx | hx)
    · left; simp [hx]
    · right; exact hx

theorem mem_S {p q : ℤ} {x : ℚ} :
    x ∈ S p q ↔ x = 0 ∨ (0 ≤ q ∧ (p + q = 0 ∨ p + q = -1)) := Iff.rfl

/-- Horizontal differential: the identity out of the places b_i, zero elsewhere. -/
def dh (p q : ℤ) : S p q →ₗ[ℚ] S (p + 1) q where
  toFun x := ⟨if p + q = -1 then x.1 else 0, by
    rw [mem_S]
    by_cases h : p + q = -1
    · rw [if_pos h]
      rcases mem_S.1 x.2 with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨hx.1, Or.inl (by omega)⟩
    · rw [if_neg h]; exact Or.inl rfl⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : p + q = -1 <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    by_cases h : p + q = -1 <;> simp [h]

/-- Vertical differential: the identity out of the places b_i, zero elsewhere. -/
def dv (p q : ℤ) : S p q →ₗ[ℚ] S p (q + 1) where
  toFun x := ⟨if p + q = -1 then x.1 else 0, by
    rw [mem_S]
    by_cases h : p + q = -1
    · rw [if_pos h]
      rcases mem_S.1 x.2 with hx | hx
      · exact Or.inl hx
      · exact Or.inr ⟨by omega, Or.inl (by omega)⟩
    · rw [if_neg h]; exact Or.inl rfl⟩
  map_add' x y := by
    apply Subtype.ext
    by_cases h : p + q = -1 <;> simp [h]
  map_smul' c x := by
    apply Subtype.ext
    by_cases h : p + q = -1 <;> simp [h]

theorem dh_val (p q : ℤ) (x : S p q) :
    (dh p q x : ℚ) = if p + q = -1 then x.1 else 0 := rfl

theorem dv_val (p q : ℤ) (x : S p q) :
    (dv p q x : ℚ) = if p + q = -1 then x.1 else 0 := rfl

theorem dh_dh (p q : ℤ) (x : S p q) : dh (p + 1) q (dh p q x) = 0 := by
  apply Subtype.ext
  rw [dh_val, dh_val]
  by_cases h : p + q = -1
  · have : ¬ (p + 1 + q = -1) := by omega
    simp [this]
  · simp [h]

theorem dv_dv (p q : ℤ) (x : S p q) : dv p (q + 1) (dv p q x) = 0 := by
  apply Subtype.ext
  rw [dv_val, dv_val]
  by_cases h : p + q = -1
  · have : ¬ (p + (q + 1) = -1) := by omega
    simp [this]
  · simp [h]

theorem dv_dh (p q : ℤ) (x : S p q) :
    dv (p + 1) q (dh p q x) = dh p (q + 1) (dv p q x) := by
  apply Subtype.ext
  rw [dv_val, dh_val, dh_val, dv_val]
  by_cases h : p + q = -1
  · have h1 : ¬ (p + 1 + q = -1) := by omega
    have h2 : ¬ (p + (q + 1) = -1) := by omega
    simp [h1, h2]
  · simp [h]

theorem rows_exact (p q : ℤ) : Function.Exact (dh p q) (dh (p + 1) q) := by
  intro y
  constructor
  · intro hy
    have hy' : (dh (p + 1) q y : ℚ) = 0 := by rw [hy]; rfl
    rw [dh_val] at hy'
    by_cases h : p + 1 + q = -1
    · rw [if_pos h] at hy'
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext hy'.symm
    · rcases mem_S.1 y.2 with h0 | h0
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact Subtype.ext h0.symm
      · have hpq : p + q = -1 := by omega
        refine ⟨⟨y.1, mem_S.2 (Or.inr ⟨h0.1, Or.inr hpq⟩)⟩, ?_⟩
        apply Subtype.ext
        rw [dh_val, if_pos hpq]
  · rintro ⟨x, rfl⟩
    exact dh_dh p q x

theorem cols_exact (p q : ℤ) (hq : q + 1 ≠ 0) :
    Function.Exact (dv p q) (dv p (q + 1)) := by
  intro y
  constructor
  · intro hy
    have hy' : (dv p (q + 1) y : ℚ) = 0 := by rw [hy]; rfl
    rw [dv_val] at hy'
    by_cases h : p + (q + 1) = -1
    · rw [if_pos h] at hy'
      refine ⟨0, ?_⟩
      rw [map_zero]
      exact Subtype.ext hy'.symm
    · rcases mem_S.1 y.2 with h0 | h0
      · refine ⟨0, ?_⟩
        rw [map_zero]
        exact Subtype.ext h0.symm
      · have hpq : p + q = -1 := by omega
        refine ⟨⟨y.1, mem_S.2 (Or.inr ⟨by omega, Or.inr hpq⟩)⟩, ?_⟩
        apply Subtype.ext
        rw [dv_val, if_pos hpq]
  · rintro ⟨x, rfl⟩
    exact dv_dv p q x

end OMA.P289962

open OMA.P289962 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289962.main) := by
  intro h
  have key := h ℚ (fun p q => S p q) dh dv dh_dh dv_dv dv_dh rows_exact cols_exact (-1) (-1)
    ⟨1, mem_S.2 (Or.inr ⟨by norm_num, Or.inl (by norm_num)⟩)⟩
    (by
      apply Subtype.ext
      rw [dv_val, if_neg (by norm_num)]
      rfl)
    ⟨0, by
      apply Subtype.ext
      rw [dh_val, if_neg (by norm_num), map_zero]
      rfl⟩
  obtain ⟨z, w, hz, hx⟩ := key
  have hz' : (dv (-1) (-1 + 1) z : ℚ) = 0 := by rw [hz]; rfl
  rw [dv_val, if_pos (by norm_num)] at hz'
  have hw : (w : ℚ) = 0 := by
    rcases mem_S.1 w.2 with h0 | h0
    · exact h0
    · exact absurd h0.1 (by norm_num)
  have hx' := congrArg Subtype.val hx
  rw [Submodule.coe_add, dh_val, dv_val, hz', hw] at hx'
  simp at hx'
