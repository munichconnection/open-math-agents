import OMAStatements.S_mo_384300

open OMA.S_mo_384300

def vs : Fin 14 → Fin 3 → ℤ :=
  ![![1, 0, 0], ![0, 1, 0], ![0, 0, 1], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1], ![1, 1, 1],
    ![1, 2, 0], ![0, 1, 2], ![2, 0, 1], ![1, 1, 2], ![1, 2, 1], ![2, 1, 1], ![1, 1, 3]]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384300.main) := by
  intro h
  have hone : ∀ i : Fin 14, ∃ j, vs i j = 1 := by decide
  obtain ⟨w, hw⟩ := h 2 14 vs fun i d hd => by obtain ⟨j, hj⟩ := hone i; exact isUnit_of_dvd_one (hj ▸ hd j)
  have bmod {u : Fin 3 → ℤ} (he : ExtendsToBasis u w) :
      (¬ ∀ r, ((w r : ℤ) : ZMod 2) = 0) ∧ (u ≠ w → ¬ ∀ r, ((u r : ℤ) : ZMod 2) = (w r : ZMod 2)) := by
    obtain ⟨b, hb⟩ := he
    obtain ⟨j1, hj1⟩ := hb (Set.mem_insert _ _)
    obtain ⟨j2, hj2⟩ := hb (Set.mem_insert_of_mem _ (Set.mem_singleton _))
    let N := (Int.castRingHom (ZMod 2)).mapMatrix ((Pi.basisFun ℤ (Fin 3)).toMatrix b)
    have hdet : N.det ≠ 0 := by
      rw [← RingHom.map_det]; simpa only [Module.Basis.det_apply] using
        (((Pi.basisFun ℤ (Fin 3)).isUnit_det b).map (Int.castRingHom (ZMod 2))).ne_zero
    have hN (r j) : N r j = ((b j r : ℤ) : ZMod 2) := by aesop
    exact ⟨fun h0 => hdet (Matrix.det_eq_zero_of_column_eq_zero j2 fun r => by rw [hN, hj2]; exact h0 r),
      fun hne heq => hdet (Matrix.det_zero_of_column_eq (fun e => hne (hj1 ▸ hj2 ▸ congrArg b e))
        fun r => by rw [hN, hN, hj1, hj2]; exact heq r)⟩
  have hcov : ∀ x : Fin 3 → ZMod 2, (¬ ∀ r, x r = 0) → ∃ i i' : Fin 14, vs i ≠ vs i' ∧
      (∀ r, ((vs i r : ℤ) : ZMod 2) = x r) ∧ ∀ r, ((vs i' r : ℤ) : ZMod 2) = x r := by decide
  obtain ⟨i, i', hii', hi, hi'⟩ := hcov _ (bmod (hw 0)).1
  grind
