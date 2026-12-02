import OMAStatements.S_mo_292536

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292536.main) := by
  intro hmain
  let H : Subgroup (Equiv.Perm (Fin 4)) :=
    { carrier := {g | ∀ x : Fin 4, g (x + 2) = g x + 2}
      one_mem' := fun _ => rfl
      mul_mem' := fun {f g} hf hg x => by
        have hf' : ∀ z : Fin 4, f (z + 2) = f z + 2 := hf
        have hg' : ∀ z : Fin 4, g (z + 2) = g z + 2 := hg
        change f (g (x + 2)) = f (g x) + 2
        rw [hg', hf']
      inv_mem' := fun {f} hf x => by
        have hf' : ∀ z : Fin 4, f (z + 2) = f z + 2 := hf
        apply f.injective
        change f (f.symm (x + 2)) = f (f.symm x + 2)
        rw [f.apply_symm_apply, hf', f.apply_symm_apply] }
  have htrans : MulAction.IsPretransitive H (Fin 4) := ⟨fun x y => by
    let g : Equiv.Perm (Fin 4) :=
      { toFun := fun z => z + (y - x)
        invFun := fun z => z - (y - x)
        left_inv := fun z => add_sub_cancel_right z (y - x)
        right_inv := fun z => sub_add_cancel z (y - x) }
    refine ⟨⟨g, fun z => by change (z + 2) + (y - x) = (z + (y - x)) + 2; abel⟩, ?_⟩
    change x + (y - x) = y
    exact add_sub_cancel x y⟩
  let τ : Equiv.Perm (Fin 4) := Equiv.swap (0 : Fin 4) 2
  have hτH : τ ∈ H := by
    intro x
    dsimp only [τ]
    fin_cases x <;> decide
  have hτ3 : (⟨τ, hτH⟩ : H) ∈ MulAction.stabilizer H (Fin.last 3) := by
    change Equiv.swap (0 : Fin 4) 2 3 = 3
    decide
  let τS : MulAction.stabilizer H (Fin.last 3) := ⟨⟨τ, hτH⟩, hτ3⟩
  have hS : ∀ g : MulAction.stabilizer H (Fin.last 3), g = 1 ∨ g = τS := by
    intro g
    have h3 : g.1.1 3 = 3 := g.2
    have hH : ∀ z : Fin 4, g.1.1 (z + 2) = g.1.1 z + 2 := g.1.2
    have h1 : g.1.1 1 = 1 := by
      have h := hH 3
      rw [h3, show (3 : Fin 4) + 2 = 1 by decide] at h
      exact h
    have hne3 : g.1.1 0 ≠ 3 := fun h =>
      absurd (g.1.1.injective (h.trans h3.symm)) (by decide)
    have hne1 : g.1.1 0 ≠ 1 := fun h =>
      absurd (g.1.1.injective (h.trans h1.symm)) (by decide)
    have h0 : g.1.1 0 = 0 ∨ g.1.1 0 = 2 := by
      generalize g.1.1 0 = v at hne3 hne1 ⊢
      fin_cases v <;> simp_all
    rcases h0 with h0 | h0
    · left
      have h2 : g.1.1 2 = 2 := by
        have h := hH 0
        rw [h0, zero_add] at h
        exact h
      apply Subtype.ext; apply Subtype.ext; ext i
      fin_cases i <;> simp [h0, h1, h2, h3]
    · right
      have h2 : g.1.1 2 = 0 := by
        have h := hH 0
        rw [h0, zero_add, show (2 : Fin 4) + 2 = 0 by decide] at h
        exact h
      have hτ0 : τS.1.1 0 = 2 := Equiv.swap_apply_left (0 : Fin 4) 2
      have hτ1 : τS.1.1 1 = 1 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      have hτ2 : τS.1.1 2 = 0 := Equiv.swap_apply_right (0 : Fin 4) 2
      have hτ3 : τS.1.1 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
      apply Subtype.ext; apply Subtype.ext; apply Equiv.ext; intro i
      fin_cases i
      · exact h0.trans hτ0.symm
      · exact h1.trans hτ1.symm
      · exact h2.trans hτ2.symm
      · exact h3.trans hτ3.symm
  have hcyc : IsCyclic (MulAction.stabilizer H (Fin.last 3)) :=
    isCyclic_iff_exists_zpowers_eq_top.mpr ⟨τS, eq_top_iff.mpr fun g _ => by
      rcases hS g with rfl | rfl
      · exact Subgroup.mem_zpowers_iff.mpr ⟨0, by simp⟩
      · exact Subgroup.mem_zpowers_iff.mpr ⟨1, by simp⟩⟩
  let eS : MulAction.stabilizer H (Fin.last 3) ≃ Bool :=
    { toFun := fun g => g.1.1 0 == 2
      invFun := fun b => if b then τS else 1
      left_inv := fun g => by
        rcases hS g with rfl | rfl
        · change (if ((0 : Fin 4) == 2) then τS else 1) = 1
          rfl
        · change (if (Equiv.swap (0 : Fin 4) 2 0 == 2) then τS else 1) = τS
          simp
      right_inv := fun b => by
        cases b
        · change ((0 : Fin 4) == 2) = false
          rfl
        · change (Equiv.swap (0 : Fin 4) 2 0 == 2) = true
          simp }
  have hcard : Nat.card (MulAction.stabilizer H (Fin.last 3)) = 2 := by
    rw [Nat.card_congr eS, Nat.card_eq_fintype_card, Fintype.card_bool]
  have hdvd := hmain 3 H htrans hcyc
  rw [hcard] at hdvd
  omega
