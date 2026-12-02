import FormalConjectures.GreensOpenProblems.«2»
/-! Erdős's upper bound, originally formalized by @ldy985.
This shortening lets omega discharge the integer-to-natural interval casts directly. -/

open Finset

theorem OMA.solution : type_of% @Green2.green_2_upper_bound_erdos := by
  refine ⟨3, Filter.eventually_atTop.mpr ⟨1, fun n hn => ?_⟩⟩
  let a : ℕ := n / 2; let b : ℕ := n - 1 - n / 2
  let I := Icc (-(a : ℤ)) (b : ℤ)
  have hcard : I.card = n := by rw [Int.card_Icc]; omega
  refine ⟨I, hcard, ?_⟩
  have hM : Green2.maxRestrictedSumAvoidingSubsetSize I ≤ n / 4 + 2 := by
    refine Finset.sup_le fun S hS => ?_
    rw [mem_filter, mem_powerset] at hS
    have hin : ∀ x ∈ S, -(a : ℤ) ≤ x ∧ x ≤ b := fun x hx => mem_Icc.mp (hS.1 hx)
    have hpair : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x + y < -(a : ℤ) ∨ (b : ℤ) < x + y := fun x hx y hy hxy => by
      by_contra h; push Not at h
      exact disjoint_left.mp hS.2 (mem_image.mpr ⟨(x, y), mem_offDiag.mpr ⟨hx, hy, hxy⟩, rfl⟩) (mem_Icc.mpr ⟨h.1, h.2⟩)
    set T := S.filter fun x => -(a : ℤ) ≤ 2 * x ∧ 2 * x ≤ b
    set P := S.filter fun x => (b : ℤ) < 2 * x
    set N := S.filter fun x => 2 * x < -(a : ℤ)
    have hT1 : T.card ≤ 1 := card_le_one.mpr fun x hx y hy => by
      rw [mem_filter] at hx hy; by_contra hxy; have := hpair x hx.1 y hy.1 hxy; omega
    have hPN : P = ∅ ∨ N = ∅ := by
      by_contra h; push Not at h; obtain ⟨p, hp⟩ := h.1; obtain ⟨q, hq⟩ := h.2
      rw [mem_filter] at hp hq; have := hin p hp.1; have := hin q hq.1
      have := hpair p hp.1 q hq.1 (by omega); omega
    have hPc : (P.card : ℤ) ≤ (b : ℤ) - (b : ℤ) / 2 := by
      have := card_le_card (show P ⊆ Ioc ((b : ℤ) / 2) b from fun x hx => by
        rw [mem_filter] at hx; have := hin x hx.1; rw [mem_Ioc]; omega)
      rw [Int.card_Ioc] at this; omega
    have hNc : (N.card : ℤ) ≤ (a : ℤ) - (a : ℤ) / 2 := by
      have := card_le_card (show N ⊆ Ico (-(a : ℤ)) (-((a : ℤ) / 2)) from fun x hx => by
        rw [mem_filter] at hx; have := hin x hx.1; rw [mem_Ico]; omega)
      rw [Int.card_Ico] at this; omega
    have hcov : S.card ≤ T.card + P.card + N.card := (card_le_card fun x hx => by
      simp only [mem_union, mem_filter, T, P, N]
      by_cases h1 : (b : ℤ) < 2 * x; · exact .inl (.inr ⟨hx, h1⟩)
      · by_cases h2 : 2 * x < -(a : ℤ); · exact .inr ⟨hx, h2⟩
        · exact .inl (.inl ⟨hx, by omega, by omega⟩)).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
    rcases hPN with h | h <;> simp [h] at hcov <;> omega
  rw [hcard]
  have hR : (4 : ℝ) * (Green2.maxRestrictedSumAvoidingSubsetSize I : ℝ) ≤ n + 8 := by exact_mod_cast (show 4 * Green2.maxRestrictedSumAvoidingSubsetSize I ≤ n + 8 by omega)
  linarith [Nat.cast_nonneg (α := ℝ) n]
