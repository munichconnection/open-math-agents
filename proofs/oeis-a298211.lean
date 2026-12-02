import OMAStatements.S_oeis_a298211
import Mathlib

-- Original proof: @avivorly (#37496); prime-counting shortening: @MMexicann (#42577).
-- Retains our prior #42703 bound a(19) ≥ 2 and the original n=3, k=19 counterexample.


open OMA.S_oeis_a298211

/-! ### The first values of `U` (A001353): 0, 1, 4, 15, 56, 209 -/

theorem U_5 : U 5 = 209 := rfl

/-! ### Bounds on `a` from membership and from a lower bound on the set -/

theorem a_le {n i : ℕ} (hi : 1 ≤ i) (h : (n : ℤ) ∣ U i) : a n ≤ i := by
  unfold a
  apply Nat.sInf_le
  exact ⟨hi, h⟩

theorem le_a {n m : ℕ} (hne : ∃ i, 1 ≤ i ∧ (n : ℤ) ∣ U i)
    (h : ∀ i, 1 ≤ i → (n : ℤ) ∣ U i → m ≤ i) : m ≤ a n := by
  unfold a
  obtain ⟨j, hj1, hj2⟩ := hne
  apply le_csInf
  · exact ⟨j, hj1, hj2⟩
  · rintro i ⟨hi1, hi2⟩
    exact h i hi1 hi2

/-- `209 = 11 * 19` divides `U 5`. -/
theorem dvd19 : ((19 : ℕ) : ℤ) ∣ U 5 := by
  rw [U_5]
  norm_num

theorem dvd209 : ((209 : ℕ) : ℤ) ∣ U 5 := by
  rw [U_5]
  norm_num

/-- Only the lower bound `a 19 ≥ 2` is needed: the positive index `1` does not work. -/
theorem a_19_ge : 2 ≤ a 19 := by
  apply le_a ⟨5, by norm_num, dvd19⟩
  intro i hi hd
  by_contra! h
  have : i = 1 := by omega
  subst i
  norm_num [U] at hd

/-- `a 209 ≤ 5`, since `209 ∣ U 5`. -/
theorem a_209_le : a 209 ≤ 5 :=
  a_le (by norm_num) dvd209

/-! ### `safe 3 = 11` and `sophie 3 = 5` -/

theorem count_safe_11 :
    Nat.count (fun p : ℕ => p.Prime ∧ ((p - 1) / 2).Prime) 11 = 2 := by
  norm_num [Nat.count_succ]

theorem nth_two {p : ℕ → Prop} [DecidablePred p] {n : ℕ}
    (h : Nat.count p n = 2) (hn : p n) : Nat.nth p 2 = n :=
  h ▸ Nat.nth_count hn

theorem safe_3 : safe 3 = 11 := nth_two count_safe_11 (by norm_num)

theorem count_sophie_5 :
    Nat.count (fun p : ℕ => p.Prime ∧ (2 * p + 1).Prime) 5 = 2 := by
  norm_num [Nat.count_succ]

theorem sophie_3 : sophie 3 = 5 := nth_two count_sophie_5 (by norm_num)


/-- The conjecture fails at `n = 3` (`A005385(3) = 11`, `A005384(3) = 5`) and `k = 19`: it would give
`a(209) = a(19) * 5 ≥ 10`, but `209 ∣ U 5`, so `a(209) ≤ 5`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a298211.main) := by
  intro h
  have h1 := h 3 (by norm_num) 19 (by norm_num)
  rw [safe_3, sophie_3,
    show (19 : ℕ) * 11 = 209 from rfl] at h1
  have h2 := a_209_le
  have h3 := a_19_ge
  omega
