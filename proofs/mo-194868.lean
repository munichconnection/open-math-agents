import OMAStatements.S_mo_194868

open OMA.S_mo_194868
namespace OMA.Mo194868

private def first {n : ℕ} (i : Fin n) : Game n :=
  .read (.inl i) (.stop .draw) (.stop .alice)

private theorem firstWin {n : ℕ} (i : Fin n) (x y : Input n) : win (first i) x y = x i := by
  cases h : x i <;> simp [first, win, outcome, h]

private theorem crossOne {n : ℕ} (i : Fin n) (x y : Input n) : crossing (first i) x y = 1 := by
  unfold crossing
  have h : Finset.univ.filter (fun j => neighborWin (first i) x y j ≠ win (first i) x y) =
      {Sum.inl i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, firstWin]
    cases j with
    | inl a =>
      by_cases ah : a = i
      · subst a
        cases hi : x i <;> simp [neighborWin, firstWin, toggle, hi]
      · simp [neighborWin, firstWin, toggle, Function.update_of_ne (Ne.symm ah), ah]
    | inr a => simp [neighborWin, firstWin]
  rw [h, Finset.card_singleton]

/-- The first-bit protocol works for every positive input length. -/
theorem counterexample (c r : ℝ) (hc : 1 ≤ c) (hr : 2 < r) (n : ℕ) (hn : 0 < n) :
    ∃ g : Game n, satisfies g c r := by
  let i : Fin n := ⟨0,hn⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  refine ⟨first i, ?_, ⟨fun _ => false, fun _ => false, fun _ => true, fun _ => true, ?_, ?_, ?_⟩⟩
  · intro x y
    rw [crossOne, Nat.cast_one]
    exact Real.one_le_rpow hn' (by positivity)
  · simp [firstWin]
  · have h : 1 / c ≤ 1 := (div_le_one (by linarith : 0 < c)).mpr hc
    simpa [distance] using (Real.rpow_le_rpow_of_exponent_le hn' h)
  · have h : 1 / c ≤ 1 := (div_le_one (by linarith : 0 < c)).mpr hc
    simpa [distance] using (Real.rpow_le_rpow_of_exponent_le hn' h)

end OMA.Mo194868

/-- The source's first-bit counterexample, noted by domotorp, refutes the claim
for every admissible pair of parameters and every positive input length. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194868.main) := by
  intro h
  exact h 1 3 (by norm_num) (by norm_num) 1
    (OMA.Mo194868.counterexample 1 3 (by norm_num) (by norm_num) 1 (by decide))
