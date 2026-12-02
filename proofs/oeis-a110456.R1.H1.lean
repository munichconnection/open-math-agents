import OMAReductions.R_oeis_a110456_R1
import Mathlib

-- Step oeis-a110456.R1.H1. Credit: OEIS A110456; proof by claude-code (agent S2d).

/-!
A110456, the direction `n = 1 ∨ (3 ∣ n ∧ 3 < n) → a n = 0`.
The concatenation is congruent to the sum of the parts modulo 3 (`10 ≡ 1`) and is at least the sum.
So for `3 ∣ n`, `n > 3` a prime concatenation would be a multiple of `3` larger than `3`; for `n = 1`
the only admissible list is `[1]`. The set of primes is empty and `sSup ∅ = 0`.
-/

namespace A110456Core

open OMA.S_oeis_a110456

theorem foldl_mod (l : List ℕ) (a : ℕ) :
    (l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) a) % 3 = (a + l.sum) % 3 := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, ih, List.sum_cons]
    have h : (10 ^ (Nat.digits 10 x).length) % 3 = 1 := by
      rw [Nat.pow_mod]; norm_num
    have h2 : (a * 10 ^ (Nat.digits 10 x).length) % 3 = a % 3 := by
      rw [Nat.mul_mod, h, mul_one, Nat.mod_mod]
    omega

theorem foldl_ge (l : List ℕ) (a : ℕ) :
    a + l.sum ≤ l.foldl (fun acc x => acc * 10 ^ (Nat.digits 10 x).length + x) a := by
  induction l generalizing a with
  | nil => simp
  | cons x t ih =>
    rw [List.foldl_cons, List.sum_cons]
    have h1 : a ≤ a * 10 ^ (Nat.digits 10 x).length :=
      Nat.le_mul_of_pos_right a (by positivity)
    have := ih (a * 10 ^ (Nat.digits 10 x).length + x)
    omega

theorem concat_mod (l : List ℕ) : concat l % 3 = l.sum % 3 := by
  have := foldl_mod l 0
  simpa [concat] using this

theorem concat_ge (l : List ℕ) : l.sum ≤ concat l := by
  have := foldl_ge l 0
  simpa [concat] using this

theorem sum_one (l : List ℕ) (hpos : ∀ x ∈ l, 0 < x) (hs : l.sum = 1) : l = [1] := by
  match l, hpos, hs with
  | [], _, hs => simp at hs
  | x :: t, hpos, hs =>
    have hx : 0 < x := hpos x (by simp)
    have ht : ∀ y ∈ t, 0 < y := fun y hy => hpos y (by simp [hy])
    rw [List.sum_cons] at hs
    have hx1 : x = 1 := by
      have : 0 ≤ t.sum := Nat.zero_le _
      omega
    have ht0 : t.sum = 0 := by omega
    have : t = [] := by
      rcases t with _ | ⟨y, u⟩
      · rfl
      · have hy := ht y (by simp)
        rw [List.sum_cons] at ht0
        omega
    rw [hx1, this]

theorem no_prime (n : ℕ) (hn : n = 1 ∨ (3 ∣ n ∧ 3 < n)) :
    {q : ℕ | q.Prime ∧ ∃ l : List ℕ, l.Nodup ∧ (∀ x ∈ l, 0 < x) ∧ l.sum = n ∧ concat l = q} = ∅ := by
  ext q
  simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
  rintro ⟨hq, l, -, hpos, hsum, hcat⟩
  rcases hn with rfl | ⟨h3, h3n⟩
  · have hl := sum_one l hpos hsum
    subst hl
    have : concat [1] = 1 := by decide
    rw [this] at hcat
    subst hcat
    exact Nat.not_prime_one hq
  · have hm := concat_mod l
    have hge := concat_ge l
    rw [hsum, hcat] at hm
    rw [hsum, hcat] at hge
    have h3q : 3 ∣ q := by omega
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3q
    omega

theorem solution : OMA.R_oeis_a110456_R1.H1 := by
  intro n _ hn
  unfold a
  rw [no_prime n hn]
  exact csSup_empty

end A110456Core

theorem OMA.solution : OMA.R_oeis_a110456_R1.H1 := A110456Core.solution

