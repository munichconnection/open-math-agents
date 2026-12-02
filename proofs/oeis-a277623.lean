import OMAStatements.S_oeis_a277623

/-!
The decimal word `2000000001` is intrinsically admissible, but it requires
exactly nine pending even digits. Every noninitial odd term comes after an even
term, whose last digit leaves at most eight pending even digits.
-/

namespace OMA.S_oeis_a277623

private def run (l : List ℕ) (s : Option ℕ) : Option ℕ :=
  l.foldl (fun state digit => state.bind (consume · digit)) s

private lemma run_append (l r : List ℕ) (s : Option ℕ) :
    run (l ++ r) s = run r (run l s) := by
  simp [run, List.foldl_append]

private lemma run_bound (l : List ℕ) (s : Option ℕ)
    (hs : s.getD 0 ≤ 9) (hl : ∀ a ∈ l, a ≤ 9) :
    (run l s).getD 0 ≤ 9 := by
  induction l generalizing s with
  | nil => exact hs
  | cons a l ih =>
    change (run l (s.bind (consume · a))).getD 0 ≤ 9
    apply ih
    · have ha : a ≤ 9 := hl a (by simp)
      cases s with
      | none => simp
      | some q =>
        simp only [Option.bind_some, Option.getD_some] at *
        unfold consume
        split <;> split <;> simp_all <;> omega
    · intro b hb
      exact hl b (by simp [hb])

private lemma run_final_even (l : List ℕ) (a d : ℕ)
    (ha : Even a) (hd : d ≤ 9) (hl : ∀ b ∈ l, b ≤ 9) :
    (run (l ++ [a]) (some d)).getD 0 ≤ 8 := by
  rw [run_append]
  have hs := run_bound l (some d) hd hl
  cases h : run l (some d) with
  | none => simp [run]
  | some q =>
    rw [h] at hs
    have hq : q ≤ 9 := hs
    have hnot : ¬ Odd a := Nat.not_odd_iff_even.mpr ha
    by_cases hz : q = 0
    · simp [run, consume, hz, hnot]
    · have hsmall : q - 1 ≤ 8 := by omega
      simpa [run, consume, hz, ha] using hsmall

private lemma digits_bound (n d : ℕ) (hd : d ≤ 9) :
    (consumeDigits d n).getD 0 ≤ 9 := by
  change (run (Nat.digits 10 n).reverse (some d)).getD 0 ≤ 9
  apply run_bound _ (some d) hd
  intro a ha
  have hh : a < 10 := Nat.digits_lt_base (by decide) (by simpa using ha)
  omega

private lemma final_even (n d : ℕ) (hn : 0 < n) (he : Even n) (hd : d ≤ 9) :
    (consumeDigits d n).getD 0 ≤ 8 := by
  have hds := Nat.digits_add 10 (by decide) (n % 10) (n / 10) (by omega) (by omega)
  have heq : n % 10 + 10 * (n / 10) = n := by omega
  rw [heq] at hds
  change (run (Nat.digits 10 n).reverse (some d)).getD 0 ≤ 8
  rw [hds, List.reverse_cons]
  refine run_final_even _ _ _ ?_ hd ?_
  · rw [Nat.even_iff] at he ⊢
    omega
  · intro a ha
    have hh : a < 10 := Nat.digits_lt_base (by decide) (by simpa using ha)
    omega

private def pairs : ℕ → List ℕ
  | 0 => [1, 0]
  | m + 1 => 1 :: 0 :: pairs m

private lemma pairs_length (m : ℕ) : m ≤ (pairs m).length := by
  induction m with
  | zero => decide
  | succ m ih => simp [pairs]; omega

private lemma pairs_digits (m a : ℕ) (ha : a ∈ pairs m) : a < 10 := by
  induction m with
  | zero => simp [pairs] at ha; omega
  | succ m ih => simp [pairs] at ha; rcases ha with h | h | h
                 · omega
                 · omega
                 · exact ih h

private lemma pairs_reverse_shape (m : ℕ) : ∃ rest, (pairs m).reverse = 0 :: rest := by
  induction m with
  | zero => exact ⟨[1], rfl⟩
  | succ m ih =>
    obtain ⟨xs, hxs⟩ := ih
    refine ⟨xs ++ [0, 1], ?_⟩
    simp [pairs, List.reverse_cons, hxs, List.append_assoc]

private lemma leading_nonzero (d m : ℕ) (h : List.replicate d 2 ++ pairs m ≠ []) :
    (List.replicate d 2 ++ pairs m).head h ≠ 0 := by
  cases d with
  | zero => cases m <;> simp [pairs]
  | succ d => simp

private lemma run_pairs (m : ℕ) : run (pairs m) (some 0) = some 0 := by
  induction m with
  | zero => decide
  | succ m ih =>
    change run (pairs m) ((some (0 : ℕ)).bind (consume · 1) |>.bind (consume · 0)) = some 0
    exact (show ((some (0 : ℕ)).bind (consume · 1) |>.bind (consume · 0)) = some 0 by decide) ▸ ih

private lemma run_replicate (d : ℕ) : run (List.replicate d 2) (some d) = some 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change run (List.replicate d 2) ((some (d+1)).bind (consume · 2)) = some 0
    simpa [consume, show Even (2 : ℕ) by decide] using ih

/-- A word of (d) leading 2s followed by sufficiently many copies of "10"
is an admissible even candidate outside any finite set of used terms. -/
private lemma fresh_even (used : Finset ℕ) (d : ℕ) :
    ∃ n : ℕ, 0 < n ∧ n ∉ used ∧ Even n ∧ consumeDigits d n = some 0 := by
  let m := used.sup (fun n => (Nat.digits 10 n).length) + 1
  let l := List.replicate d 2 ++ pairs m
  let n := Nat.ofDigits 10 l.reverse
  have hdigits : Nat.digits 10 n = l.reverse := by
    apply Nat.digits_ofDigits 10 (by decide)
    · intro a ha
      have hh : a ∈ List.replicate d 2 ++ pairs m := List.mem_reverse.mp ha
      simp only [List.mem_append] at hh
      rcases hh with hh | hh
      · have : a = 2 := (List.eq_of_mem_replicate hh)
        omega
      · exact pairs_digits _ _ hh
    · intro hne
      rw [List.getLast_reverse]
      exact leading_nonzero d m _
  have hlen : m ≤ (Nat.digits 10 n).length := by
    rw [hdigits, List.length_reverse]
    have := pairs_length m
    simp only [l, List.length_append, List.length_replicate]
    omega
  have hn : n ≠ 0 := by
    intro hz
    simp [hz] at hlen
  have he : Even n := by
    have hlast : l.reverse.head! = 0 := by
      obtain ⟨_, hshape⟩ := pairs_reverse_shape m
      simp [l, List.reverse_append, hshape]
    rw [← hdigits, Nat.head!_digits (by decide : 10 ≠ 1)] at hlast
    rw [Nat.even_iff]
    omega
  refine ⟨n, by omega, ?_, he, ?_⟩
  · intro hmem
    have hle := Finset.le_sup (f := fun n : ℕ => (Nat.digits 10 n).length) hmem
    dsimp [m] at hlen
    omega
  · change run (Nat.digits 10 n).reverse (some d) = some 0
    rw [hdigits, List.reverse_reverse]
    simp only [l, run_append, run_replicate, run_pairs]

private def eligible (s : Prefix) : Set ℕ :=
  {k | 0 < k ∧ k ∉ s.used ∧
    (consume s.evenTermsDue k).isSome = true ∧
    (consumeDigits s.evenDigitsDue k).isSome = true}

private lemma choose_even (s : Prefix) (hs : 0 < s.evenTermsDue) :
    0 < sInf (eligible s) ∧ Even (sInf (eligible s)) := by
  obtain ⟨n, hn, hused, he, hd⟩ := fresh_even s.used s.evenDigitsDue
  have hne : (eligible s).Nonempty := ⟨n, hn, hused, by simp [consume, ne_of_gt hs, he], by simp [hd]⟩
  have hmem : sInf (eligible s) ∈ eligible s := Nat.sInf_mem hne
  refine ⟨hmem.1, ?_⟩
  have hvalid := hmem.2.2.1
  by_contra hf
  simp [consume, ne_of_gt hs, hf] at hvalid

private lemma state_invariant (j : ℕ) :
    (greedyState j).evenDigitsDue ≤ 9 ∧
    ((greedyState j).evenTermsDue = 0 → (greedyState j).evenDigitsDue ≤ 8) := by
  induction j with
  | zero => simp [greedyState]
  | succ j ih =>
    let s := greedyState j
    let x := sInf (eligible s)
    change (consumeDigits s.evenDigitsDue x).getD 0 ≤ 9 ∧
      ((consume s.evenTermsDue x).getD 0 = 0 → (consumeDigits s.evenDigitsDue x).getD 0 ≤ 8)
    refine ⟨digits_bound x _ ih.1, ?_⟩
    intro hterm
    by_cases h : s.evenTermsDue = 0
    · by_cases hx : x = 0
      · have hs : s.evenDigitsDue ≤ 8 := ih.2 h
        simpa [hx, consumeDigits] using hs
      · have hne : (eligible s).Nonempty := by
          by_contra hn
          have he : eligible s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
          simp [x, he, Nat.sInf_empty] at hx
        have hmem : x ∈ eligible s := Nat.sInf_mem hne
        have hvalid := hmem.2.2.1
        by_cases ho : Odd x
        · have hz : x = 0 := by simpa [consume,h,ho] using hterm
          contradiction
        · simp [consume,h,ho] at hvalid
    · have hx := choose_even s (Nat.pos_of_ne_zero h)
      exact final_even x _ hx.1 hx.2 ih.1

private lemma counterexample_digits :
    Nat.digits 10 2000000001 = [1, 0, 0, 0, 0, 0, 0, 0, 0, 2] := by
  change Nat.digits 10 (Nat.ofDigits 10 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2]) =
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 2]
  apply Nat.digits_ofDigits 10 (by decide)
  · intro a ha
    simp at ha
    omega
  · intro h
    change (2 : ℕ) ≠ 0
    decide

private lemma bad_digits : ∀ d : Fin 10, (consumeDigits d.val 2000000001).isSome = true ↔ d.val = 9 := by
  simp only [consumeDigits, counterexample_digits]
  decide +kernel

private lemma never_used (j : ℕ) : 2000000001 ∉ (greedyState j).used := by
  induction j with
  | zero => simp [greedyState]
  | succ j ih =>
    let s := greedyState j
    let x := sInf (eligible s)
    change 2000000001 ∉ insert x s.used
    simp only [Finset.mem_insert, not_or]
    refine ⟨?_, ih⟩
    intro hx
    have hne : (eligible s).Nonempty := by
      by_contra h
      have he : eligible s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
      simp [x, he, Nat.sInf_empty] at hx
    have hmem : x ∈ eligible s := Nat.sInf_mem hne
    have hinv := state_invariant j
    change s.evenDigitsDue ≤ 9 ∧ (s.evenTermsDue = 0 → s.evenDigitsDue ≤ 8) at hinv
    have ht : s.evenTermsDue = 0 := by
      by_contra hn
      have he := (choose_even s (Nat.pos_of_ne_zero hn)).2
      change Even x at he
      have hk : ¬ Even (2000000001 : ℕ) := by decide
      apply hk
      rwa [hx]
    have hu : s.evenDigitsDue = 9 :=
      (bad_digits ⟨s.evenDigitsDue, by have := hinv.1; omega⟩).mp (by simpa [← hx] using hmem.2.2.2)
    have hsmall : s.evenDigitsDue ≤ 8 := hinv.2 ht
    omega

end OMA.S_oeis_a277623

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a277623.main) := by
  intro h
  have hd := (OMA.S_oeis_a277623.bad_digits ⟨9, by decide⟩).mpr rfl
  obtain ⟨j, hj⟩ := h 2000000001 (by decide) ⟨9, by decide, hd⟩
  exact OMA.S_oeis_a277623.never_used j hj


