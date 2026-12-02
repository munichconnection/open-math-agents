import OMAStatements.S_oeis_a095205
import Mathlib

namespace OMA.P_oeis_a095205

open OMA.S_oeis_a095205

private abbrev target : ℕ := 1023456789

private theorem freq_append (l : List ℕ) (k i : ℕ) :
    freq (l ++ [k]) i = freq l i + (decDigits k).count i := by
  simp [freq, List.count_append]

private theorem target_count (i : ℕ) (hi : i ≤ 9) :
    (decDigits target).count i = 1 := by
  interval_cases i <;> decide

private theorem target_allowed {l : List ℕ} (hl : Allowed l) :
    Allowed (l ++ [target]) := by
  intro i j hij hj
  have hi : i ≤ 9 := by omega
  rw [freq_append, freq_append, target_count i hi, target_count j hj]
  have h := hl i j hij hj
  omega

private theorem next_spec {l : List ℕ} (h : ∃ k, Admissible l k) :
    Admissible l (next l) := by
  classical
  simp only [next, dif_pos h]
  exact Nat.find_spec h

private theorem next_le_target {l : List ℕ} (hl : Allowed l) (ht : target ∉ l) :
    next l ≤ target := by
  classical
  have hc : Admissible l target := ⟨ht, target_allowed hl⟩
  have h : ∃ k, Admissible l k := ⟨target, hc⟩
  simp only [next, dif_pos h]
  exact Nat.find_min' h hc

private theorem digit_bound {k i : ℕ} (hi : i ∈ decDigits k) : i < 10 := by
  by_cases hk : k = 0
  · simp [decDigits, hk] at hi
    omega
  · exact Nat.digits_lt_base (by decide) (by simpa [decDigits, hk] using hi)

private theorem short_digits {k : ℕ} (hk : k ≤ target) :
    (decDigits k).length ≤ 10 := by
  by_cases hzero : k = 0
  · simp [decDigits, hzero]
  · rw [decDigits, if_neg hzero, Nat.digits_length_le_iff (by decide : 1 < 10)]
    exact lt_of_le_of_lt hk (by decide)

/-- A repeated digit would force every other digit to occur as well, since the
    frequencies are ordered and differ by at most one both before and after appending. -/
private theorem digits_nodup {l : List ℕ} {k : ℕ} (hl : Allowed l)
    (ha : Allowed (l ++ [k])) (hk : k ≤ target) : (decDigits k).Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro i
  by_contra! hrepeat
  have hiMem : i ∈ decDigits k := List.count_pos_iff.mp (by omega)
  have hi : i ≤ 9 := by have := digit_bound hiMem; omega
  have hall : Finset.range 10 ⊆ (decDigits k).toFinset := by
    intro j hj
    have hj' : j ≤ 9 := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hj
    rw [List.mem_toFinset]
    by_contra hjMem
    have hz : (decDigits k).count j = 0 :=
      Nat.eq_zero_of_not_pos (fun hp => hjMem (List.count_pos_iff.mp hp))
    rcases lt_trichotomy i j with hij | heq | hji
    · have h₁ := (hl i j hij hj').1
      have h₂ := (ha i j hij hj').2
      rw [freq_append, freq_append, hz] at h₂
      omega
    · exact hjMem (heq ▸ hiMem)
    · have h₁ := (hl j i hji hi).2
      have h₂ := (ha j i hji hi).1
      rw [freq_append, freq_append, hz] at h₂
      omega
  have hcard : 10 ≤ (decDigits k).toFinset.card := by
    simpa using Finset.card_le_card hall
  have hlength := short_digits hk
  have hupper := List.toFinset_card_le (decDigits k)
  have heq : (decDigits k).toFinset.card = (decDigits k).length := by omega
  have hn : (decDigits k).Nodup := by
    exact (Multiset.toFinset_card_eq_card_iff_nodup (m := (decDigits k : Multiset ℕ))).mp heq
  have := List.nodup_iff_count_le_one.mp hn i
  omega

private theorem terms_succ (n : ℕ) : terms (n + 1) = terms n ++ [a n] := rfl

private theorem terms_length (n : ℕ) : (terms n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [terms_succ, ih]

/-- Until the target is used, the greedy minimum is at most the target, and
    each chosen integer has distinct digits. -/
private theorem prefix_properties (n : ℕ) (ht : target ∉ terms n) :
    Allowed (terms n) ∧ (terms n).Nodup ∧ ∀ k ∈ terms n, (decDigits k).Nodup := by
  induction n with
  | zero => simp [terms, Allowed, freq]
  | succ n ih =>
      rw [terms_succ] at ht ⊢
      have hbefore : target ∉ terms n :=
        fun h => ht (List.mem_append_left _ h)
      obtain ⟨hl, hn, hd⟩ := ih hbefore
      have hc : Admissible (terms n) (a n) :=
        next_spec ⟨target, hbefore, target_allowed hl⟩
      have hle : a n ≤ target := next_le_target hl hbefore
      have hnew := digits_nodup hl hc.2 hle
      refine ⟨hc.2, hn.append (by simp) ?_, ?_⟩
      · simpa using hc.1
      · intro k hk
        rcases List.mem_append.mp hk with hk | hk
        · exact hd k hk
        · simpa using (List.mem_singleton.mp hk) ▸ hnew

private theorem digits_length_of_nodup {k : ℕ} (hk : (decDigits k).Nodup) :
    (decDigits k).length ≤ 10 := by
  have hs : (decDigits k).toFinset ⊆ Finset.range 10 := by
    intro i hi
    exact Finset.mem_range.mpr (digit_bound (List.mem_toFinset.mp hi))
  simpa [List.toFinset_card_of_nodup hk] using Finset.card_le_card hs

private theorem bounded_of_nodup {k : ℕ} (hk : (decDigits k).Nodup) :
    k < 10 ^ 10 := by
  by_cases hzero : k = 0
  · subst k
    decide
  · apply (Nat.digits_length_le_iff (by decide : 1 < 10) k).mp
    simpa [decDigits, hzero] using digits_length_of_nodup hk

private theorem length_le_d {l : List ℕ} (hl : l.Nodup)
    (hd : ∀ k ∈ l, (decDigits k).Nodup) : l.length ≤ d := by
  let toBounded (x : {k : ℕ // (decDigits k).Nodup}) : Fin (10 ^ 10) :=
    ⟨x, bounded_of_nodup x.property⟩
  have : Finite {k : ℕ // (decDigits k).Nodup} :=
    Finite.of_injective toBounded (fun x y h => Subtype.ext (congrArg Fin.val h))
  let embed (i : Fin l.length) : {k : ℕ // (decDigits k).Nodup} :=
    ⟨l.get i, hd _ (List.get_mem _ _)⟩
  have hinj : Function.Injective embed :=
    fun _ _ h => hl.injective_get (congrArg Subtype.val h)
  simpa [d] using Nat.card_le_card_of_injective embed hinj

private theorem target_unused_of_choice {n : ℕ} (hn : a n = target) : target ∉ terms n := by
  by_cases h : ∃ k, Admissible (terms n) k
  · rw [← hn]
    exact (next_spec h).1
  · have hz : a n = 0 := by simp [a, next, h]
    rw [hz] at hn
    contradiction

theorem result : (∃ n : ℕ, a n = target) ∧ ∀ n : ℕ, a n = target → n < d := by
  constructor
  · by_contra! h
    have hnot (n : ℕ) : target ∉ terms n := by
      induction n with
      | zero => simp [terms]
      | succ n ih => simp [terms_succ, ih, Ne.symm (h n)]
    obtain ⟨_, hn, hd⟩ := prefix_properties (d + 1) (hnot _)
    have hlen := length_le_d hn hd
    rw [terms_length] at hlen
    omega
  · intro n hn
    have ht := target_unused_of_choice hn
    obtain ⟨_, hnlist, hd⟩ := prefix_properties n ht
    have hnt : (decDigits target).Nodup := by decide
    have hnl : (terms n ++ [target]).Nodup := hnlist.append (by simp) (by simpa using ht)
    have hdl (k : ℕ) (hk : k ∈ terms n ++ [target]) : (decDigits k).Nodup := by
      rcases List.mem_append.mp hk with hk | hk
      · exact hd k hk
      · simpa [List.mem_singleton.mp hk] using hnt
    have hlen := length_le_d hnl hdl
    simp [terms_length] at hlen
    omega

end OMA.P_oeis_a095205

theorem OMA.solution : type_of% @OMA.S_oeis_a095205.main := by
  exact OMA.P_oeis_a095205.result
