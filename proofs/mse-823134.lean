import OMAStatements.S_mse_823134
import Mathlib

open OMA.S_mse_823134

namespace MSE823134

theorem solve (B : ℕ)
    (h : ∀ N : ℕ, ∃ p q : ℕ, N ≤ p ∧ p < q ∧ q-p ≤ B ∧ p.Prime ∧ q.Prime) :
    ∃ d : ℕ, 0 < d ∧ d ≤ B ∧ Even d ∧
      ∀ N : ℕ, ∃ p : ℕ, N ≤ p ∧ p.Prime ∧ (p+d).Prime := by
  classical
  by_contra hne
  push_neg at hne
  let f : ℕ → ℕ := fun d =>
    if hd : 0 < d ∧ d ≤ B ∧ Even d then Classical.choose (hne d hd.1 hd.2.1 hd.2.2) else 0
  have hf : ∀ d, ∀ hd : 0 < d ∧ d ≤ B ∧ Even d, ∀ p, f d ≤ p → p.Prime → ¬ (p + d).Prime := by
    intro d hd p hp
    have := Classical.choose_spec (hne d hd.1 hd.2.1 hd.2.2) p
    simp only [f, dif_pos hd] at hp
    exact this hp
  obtain ⟨p, q, hNp, hpq, hqB, hp, hq⟩ := h (3 + ∑ d ∈ Finset.range (B + 1), f d)
  have hp3 : 3 ≤ p := le_trans (Nat.le_add_right _ _) hNp
  have hq3 : 3 ≤ q := by omega
  have hpo : Odd p := (hp.eq_two_or_odd').resolve_left (by omega)
  have hqo : Odd q := (hq.eq_two_or_odd').resolve_left (by omega)
  have hd : 0 < q - p ∧ q - p ≤ B ∧ Even (q - p) :=
    ⟨Nat.sub_pos_of_lt hpq, hqB, Nat.Odd.sub_odd hqo hpo⟩
  have hle : f (q - p) ≤ p := by
    have hmem : q - p ∈ Finset.range (B + 1) := Finset.mem_range.mpr (by omega)
    have := Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) hmem
    omega
  apply hf (q - p) hd p hle hp
  rwa [Nat.add_sub_cancel' hpq.le]

end MSE823134

theorem OMA.solution : type_of% @OMA.S_mse_823134.main := MSE823134.solve
