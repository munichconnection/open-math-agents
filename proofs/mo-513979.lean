import OMAStatements.S_mo_513979
import Mathlib
open OMA.S_mo_513979
private theorem zero_iff {n} (E : Finset (Fin n × Fin n)) (S : Finset (Fin n)) : (missed E S).card = 0 ↔ Cover E S := by
  constructor
  · intro hz e he
    by_contra hn
    have h1 : e.1 ∉ S := fun h => hn (Or.inl h)
    have h2 : e.2 ∉ S := fun h => hn (Or.inr h)
    have hm : e ∈ missed E S := by simp [missed, he, h1, h2]
    have hempty : missed E S = ∅ := Finset.card_eq_zero.mp hz
    rw [hempty] at hm
    exact Finset.notMem_empty _ hm
  · intro hc
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro e he
    rcases Finset.mem_filter.mp he with ⟨heE, h1, h2⟩
    rcases hc e heE with ha | hb
    · exact h1 ha
    · exact h2 hb
private theorem finite_val {n} {E : Finset (Fin n × Fin n)} {w : Fin n → ℕ} {S : Finset (Fin n)} (h : Cover E S) : value (code E w S) = ((S.sum w : ℕ) : Ordinal) := by simp [value, code, (zero_iff E S).2 h]
private theorem infinite_val {n} {E : Finset (Fin n × Fin n)} {w : Fin n → ℕ} {S : Finset (Fin n)} (h : ¬ Cover E S) : Ordinal.omega0 ≤ value (code E w S) := by
  have hn : 1 ≤ (missed E S).card := Nat.one_le_iff_ne_zero.mpr (fun z => h ((zero_iff E S).1 z))
  have ho : (1 : Ordinal.{0}) ≤ ((missed E S).card : Ordinal) := by exact_mod_cast hn
  change Ordinal.omega0 ≤ Ordinal.omega0 * ((missed E S).card : Ordinal) + ((S.sum w : ℕ) : Ordinal)
  calc
    _ = Ordinal.omega0 * 1 := (mul_one _).symm
    _ ≤ Ordinal.omega0 * ((missed E S).card : Ordinal) := by gcongr
    _ ≤ _ := le_self_add

theorem OMA.solution : type_of% @OMA.S_mo_513979.main := by
  intro n E w S
  constructor
  · intro h
    have hs : Cover E S := by
      by_contra hn
      have hu : Cover E Finset.univ := by intro e he; simp
      have hh := h Finset.univ
      rw [finite_val hu] at hh
      exact (Ordinal.natCast_lt_omega0 _).not_ge ((infinite_val (w := w) hn).trans hh)
    refine ⟨hs, fun T ht => ?_⟩
    have hh := h T
    rw [finite_val hs, finite_val ht] at hh
    exact_mod_cast hh
  · rintro ⟨hs, hm⟩ T
    rw [finite_val hs]
    by_cases ht : Cover E T
    · rw [finite_val ht]
      exact_mod_cast hm T ht
    · exact (Ordinal.natCast_lt_omega0 _).le.trans (infinite_val ht)
