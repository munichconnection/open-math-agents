import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R3
import Mathlib

-- Step Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos1052.erdos_1052.R2.H2.R2.H1.R3.H2.R1.H1.R3
-- Credit: @ArtSabintsev
-- H1 := ∀ p e : ℕ, (p % 3 = 2 ∧ Odd e → 3 ∣ 1 + p ^ e) ∧ ((p % 3 = 1 ∨ (p % 3 = 2 ∧ Even e)) → ¬ 3 ∣ 1 + p ^ e)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H2_R1_H1_R3.H1 := by
  intro p e
  have h2pow : (2 ^ e) % 3 = if Even e then 1 else 2 := by
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, Nat.mul_mod, ih]
      by_cases he : Even e
      · have hsucc : ¬Even (e + 1) := fun hs => (Nat.even_add_one.mp hs) he
        rw [if_pos he, if_neg hsucc]
        try decide
      · have hsucc : Even (e + 1) := Nat.even_add_one.mpr he
        rw [if_neg he, if_pos hsucc]
        try decide
  have hpowe : (p ^ e) % 3 = ((p % 3) ^ e) % 3 := Nat.pow_mod _ _ _
  constructor
  · rintro ⟨hp, ho⟩
    have hmod : (p ^ e) % 3 = 2 := by
      rw [hpowe, hp]
      have hne : ¬Even e := Nat.not_even_iff_odd.mpr ho
      simpa [hne] using h2pow
    rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
    try decide
  · rintro (hp | ⟨hp, he⟩)
    · rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hpowe, hp, Nat.one_pow]
      try decide
    · have hmod : (p ^ e) % 3 = 1 := by
        rw [hpowe, hp]
        simpa [he] using h2pow
      rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, hmod]
      try decide
