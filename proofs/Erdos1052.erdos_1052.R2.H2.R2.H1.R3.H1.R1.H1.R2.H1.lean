import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2
import Mathlib

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R3_H1_R1_H1_R2.H1 := by
  intro p e hp hp2 hcond
  have hodd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hpow : p ^ e % 4 = 1 := by
    rcases hcond with heven | hp4
    · rcases heven with ⟨k, rfl⟩
      have hsq : p ^ 2 % 4 = 1 := by
        have hcases : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hcases with h1 | h3
        · rw [Nat.pow_mod, h1]
        · rw [Nat.pow_mod, h3]
      rw [← two_mul, pow_mul, Nat.pow_mod, hsq]
      simp
    · rw [Nat.pow_mod, hp4]
      simp
  have hmod4 : (1 + p ^ e) % 4 = 2 := by omega
  have hne : 1 + p ^ e ≠ 0 := by omega
  have hdvd1 : 2 ^ 1 ∣ 1 + p ^ e := by
    rw [pow_one, Nat.dvd_iff_mod_eq_zero]
    omega
  have hndvd2 : ¬ (2 ^ 2 ∣ 1 + p ^ e) := by
    rw [Nat.dvd_iff_mod_eq_zero]
    omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mp hdvd1
  have hlt : ¬ (2 ≤ (1 + p ^ e).factorization 2) := fun h =>
    hndvd2 ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne).mpr h)
  omega
