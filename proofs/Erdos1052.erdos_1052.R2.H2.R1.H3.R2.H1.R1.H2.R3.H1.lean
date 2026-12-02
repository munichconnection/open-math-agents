import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3
import Mathlib

/-!
Proof of `Erdos1052.erdos_1052.R2.H2.R1.H3.R2.H1.R1.H2.R3.H1`: for an odd prime `p` with `Even e ∨ p % 4 = 1`, `v_2(1 + p ^ e) = 1`.
-/

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H1_R1_H2_R3.H1 := by
  intro p e hp hp2 hcond
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | h
    · exact absurd rfl hp2
    · exact h
  have hpow4 : p ^ e % 4 = 1 := by
    rcases hcond with ⟨k, rfl⟩ | hp4
    · rw [← two_mul, pow_mul, Nat.pow_mod]
      have hsq : p ^ 2 % 4 = 1 := by
        have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rw [Nat.pow_mod]
        rcases h4 with h | h <;> rw [h] <;> decide
      rw [hsq, one_pow]; decide
    · rw [Nat.pow_mod, hp4, one_pow]; decide
  have hmod4 : (1 + p ^ e) % 4 = 2 := by omega
  have hne0 : 1 + p ^ e ≠ 0 := by positivity
  have h2dvd : 2 ^ 1 ∣ 1 + p ^ e := by omega
  have h4ndvd : ¬ 2 ^ 2 ∣ 1 + p ^ e := by omega
  have hge : 1 ≤ (1 + p ^ e).factorization 2 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mp h2dvd
  have hlt : ¬ 2 ≤ (1 + p ^ e).factorization 2 := fun h =>
    h4ndvd ((Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hne0).mpr h)
  omega
