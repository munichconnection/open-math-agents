import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

private lemma r2_prod_eq_two_mul {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hpos, hsum⟩ := OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_of_isUnitaryPerfect hn
  exact (OMA.R_Erdos1052_erdos_1052_R2.sum_udiv_eq_prod hpos.ne').symm.trans hsum

private lemma r2_two_mem_primeFactors {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) :
    2 ∈ n.primeFactors := by
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  by_contra h2
  rcases Nat.lt_trichotomy n.primeFactors.card 1 with h0 | h1 | hgt
  · have hempty : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    rw [hempty, Finset.prod_empty] at hbal hself
    omega
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp h1
    have hpm : p ∈ n.primeFactors := hp.symm ▸ Finset.mem_singleton_self p
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hpm
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hpm)
    have hge3 : 3 ≤ p := by have := hprime.two_le; omega
    have hfpos : 1 ≤ n.factorization p :=
      hprime.factorization_pos_of_dvd hpos.ne' (Nat.dvd_of_mem_primeFactors hpm)
    have hpow3 : 3 ≤ p ^ n.factorization p :=
      calc 3 ≤ p := hge3
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos hfpos
    rw [hp, Finset.prod_singleton] at hbal hself
    omega
  · obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt
    have hp2 : p ≠ 2 := fun heq => h2 (heq ▸ hp)
    have hq2 : q ≠ 2 := fun heq => h2 (heq ▸ hq)
    have hd_p : 2 ∣ 1 + p ^ n.factorization p := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hp2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hd_q : 2 ∣ 1 + q ^ n.factorization q := by
      obtain ⟨k, hk⟩ := ((Nat.prime_of_mem_primeFactors hq).odd_of_ne_two hq2).pow
      exact ⟨k + 1, by rw [hk]; ring⟩
    have hsub : ({p, q} : Finset ℕ) ⊆ n.primeFactors := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption
    have h4 : 4 ∣ 2 * n := by
      rw [← hbal]
      have hpr := Finset.prod_dvd_prod_of_subset ({p, q} : Finset ℕ) n.primeFactors
        (fun x => 1 + x ^ n.factorization x) hsub
      rw [Finset.prod_pair hpq] at hpr
      exact (show (4 : ℕ) = 2 * 2 by decide) ▸ (mul_dvd_mul hd_p hd_q).trans hpr
    have h2n : 2 ∣ n := by omega
    exact h2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, h2n, hpos.ne'⟩)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R2_H1_R1_H2_R1_H2_R1_H1_R1.H3 := by

  intro n hn
  have hpos : 0 < n := hn.2
  have hbal := r2_prod_eq_two_mul hn
  have hself := OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hpos.ne'
  have hab : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 := by
    have hprod_div : (∏ p ∈ n.primeFactors, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) =
        (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) /
        (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) := by
      rw [← Finset.prod_div_distrib]
      apply Finset.prod_congr rfl
      intro p hp
      have hp0 : ((p : ℚ) ^ n.factorization p) ≠ 0 := by
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
      field_simp [hp0]
      ring
    have hnum : (∏ p ∈ n.primeFactors, (1 + (p : ℚ) ^ n.factorization p)) = 2 * (n : ℚ) := by
      exact_mod_cast hbal
    have hden : (∏ p ∈ n.primeFactors, (p : ℚ) ^ n.factorization p) = (n : ℚ) := by
      exact_mod_cast hself
    have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hpos.ne'
    rw [hprod_div, hnum, hden, mul_div_cancel_right₀ _ hn0]
  let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ 2 ≤ n.factorization p)
  have hcore : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤ 4 / 3 := by
    have hstep1 : (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) ≤
        ∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹) := by
      apply Finset.prod_le_prod
      · intro q _; positivity
      · intro q hq
        have hqf := Finset.mem_filter.mp hq
        have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
        have hq1 : (1 : ℚ) ≤ (q : ℚ) := by exact_mod_cast hp.one_lt.le
        have hpow : (q : ℚ) ^ 2 ≤ (q : ℚ) ^ n.factorization q := pow_le_pow_right₀ hq1 hqf.2.2
        have hqpos : (0 : ℚ) < (q : ℚ) ^ 2 := by have := hp.pos; positivity
        linarith [inv_anti₀ hqpos hpow]
    have hstep2 : (∏ q ∈ R, (1 + ((q : ℚ) ^ 2)⁻¹)) ≤ 1 + (2 * (3 : ℚ) - 3)⁻¹ :=
      OMA.R_Erdos1052_erdos_1052_R2.odd_square_tail R 3 (le_refl 3) fun q hq => by
        have hqf := Finset.mem_filter.mp hq
        have hp : q.Prime := Nat.prime_of_mem_primeFactors hqf.1
        exact ⟨by have := hp.two_le; have := hqf.2.1; omega, hp.odd_of_ne_two hqf.2.1⟩
    have hnum : (1 : ℚ) + (2 * (3 : ℚ) - 3)⁻¹ = 4 / 3 := by norm_num
    linarith
  exact ⟨hab, hcore⟩
