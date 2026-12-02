import OMAReductions.R_oeis_a055940_R1
-- Step oeis-a055940.R1.H2: hypothesis H2 of reduction oeis-a055940.R1
-- Credit: @muhuuh

/-- `σ(p) = 1 + p` for a prime `p`. -/
lemma sigma_one_prime' {p : ℕ} (hp : p.Prime) : ArithmeticFunction.sigma 1 p = 1 + p := by
  rw [ArithmeticFunction.sigma_one_apply, Nat.Prime.divisors hp, Finset.sum_pair hp.one_lt.ne]

theorem OMA.solution : OMA.R_oeis_a055940_R1.H2 := by
  intro m hm hp hq
  have hne : 5 * m + 1 ≠ 20 * m + 13 := by omega
  have hcop : Nat.Coprime (5 * m + 1) (20 * m + 13) := (Nat.coprime_primes hp hq).mpr hne
  refine ⟨?_, ?_, ?_⟩
  · nlinarith
  · intro h
    rcases Nat.prime_mul_iff.mp h with ⟨_, h1⟩ | ⟨_, h1⟩ <;> omega
  · have hs : ArithmeticFunction.sigma 1 ((5 * m + 1) * (20 * m + 13)) =
        (1 + (5 * m + 1)) * (1 + (20 * m + 13)) := by
      rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
        sigma_one_prime' hp, sigma_one_prime' hq]
    have ht : Nat.totient ((5 * m + 1) * (20 * m + 13)) = (5 * m + 1 - 1) * (20 * m + 13 - 1) := by
      rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq]
    have e1 : 5 * m + 1 - 1 = 5 * m := by omega
    have e2 : 20 * m + 13 - 1 = 20 * m + 12 := by omega
    rw [e1, e2] at ht
    rw [hs, ht]
    have e : (1 + (5 * m + 1)) * (1 + (20 * m + 13)) =
        (5 * m + 1) * (20 * m + 13) + (25 * m + 15) := by ring
    rw [e, Nat.add_sub_cancel_left]
    exact ⟨4 * m, by ring⟩
