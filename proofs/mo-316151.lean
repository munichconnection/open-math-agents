import OMAStatements.S_mo_316151

theorem OMA.solution : type_of% @OMA.S_mo_316151.main := by
  intro k hk
  have hsub : {p : ℕ | p.Prime ∧ orderOf (2 : ZMod p) = k} ⊆ ((2 ^ k - 1 : ℕ).primeFactors : Set ℕ) := by
    rintro p ⟨hp, hord⟩
    haveI := Fact.mk hp
    have h2 : (2 : ZMod p) ^ k = 1 := by rw [← hord]; exact pow_orderOf_eq_one _
    have hpos : 0 < 2 ^ k := by positivity
    have hd : p ∣ 2 ^ k - 1 := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : ((2 ^ k - 1 : ℕ) : ZMod p) = (2 : ZMod p) ^ k - 1 := by
        rw [Nat.cast_sub (Nat.one_le_two_pow)]; simp
      rw [this, h2]; simp
    have hne : 2 ^ k - 1 ≠ 0 := by
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    simp [Nat.mem_primeFactors, hp, hd, hne]
  set N := 2 ^ k - 1 with hN
  have hfin : (N.primeFactors : Set ℕ).Finite := N.primeFactors.finite_toSet
  have h1 := Set.ncard_le_ncard hsub hfin
  rw [Set.ncard_coe_finset] at h1
  have h3 : ∀ p ∈ N.primeFactors, 3 ≤ p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hpd := Nat.dvd_of_mem_primeFactors hp
    have hodd : N % 2 = 1 := by
      have : 2 ∣ 2 ^ k := dvd_pow_self 2 hk.ne'
      have : 0 < 2 ^ k := by positivity
      omega
    by_contra hlt
    have : p = 2 := by
      have := hpp.two_le; omega
    subst this
    omega
  have hprod : ∏ p ∈ N.primeFactors, p ≤ N := Nat.le_of_dvd (by
    have : 2 ≤ 2 ^ k := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    omega) (Nat.prod_primeFactors_dvd N)
  have hpow : 3 ^ N.primeFactors.card ≤ ∏ p ∈ N.primeFactors, p := by
    have := Finset.pow_card_le_prod N.primeFactors (fun p => p) 3 h3
    simpa using this
  have hlt : N < 2 ^ k := by
    have : 0 < 2 ^ k := by positivity
    omega
  have h4 : 2 ^ N.primeFactors.card ≤ 3 ^ N.primeFactors.card :=
    Nat.pow_le_pow_left (by norm_num) _
  have h5 : 2 ^ N.primeFactors.card < 2 ^ k := by omega
  have h6 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).1 h5
  omega
