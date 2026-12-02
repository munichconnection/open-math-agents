import OMAStatements.S_oeis_a105414

-- Problem: A105414: Primes p = prime(k) such that both p+2 and prime(k+7)-2 are prime numbers.
-- Upstream: formal-conjectures statements/oeis-a105414.lean:0 (declaration OMA.S_oeis_a105414.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)

open OMA.S_oeis_a105414

private lemma nth_prime_le_of_prime_gt {i q : ℕ} (hq : q.Prime) (hlt : Nat.nth Nat.Prime i < q) :
    Nat.nth Nat.Prime (i + 1) ≤ q := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : i < Nat.count Nat.Prime q := by
    by_contra h
    have hle : Nat.count Nat.Prime q ≤ i := Nat.le_of_not_lt h
    have h1 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime i := hmono.monotone hle
    rw [hcnt] at h1
    omega
  have h2 : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) :=
    hmono.monotone (Nat.succ_le_of_lt hij)
  rwa [hcnt] at h2

private lemma le_nth_prime_of_prime_lt {i q : ℕ} (hq : q.Prime) (hlt : q < Nat.nth Nat.Prime (i + 1)) :
    q ≤ Nat.nth Nat.Prime i := by
  have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hcnt : Nat.nth Nat.Prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
  have hij : Nat.count Nat.Prime q < i + 1 := by
    by_contra h
    have hle : i + 1 ≤ Nat.count Nat.Prime q := Nat.le_of_not_lt h
    have h1 : Nat.nth Nat.Prime (i + 1) ≤ Nat.nth Nat.Prime (Nat.count Nat.Prime q) := hmono.monotone hle
    rw [hcnt] at h1
    omega
  have h2 : Nat.nth Nat.Prime (Nat.count Nat.Prime q) ≤ Nat.nth Nat.Prime i :=
    hmono.monotone (Nat.lt_succ_iff.mp hij)
  rwa [hcnt] at h2

private lemma not_three_consecutive_odd_primes {p : ℕ} (hp0 : p.Prime) (hp2 : (p + 2).Prime)
    (hp4 : (p + 4).Prime) (hgt : 3 < p) : False := by
  have h3 : Nat.Prime 3 := by norm_num
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    have heq := (Nat.prime_dvd_prime_iff_eq h3 hp0).mp hdvd
    omega
  · have hdvd : 3 ∣ p + 2 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h3 hp2).mp hdvd
    omega
  · have hdvd : 3 ∣ p + 4 := Nat.dvd_of_mod_eq_zero (by omega)
    have heq := (Nat.prime_dvd_prime_iff_eq h3 hp4).mp hdvd
    omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a105414.main) := by
  intro hmain
  have hinf : (goodIndices 2).Infinite := hmain 2 (by omega)
  have hsub : goodIndices 2 ⊆ {i : ℕ | i < 2} := by
    intro i hi
    rcases hi with ⟨h1, h2⟩
    show i < 2
    by_contra hlt
    have hge : 2 ≤ i := Nat.le_of_not_lt hlt
    have hmono : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have hp : (Nat.nth Nat.Prime i).Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i
    have hp1 : (Nat.nth Nat.Prime (i + 1)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 1)
    have hp2 : (Nat.nth Nat.Prime (i + 2)).Prime :=
      Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (i + 2)
    have hgt3 : 3 < Nat.nth Nat.Prime i := by
      have h1lt : 1 < i := by omega
      have hstep := hmono h1lt
      rw [Nat.nth_prime_one_eq_three] at hstep
      exact hstep
    set p := Nat.nth Nat.Prime i
    set p1 := Nat.nth Nat.Prime (i + 1)
    set p2 := Nat.nth Nat.Prime (i + 2)
    have hp_lt_p1 : p < p1 := hmono (by omega)
    have hp1_lt_p2 : p1 < p2 := hmono (by omega)
    have hp1_le : p1 ≤ p + 2 := nth_prime_le_of_prime_gt h1 (by omega)
    have hp_odd : p % 2 = 1 := by
      rcases hp.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    have hp1_odd : p1 % 2 = 1 := by
      rcases hp1.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    have hp2_odd : p2 % 2 = 1 := by
      rcases hp2.eq_two_or_odd with h2eq | hodd
      · omega
      · exact hodd
    have hp1_eq : p1 = p + 2 := by omega
    have hp2_sub_le : p2 - 2 ≤ p1 :=
      le_nth_prime_of_prime_lt (i := i + 1) h2 (by change p2 - 2 < p2; omega)
    have hp2_eq : p2 = p + 4 := by omega
    rw [hp2_eq] at hp2
    exact not_three_consecutive_odd_primes hp h1 hp2 hgt3
  exact hinf ((Set.finite_lt_nat 2).subset hsub)
