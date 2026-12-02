import OMAStatements.S_oeis_a378980

-- Problem: OEIS A378980, Antti Karttunen's conjecture on successive-prime substitution.
-- Source: https://oeis.org/A378980
-- Credit: @cole-dexter (Cole Dexter and GPT 6.2 Astra)
-- Counterexample: 2 * 31 * 37 * 2161 * 5191247.
open OMA.S_oeis_a378980

/-- A finite gap suffices. No prime-counting computation up to the endpoints occurs. -/
private theorem shiftedPrime_of_gap {p q : ℕ} (h : p < q) (hq : Nat.Prime q)
    (gap : ∀ i : Fin (q - p - 1), ¬ Nat.Prime (p + i.val + 1)) :
    Nat.nth Nat.Prime (Nat.primeCounting p) = q := by
  change Nat.nth Nat.Prime (Nat.count Nat.Prime (p + 1)) = q
  have eq : Nat.count Nat.Prime (p + 1) = Nat.count Nat.Prime q := by
    apply le_antisymm (Nat.count_monotone Nat.Prime h)
    by_contra! bad
    obtain ⟨x, hx, hprime⟩ := Nat.exists_of_count_lt_count bad
    rcases hx with ⟨lo, hi⟩
    have idx : x - (p + 1) < q - p - 1 := by omega
    have noPrime := gap ⟨x - (p + 1), idx⟩
    apply noPrime
    simpa only [show p + (x - (p + 1)) + 1 = x by omega] using hprime
  rw [eq, Nat.nth_count hq]


/-- A short table of proper divisors rules out primes between the two endpoints. -/
private theorem shiftedPrime_of_divisors {p q : ℕ} (h : p < q) (hq : Nat.Prime q)
    (d : Fin (q - p - 1) → ℕ)
    (good : ∀ i, 1 < d i ∧ d i < p + i.val + 1 ∧ (p + i.val + 1) % d i = 0) :
    Nat.nth Nat.Prime (Nat.primeCounting p) = q := by
  refine shiftedPrime_of_gap h hq (fun i hprime => ?_)
  obtain ⟨lo, hi, dvd⟩ := good i
  have hh := hprime.eq_one_or_self_of_dvd (d i) (Nat.dvd_of_mod_eq_zero dvd)
  omega

private theorem shifted_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    A003961 (m * n) = A003961 m * A003961 n := by
  unfold A003961
  rw [Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ a b => pow_add _ a b)

private theorem shifted_prime_pow {p q e : ℕ} (hp : Nat.Prime p)
    (hs : Nat.nth Nat.Prime (Nat.primeCounting p) = q) : A003961 (p ^ e) = q ^ e := by
  unfold A003961
  rw [hp.factorization_pow, Finsupp.prod_single_index (h := fun r t => Nat.nth Nat.Prime (Nat.primeCounting r) ^ t) (pow_zero _), hs]

/-- A simple recursive formula for the true divisor sum of a prime power. -/
private def primePowerSigma (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => primePowerSigma p e + p ^ (e + 1)

private theorem sigma_prime_pow {p e : ℕ} (hp : Nat.Prime p) :
    ArithmeticFunction.sigma 1 (p ^ e) = primePowerSigma p e := by
  rw [ArithmeticFunction.sigma_one_apply_prime_pow hp]
  induction e with
  | zero => simp [primePowerSigma]
  | succ e ih => rw [Finset.sum_range_succ, ih, primePowerSigma]

/-- Add a coprime prime power to already certified arithmetic data for a cofactor. -/
private theorem eval_factor {m M S p q e : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p)
    (hc : Nat.Coprime m (p ^ e)) (hs : Nat.nth Nat.Prime (Nat.primeCounting p) = q)
    (hM : A003961 m = M) (hS : ArithmeticFunction.sigma 1 m = S) :
    A003961 (m * p ^ e) = M * q ^ e ∧
        ArithmeticFunction.sigma 1 (m * p ^ e) = S * primePowerSigma p e := by
  constructor
  · rw [shifted_mul hm (pow_ne_zero _ hp.ne_zero), shifted_prime_pow hp hs, hM]
  · rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hc, sigma_prime_pow hp, hS]

private theorem eval_one : A003961 1 = 1 ∧ ArithmeticFunction.sigma 1 1 = 1 := by
  simp [A003961, ArithmeticFunction.isMultiplicative_sigma.map_one]

private theorem p2 : Nat.Prime 2 := by norm_num

private theorem p3 : Nat.Prime 3 := by norm_num

private theorem p31 : Nat.Prime 31 := by norm_num

private theorem p37 : Nat.Prime 37 := by norm_num

private theorem p41 : Nat.Prime 41 := by norm_num

private theorem p2161 : Nat.Prime 2161 := by norm_num

private theorem p2179 : Nat.Prime 2179 := by norm_num

private theorem p5191247 : Nat.Prime 5191247 := by norm_num

private theorem p5191253 : Nat.Prime 5191253 := by norm_num

private theorem nxt2 : Nat.nth Nat.Prime (Nat.primeCounting 2) = 3 := by
  apply shiftedPrime_of_gap (by decide) p3
  exact fun i => Fin.elim0 i

private theorem nxt31 : Nat.nth Nat.Prime (Nat.primeCounting 31) = 37 := by
  apply shiftedPrime_of_divisors (by decide) p37 ![2, 3, 2, 5, 2]
  decide +kernel

private theorem nxt37 : Nat.nth Nat.Prime (Nat.primeCounting 37) = 41 := by
  apply shiftedPrime_of_divisors (by decide) p41 ![2, 3, 2]
  decide +kernel

private theorem nxt2161 : Nat.nth Nat.Prime (Nat.primeCounting 2161) = 2179 := by
  apply shiftedPrime_of_divisors (by decide) p2179 ![2, 3, 2, 5, 2, 11, 2, 3, 2, 13, 2, 41, 2, 3, 2, 7, 2]
  decide +kernel

private theorem nxt5191247 : Nat.nth Nat.Prime (Nat.primeCounting 5191247) = 5191253 := by
  apply shiftedPrime_of_divisors (by decide) p5191253 ![2, 7, 2, 3, 2]
  decide +kernel


private theorem eval_factor_fixed {m M S p q e N A D : ℕ} (hm : m ≠ 0) (hp : Nat.Prime p)
    (hc : Nat.Coprime m (p ^ e)) (hs : Nat.nth Nat.Prime (Nat.primeCounting p) = q)
    (hM : A003961 m = M) (hS : ArithmeticFunction.sigma 1 m = S)
    (hn : m * p ^ e = N) (ha : M * q ^ e = A) (hd : S * primePowerSigma p e = D) :
    A003961 N = A ∧ ArithmeticFunction.sigma 1 N = D := by
  subst N A D
  exact eval_factor hm hp hc hs hM hS

private theorem eval_witness :
    A003961 25734745255498 = 51479730046137 ∧
    ArithmeticFunction.sigma 1 25734745255498 = 40943248386048 := by
  have h2 : A003961 2 = 3 ∧ ArithmeticFunction.sigma 1 2 = 3 :=
    @eval_factor_fixed 1 1 1 2 3 1 2 3 3
      (by decide) p2 (by decide) nxt2 eval_one.1 eval_one.2 (by decide) (by decide) (by decide)
  have h62 : A003961 62 = 111 ∧ ArithmeticFunction.sigma 1 62 = 96 :=
    @eval_factor_fixed 2 3 3 31 37 1 62 111 96
      (by decide) p31 (by decide) nxt31 h2.1 h2.2 (by decide) (by decide) (by decide)
  have h2294 : A003961 2294 = 4551 ∧ ArithmeticFunction.sigma 1 2294 = 3648 :=
    @eval_factor_fixed 62 111 96 37 41 1 2294 4551 3648
      (by decide) p37 (by decide) nxt37 h62.1 h62.2 (by decide) (by decide) (by decide)
  have h4957334 : A003961 4957334 = 9916629 ∧ ArithmeticFunction.sigma 1 4957334 = 7886976 :=
    @eval_factor_fixed 2294 4551 3648 2161 2179 1 4957334 9916629 7886976
      (by decide) p2161 (by decide) nxt2161 h2294.1 h2294.2 (by decide) (by decide) (by decide)
  have h25734745255498 : A003961 25734745255498 = 51479730046137 ∧ ArithmeticFunction.sigma 1 25734745255498 = 40943248386048 :=
    @eval_factor_fixed 4957334 9916629 7886976 5191247 5191253 1 25734745255498 51479730046137 40943248386048
      (by decide) p5191247 (by decide) nxt5191247 h4957334.1 h4957334.2 (by decide) (by decide) (by decide)
  exact h25734745255498

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a378980.main) := by
  intro claim
  obtain ⟨hshift, hsigma⟩ := eval_witness
  have term : IsTerm 25734745255498 := by
    unfold IsTerm
    rw [hshift, hsigma]
    refine ⟨by decide, (1029 : ℤ), ?_⟩
    decide
  have hg := claim 25734745255498 term (by decide)
  rw [hshift] at hg
  exact (by decide : ¬ Nat.gcd 25734745255498 51479730046137 = 1) hg
