import OMAReductions.R_oeis_a373611_R1

-- Step H2 of reduction oeis-a373611.R1 (reductions/oeis-a373611.R1.lean)
-- Credit: @julianibarz

namespace OMA.R_oeis_a373611_R1.H2Proof

open OMA.S_oeis_a373611 Finset

lemma two_mul_polygonal (k : ℕ) : 2 * polygonal k = k * (7 * k - 5) := by
  unfold polygonal
  have h : 2 ∣ k * (7 * k - 5) := by
    rcases Nat.even_or_odd k with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (7 * (t + t) - 5), by ring⟩
    · refine ⟨(2 * t + 1) * (7 * t + 1), ?_⟩
      have h1 : 7 * (2 * t + 1) - 5 = 2 * (7 * t + 1) := by omega
      rw [h1]
      ring
  exact Nat.mul_div_cancel' h

lemma polygonal_le_of_lt {k : ℕ} (hk : k < 306) : polygonal k ≤ 324825 := by
  have h2 := two_mul_polygonal k
  have hmul : k * (7 * k - 5) ≤ 305 * 2130 :=
    Nat.mul_le_mul (by omega) (by omega)
  omega

lemma disc_eq {k : ℕ} (hk : k < 306) :
    56 * ((325808 - polygonal k : ℕ) : ℤ) + (14 * (k : ℤ) - 5) ^ 2 = 18245273 := by
  have hle : polygonal k ≤ 325808 := by
    have := polygonal_le_of_lt hk
    omega
  have h2 := two_mul_polygonal k
  rcases k with _ | k
  · norm_num [polygonal]
  · have hsub : 7 * (k + 1) - 5 = 7 * k + 2 := by omega
    rw [hsub] at h2
    have hz : (2 : ℤ) * (polygonal (k + 1) : ℤ) = ((k + 1 : ℕ) : ℤ) * (7 * (k : ℤ) + 2) := by
      exact_mod_cast h2
    have hsub2 : ((325808 - polygonal (k + 1) : ℕ) : ℤ) = 325808 - (polygonal (k + 1) : ℤ) :=
      Nat.cast_sub hle
    rw [hsub2]
    push_cast at hz ⊢
    linear_combination -28 * hz

lemma not_dvd_of_qnr {k q : ℕ} (hk : k < 306) (hq : Nat.Prime q) (hqodd : q % 2 = 1)
    (hndvd : 18245273 % q ≠ 0)
    (hpow : (18245273 % q) ^ ((q - 1) / 2) % q ≠ 1) :
    ¬ q ∣ (325808 - polygonal k) := by
  intro ⟨c, hc⟩
  have hd := disc_eq hk
  rw [hc] at hd
  have : Fact q.Prime := ⟨hq⟩
  have hZ : ((14 * (k : ℤ) - 5 : ℤ) : ZMod q) ^ 2 = (18245273 : ZMod q) := by
    have h1 : ((56 * ((q * c : ℕ) : ℤ) + (14 * (k : ℤ) - 5) ^ 2 : ℤ) : ZMod q) =
        ((18245273 : ℤ) : ZMod q) := congrArg (Int.cast : ℤ → ZMod q) hd
    push_cast at h1
    simpa using h1
  have hne : ((14 * (k : ℤ) - 5 : ℤ) : ZMod q) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by norm_num)] at hZ
    have hq_dvd : q ∣ 18245273 := (ZMod.natCast_eq_zero_iff 18245273 q).mp hZ.symm
    exact hndvd (Nat.mod_eq_zero_of_dvd hq_dvd)
  have hflt : ((14 * (k : ℤ) - 5 : ℤ) : ZMod q) ^ (q - 1) = 1 :=
    ZMod.pow_card_sub_one_eq_one hne
  have h2 : 2 * ((q - 1) / 2) = q - 1 := by omega
  have hZpow : (18245273 : ZMod q) ^ ((q - 1) / 2) = 1 := by
    rw [← hZ, ← pow_mul, h2, hflt]
  have hcast : (((18245273 % q) ^ ((q - 1) / 2) % q : ℕ) : ZMod q) = (1 : ZMod q) := by
    have hmod1 : ((18245273 % q : ℕ) : ZMod q) = (18245273 : ZMod q) := by
      simp [ZMod.natCast_mod]
    have hmod2 : ((((18245273 % q) ^ ((q - 1) / 2) % q : ℕ) : ZMod q)) =
        (((18245273 % q) ^ ((q - 1) / 2) : ℕ) : ZMod q) := by
      simp [ZMod.natCast_mod]
    rw [hmod2]
    push_cast
    rw [hmod1]
    exact hZpow
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (Nat.mod_lt _ hq.pos), ZMod.val_one] at hval
  exact hpow hval

lemma small_dvd_pow_two {p d : ℕ} (hp : 0 < p) (hd : d ∣ p) (hd32 : d ≤ 32)
    (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) (h11 : ¬ 11 ∣ p) (h13 : ¬ 13 ∣ p)
    (h17 : ¬ 17 ∣ p) (h19 : ¬ 19 ∣ p) (h23 : ¬ 23 ∣ p) (h29 : ¬ 29 ∣ p) (h31 : ¬ 31 ∣ p)
    (h7 : d ≤ 4 ∨ ¬ 7 ∣ p) :
    d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16 ∨ d = 32 := by
  have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd hp
  interval_cases d <;> omega

lemma gap_pow_two {p : ℕ} (hp32 : 32 ≤ p)
    (h3 : ¬ 3 ∣ p) (h5 : ¬ 5 ∣ p) (h11 : ¬ 11 ∣ p) (h13 : ¬ 13 ∣ p)
    (h17 : ¬ 17 ∣ p) (h19 : ¬ 19 ∣ p) (h23 : ¬ 23 ∣ p) (h29 : ¬ 29 ∣ p) (h31 : ¬ 31 ∣ p)
    (m : ℕ) (S : Finset ℕ) (hm32 : m ≤ 32) (hnd : ¬ m ∣ p)
    (h7 : m ≤ 4 ∨ ¬ 7 ∣ p)
    (hS : ∀ d, d ≤ m → d ≠ m → (d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8 ∨ d = 16) → d ∈ S)
    (hsum : ∑ d ∈ S, d < m) :
    ∃ m' : ℕ, m' ≤ p ∧ (∑ d ∈ (range (m' + 1)).filter (· ∣ p), d) < m' := by
  refine ⟨m, by omega, lt_of_le_of_lt ?_ hsum⟩
  apply Finset.sum_le_sum_of_subset
  intro d hd
  rw [mem_filter, mem_range] at hd
  have hdm : d ≤ m := by omega
  have hne : d ≠ m := fun h => hnd (h ▸ hd.2)
  have hpow := small_dvd_pow_two (by omega) hd.2 (by omega) h3 h5 h11 h13 h17 h19 h23 h29 h31
    (h7.imp (fun h => by omega) id)
  rcases hpow with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hS 1 hdm hne (Or.inl rfl)
  · exact hS 2 hdm hne (Or.inr (Or.inl rfl))
  · exact hS 4 hdm hne (Or.inr (Or.inr (Or.inl rfl)))
  · exact hS 8 hdm hne (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · exact hS 16 hdm hne (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  · omega

lemma sum_divisors_two_pow (a : ℕ) :
    ∑ d ∈ (2 ^ a).divisors, d = 2 ^ (a + 1) - 1 := by
  rw [Nat.divisors_prime_pow Nat.prime_two, Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction a with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    omega

lemma sum_divisors_seven_pow (b : ℕ) :
    ∑ d ∈ (7 ^ b).divisors, d = (7 ^ (b + 1) - 1) / 6 := by
  rw [Nat.divisors_prime_pow (by norm_num : Nat.Prime 7), Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk]
  induction b with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : 1 ≤ 7 ^ (n + 1) := Nat.one_le_pow _ _ (by omega)
    have h6 : 6 ∣ 7 ^ (n + 1) - 1 := by
      have : (7 ^ (n + 1)) % 6 = 1 := by
        rw [Nat.pow_mod]
        norm_num
      omega
    have h7 : 7 ^ (n + 2) = 7 * 7 ^ (n + 1) := by ring
    omega

lemma sum_divisors_two_pow_mul_seven_pow (a b : ℕ) :
    ∑ d ∈ (2 ^ a * 7 ^ b).divisors, d =
      (2 ^ (a + 1) - 1) * ((7 ^ (b + 1) - 1) / 6) := by
  have hcop : Nat.Coprime (2 ^ a) (7 ^ b) := (by norm_num : Nat.Coprime 2 7).pow a b
  have hsig : ∀ n, ∑ d ∈ n.divisors, d = ArithmeticFunction.sigma 1 n := by
    intro n
    simp [ArithmeticFunction.sigma_apply]
  rw [hsig, ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime hcop,
    ← hsig, ← hsig, sum_divisors_two_pow, sum_divisors_seven_pow]

lemma gap_of_factor {p a b q e : ℕ}
    (hp : p = 2 ^ a * 7 ^ b * q ^ e)
    (hq : Nat.Prime q) (he : 1 ≤ e)
    (hm : (2 ^ (a + 1) - 1) * ((7 ^ (b + 1) - 1) / 6) + 1 < q) :
    ∃ m : ℕ, m ≤ p ∧ (∑ d ∈ (range (m + 1)).filter (· ∣ p), d) < m := by
  set A : ℕ := 2 ^ a * 7 ^ b
  set S : ℕ := (2 ^ (a + 1) - 1) * ((7 ^ (b + 1) - 1) / 6)
  refine ⟨S + 1, ?_, ?_⟩
  · have hA : 1 ≤ A := Nat.mul_pos (Nat.one_le_pow _ _ (by omega)) (Nat.one_le_pow _ _ (by omega))
    have hqe : q ≤ q ^ e := Nat.le_self_pow (by omega) q
    have hle : q ^ e ≤ A * q ^ e := Nat.le_mul_of_pos_left _ hA
    omega
  · have hsub : (range (S + 1 + 1)).filter (· ∣ p) ⊆ A.divisors := by
      intro d hd
      rw [mem_filter, mem_range] at hd
      have hp0 : 0 < p := by
        rw [hp]
        exact Nat.mul_pos (Nat.mul_pos (by positivity) (by positivity))
          (Nat.pow_pos hq.pos)
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hd.2 hp0
      have hdlt : d < q := by omega
      have hndvd : ¬ q ∣ d := Nat.not_dvd_of_pos_of_lt hd0 hdlt
      have hcop1 : Nat.Coprime q d := hq.coprime_iff_not_dvd.mpr hndvd
      have hcop : Nat.Coprime d (q ^ e) := (hcop1.pow_left e).symm
      have hdA : d ∣ A := hcop.dvd_of_dvd_mul_right (hp ▸ hd.2)
      exact Nat.mem_divisors.mpr ⟨hdA, by positivity⟩
    calc
      ∑ d ∈ (range (S + 1 + 1)).filter (· ∣ p), d
        ≤ ∑ d ∈ A.divisors, d := Finset.sum_le_sum_of_subset hsub
      _ = S := sum_divisors_two_pow_mul_seven_pow a b
      _ < S + 1 := Nat.lt_succ_self S

lemma mod56_of_dvd4_dvd7 {k : ℕ} (hk : k < 306)
    (h4 : 4 ∣ (325808 - polygonal k)) (h7 : 7 ∣ (325808 - polygonal k)) :
    k % 56 = 0 ∨ k % 56 = 35 := by
  have hle : polygonal k ≤ 325808 := by
    have := polygonal_le_of_lt hk
    omega
  have h2 := two_mul_polygonal k
  have heq : 2 * (325808 - polygonal k) + k * (7 * k - 5) = 651616 := by omega
  have h8 : (k * (7 * k - 5)) % 8 = 0 := by omega
  have h7k : (k * (7 * k - 5)) % 7 = 0 := by omega
  rcases k with _ | k'
  · left; rfl
  · have hsub : 7 * (k' + 1) - 5 = 7 * k' + 2 := by omega
    rw [hsub] at h8 h7k
    have hm7 : (k' + 1) % 7 = 0 := by
      have : ((k' + 1) % 7 * ((7 * k' + 2) % 7)) % 7 = 0 := by
        rw [← Nat.mul_mod]; exact h7k
      have h2m : (7 * k' + 2) % 7 = 2 := by omega
      rw [h2m] at this
      omega
    have hm8 : (k' + 1) % 8 = 0 ∨ (k' + 1) % 8 = 3 := by
      have : ((k' + 1) % 8 * ((7 * k' + 2) % 8)) % 8 = 0 := by
        rw [← Nat.mul_mod]; exact h8
      set r := (k' + 1) % 8
      have hr : r < 8 := Nat.mod_lt _ (by omega)
      have h2m : (7 * k' + 2) % 8 = (7 * r + 3) % 8 := by omega
      rw [h2m] at this
      interval_cases r <;> omega
    omega

lemma mod64_of_dvd32 {k : ℕ} (hk : k < 306)
    (h32 : 32 ∣ (325808 - polygonal k)) :
    k % 64 = 32 ∨ k % 64 = 51 := by
  have hle : polygonal k ≤ 325808 := by
    have := polygonal_le_of_lt hk
    omega
  have h2 := two_mul_polygonal k
  have heq : 2 * (325808 - polygonal k) + k * (7 * k - 5) = 651616 := by omega
  have h64 : (k * (7 * k - 5)) % 64 = 32 := by omega
  rcases k with _ | k'
  · simp at h64
  · have hsub : 7 * (k' + 1) - 5 = 7 * k' + 2 := by omega
    rw [hsub] at h64
    set r := (k' + 1) % 64
    have hr : r < 64 := Nat.mod_lt _ (by omega)
    have hmod : (r * (7 * r + 59)) % 64 = 32 := by
      have h1 : (7 * k' + 2) % 64 = (7 * r + 59) % 64 := by omega
      have h2' : ((k' + 1) % 64 * ((7 * k' + 2) % 64)) % 64 = 32 := by
        rw [← Nat.mul_mod]; exact h64
      rw [h1] at h2'
      simpa [Nat.mul_mod, r] using h2'
    have h32dvd : 32 ∣ r * (7 * r + 59) := by omega
    by_cases hpar : r % 2 = 0
    · have hcop : Nat.Coprime 32 (7 * r + 59) := by
        have h2cop : Nat.Coprime 2 (7 * r + 59) :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2cop.pow_left 5
      have hdvd : 32 ∣ r := hcop.dvd_of_dvd_mul_right h32dvd
      have : r = 0 ∨ r = 32 := by omega
      rcases this with h0 | h32r
      · rw [h0] at hmod; omega
      · left; exact h32r
    · have hcop : Nat.Coprime 32 r := by
        have h2cop : Nat.Coprime 2 r :=
          Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
        simpa [show (32 : ℕ) = 2 ^ 5 by norm_num] using h2cop.pow_left 5
      have hdvd : 32 ∣ (7 * r + 59) := hcop.dvd_of_dvd_mul_left h32dvd
      have : r = 19 ∨ r = 51 := by omega
      rcases this with h19 | h51
      · rw [h19] at hmod; omega
      · right; exact h51

end OMA.R_oeis_a373611_R1.H2Proof

open OMA.S_oeis_a373611 OMA.R_oeis_a373611_R1.H2Proof

theorem OMA.solution : OMA.R_oeis_a373611_R1.H2 := by
  intro k hk
  have hp32 : 32 ≤ 325808 - polygonal k := by
    have := polygonal_le_of_lt hk
    omega
  have h3 : ¬ 3 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h5 : ¬ 5 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h11 : ¬ 11 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h13 : ¬ 13 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h17 : ¬ 17 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h19 : ¬ 19 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h23 : ¬ 23 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h29 : ¬ 29 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h31 : ¬ 31 ∣ (325808 - polygonal k) := not_dvd_of_qnr hk (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  by_cases h2 : 2 ∣ (325808 - polygonal k)
  · by_cases h4 : 4 ∣ (325808 - polygonal k)
    · by_cases h7 : 7 ∣ (325808 - polygonal k)
      · have hk56 := mod56_of_dvd4_dvd7 hk h4 h7
        have hcases : k = 0 ∨ k = 35 ∨ k = 56 ∨ k = 91 ∨ k = 112 ∨ k = 147 ∨
            k = 168 ∨ k = 203 ∨ k = 224 ∨ k = 259 ∨ k = 280 := by omega
        rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact gap_of_factor (a := 4) (b := 1) (q := 2909) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 3) (b := 1) (q := 5743) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 2) (b := 2) (q := 1607) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 2) (b := 1) (q := 103) (e := 2) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 3) (b := 1) (q := 5039) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 4) (b := 1) (q := 2237) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 2) (b := 1) (q := 8123) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 2) (b := 2) (q := 929) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 5) (b := 1) (q := 673) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 3) (b := 1) (q := 1637) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
        · exact gap_of_factor (a := 2) (b := 1) (q := 1861) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
      · by_cases h8 : 8 ∣ (325808 - polygonal k)
        · by_cases h16 : 16 ∣ (325808 - polygonal k)
          · by_cases h32 : 32 ∣ (325808 - polygonal k)
            · have hk64 := mod64_of_dvd32 hk h32
              have hcases : k = 32 ∨ k = 51 ∨ k = 96 ∨ k = 115 ∨ k = 160 ∨
                  k = 179 ∨ k = 224 ∨ k = 243 ∨ k = 288 := by omega
              rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact gap_of_factor (a := 8) (b := 0) (q := 1259) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 5) (b := 0) (q := 9901) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 5) (b := 0) (q := 9181) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 8) (b := 0) (q := 1093) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 6) (b := 0) (q := 3697) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 5) (b := 0) (q := 6691) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 5) (b := 1) (q := 673) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 6) (b := 0) (q := 1871) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
              · exact gap_of_factor (a := 7) (b := 0) (q := 283) (e := 1) (by norm_num [polygonal]) (by norm_num) (by omega) (by norm_num)
            · exact gap_pow_two hp32 h3 h5 h11 h13 h17 h19 h23 h29 h31 32 {1, 2, 4, 8, 16}
                (by omega) h32 (Or.inr h7) (by intro d hdm hne h; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by norm_num)
          · exact gap_pow_two hp32 h3 h5 h11 h13 h17 h19 h23 h29 h31 16 {1, 2, 4, 8}
              (by omega) h16 (Or.inr h7) (by intro d hdm hne h; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by norm_num)
        · exact gap_pow_two hp32 h3 h5 h11 h13 h17 h19 h23 h29 h31 8 {1, 2, 4}
            (by omega) h8 (Or.inr h7) (by intro d hdm hne h; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by norm_num)
    · exact gap_pow_two hp32 h3 h5 h11 h13 h17 h19 h23 h29 h31 4 {1, 2}
        (by omega) h4 (Or.inl (by omega)) (by intro d hdm hne h; simp only [Finset.mem_insert, Finset.mem_singleton]; omega) (by norm_num)
  · exact gap_pow_two hp32 h3 h5 h11 h13 h17 h19 h23 h29 h31 2 {1}
      (by omega) h2 (Or.inl (by omega)) (by intro d hdm hne h; simp only [Finset.mem_singleton]; omega) (by norm_num)
