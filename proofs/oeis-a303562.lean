import OMAStatements.S_oeis_a303562
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Tactic

namespace OMA.P_oeis_a303562

open OMA.S_oeis_a303562

private lemma zmod2_ps_two : (2 : PowerSeries (ZMod 2)) = 0 := by
  have h : (2 : ZMod 2) = 0 := by decide
  rw [← map_ofNat (PowerSeries.C (R := ZMod 2)), h, map_zero]

private lemma zmod2_ps_add_self (f : PowerSeries (ZMod 2)) : f + f = 0 := by
  rw [← two_mul, zmod2_ps_two, zero_mul]

private lemma zmod2_ps_add_sq (f g : PowerSeries (ZMod 2)) : (f + g) ^ 2 = f ^ 2 + g ^ 2 := by
  calc (f + g) ^ 2 = f ^ 2 + 2 * (f * g) + g ^ 2 := by ring
    _ = f ^ 2 + 0 * (f * g) + g ^ 2 := by rw [zmod2_ps_two]
    _ = f ^ 2 + g ^ 2 := by ring

private lemma coeff_sq_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 2) = if Even n then PowerSeries.coeff (n / 2) f else 0 := by
  have h : PowerSeries.expand 2 (by decide) f = f ^ 2 := by
    simpa only [ZMod.frobenius_zmod, MvPowerSeries.map_id, RingHom.id_apply,
      PowerSeries.expand] using
      (MvPowerSeries.map_frobenius_expand (σ := Unit) (R := ZMod 2) 2 (by decide) (f := f))
  rw [← h, PowerSeries.coeff_expand]
  simp only [even_iff_two_dvd]

private lemma coeff_pow4_zmod2 (f : PowerSeries (ZMod 2)) (n : ℕ) :
    PowerSeries.coeff n (f ^ 4) = if 4 ∣ n then PowerSeries.coeff (n / 4) f else 0 := by
  have h4 : f ^ 4 = (f ^ 2) ^ 2 := by ring
  rw [h4, coeff_sq_zmod2]
  by_cases h2 : Even n
  · rw [if_pos h2, coeff_sq_zmod2]
    by_cases h4d : 4 ∣ n
    · rw [if_pos h4d]
      have hev2 : Even (n / 2) := by rcases h4d with ⟨q, rfl⟩; exact ⟨q, by omega⟩
      rw [if_pos hev2, show n / 2 / 2 = n / 4 by omega]
    · rw [if_neg h4d]
      have hnev2 : ¬ Even (n / 2) := by
        rintro ⟨q, hq⟩; exact h4d ⟨q, by rcases h2 with ⟨m, rfl⟩; omega⟩
      rw [if_neg hnev2]
  · rw [if_neg h2]
    have h4nd : ¬ 4 ∣ n := by rintro ⟨q, rfl⟩; exact h2 ⟨2 * q, by omega⟩
    rw [if_neg h4nd]

private lemma three_dvd_four_pow_sub_one (k : ℕ) : 3 ∣ 4 ^ k - 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases ih with ⟨q, hq⟩
    have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
    refine ⟨4 * q + 1, ?_⟩
    rw [pow_succ']
    omega

private lemma div3_four_pow_succ (k : ℕ) :
    (4 ^ (k + 1) - 1) / 3 = 4 * ((4 ^ k - 1) / 3) + 1 := by
  rcases three_dvd_four_pow_sub_one k with ⟨q, hq⟩
  have h1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by decide)
  have h2 : 4 ^ (k + 1) - 1 = 3 * (4 * q + 1) := by rw [pow_succ']; omega
  rw [h2, hq, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide)]

private noncomputable def C0 : PowerSeries (ZMod 2) :=
  letI := Classical.decPred (fun n : ℕ => ∃ k : ℕ, n = (4 ^ k - 1) / 3)
  PowerSeries.mk fun n => if ∃ k : ℕ, n = (4 ^ k - 1) / 3 then 1 else 0

private lemma coeff_C0 (n : ℕ) :
    letI := Classical.decPred (fun n : ℕ => ∃ k : ℕ, n = (4 ^ k - 1) / 3)
    PowerSeries.coeff n C0 = if ∃ k : ℕ, n = (4 ^ k - 1) / 3 then 1 else 0 := by
  classical
  simp [C0]

private lemma C0_const : PowerSeries.constantCoeff C0 = 1 := by
  classical
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_C0, if_pos ⟨0, by norm_num⟩]

private lemma C0_coeff1 : PowerSeries.coeff 1 C0 = 1 := by
  classical
  rw [coeff_C0, if_pos ⟨1, by norm_num⟩]

private lemma C0_quartic : C0 = 1 + (PowerSeries.X : PowerSeries (ZMod 2)) * C0 ^ 4 := by
  classical
  ext n
  rw [coeff_C0, map_add, PowerSeries.coeff_one]
  rw [← pow_one (PowerSeries.X : PowerSeries (ZMod 2)), PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero =>
    rw [if_pos ⟨0, by norm_num⟩, if_pos rfl, if_neg (by omega), add_zero]
  | succ m =>
    rw [if_neg (by omega : m + 1 ≠ 0), zero_add, if_pos (by omega : 1 ≤ m + 1),
      Nat.add_sub_cancel, coeff_pow4_zmod2]
    by_cases h4 : 4 ∣ m
    · rw [if_pos h4, coeff_C0]
      have hiff : (∃ k : ℕ, m + 1 = (4 ^ k - 1) / 3) ↔ (∃ k : ℕ, m / 4 = (4 ^ k - 1) / 3) := by
        rcases h4 with ⟨j, rfl⟩
        rw [Nat.mul_div_cancel_left j (by decide)]
        constructor
        · rintro ⟨k, hk⟩
          cases k with
          | zero => simp at hk
          | succ k' =>
            rw [div3_four_pow_succ] at hk
            exact ⟨k', by omega⟩
        · rintro ⟨k, hk⟩
          exact ⟨k + 1, by rw [div3_four_pow_succ, ← hk]⟩
      by_cases h : ∃ k : ℕ, m + 1 = (4 ^ k - 1) / 3
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]
    · rw [if_neg h4]
      have hnot : ¬ ∃ k : ℕ, m + 1 = (4 ^ k - 1) / 3 := by
        rintro ⟨k, hk⟩
        cases k with
        | zero => simp at hk
        | succ k' =>
          rw [div3_four_pow_succ] at hk
          exact h4 ⟨(4 ^ k' - 1) / 3, by omega⟩
      rw [if_neg hnot]

private noncomputable def B0 : PowerSeries (ZMod 2) := Ring.inverse C0

private lemma C0_mul_B0 : C0 * B0 = 1 := by
  have hu : IsUnit C0 := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [C0_const]; exact isUnit_one)
  exact Ring.mul_inverse_cancel C0 hu

private lemma B0_const : PowerSeries.constantCoeff B0 = 1 := by
  have h := congrArg PowerSeries.constantCoeff C0_mul_B0
  rw [map_mul, C0_const, one_mul, map_one] at h
  exact h

private lemma B0_coeff1 : PowerSeries.coeff 1 B0 = 1 := by
  have h := congrArg (PowerSeries.coeff 1) C0_mul_B0
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i C0 * PowerSeries.coeff j B0),
      Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
      PowerSeries.coeff_one, if_neg (by omega),
      PowerSeries.coeff_zero_eq_constantCoeff,
      C0_const, B0_const, C0_coeff1, one_mul, mul_one] at h
  have h1 : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
  exact h1 _ h

private noncomputable def u0 : PowerSeries (ZMod 2) := 1 + B0

private lemma u0_const : PowerSeries.constantCoeff u0 = 0 := by
  rw [u0, map_add, map_one, B0_const]; decide

private lemma B0_eq_one_add_u0 : B0 = 1 + u0 := by
  rw [u0, ← add_assoc, zmod2_ps_add_self, zero_add]

private lemma u0_quartic : u0 * (1 + u0) ^ 3 = (PowerSeries.X : PowerSeries (ZMod 2)) := by
  have h1 : C0 * B0 ^ 4 = B0 ^ 4 + (PowerSeries.X : PowerSeries (ZMod 2)) * (C0 * B0) ^ 4 := by
    conv_lhs => rw [C0_quartic]
    ring
  rw [C0_mul_B0, one_pow, mul_one] at h1
  have h2 : B0 ^ 3 = B0 ^ 4 + PowerSeries.X := by
    calc B0 ^ 3 = (C0 * B0) * B0 ^ 3 := by rw [C0_mul_B0, one_mul]
      _ = C0 * B0 ^ 4 := by ring
      _ = B0 ^ 4 + PowerSeries.X := h1
  have h3 : B0 ^ 3 + B0 ^ 4 = PowerSeries.X := by
    calc B0 ^ 3 + B0 ^ 4 = (B0 ^ 4 + PowerSeries.X) + B0 ^ 4 := by rw [h2]
      _ = (B0 ^ 4 + B0 ^ 4) + PowerSeries.X := by ring
      _ = 0 + PowerSeries.X := by rw [zmod2_ps_add_self]
      _ = PowerSeries.X := zero_add _
  rw [← B0_eq_one_add_u0, u0]
  calc (1 + B0) * B0 ^ 3 = B0 ^ 3 + B0 ^ 4 := by ring
    _ = PowerSeries.X := h3

private lemma coeff_pow_eq_zero_of_lt {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) {d n : ℕ} (h : n < d) :
    PowerSeries.coeff n (g ^ d) = 0 := by
  have hgX : g = PowerSeries.X * PowerSeries.mk (fun p => PowerSeries.coeff (p + 1) g) := by
    ext k
    rw [← pow_one PowerSeries.X, PowerSeries.coeff_X_pow_mul']
    cases k with
    | zero => rw [if_neg (by omega), PowerSeries.coeff_zero_eq_constantCoeff, hg0]
    | succ p => rw [if_pos (by omega), Nat.add_sub_cancel, PowerSeries.coeff_mk]
  rw [hgX, mul_pow, PowerSeries.coeff_X_pow_mul', if_neg (by omega)]

private lemma coeff_subst_eq_sum {R : Type*} [CommRing R] {g : PowerSeries R}
    (hg0 : PowerSeries.constantCoeff g = 0) (F : PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.subst g F) =
      ∑ d ∈ Finset.range (n + 1), PowerSeries.coeff d F * PowerSeries.coeff n (g ^ d) := by
  have hg : PowerSeries.HasSubst g := PowerSeries.HasSubst.of_constantCoeff_zero hg0
  rw [PowerSeries.coeff_subst' hg]
  simp only [smul_eq_mul]
  apply finsum_eq_sum_of_support_subset
  intro d hd
  simp only [Function.mem_support, ne_eq] at hd
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hge
  exact hd (by rw [coeff_pow_eq_zero_of_lt hg0 (by omega), mul_zero])

private noncomputable def inv1X : PowerSeries (ZMod 2) :=
  PowerSeries.mk fun _ => 1

private lemma one_add_X_mul_inv1X :
    ((1 : PowerSeries (ZMod 2)) + PowerSeries.X) * inv1X = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_one]
  rw [← pow_one (PowerSeries.X : PowerSeries (ZMod 2)), PowerSeries.coeff_X_pow_mul']
  cases n with
  | zero => simp [inv1X]
  | succ m =>
    rw [if_pos (by omega), Nat.add_sub_cancel, if_neg (by omega)]
    simp only [inv1X, PowerSeries.coeff_mk]
    decide

private lemma coeff_one_add_X_pow (m k : ℕ) :
    PowerSeries.coeff k (((1 : PowerSeries (ZMod 2)) + PowerSeries.X) ^ m) =
      (Nat.choose m k : ZMod 2) := by
  induction m generalizing k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    cases k with
    | zero => simp
    | succ k' => simp
  | succ m ih =>
    rw [pow_succ, mul_add, mul_one, map_add, ih]
    have hXmul : ((1 : PowerSeries (ZMod 2)) + PowerSeries.X) ^ m * PowerSeries.X =
        PowerSeries.X ^ 1 * ((1 : PowerSeries (ZMod 2)) + PowerSeries.X) ^ m := by ring
    rw [hXmul, PowerSeries.coeff_X_pow_mul']
    cases k with
    | zero => simp
    | succ k' =>
      rw [if_pos (by omega), Nat.add_sub_cancel, ih, Nat.choose_succ_succ, Nat.cast_add, add_comm]

private lemma coeff_inv1X_pow (m k : ℕ) (hm : 1 ≤ m) :
    PowerSeries.coeff k (inv1X ^ m) = (Nat.choose (m + k - 1) k : ZMod 2) := by
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      simp only [zero_add, pow_one, inv1X, PowerSeries.coeff_mk, Nat.add_sub_cancel_left,
        Nat.choose_self, Nat.cast_one]
    | succ m' =>
      have hmul : inv1X ^ (m' + 2) = inv1X ^ (m' + 1) * inv1X := by rw [pow_succ]
      rw [hmul, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => PowerSeries.coeff i (inv1X ^ (m' + 1)) * PowerSeries.coeff j inv1X)]
      have h1 : ∀ j, PowerSeries.coeff j inv1X = 1 := fun j => by simp [inv1X]
      simp only [h1, mul_one]
      have hsum : ∀ j ∈ Finset.range (k + 1),
          PowerSeries.coeff j (inv1X ^ (m' + 1)) = (Nat.choose (m' + j) j : ZMod 2) := by
        intro j _
        rw [ih j (by omega), show m' + 1 + j - 1 = m' + j by omega]
      rw [Finset.sum_congr rfl hsum]
      have hhockey : ∑ j ∈ Finset.range (k + 1), Nat.choose (m' + j) j =
          Nat.choose (m' + 1 + k) k := by
        clear ih hmul hsum h1
        induction k with
        | zero => simp
        | succ k' ihk =>
          rw [Finset.sum_range_succ, ihk]
          have h1 := Nat.choose_succ_succ (m' + 1 + k') k'
          simp only [Nat.succ_eq_add_one] at h1
          have h2 : m' + 1 + k' + 1 = m' + 1 + (k' + 1) := by omega
          have h3 : m' + (k' + 1) = m' + 1 + k' := by omega
          rw [h2] at h1
          rw [h3]
          omega
      rw [← Nat.cast_sum, hhockey, show m' + 1 + 1 + k - 1 = m' + 1 + k by omega]

private lemma choose_even_of_bit {M K v : ℕ}
    (hK : (K / 2 ^ v) % 2 = 1) (hM : (M / 2 ^ v) % 2 = 0) :
    (Nat.choose M K : ZMod 2) = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction v generalizing M K with
  | zero =>
    simp only [pow_zero, Nat.div_one] at hK hM
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := M) (k := K)
    rw [← ZMod.natCast_eq_natCast_iff] at hluc
    rw [hluc, hM, hK, Nat.choose_zero_succ, zero_mul, Nat.cast_zero]
  | succ v ih =>
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2) (n := M) (k := K)
    rw [← ZMod.natCast_eq_natCast_iff] at hluc
    rw [hluc]
    have hK' : ((K / 2) / 2 ^ v) % 2 = 1 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hK
    have hM' : ((M / 2) / 2 ^ v) % 2 = 0 := by
      rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact hM
    have hrec := ih hK' hM'
    rw [Nat.cast_mul, hrec, mul_zero]

private lemma choose_four_mul_even (r : ℕ) (hr : 1 ≤ r) :
    (Nat.choose (4 * r) r : ZMod 2) = 0 := by
  have hex : ∃ v u : ℕ, r = 2 ^ v * u ∧ u % 2 = 1 := by
    have haux : ∀ m : ℕ, 1 ≤ m → ∃ v u : ℕ, m = 2 ^ v * u ∧ u % 2 = 1 := by
      intro m
      induction m using Nat.strongRecOn with
      | ind m ihm =>
        intro hm
        by_cases h2 : m % 2 = 0
        · obtain ⟨v, u, heq, hu⟩ := ihm (m / 2) (by omega) (by omega)
          refine ⟨v + 1, u, ?_, hu⟩
          rw [pow_succ', mul_assoc, ← heq]; omega
        · exact ⟨0, m, by simp, by omega⟩
    exact haux r hr
  obtain ⟨v, u, hreq, huodd⟩ := hex
  refine choose_even_of_bit (v := v) ?_ ?_
  · rw [hreq, Nat.mul_div_cancel_left u (pow_pos (by decide) v)]
    exact huodd
  · rw [hreq, show 4 * (2 ^ v * u) = 2 ^ v * (4 * u) by ring,
        Nat.mul_div_cancel_left (4 * u) (pow_pos (by decide) v)]
    omega

private lemma lagrange_quartic_zmod2 (F : PowerSeries (ZMod 2)) (k : ℕ) :
    PowerSeries.coeff k
      (PowerSeries.subst (PowerSeries.X * (1 + PowerSeries.X) ^ 3) F * inv1X ^ (3 * k + 1)) =
      PowerSeries.coeff k F := by
  set S : PowerSeries (ZMod 2) := PowerSeries.X * (1 + PowerSeries.X) ^ 3
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    dsimp only [S]
    rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (PowerSeries.subst S F) * PowerSeries.coeff j (inv1X ^ (3 * k + 1)))]
  have hsubst_split : ∀ i ∈ Finset.range (k + 1),
      PowerSeries.coeff i (PowerSeries.subst S F) =
        ∑ d ∈ Finset.range (k + 1), PowerSeries.coeff d F * PowerSeries.coeff i (S ^ d) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [coeff_subst_eq_sum hS0]
    refine Finset.sum_subset (Finset.range_mono (by omega)) fun d _ hd => ?_
    rw [Finset.mem_range] at hd
    rw [coeff_pow_eq_zero_of_lt hS0 (by omega), mul_zero]
  have hswap :
      ∑ i ∈ Finset.range (k + 1),
        PowerSeries.coeff i (PowerSeries.subst S F) * PowerSeries.coeff (k - i) (inv1X ^ (3 * k + 1)) =
      ∑ d ∈ Finset.range (k + 1),
        PowerSeries.coeff d F * PowerSeries.coeff k (S ^ d * inv1X ^ (3 * k + 1)) := by
    calc ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff i (PowerSeries.subst S F) * PowerSeries.coeff (k - i) (inv1X ^ (3 * k + 1))
        = ∑ i ∈ Finset.range (k + 1),
          (∑ d ∈ Finset.range (k + 1), PowerSeries.coeff d F * PowerSeries.coeff i (S ^ d)) *
            PowerSeries.coeff (k - i) (inv1X ^ (3 * k + 1)) := by
          refine Finset.sum_congr rfl fun i hi => ?_; rw [hsubst_split i hi]
      _ = ∑ i ∈ Finset.range (k + 1), ∑ d ∈ Finset.range (k + 1),
          PowerSeries.coeff d F * (PowerSeries.coeff i (S ^ d) *
            PowerSeries.coeff (k - i) (inv1X ^ (3 * k + 1))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
      _ = ∑ d ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (k + 1),
          PowerSeries.coeff d F * (PowerSeries.coeff i (S ^ d) *
            PowerSeries.coeff (k - i) (inv1X ^ (3 * k + 1))) := Finset.sum_comm
      _ = ∑ d ∈ Finset.range (k + 1),
          PowerSeries.coeff d F * PowerSeries.coeff k (S ^ d * inv1X ^ (3 * k + 1)) := by
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [← Finset.mul_sum, PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun i j => PowerSeries.coeff i (S ^ d) * PowerSeries.coeff j (inv1X ^ (3 * k + 1)))]
  rw [hswap]
  rw [Finset.sum_eq_single k]
  · have hcancel : S ^ k * inv1X ^ (3 * k + 1) = PowerSeries.X ^ k * inv1X := by
      dsimp only [S]
      have h3 : 3 * k + 1 = 3 * k + 1 := rfl
      calc (PowerSeries.X * (1 + PowerSeries.X) ^ 3) ^ k * inv1X ^ (3 * k + 1)
          = PowerSeries.X ^ k * (((1 + PowerSeries.X) * inv1X) ^ (3 * k) * inv1X) := by
            rw [mul_pow, ← pow_mul, pow_succ, mul_pow]; ring
        _ = PowerSeries.X ^ k * (1 ^ (3 * k) * inv1X) := by rw [one_add_X_mul_inv1X]
        _ = PowerSeries.X ^ k * inv1X := by rw [one_pow, one_mul]
    rw [hcancel, PowerSeries.coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self]
    simp [inv1X]
  · intro d hd hne
    rw [Finset.mem_range] at hd
    have hlt : d < k := by omega
    have hcancel : S ^ d * inv1X ^ (3 * k + 1) = PowerSeries.X ^ d * inv1X ^ (3 * (k - d) + 1) := by
      dsimp only [S]
      have hexp : 3 * k + 1 = 3 * d + (3 * (k - d) + 1) := by omega
      calc (PowerSeries.X * (1 + PowerSeries.X) ^ 3) ^ d * inv1X ^ (3 * k + 1)
          = (PowerSeries.X ^ d * (1 + PowerSeries.X) ^ (3 * d)) *
              (inv1X ^ (3 * d) * inv1X ^ (3 * (k - d) + 1)) := by
            rw [mul_pow, ← pow_mul, hexp, pow_add]
        _ = PowerSeries.X ^ d * (((1 + PowerSeries.X) * inv1X) ^ (3 * d) * inv1X ^ (3 * (k - d) + 1)) := by
            rw [mul_pow]; ring
        _ = PowerSeries.X ^ d * inv1X ^ (3 * (k - d) + 1) := by
            rw [one_add_X_mul_inv1X, one_pow, one_mul]
    rw [hcancel, PowerSeries.coeff_X_pow_mul', if_pos (by omega)]
    rw [coeff_inv1X_pow (3 * (k - d) + 1) (k - d) (by omega)]
    rw [show 3 * (k - d) + 1 + (k - d) - 1 = 4 * (k - d) by omega]
    rw [choose_four_mul_even (k - d) (by omega), mul_zero]
  · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self k)) h

private lemma subst_S_u0 :
    PowerSeries.subst (PowerSeries.X * (1 + PowerSeries.X) ^ 3) u0 =
      (PowerSeries.X : PowerSeries (ZMod 2)) := by
  set S : PowerSeries (ZMod 2) := PowerSeries.X * (1 + PowerSeries.X) ^ 3
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    dsimp only [S]; rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hS : PowerSeries.HasSubst S := PowerSeries.HasSubst.of_constantCoeff_zero hS0
  set g : PowerSeries (ZMod 2) := PowerSeries.subst S u0
  have hg0 : PowerSeries.constantCoeff g = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_subst_eq_sum hS0]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, u0_const]
  have hgeq : g * (1 + g) ^ 3 = S := by
    have h1 := congrArg (PowerSeries.subst S) u0_quartic
    have hone : PowerSeries.subst S (1 : PowerSeries (ZMod 2)) = 1 := by
      ext m
      rw [coeff_subst_eq_sum hS0, Finset.sum_eq_single 0]
      · simp [PowerSeries.coeff_one]
      · intro d _ hd; rw [PowerSeries.coeff_one, if_neg hd, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ m)) h
    rw [PowerSeries.subst_mul hS, PowerSeries.subst_pow hS, PowerSeries.subst_add hS,
        hone, PowerSeries.subst_X hS] at h1
    exact h1
  have hdiff : g + PowerSeries.X =
      (g + PowerSeries.X) * ((g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) +
        (g + PowerSeries.X) ^ 3) := by
    have h0 : g * (1 + g) ^ 3 + S = 0 := by rw [hgeq, zmod2_ps_add_self]
    have hSdef : S = PowerSeries.X * (1 + PowerSeries.X) ^ 3 := rfl
    have hexp : g * (1 + g) ^ 3 + PowerSeries.X * (1 + PowerSeries.X) ^ 3 =
        (g + PowerSeries.X) + (g + PowerSeries.X) *
          ((g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) +
            (g + PowerSeries.X) ^ 3) := by
      have h2 := zmod2_ps_two
      calc g * (1 + g) ^ 3 + PowerSeries.X * (1 + PowerSeries.X) ^ 3
          = (g + PowerSeries.X) + (g + PowerSeries.X) *
              ((g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) +
                (g + PowerSeries.X) ^ 3) +
              2 * (g ^ 2 + PowerSeries.X ^ 2 + g ^ 3 + PowerSeries.X ^ 3 -
                g * PowerSeries.X - g ^ 2 * PowerSeries.X - g * PowerSeries.X ^ 2 -
                2 * g ^ 3 * PowerSeries.X - 3 * g ^ 2 * PowerSeries.X ^ 2 - 2 * g * PowerSeries.X ^ 3) := by
            ring
        _ = (g + PowerSeries.X) + (g + PowerSeries.X) *
              ((g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) +
                (g + PowerSeries.X) ^ 3) := by
            rw [h2, zero_mul, add_zero]
    rw [hSdef, hexp] at h0
    have hadd := congrArg (· + (g + PowerSeries.X) *
      ((g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) +
        (g + PowerSeries.X) ^ 3)) h0
    rw [add_assoc, zmod2_ps_add_self, add_zero, zero_add] at hadd
    exact hadd
  set Q : PowerSeries (ZMod 2) :=
    (g + PowerSeries.X) + (g ^ 2 + g * PowerSeries.X + PowerSeries.X ^ 2) + (g + PowerSeries.X) ^ 3
  have hQ0 : PowerSeries.constantCoeff Q = 0 := by
    dsimp only [Q]
    simp only [map_add, map_mul, map_pow, hg0, PowerSeries.constantCoeff_X]
    decide
  have hzero : ∀ n, PowerSeries.coeff n (g + PowerSeries.X) = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hc := congrArg (PowerSeries.coeff n) hdiff
      change PowerSeries.coeff n (g + PowerSeries.X) = PowerSeries.coeff n ((g + PowerSeries.X) * Q) at hc
      rw [hc, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [Finset.mem_antidiagonal] at hp
      by_cases hp2 : p.2 = 0
      · rw [hp2, PowerSeries.coeff_zero_eq_constantCoeff, hQ0, mul_zero]
      · rw [ih p.1 (by omega), zero_mul]
  ext n
  have h0 := hzero n
  rw [map_add] at h0
  have heq : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
  exact heq _ _ h0

private lemma coeff_B0_pow (m k : ℕ) (hm : 3 * k + 1 ≤ m) :
    PowerSeries.coeff k (B0 ^ m) = (Nat.choose (m - 3 * k - 1) k : ZMod 2) := by
  set S : PowerSeries (ZMod 2) := PowerSeries.X * (1 + PowerSeries.X) ^ 3
  have hS0 : PowerSeries.constantCoeff S = 0 := by
    dsimp only [S]; rw [map_mul, PowerSeries.constantCoeff_X, zero_mul]
  have hS : PowerSeries.HasSubst S := PowerSeries.HasSubst.of_constantCoeff_zero hS0
  rw [← lagrange_quartic_zmod2 (B0 ^ m) k]
  have hsub : PowerSeries.subst S (B0 ^ m) = (1 + PowerSeries.X) ^ m := by
    have hone : PowerSeries.subst S (1 : PowerSeries (ZMod 2)) = 1 := by
      ext j
      rw [coeff_subst_eq_sum hS0, Finset.sum_eq_single 0]
      · simp [PowerSeries.coeff_one]
      · intro d _ hd; rw [PowerSeries.coeff_one, if_neg hd, zero_mul]
      · intro h; exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ j)) h
    rw [PowerSeries.subst_pow hS, B0_eq_one_add_u0, PowerSeries.subst_add hS,
        hone, subst_S_u0]
  rw [hsub]
  have hcancel : (1 + PowerSeries.X) ^ m * inv1X ^ (3 * k + 1) =
      (1 + PowerSeries.X) ^ (m - 3 * k - 1) := by
    have hexp : m = (m - 3 * k - 1) + (3 * k + 1) := by omega
    calc (1 + PowerSeries.X) ^ m * inv1X ^ (3 * k + 1)
        = (1 + PowerSeries.X) ^ (m - 3 * k - 1) *
            ((1 + PowerSeries.X) ^ (3 * k + 1) * inv1X ^ (3 * k + 1)) := by
          conv_lhs => rw [hexp, pow_add]; rw [mul_assoc]
      _ = (1 + PowerSeries.X) ^ (m - 3 * k - 1) * ((1 + PowerSeries.X) * inv1X) ^ (3 * k + 1) := by
          rw [mul_pow]
      _ = (1 + PowerSeries.X) ^ (m - 3 * k - 1) := by
          rw [one_add_X_mul_inv1X, one_pow, mul_one]
  rw [hcancel, coeff_one_add_X_pow]

private lemma choose_sq_even (k : ℕ) (hk : 2 ≤ k) :
    (Nat.choose (k ^ 2) k : ZMod 2) = 0 := by
  have hex : ∀ m : ℕ, 1 ≤ m → ∃ v u : ℕ, m = 2 ^ v * u ∧ u % 2 = 1 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ihm =>
      intro hm
      by_cases h2 : m % 2 = 0
      · obtain ⟨v, u, heq, hu⟩ := ihm (m / 2) (by omega) (by omega)
        refine ⟨v + 1, u, ?_, hu⟩
        rw [pow_succ', mul_assoc, ← heq]; omega
      · exact ⟨0, m, by simp, by omega⟩
  by_cases hev : k % 2 = 0
  · obtain ⟨v, u, hkeq, huodd⟩ := hex k (by omega)
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp at hkeq; omega
      · exact hpos
    refine choose_even_of_bit (v := v) ?_ ?_
    · rw [hkeq, Nat.mul_div_cancel_left u (pow_pos (by decide) v)]
      exact huodd
    · have hsq : k ^ 2 = 2 ^ v * (2 ^ v * u ^ 2) := by rw [hkeq]; ring
      rw [hsq, Nat.mul_div_cancel_left _ (pow_pos (by decide) v)]
      have h2v : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
      rcases h2v with ⟨q, hq⟩
      rw [hq, mul_assoc]; omega
  · -- k is odd and k ≥ 3, write k - 1 = 2^v * u with v ≥ 1, u odd
    obtain ⟨v, u, hkm1, huodd⟩ := hex (k - 1) (by omega)
    have hv1 : 1 ≤ v := by
      rcases Nat.eq_zero_or_pos v with rfl | hpos
      · simp at hkm1; omega
      · exact hpos
    have h2v_ge2 : 2 ≤ 2 ^ v := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ v := Nat.pow_le_pow_right (by decide) hv1
    have hkeq : k = 2 ^ v * u + 1 := by omega
    refine choose_even_of_bit (v := v) ?_ ?_
    · rw [hkeq, Nat.mul_add_div (pow_pos (by decide) v), Nat.div_eq_of_lt (by omega), add_zero]
      exact huodd
    · have h2v_even : 2 ∣ 2 ^ v := dvd_pow_self 2 (by omega)
      rcases h2v_even with ⟨q, hq⟩
      have hsq : k ^ 2 = 2 ^ v * (2 * (q * u ^ 2 + u)) + 1 := by
        rw [hkeq, hq]; ring
      rw [hsq, Nat.mul_add_div (pow_pos (by decide) v), Nat.div_eq_of_lt (by omega), add_zero]
      omega

private lemma coeff_pow_diff_of_agree {f g : PowerSeries (ZMod 2)}
    (hf0 : PowerSeries.constantCoeff f = 1) (hg0 : PowerSeries.constantCoeff g = 1)
    {n : ℕ} (hagree : ∀ j < n, PowerSeries.coeff j f = PowerSeries.coeff j g) (m : ℕ) :
    PowerSeries.coeff n (f ^ m) + PowerSeries.coeff n (g ^ m) =
      (m : ZMod 2) * (PowerSeries.coeff n f + PowerSeries.coeff n g) := by
  induction m with
  | zero => simp; split_ifs <;> decide
  | succ m ih =>
    have hpow_agree : ∀ j < n, PowerSeries.coeff j (f ^ m) = PowerSeries.coeff j (g ^ m) := by
      clear ih
      induction m with
      | zero => intro j _; simp
      | succ m ihm =>
        intro j hj
        rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
        refine Finset.sum_congr rfl fun p hp => ?_
        rw [Finset.mem_antidiagonal] at hp
        rw [ihm p.1 (by omega), hagree p.2 (by omega)]
    have hfpow0 : PowerSeries.constantCoeff (f ^ m) = 1 := by rw [map_pow, hf0, one_pow]
    have hgpow0 : PowerSeries.constantCoeff (g ^ m) = 1 := by rw [map_pow, hg0, one_pow]
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (f ^ m) * PowerSeries.coeff j f),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i (g ^ m) * PowerSeries.coeff j g),
        ← Finset.sum_add_distrib]
    cases n with
    | zero =>
      simp only [Finset.sum_range_one, Nat.sub_self, PowerSeries.coeff_zero_eq_constantCoeff,
        hf0, hg0, hfpow0, hgpow0, mul_one]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [h11, mul_zero]
    | succ n' =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ']
      have hmid : ∑ k ∈ Finset.range n',
          (PowerSeries.coeff (k + 1) (f ^ m) * PowerSeries.coeff (n' + 1 - (k + 1)) f +
           PowerSeries.coeff (k + 1) (g ^ m) * PowerSeries.coeff (n' + 1 - (k + 1)) g) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_range] at hk
        rw [hpow_agree (k + 1) (by omega), hagree (n' + 1 - (k + 1)) (by omega)]
        generalize PowerSeries.coeff (k + 1) (g ^ m) * PowerSeries.coeff (n' + 1 - (k + 1)) g = x
        revert x; decide
      rw [hmid, zero_add, Nat.sub_zero, Nat.sub_self,
          PowerSeries.coeff_zero_eq_constantCoeff,
          hfpow0, hgpow0, hf0, hg0, one_mul, one_mul, mul_one, mul_one]
      rw [add_comm (PowerSeries.coeff (n' + 1) f + PowerSeries.coeff (n' + 1) g),
          ih, Nat.cast_succ]
      ring

private lemma odd_iff_zmod2_eq_one (z : ℤ) : Odd z ↔ (z : ZMod 2) = 1 := by
  constructor
  · rintro ⟨k, rfl⟩
    push_cast
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul, zero_add]
  · intro h
    rw [Int.odd_iff]
    by_contra hne
    have h0 : z % 2 = 0 := by omega
    have hdiv : (2 : ℤ) ∣ z := Int.dvd_of_emod_eq_zero h0
    rcases hdiv with ⟨k, rfl⟩
    push_cast at h
    have h2 : (2 : ZMod 2) = 0 := by decide
    rw [h2, zero_mul] at h
    exact absurd h (by decide)

theorem solution : type_of% @OMA.S_oeis_a303562.main := by
  intro A hA0 hA1 hEq
  let φ : PowerSeries ℤ →+* PowerSeries (ZMod 2) := PowerSeries.map (Int.castRingHom (ZMod 2))
  let B : PowerSeries ℤ := Ring.inverse A
  have hA_unit : IsUnit A := PowerSeries.isUnit_iff_constantCoeff.mpr (by rw [hA0]; exact isUnit_one)
  have hAB : A * B = 1 := Ring.mul_inverse_cancel A hA_unit
  let a2 : PowerSeries (ZMod 2) := φ A
  let b2 : PowerSeries (ZMod 2) := φ B
  have ha2b2 : a2 * b2 = 1 := by
    dsimp only [a2, b2]
    rw [← map_mul, hAB, map_one]
  have ha2_0 : PowerSeries.constantCoeff a2 = 1 := by
    dsimp only [a2, φ]
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
        PowerSeries.coeff_zero_eq_constantCoeff, hA0, map_one]
  have ha2_1 : PowerSeries.coeff 1 a2 = 1 := by
    dsimp only [a2, φ]; rw [PowerSeries.coeff_map, hA1]; simp
  have hb2_0 : PowerSeries.constantCoeff b2 = 1 := by
    have h := congrArg PowerSeries.constantCoeff ha2b2
    rw [map_mul, ha2_0, one_mul, map_one] at h; exact h
  have hb2_1 : PowerSeries.coeff 1 b2 = 1 := by
    have h := congrArg (PowerSeries.coeff 1) ha2b2
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun i j => PowerSeries.coeff i a2 * PowerSeries.coeff j b2),
        Finset.sum_range_succ, Finset.sum_range_one, Nat.sub_zero, Nat.sub_self,
        PowerSeries.coeff_one, if_neg (by omega),
        PowerSeries.coeff_zero_eq_constantCoeff,
        ha2_0, hb2_0, ha2_1, one_mul, mul_one] at h
    have h1 : ∀ x : ZMod 2, x + 1 = 0 → x = 1 := by decide
    exact h1 _ h
  have hb2_eq : ∀ n : ℕ, 2 < n → PowerSeries.coeff (n - 1) (b2 ^ (n ^ 2 + n - 1)) = 0 := by
    intro n hn
    have h := congrArg (Int.castRingHom (ZMod 2)) (hEq n hn)
    simp only [map_zero, ← PowerSeries.coeff_map, map_pow] at h
    exact h
  have hB0_eq : ∀ n : ℕ, 2 < n → PowerSeries.coeff (n - 1) (B0 ^ (n ^ 2 + n - 1)) = 0 := by
    intro n hn
    set k := n - 1
    have hk : 2 ≤ k := by omega
    have hne : n = k + 1 := by omega
    have hm_eq : n ^ 2 + n - 1 = k ^ 2 + 3 * k + 1 := by
      rw [hne]; ring_nf; omega
    rw [hm_eq, coeff_B0_pow (k ^ 2 + 3 * k + 1) k (by omega)]
    rw [show k ^ 2 + 3 * k + 1 - 3 * k - 1 = k ^ 2 by omega]
    exact choose_sq_even k hk
  have hb2_eq_B0 : b2 = B0 := by
    ext k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rcases k with _ | _ | k'
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, hb2_0, B0_const]
      · rw [hb2_1, B0_coeff1]
      · set m := k' + 2
        set n := m + 1
        have h1 := coeff_pow_diff_of_agree hb2_0 B0_const ih (n ^ 2 + n - 1)
        have hnm : n - 1 = m := by omega
        rw [← hnm, hb2_eq n (by omega), hB0_eq n (by omega), add_zero] at h1
        have hodd_exp : ((n ^ 2 + n - 1 : ℕ) : ZMod 2) = 1 := by
          have hmod : (n ^ 2 + n - 1) % 2 = 1 := by
            have hnn : (n ^ 2 + n) % 2 = 0 := by
              rw [sq, Nat.add_mod, Nat.mul_mod]
              rcases Nat.mod_two_eq_zero_or_one n with h0 | h0 <;> rw [h0]
            have hge1 : 1 ≤ n ^ 2 + n := by
              have : 1 ≤ n := by omega
              nlinarith
            omega
          rw [← ZMod.natCast_mod, hmod]; rfl
        rw [hodd_exp, one_mul] at h1
        have heq : ∀ x y : ZMod 2, x + y = 0 → x = y := by decide
        exact heq _ _ h1.symm
  have ha2_eq_C0 : a2 = C0 := by
    calc a2 = a2 * 1 := (mul_one _).symm
      _ = a2 * (B0 * C0) := by rw [mul_comm B0 C0, C0_mul_B0]
      _ = (a2 * b2) * C0 := by rw [hb2_eq_B0]; ring
      _ = 1 * C0 := by rw [ha2b2]
      _ = C0 := one_mul _
  intro n
  rw [odd_iff_zmod2_eq_one]
  have hc : ((PowerSeries.coeff n A : ℤ) : ZMod 2) = PowerSeries.coeff n C0 := by
    rw [← ha2_eq_C0]; dsimp only [a2, φ]; rw [PowerSeries.coeff_map]; rfl
  rw [hc]
  classical
  rw [coeff_C0]
  split_ifs with h
  · exact iff_of_true rfl h
  · exact iff_of_false (by decide) h

end OMA.P_oeis_a303562

theorem OMA.solution : type_of% @OMA.S_oeis_a303562.main := OMA.P_oeis_a303562.solution
