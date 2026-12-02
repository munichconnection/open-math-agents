import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R2
import Mathlib

/-!
# Reusable balance-equation and seed-modulus lemmas for Erdos1052 Wave 5A (18 slots)
-/

namespace Scratch1052W5A

open scoped BigOperators

private lemma prod_odd_of_forall_odd {S : Finset ℕ} (h : ∀ q ∈ S, Odd q) :
    Odd (∏ q ∈ S, q) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert q T hq ih =>
    rw [Finset.prod_insert hq]
    exact (h q (Finset.mem_insert_self _ _)).mul
      (ih fun x hx => h x (Finset.mem_insert_of_mem hx))

private lemma distinct_sum_ge_two_bound :
    ∀ n : ℕ, ∀ E : Finset ℕ, E.card = n → (∀ x ∈ E, 2 ≤ x) →
      n * (n + 3) ≤ 2 * ∑ x ∈ E, x := by
  intro n
  induction n with
  | zero => intro E hE _; simp [Finset.card_eq_zero.mp hE]
  | succ n ih =>
    intro E hE hge
    have hne : E.Nonempty := Finset.card_pos.mp (by omega)
    let m := E.max' hne
    have hmE : m ∈ E := Finset.max'_mem E hne
    let E' := E.erase m
    have hcard' : E'.card = n := by
      change (E.erase m).card = n
      rw [Finset.card_erase_of_mem hmE, hE]
      omega
    have hge' : ∀ x ∈ E', 2 ≤ x := fun x hx => hge x (Finset.mem_of_mem_erase hx)
    have hsub : E' ⊆ Finset.Ico 2 m := by
      intro x hx
      have hxm : x ≠ m := (Finset.mem_erase.mp hx).1
      have hxE : x ∈ E := Finset.mem_of_mem_erase hx
      have hle : x ≤ m := Finset.le_max' E x hxE
      exact Finset.mem_Ico.mpr ⟨hge x hxE, lt_of_le_of_ne hle hxm⟩
    have hm_ge : n + 2 ≤ m := by
      have h1 := Finset.card_le_card hsub
      rw [hcard', Nat.card_Ico] at h1
      have hm2 : 2 ≤ m := hge m hmE
      omega
    have hih := ih E' hcard' hge'
    have hsum : ∑ x ∈ E, x = (∑ x ∈ E', x) + m := by
      rw [add_comm]
      exact (Finset.add_sum_erase E id hmE).symm
    rw [hsum]
    nlinarith

theorem bal_two_adic :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∑ t ∈ S, (1 + t).factorization 2) ≤ a + 1 ∧ S.card ≤ a + 1 := by
  intro c hc a S b u _ hsub hS hbal
  have hu0 : u ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hP0 : (∏ q ∈ S, (1 + q)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ => by omega
  have hQ0 : (∏ q ∈ S, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun q hq => (hS q hq).1.ne_zero
  have hc0 : c ≠ 0 := hc.pos.ne'
  have hQodd : Odd (∏ q ∈ S, q) := prod_odd_of_forall_odd fun q hq =>
    (hS q hq).1.odd_of_ne_two (by have := (Finset.mem_Icc.mp (hsub hq)).1; omega)
  have hodd_rhs : Odd (c * ∏ q ∈ S, q) := hc.mul hQodd
  have hnot2 : ¬ 2 ∣ c * ∏ q ∈ S, q := fun h => by
    rcases hodd_rhs with ⟨k, hk⟩; rcases h with ⟨m, hm⟩; omega
  have hrhs_eq : (2 * (2 ^ a * c)) * (∏ q ∈ S, q) = 2 ^ (a + 1) * (c * ∏ q ∈ S, q) := by
    rw [pow_succ]; ring
  have hfac_eq : (u * ∏ q ∈ S, (1 + q)).factorization 2 =
      (2 ^ (a + 1) * (c * ∏ q ∈ S, q)).factorization 2 := by
    rw [hbal, hrhs_eq]
  rw [Nat.factorization_mul hu0 hP0, Finsupp.add_apply] at hfac_eq
  rw [Nat.factorization_mul (by positivity) (mul_ne_zero hc0 hQ0), Finsupp.add_apply,
    Nat.Prime.factorization_pow Nat.prime_two, Finsupp.single_eq_same,
    Nat.factorization_eq_zero_of_not_dvd hnot2, add_zero] at hfac_eq
  have hprod_fac : (∏ q ∈ S, (1 + q)).factorization 2 = ∑ q ∈ S, (1 + q).factorization 2 := by
    rw [Nat.factorization_prod (g := fun q => 1 + q) (fun q _ => by omega), Finsupp.finsetSum_apply]
  have hsum_le : (∑ q ∈ S, (1 + q).factorization 2) ≤ a + 1 := by
    rw [← hprod_fac]; omega
  have hcard_le : S.card ≤ ∑ q ∈ S, (1 + q).factorization 2 := by
    have h1 : ∀ q ∈ S, 1 ≤ (1 + q).factorization 2 := fun q hq => by
      have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
      have hqo : Odd q := (hS q hq).1.odd_of_ne_two (by omega)
      have h2q : 2 ∣ 1 + q := by rcases hqo with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
      exact (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2q
    calc S.card = ∑ _q ∈ S, 1 := by simp
      _ ≤ ∑ q ∈ S, (1 + q).factorization 2 := Finset.sum_le_sum h1
  exact ⟨hsum_le, le_trans hcard_le hsum_le⟩

theorem bal_odd_part_dvd :
    ∀ c : ℕ, Odd c → ∀ a : ℕ, ∀ S : Finset ℕ,
      let b := 2 ^ a * c
      let u := ∏ q ∈ b.primeFactors, (1 + q ^ b.factorization q)
      5 ≤ a → S ⊆ Finset.Icc 3 u →
      (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
      u * (∏ p ∈ S, (1 + p)) = (2 * b) * ∏ p ∈ S, p →
      (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ c * ∏ s ∈ S, s ∧
      ∀ t ∈ S, 2 * ordCompl[2] (1 + t) ≤ 1 + t ∧ ordCompl[2] (1 + t) < t := by
  intro c hc a S b u _ hsub hS hbal
  have hprod_dvd : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ ∏ q ∈ S, (1 + q) :=
    Finset.prod_dvd_prod_of_dvd _ _ fun t _ => Nat.ordCompl_dvd (1 + t) 2
  have hdvd_all : (∏ t ∈ S, ordCompl[2] (1 + t)) ∣ 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
    have hrhs : (2 * b) * ∏ s ∈ S, s = 2 ^ (a + 1) * (c * ∏ s ∈ S, s) := by
      dsimp only [b]; rw [pow_succ]; ring
    rw [← hrhs, ← hbal]
    exact dvd_mul_of_dvd_right hprod_dvd u
  have hcop : Nat.Coprime (∏ t ∈ S, ordCompl[2] (1 + t)) (2 ^ (a + 1)) := by
    refine Nat.coprime_prod_left_iff.mpr fun t _ => ?_
    exact ((Nat.prime_two.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_ordCompl Nat.prime_two (by omega))).pow_left _).symm
  refine ⟨hcop.dvd_of_dvd_mul_left hdvd_all, ?_⟩
  intro t ht
  have ht3 : 3 ≤ t := (Finset.mem_Icc.mp (hsub ht)).1
  have htodd : Odd t := (hS t ht).1.odd_of_ne_two (by omega)
  have h2t : 2 ∣ 1 + t := by rcases htodd with ⟨k, rfl⟩; exact ⟨k + 1, by omega⟩
  have h1fac : 1 ≤ (1 + t).factorization 2 :=
    (Nat.Prime.dvd_iff_one_le_factorization Nat.prime_two (by omega)).mp h2t
  have h2le : 2 ≤ 2 ^ (1 + t).factorization 2 :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) h1fac)
  have hfac := Nat.ordProj_mul_ordCompl_eq_self (1 + t) 2
  have h2oc : 2 * ordCompl[2] (1 + t) ≤ 1 + t := by
    calc 2 * ordCompl[2] (1 + t)
        ≤ 2 ^ (1 + t).factorization 2 * ordCompl[2] (1 + t) := Nat.mul_le_mul_right _ h2le
      _ = 1 + t := hfac
  exact ⟨h2oc, by omega⟩

theorem seed_pair_sq_bound :
    ∀ a p r : ℕ, 1 ≤ a → p.Prime → r.Prime → p ≠ r → p * r ∣ 2 ^ a + 1 →
      3 ≤ min p r ∧ (min p r) ^ 2 < 2 ^ a + 1 := by
  intro a p r ha hp hr hne hdvd
  have hnot2 : ¬ 2 ∣ 2 ^ a + 1 := by
    have : 2 ∣ 2 ^ a := dvd_pow_self 2 (by omega)
    omega
  have hp2 : p ≠ 2 := fun h => hnot2 (dvd_trans (h ▸ dvd_mul_right p r) hdvd)
  have hr2 : r ≠ 2 := fun h => hnot2 (dvd_trans (h ▸ dvd_mul_left r p) hdvd)
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hr3 : 3 ≤ r := by have := hr.two_le; omega
  have hle : p * r ≤ 2 ^ a + 1 := Nat.le_of_dvd (by positivity) hdvd
  have hlt : (min p r) ^ 2 < p * r := by
    rw [sq]
    rcases lt_or_gt_of_ne hne with h | h
    · rw [min_eq_left h.le]; exact Nat.mul_lt_mul_of_pos_left h (by omega)
    · rw [min_eq_right h.le]; exact Nat.mul_lt_mul_of_pos_right h (by omega)
  exact ⟨le_min hp3 hr3, lt_of_lt_of_le hlt hle⟩

end Scratch1052W5A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H3_R2_H2_R2.H2 := Scratch1052W5A.bal_odd_part_dvd
