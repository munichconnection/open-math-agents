import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2
import Mathlib

namespace Scratch1052R2H2

open scoped BigOperators

private lemma prime_dvd_support_of_gt {c a q p : ℕ} {S : Finset ℕ}
    (hc : Odd c) (hq : q ∈ S) (hp : p.Prime) (hgt : max 2 c < p)
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hbal : (∏ x ∈ (2 ^ a * c).primeFactors, (1 + x ^ (2 ^ a * c).factorization x)) *
      (∏ s ∈ S, (1 + s)) = (2 * (2 ^ a * c)) * (∏ s ∈ S, s))
    (hdvd : p ∣ 1 + q) : p ∈ S := by
  have hprod : p ∣ ∏ s ∈ S, (1 + s) := dvd_trans hdvd (Finset.dvd_prod_of_mem _ hq)
  have hlhs : p ∣ (2 * (2 ^ a * c)) * (∏ s ∈ S, s) := by
    rw [← hbal]
    exact dvd_mul_of_dvd_right hprod _
  have hp2 : ¬ p ∣ 2 := fun h => by
    have := Nat.le_of_dvd (by decide) h
    omega
  have hp2a : ¬ p ∣ 2 ^ a := fun h => hp2 (hp.dvd_of_dvd_pow h)
  have hpc : ¬ p ∣ c := fun h => by
    have := Nat.le_of_dvd hc.pos h
    omega
  have hp2ac : ¬ p ∣ 2 ^ a * c := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2a h1
    · exact hpc h2
  have hp2b : ¬ p ∣ 2 * (2 ^ a * c) := fun h => by
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact hp2 h1
    · exact hp2ac h2
  have hSprod : p ∣ ∏ s ∈ S, s := (hp.dvd_mul.mp hlhs).resolve_left hp2b
  obtain ⟨s, hs, hps⟩ := (hp.prime.dvd_finsetProd_iff _).mp hSprod
  have hEq : p = s := (Nat.prime_dvd_prime_iff_eq hp (hS s hs).1).mp hps
  rwa [hEq]

private lemma two_mul_dvd_of_odd_prime_pair {q p r : ℕ}
    (hq : q.Prime) (hq3 : 3 ≤ q) (hp : p.Prime) (hr : r.Prime)
    (hp3 : 3 ≤ p) (hr3 : 3 ≤ r) (hdiv : p * r ∣ 1 + q) :
    2 * (p * r) ∣ 1 + q := by
  have hqodd : Odd q := hq.odd_of_ne_two (by omega)
  have h2q : 2 ∣ 1 + q := by
    rcases hqodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcp : Nat.Coprime 2 p := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  have hcr : Nat.Coprime 2 r := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr).mp h
    omega
  exact (hcp.mul_right hcr).mul_dvd_of_dvd_of_dvd h2q hdiv

private lemma edge_halving {S : Finset ℕ} {a c x y : ℕ}
    (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    (hx : x ∈ S) (hy : y ∈ S) (hdvd : y ∣ 1 + x) :
    2 * y ≤ 1 + x ∧ y < x := by
  have hx3 : 3 ≤ x := (Finset.mem_Icc.mp (hsub hx)).1
  have hy3 : 3 ≤ y := (Finset.mem_Icc.mp (hsub hy)).1
  have hxodd : Odd x := (hS x hx).1.odd_of_ne_two (by omega)
  have h2x : 2 ∣ 1 + x := by
    rcases hxodd with ⟨k, rfl⟩
    exact ⟨k + 1, by omega⟩
  have hcy : Nat.Coprime 2 y := (Nat.prime_two.coprime_iff_not_dvd).mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two (hS y hy).1).mp h
    omega
  have h2y : 2 * y ∣ 1 + x := hcy.mul_dvd_of_dvd_of_dvd h2x hdvd
  have hle : 2 * y ≤ 1 + x := Nat.le_of_dvd (by omega) h2y
  exact ⟨hle, by omega⟩

private lemma reflTrans_mem_and_decay {S : Finset ℕ} {a c : ℕ}
    (hsub : S ⊆ Finset.Icc 3 (∏ p ∈ (2 ^ a * c).primeFactors, (1 + p ^ (2 ^ a * c).factorization p)))
    (hS : ∀ s ∈ S, s.Prime ∧ ¬ s ∣ 2 ^ a * c)
    {R : ℕ → ℕ → Prop} (hR : ∀ x y, R x y → y ∈ S ∧ y ∣ 1 + x)
    {x y : ℕ} (hx : x ∈ S) (hpath : Relation.ReflTransGen R x y) :
    y ∈ S ∧ y ≤ x ∧ ∃ k : ℕ, 2 ^ k * (y - 1) ≤ x - 1 := by
  induction hpath with
  | refl => exact ⟨hx, le_rfl, 0, by simp⟩
  | @tail u v _ huv ih =>
    obtain ⟨huS, hux, k, hk⟩ := ih
    obtain ⟨hvS, hvdiv⟩ := hR u v huv
    have hstep := edge_halving hsub hS huS hvS hvdiv
    have hv3 : 3 ≤ v := (Finset.mem_Icc.mp (hsub hvS)).1
    refine ⟨hvS, by omega, k + 1, ?_⟩
    calc 2 ^ (k + 1) * (v - 1) = 2 ^ k * (2 * (v - 1)) := by ring
      _ ≤ 2 ^ k * (u - 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ x - 1 := hk

theorem r1_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
        ∀ t ∈ S, ∀ f h : ℕ,
          Relation.ReflTransGen sole t f → largest f h →
          (∃ z, edge f z ∧ z ≠ h) →
          f ∈ S ∧ h ∈ S ∧ ∃ z ∈ S, 3 ≤ z ∧ z < h ∧ 2 * z * h ∣ 1 + f ∧ 6 * h ≤ 1 + f := by
  intro c _ _ a S b u _ _ hsub hS edge sole largest t ht f h htf hfh ⟨z, hfz, hzh⟩
  have hfS : f ∈ S := (reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) ht htf).1
  have hhS : h ∈ S := hfh.1.1
  have hzS : z ∈ S := hfz.1
  have hf3 : 3 ≤ f := (Finset.mem_Icc.mp (hsub hfS)).1
  have hh3 : 3 ≤ h := (Finset.mem_Icc.mp (hsub hhS)).1
  have hz3 : 3 ≤ z := (Finset.mem_Icc.mp (hsub hzS)).1
  have hzlt : z < h := lt_of_le_of_ne (hfh.2 z hfz) hzh
  have hcop_zh : Nat.Coprime z h := ((hS z hzS).1.coprime_iff_not_dvd).mpr fun hd => by
    have := (Nat.prime_dvd_prime_iff_eq (hS z hzS).1 (hS h hhS).1).mp hd
    omega
  have hzh_dvd : z * h ∣ 1 + f := hcop_zh.mul_dvd_of_dvd_of_dvd hfz.2 hfh.1.2
  have h2zh : 2 * (z * h) ∣ 1 + f :=
    two_mul_dvd_of_odd_prime_pair (hS f hfS).1 hf3 (hS z hzS).1 (hS h hhS).1 hz3 hh3 hzh_dvd
  have h2zh' : 2 * z * h ∣ 1 + f := by simpa [Nat.mul_assoc] using h2zh
  have hle : 2 * z * h ≤ 1 + f := Nat.le_of_dvd (by omega) h2zh'
  have h6 : 6 * h ≤ 1 + f := by
    have : 6 * h ≤ 2 * z * h := Nat.mul_le_mul_right h (by omega)
    omega
  exact ⟨hfS, hhS, z, hzS, hz3, hzlt, h2zh', h6⟩

theorem r2_h1 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        let sole := fun x y => edge x y ∧ ∀ z, edge x z → z = y
        let largest := fun x y => edge x y ∧ ∀ z, edge x z → z ≤ y
        ∀ t ∈ S, ∀ f h q : ℕ,
          Relation.ReflTransGen sole t f → largest f h →
          (∃ z, edge f z ∧ z ≠ h) → Relation.ReflTransGen largest h q →
          ∃ k₁ k₂ : ℕ, 6 * 2 ^ (k₁ + k₂) * (q - 1) ≤ t - 1 := by
  intro c hc hcore a S b u ha hcard hsub hS edge sole largest t ht f h q htf hfh hfork hhq
  obtain ⟨hfS, hhS, _, _, _, _, _, h6⟩ :=
    r1_h1 c hc hcore a S ha hcard hsub hS t ht f h htf hfh hfork
  obtain ⟨_, _, k₁, hk₁⟩ := reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) ht htf
  obtain ⟨_, _, k₂, hk₂⟩ := reflTrans_mem_and_decay hsub hS (fun _ _ h => h.1) hhS hhq
  have hh3 : 3 ≤ h := (Finset.mem_Icc.mp (hsub hhS)).1
  have hf3 : 3 ≤ f := (Finset.mem_Icc.mp (hsub hfS)).1
  refine ⟨k₁, k₂, ?_⟩
  calc 6 * 2 ^ (k₁ + k₂) * (q - 1)
      = 2 ^ k₁ * (6 * (2 ^ k₂ * (q - 1))) := by rw [pow_add]; ring
    _ ≤ 2 ^ k₁ * (6 * (h - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hk₂)
    _ ≤ 2 ^ k₁ * (f - 1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ t - 1 := hk₁

theorem r3_h2 :
    ∀ c : ℕ, Odd c → (∀ p ∈ c.primeFactors, 2 ≤ c.factorization p) →
      ∀ a : ℕ, ∀ S : Finset ℕ,
        let b := 2 ^ a * c
        let u := ∏ p ∈ b.primeFactors, (1 + p ^ b.factorization p)
        5 ≤ a → 4 ≤ S.card → S ⊆ Finset.Icc 3 u →
        (∀ p ∈ S, p.Prime ∧ ¬ p ∣ b) →
        u * (∏ p ∈ S, (1 + p)) = (2 * b) * (∏ p ∈ S, p) →
        let edge := fun (x y : ℕ) => y ∈ S ∧ y ∣ 1 + x
        ∀ q ∈ S, ∀ p r : ℕ, p.Prime → r.Prime → p * r ∣ 1 + q → max 2 c < min p r →
          (p ≠ r ∧ edge q p ∧ edge q r) ∨ (p = r ∧ edge q p ∧ 2 * p ^ 2 ∣ 1 + q) := by
  intro c hc _ a S b u _ _ hsub hS hbal edge q hq p r hp hr hdiv hgt
  have hp_gt : max 2 c < p := lt_of_lt_of_le hgt (min_le_left p r)
  have hr_gt : max 2 c < r := lt_of_lt_of_le hgt (min_le_right p r)
  have hpS : p ∈ S := prime_dvd_support_of_gt hc hq hp hp_gt hS hbal (dvd_trans (dvd_mul_right p r) hdiv)
  have hrS : r ∈ S := prime_dvd_support_of_gt hc hq hr hr_gt hS hbal (dvd_trans (dvd_mul_left r p) hdiv)
  have hq3 : 3 ≤ q := (Finset.mem_Icc.mp (hsub hq)).1
  have h2pr : 2 * (p * r) ∣ 1 + q :=
    two_mul_dvd_of_odd_prime_pair (hS q hq).1 hq3 hp hr (by omega) (by omega) hdiv
  have hep : edge q p := ⟨hpS, dvd_trans (dvd_mul_right p r) hdiv⟩
  have her : edge q r := ⟨hrS, dvd_trans (dvd_mul_left r p) hdiv⟩
  by_cases hpr : p = r
  · right
    refine ⟨hpr, hep, ?_⟩
    subst hpr
    simpa [sq] using h2pr
  · exact Or.inl ⟨hpr, hep, her⟩

end Scratch1052R2H2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R2_H2_R2.H1 := Scratch1052R2H2.r2_h1
