import OMAStatements.S_mo_326099
import Mathlib

namespace OMA.P_mo_326099

open OMA.S_mo_326099

lemma key (n M h : ℕ) (hh : h < n + 1) :
    ∑ d ∈ Finset.range ((n + 1) * M), phase (n + 1) ^ ((d + 1) * (h + 1))
      = if h = n then (((n + 1) * M : ℕ) : ℂ) else 0 := by
  have hp : IsPrimitiveRoot (phase (n + 1)) (n + 1) := by
    unfold phase
    exact_mod_cast Complex.isPrimitiveRoot_exp (n + 1) (by omega)
  split_ifs with hn
  · subst hn
    have e : ∀ d, phase (h + 1) ^ ((d + 1) * (h + 1)) = 1 := fun d => by
      rw [mul_comm, pow_mul, hp.pow_eq_one, one_pow]
    simp [e]
  · have hw : phase (n + 1) ^ (h + 1) ≠ 1 := fun e => by
      have h1 := (hp.pow_eq_one_iff_dvd _).1 e
      have h2 := Nat.le_of_dvd (by omega) h1
      omega
    have hwD : (phase (n + 1) ^ (h + 1)) ^ ((n + 1) * M) = 1 := by
      rw [← pow_mul, mul_comm (h + 1), mul_assoc, pow_mul, hp.pow_eq_one, one_pow]
    have e : ∀ d, phase (n + 1) ^ ((d + 1) * (h + 1))
        = phase (n + 1) ^ (h + 1) * (phase (n + 1) ^ (h + 1)) ^ d := fun d => by
      rw [← pow_succ', ← pow_mul, mul_comm]
    simp only [e]
    rw [← Finset.mul_sum]
    have g := geom_sum_mul (phase (n + 1) ^ (h + 1)) ((n + 1) * M)
    rw [hwD, sub_self] at g
    have g0 := (mul_eq_zero.1 g).resolve_right (sub_ne_zero.2 hw)
    rw [g0, mul_zero]

lemma rearr (s t : Finset ℕ) (g A : ℕ → ℕ → ℂ) :
    ∑ d ∈ s, ∑ d' ∈ s, ∑ h ∈ t, ∑ h' ∈ t, g h h' * (A d h * A d' h')
      = ∑ h ∈ t, ∑ h' ∈ t, g h h' * ((∑ d ∈ s, A d h) * (∑ d' ∈ s, A d' h')) := by
  have e : ∀ h h', g h h' * ((∑ d ∈ s, A d h) * (∑ d' ∈ s, A d' h'))
      = ∑ d ∈ s, ∑ d' ∈ s, g h h' * (A d h * A d' h') := fun h h' => by
    rw [Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  simp only [e]
  calc ∑ d ∈ s, ∑ d' ∈ s, ∑ h ∈ t, ∑ h' ∈ t, g h h' * (A d h * A d' h')
      = ∑ d ∈ s, ∑ h ∈ t, ∑ d' ∈ s, ∑ h' ∈ t, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ h ∈ t, ∑ d ∈ s, ∑ d' ∈ s, ∑ h' ∈ t, g h h' * (A d h * A d' h') := Finset.sum_comm
    _ = ∑ h ∈ t, ∑ d ∈ s, ∑ h' ∈ t, ∑ d' ∈ s, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun h _ => Finset.sum_congr rfl fun d _ => Finset.sum_comm
    _ = ∑ h ∈ t, ∑ h' ∈ t, ∑ d ∈ s, ∑ d' ∈ s, g h h' * (A d h * A d' h') :=
        Finset.sum_congr rfl fun h _ => Finset.sum_comm

lemma value (n M : ℕ) :
    weightedSum ((n + 1) * M) (n + 1)
      = ((n + 1 : ℕ) : ℂ) * ((((n + 1) * M : ℕ) : ℂ) * (((n + 1) * M : ℕ) : ℂ)) := by
  unfold weightedSum
  simp only [pow_add]
  rw [rearr (Finset.range ((n + 1) * M)) (Finset.range (n + 1))
    (fun h h' => (Nat.gcd ((h + 1) + (h' + 1)) (n + 1) : ℂ))
    (fun d h => phase (n + 1) ^ ((d + 1) * (h + 1)))]
  rw [Finset.sum_eq_single n]
  · rw [Finset.sum_eq_single n]
    · rw [key n M n (by omega), if_pos rfl]
      congr 2
      simp
    · intro b hb hbn
      rw [key n M b (Finset.mem_range.1 hb), if_neg hbn]
      simp
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  · intro b hb hbn
    refine Finset.sum_eq_zero fun b' _ => ?_
    rw [key n M b (Finset.mem_range.1 hb), if_neg hbn]
    simp
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

end OMA.P_mo_326099

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_326099.main) := by
  intro H
  obtain ⟨C, hC, hb⟩ := H 1 one_pos
  set n := ⌈2 * C⌉₊ with hn
  have h1 := hb ((n + 1) * (n + 1)) (n + 1) (by positivity) (by omega)
  rw [OMA.P_mo_326099.value] at h1
  have hq : (2 * C : ℝ) < ((n + 1 : ℕ) : ℝ) := by
    have := Nat.le_ceil (2 * C)
    push_cast
    linarith
  have hq1 : (1 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith [Nat.cast_nonneg (α := ℝ) n]
  rw [show (2 + 1 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h1
  rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast] at h1
  have hD : (((n + 1) * (n + 1) : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * ((n + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [hD] at h1
  generalize ((n + 1 : ℕ) : ℝ) = x at hq hq1 h1
  have hx0 : 0 < x := by linarith
  have hx4 : 0 < x ^ 4 := by positivity
  have a : x ^ 3 ≤ x ^ 4 := by nlinarith [pow_pos hx0 3]
  have b : C * (x ^ 3 + (x * x) ^ 2) ≤ 2 * C * x ^ 4 := by
    have e : (x * x) ^ 2 = x ^ 4 := by ring
    rw [e]
    nlinarith
  have c : 2 * C * x ^ 4 < x * x ^ 4 := mul_lt_mul_of_pos_right hq hx4
  have d : x * (x * x * (x * x)) = x * x ^ 4 := by ring
  linarith
