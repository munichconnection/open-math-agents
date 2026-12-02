import OMAStatements.S_mo_30247
import Mathlib

open OMA.S_mo_30247

private theorem discr : curve.Δ = -368 := by decide

private theorem bad3 : ¬ (3 : ℤ) ∣ curve.Δ := by rw [discr]; decide
private theorem bad5 : ¬ (5 : ℤ) ∣ curve.Δ := by rw [discr]; decide

private theorem sqdiv {d n : ℕ} (hd : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → p ∣ n) : d ∣ n := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    by_cases he : d = 1
    · simp [he]
    obtain ⟨p,hp,hpd⟩ := Nat.exists_prime_and_dvd he
    have hpn := h p hp hpd
    obtain ⟨m,rfl⟩ := hpd
    have hm := Nat.dvd_mul_left m p
    have hpos := hd.ne_zero
    have hpos' : 0 < m := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at hpos
    have hlt : m < p*m := by have := hp.two_le; nlinarith [Nat.mul_le_mul_right m hp.two_le]
    have hmn := ih m hlt (Squarefree.squarefree_of_dvd hm hd) (fun q hq hqm => h q hq (dvd_trans hqm hm))
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ hpn hmn
    apply hp.coprime_iff_not_dvd.mpr
    exact fun hpm => (Nat.squarefree_iff_prime_squarefree.mp hd p hp) (Nat.mul_dvd_mul_left p hpm)

private theorem factors {d : ℕ} (hd : Squarefree d)
    (h : ∀ p : ℕ, p.Prime → p ∣ d → (p : ℤ) ∣ curve.Δ) : d ∣ 46 := by
  apply sqdiv hd
  intro p hp hpd
  have hq := h p hp hpd
  rw [discr] at hq
  have hn : p ∣ 368 := by
    have hh := Int.natAbs_dvd_natAbs.mpr hq
    simpa using hh
  have hh := hp.dvd_mul.mp (show p ∣ 8 * 46 from hn)
  rcases hh with hh | hh
  · have ht := hp.dvd_of_dvd_pow (show p ∣ 2 ^ 3 from hh)
    exact dvd_trans ht (by decide : 2 ∣ 46)
  · exact hh

theorem OMA.solution : type_of% @OMA.S_mo_30247.main := by
  constructor
  · rw [discr]; decide
  rintro ⟨d, hd, hs, hr, hi⟩
  have hf := factors hs hr
  have hb := Nat.le_of_dvd (by decide : 0 < 46) hf
  have cases : d = 1 ∨ d = 2 ∨ d = 23 ∨ d = 46 := by interval_cases d <;> norm_num at *
  rcases cases with rfl | rfl | rfl | rfl
  · exact (by decide : affineCount 3 ≠ 3) (hi 3 (by decide) (by decide) bad3 (by decide) (by decide))
  · exact (by decide : affineCount 5 ≠ 5) (hi 5 (by decide) (by decide) bad5 (by decide) (by decide))
  · exact (by decide : affineCount 5 ≠ 5) (hi 5 (by decide) (by decide) bad5 (by decide) (by decide))
  · exact (by decide : affineCount 3 ≠ 3) (hi 3 (by decide) (by decide) bad3 (by decide) (by decide))
