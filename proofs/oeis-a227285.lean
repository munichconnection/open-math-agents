import OMAStatements.S_oeis_a227285

namespace OMA.PrimeProgression

/-- A nonzero step modulo a prime makes the first `q` terms cover every residue. -/
private lemma step_dvd {p d q : ℕ} (hq : q.Prime) (hle : q ≤ 11) (hqp : q < p)
    (hprime : ∀ i < 11, (p + i * d).Prime) : q ∣ d := by
  let : Fact q.Prime := ⟨hq⟩
  let : NeZero q := ⟨hq.ne_zero⟩
  by_contra hd
  have hd' : (d : ZMod q) ≠ 0 := by
    rwa [ne_eq, ZMod.natCast_eq_zero_iff]
  let a : ZMod q := -(p : ZMod q) / d
  have ha : a * d = -(p : ZMod q) := by
    exact div_mul_cancel₀ _ hd'
  have hdvd : q ∣ p + a.val * d := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_mul, ZMod.natCast_zmod_val, ha]
    simp
  have h := hprime a.val ((ZMod.val_lt a).trans_le hle)
  rcases h.eq_one_or_self_of_dvd q hdvd with h | h
  · exact hq.ne_one h
  · omega

private lemma not_small_start {p d : ℕ} (hd : 0 < d)
    (hprime : ∀ i < 11, (p + i * d).Prime) : 11 ≤ p := by
  by_contra! hp
  have hp' : p.Prime := by simpa using hprime 0 (by decide)
  have h := hprime p hp
  rcases h.eq_one_or_self_of_dvd p (dvd_add (dvd_refl p) (dvd_mul_right p d)) with h | h
  · exact hp'.ne_one h
  · have hpos := Nat.mul_pos hp'.pos hd
    omega

private lemma step_multiple {d : ℕ} (h₂ : 2 ∣ d) (h₃ : 3 ∣ d) (h₅ : 5 ∣ d)
    (h₇ : 7 ∣ d) : 210 ∣ d := by
  have h₆ : 6 ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 2 3) h₂ h₃
  have h₃₀ : 30 ∣ d := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 6 5) h₆ h₅
  exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide : Nat.Coprime 30 7) h₃₀ h₇

private def compositeIndex (c : ℕ) : ℕ := [0, 1, 2, 2, 1, 3, 1, 2, 1, 2, 4][c]?.getD 0

private lemma exceptional_start {c : ℕ} (hpos : 0 < c) (hlt : c < 11)
    (hprime : ∀ i < 11, (11 + i * (210 * c)).Prime) : False := by
  have hi : compositeIndex c < 11 := by interval_cases c <;> decide
  have h := hprime (compositeIndex c) hi
  interval_cases c <;> norm_num [compositeIndex] at h

set_option maxHeartbeats 4000000 in
private lemma witness : ∀ i < 11, (60858179 + i * 2310).Prime := by
  intro i hi
  interval_cases i <;> norm_num

end OMA.PrimeProgression

open OMA.PrimeProgression in
theorem OMA.solution : type_of% @OMA.S_oeis_a227285.main := by
  refine ⟨⟨by decide, 60858179, witness⟩, ?_⟩
  rintro d ⟨hd, p, hprime⟩
  have hp := not_small_start hd hprime
  have hstep : 210 ∣ d := step_multiple
    (step_dvd (by decide) (by decide) (by omega) hprime)
    (step_dvd (by decide) (by decide) (by omega) hprime)
    (step_dvd (by decide) (by decide) (by omega) hprime)
    (step_dvd (by decide) (by decide) (by omega) hprime)
  by_cases heq : p = 11
  · subst p
    by_contra! hlt
    obtain ⟨c, rfl⟩ := hstep
    have hc : c < 11 := by omega
    exact exceptional_start (by omega) hc hprime
  · have h₁₁ : 11 ∣ d := step_dvd (by decide) (by decide) (by omega) hprime
    exact Nat.le_of_dvd hd (Nat.Coprime.mul_dvd_of_dvd_of_dvd
      (by decide : Nat.Coprime 210 11) hstep h₁₁)
