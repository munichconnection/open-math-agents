import OMAStatements.S_oeis_a227284

open OMA.S_oeis_a227284

theorem OMA.solution : type_of% @OMA.S_oeis_a227284.main := by
  refine ⟨⟨by decide, 199, fun i hi => by interval_cases i <;> norm_num⟩, ?_⟩
  rintro d ⟨hd, p, hp⟩
  have div_of (q : ℕ) (hq : q.Prime) (hq7 : q ≤ 7) (hgt : q ≤ 3 ∨ q < p + d) : q ∣ d := by
    by_contra hqd
    have : Fact q.Prime := ⟨hq⟩
    let i := (-(p : ZMod q) / (d : ZMod q)).val
    have hi : i < q := ZMod.val_lt _
    have hdiv : q ∣ p + i * d := by
      rw [← ZMod.natCast_eq_zero_iff]
      have hd0 : (d : ZMod q) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]
      simp [i, div_mul_cancel₀ _ hd0]
    have heq : p + i * d = q :=
      (((hp i (by omega)).eq_one_or_self_of_dvd q hdiv).resolve_left hq.ne_one).symm
    have hiq : i + q < 9 := by
      rcases hgt with h3 | hpd
      · omega
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · omega
        · have := Nat.le_mul_of_pos_left d hpos; omega
    have hcomp := hp (i + q) hiq
    rw [show p + (i + q) * d = q * (1 + d) by nlinarith] at hcomp
    exact Nat.not_prime_mul hq.ne_one (by omega) hcomp
  have hd2 := div_of 2 (by decide) (by decide) (Or.inl (by decide))
  have hd3 := div_of 3 (by decide) (by decide) (Or.inl (by decide))
  have hp2 := (hp 0 (by decide)).two_le
  have hd5 := div_of 5 (by decide) (by decide) (Or.inr (by omega))
  have hd7 := div_of 7 (by decide) (by decide) (Or.inr (by omega))
  omega
