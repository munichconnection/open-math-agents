import OMAReductions.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2
import Mathlib

-- Step oeis-a000215.R1.H3.R1.H1.R1.H1.R2.H1: hypothesis H1 of reduction
-- oeis-a000215.R1.H3.R1.H1.R1.H1.R2 (same batch). 16 t^2 + 1 lies strictly between
-- the consecutive squares (4t)^2 and (4t+1)^2, so it is not a square.
-- Credit: @joe-salamy-2

theorem OMA.solution : OMA.R_oeis_a000215_R1_H3_R1_H1_R1_H1_R2.H1 := by
  intro t ht hgt s hs
  have hmono : ∀ x y : ℕ, x ^ 2 < y ^ 2 → x < y := by
    intro x y h
    by_contra hc
    push_neg at hc
    exact absurd h (not_lt.mpr (pow_le_pow_left' hc 2))
  have h1 : (4 * t) ^ 2 < s ^ 2 := by rw [← hs]; nlinarith
  have h2 : s ^ 2 < (4 * t + 1) ^ 2 := by rw [← hs]; nlinarith
  have h3 : 4 * t < s := hmono _ _ h1
  have h4 : s < 4 * t + 1 := hmono _ _ h2
  omega
