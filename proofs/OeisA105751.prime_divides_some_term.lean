import FormalConjectures.OEIS.«105751»

-- SPDX-License-Identifier: Apache-2.0
-- Original proof: eitanteperman; Gaussian integer pairing: B221393.
-- This revision simplifies the floor/cast bridge and the nonzero witness.
-- Credit: @science-prince
open Finset OeisA105751

theorem OMA.solution : type_of% @OeisA105751.prime_divides_some_term := by
  intro p hp
  rcases hp.eq_two_or_odd' with rfl | ⟨m, hm⟩
  · exact ⟨4, by norm_num [a_4]⟩
  let g : ℕ → GaussianInt := fun k => ⟨1, k⟩
  have value (n : ℕ) : a n = (∏ k ∈ range (n + 1), g k).im := by
    unfold a
    convert Int.floor_intCast (R := ℝ) (∏ k ∈ range (n + 1), g k).im using 1
    rw [GaussianInt.intCast_im, map_prod]
    simp [g, GaussianInt.toComplex_def]
  let z := ∏ k ∈ range p, g k
  have divisible : (p : ℤ) ∣ z.im := by
    conv_rhs =>
      dsimp [z]
      rw [hm, prod_range_succ', two_mul, prod_range_add,
        ← prod_range_reflect (fun k => g (m + k + 1)) m,
        show g 0 = 1 by rfl, mul_one, ← prod_mul_distrib]
    refine prod_induction _ (fun z : GaussianInt => (p : ℤ) ∣ z.im) ?_ (dvd_zero _) ?_
    · intro a b ha hb
      exact dvd_add (hb.mul_left _) (ha.mul_right _)
    · intro k hk
      have hk := mem_range.mp hk
      exact ⟨1, by simp [Zsqrtd.im_mul, g]; omega⟩
  by_cases h : z.im = 0
  · have hz : z ≠ 0 := prod_ne_zero_iff.mpr fun k _ hk => by
      simpa [g] using congrArg Zsqrtd.re hk
    have hr : z.re ≠ 0 := fun hr => hz (Zsqrtd.ext hr h)
    have e : a p = z.re * p := by
      rw [value, prod_range_succ]
      change (z * g p).im = _
      simp [Zsqrtd.im_mul, g, h]
    exact ⟨p, by simp [e, hr, hp.ne_zero], by simp [e]⟩
  · refine ⟨2 * m, ?_, ?_⟩ <;> rw [value, ← hm]
    · exact h
    · exact divisible
