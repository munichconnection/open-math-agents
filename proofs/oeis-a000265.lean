import OMAStatements.S_oeis_a000265

-- Problem: A000265: Remove all factors of 2 from n; or largest odd divisor of n; or odd part of n.
-- Upstream: formal-conjectures statements/oeis-a000265.lean:0 (declaration OMA.S_oeis_a000265.main)
-- Credit: @marcelopierry (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Proof_oeis_a000265

open OMA.S_oeis_a000265

private lemma a_two_mul (m : ℕ) (hm : 0 < m) : a (2 * m) = a m := by
  unfold a
  have hne : m ≠ 0 := by omega
  have hfac : (2 * m).factorization 2 = m.factorization 2 + 1 := by
    rw [Nat.factorization_mul (by norm_num) hne, Finsupp.add_apply,
      Nat.Prime.factorization_self Nat.prime_two]
    omega
  rw [hfac, pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]

private lemma a_two_mul_add_one (m : ℕ) : a (2 * m + 1) = 2 * m + 1 := by
  unfold a
  have hndvd : ¬ (2 ∣ 2 * m + 1) := by omega
  have hfac : (2 * m + 1).factorization 2 = 0 :=
    Nat.factorization_eq_zero_of_not_dvd hndvd
  rw [hfac, pow_zero, Nat.div_one]

private lemma sum_a_Icc (i : ℕ) :
    ∑ j ∈ Finset.Icc ((i + 1) / 2) i, a (j + 1) = ((i + 2) / 2) ^ 2 := by
  induction i with
  | zero =>
    simp [a_two_mul_add_one 0]
  | succ i ih =>
    rcases Nat.even_or_odd i with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hi : i = 2 * r := by omega
      subst hi
      have hl1 : (2 * r + 1) / 2 = r := by omega
      have hl2 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have hsq : (2 * r + 1 + 2) / 2 = (2 * r + 2) / 2 := by omega
      rw [hl1] at ih
      rw [hl2, hsq, ← ih]
      have hleft :
          ∑ j ∈ Finset.Icc r (2 * r), a (j + 1) =
            a (r + 1) + ∑ j ∈ Finset.Icc (r + 1) (2 * r), a (j + 1) := by
        rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega : r ≤ 2 * r),
          Finset.sum_insert (by simp)]
      have hright :
          ∑ j ∈ Finset.Icc (r + 1) (2 * r + 1), a (j + 1) =
            (∑ j ∈ Finset.Icc (r + 1) (2 * r), a (j + 1)) + a (2 * r + 2) := by
        rw [Finset.sum_Icc_succ_top (by omega : r + 1 ≤ 2 * r + 1)]
      have ha2 : a (2 * r + 2) = a (r + 1) := by
        rw [show 2 * r + 2 = 2 * (r + 1) by omega]
        exact a_two_mul (r + 1) (by omega)
      rw [hleft, hright, ha2]
      ring
    · subst hr
      have hl1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have hl2 : (2 * r + 1 + 1 + 1) / 2 = r + 1 := by omega
      rw [hl1] at ih
      rw [hl2, Finset.sum_Icc_succ_top (by omega : r + 1 ≤ 2 * r + 2), ih]
      have haodd : a (2 * r + 2 + 1) = 2 * r + 3 := a_two_mul_add_one (r + 1)
      have hc1 : (2 * r + 1 + 2) / 2 = r + 1 := by omega
      have hc2 : (2 * r + 1 + 1 + 2) / 2 = r + 2 := by omega
      rw [haodd, hc1, hc2]
      ring

private lemma t_det_ne_zero (N : ℕ) : (t N).det ≠ 0 := by
  have htri : (t N).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have hij' : (i : ℕ) < j := OrderDual.toDual_lt_toDual.mp hij
    simp [t, not_le.mpr hij']
  rw [Matrix.det_of_isLowerTriangular (t N) htri]
  rw [Finset.prod_ne_zero_iff]
  intro i _
  unfold t
  rw [if_pos ⟨le_rfl, by omega⟩]
  exact one_div_ne_zero (Nat.cast_ne_zero.mpr (by omega))

private lemma t_mulVec_a (N : ℕ) :
    (t N).mulVec (fun j : Fin N => (a (j.val + 1) : ℚ)) =
      fun i : Fin N => (((i.val + 2) / 2 : ℕ) : ℚ) := by
  ext i
  rw [Matrix.mulVec, dotProduct]
  have hsum :
      ∑ j : Fin N, t N i j * (a (j.val + 1) : ℚ) =
        ∑ j ∈ Finset.range N,
          if j ≤ i.val ∧ i.val ≤ 2 * j then
            (1 / (((i.val + 2) / 2 : ℕ) : ℚ)) * (a (j + 1) : ℚ)
          else 0 := by
    rw [Finset.sum_fin_eq_sum_range]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjN : j < N := Finset.mem_range.mp hj
    simp only [hjN, dif_pos, t]
    split_ifs <;> simp
  rw [hsum, ← Finset.sum_filter]
  have hfilter :
      (Finset.range N).filter (fun j => j ≤ i.val ∧ i.val ≤ 2 * j) =
        Finset.Icc ((i.val + 1) / 2) i.val := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    have hiN : i.val < N := i.isLt
    omega
  rw [hfilter, ← Finset.mul_sum]
  have hcast :
      (∑ j ∈ Finset.Icc ((i.val + 1) / 2) i.val, (a (j + 1) : ℚ)) =
        ((((i.val + 2) / 2 : ℕ) : ℚ)) ^ 2 := by
    exact_mod_cast sum_a_Icc i.val
  rw [hcast]
  have hne : ((((i.val + 2) / 2 : ℕ) : ℚ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hne]

private lemma main_proof : ∀ n : ℕ,
    (a (n + 1) : ℚ) = ∑ k ∈ Finset.range (n + 1), A127793 n k * (((k + 2) / 2 : ℕ) : ℚ) := by
  intro n
  have h := congrArg (Matrix.mulVec (t (n + 1))⁻¹) (t_mulVec_a (n + 1))
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _
    (isUnit_iff_ne_zero.mpr (t_det_ne_zero _)), Matrix.one_mulVec] at h
  have he := congrFun h ⟨n, Nat.lt_succ_self n⟩
  rw [Matrix.mulVec, dotProduct, Finset.sum_fin_eq_sum_range] at he
  exact he.trans (Finset.sum_congr rfl fun k hk => by
    have hkn := Finset.mem_range.mp hk
    simp [A127793, Nat.le_of_lt_succ hkn, hkn])

end OMA.Proof_oeis_a000265

theorem OMA.solution : type_of% @OMA.S_oeis_a000265.main :=
  OMA.Proof_oeis_a000265.main_proof
