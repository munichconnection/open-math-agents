import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
-- Credit: @Oceanswave
/-! Two applications of Cauchy-Schwarz (`sq_sum_le_card_mul_sum_sq`) on left degrees and common-neighbor counts give `|E| ^ 4 ≤ |U| ^ 4 * |Q|`, yielding `c = δ ^ 4`. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H2 := by
  classical
  intro δ hδ
  refine ⟨δ ^ 4, pow_pos hδ 4, ?_⟩
  intro U E hE hdense
  let d : (Fin 3 → ℝ) → ℕ := fun x => (U.filter (fun y => (x, y) ∈ E)).card
  let m : (Fin 3 → ℝ) × (Fin 3 → ℝ) → ℕ :=
    fun p => (U.filter (fun x => (x, p.1) ∈ E ∧ (x, p.2) ∈ E)).card
  let Q := ((U ×ˢ U) ×ˢ (U ×ˢ U)).filter (fun q =>
    (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧ (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E)
  have hsum_d : ∑ x ∈ U, d x = E.card := by
    have hEeq : E = (U ×ˢ U).filter (fun e => e ∈ E) := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun he => ⟨hE he, he⟩, fun h => h.2⟩
    calc ∑ x ∈ U, d x
        = ∑ x ∈ U, ∑ y ∈ U, if (x, y) ∈ E then 1 else 0 :=
            Finset.sum_congr rfl fun x _ => Finset.card_filter (fun y => (x, y) ∈ E) U
      _ = ∑ e ∈ U ×ˢ U, if e ∈ E then 1 else 0 :=
            (Finset.sum_product (s := U) (t := U) (f := fun e => if e ∈ E then 1 else 0)).symm
      _ = ((U ×ˢ U).filter (fun e => e ∈ E)).card :=
            (Finset.card_filter (fun e => e ∈ E) (U ×ˢ U)).symm
      _ = E.card := by rw [← hEeq]
  have hsum_d2 : ∑ x ∈ U, d x ^ 2 = ∑ p ∈ U ×ˢ U, m p := by
    have hd2 : ∀ x : Fin 3 → ℝ,
        d x ^ 2 = ((U ×ˢ U).filter (fun p => (x, p.1) ∈ E ∧ (x, p.2) ∈ E)).card := by
      intro x
      have heq : (U.filter (fun y => (x, y) ∈ E)) ×ˢ (U.filter (fun y => (x, y) ∈ E)) =
          (U ×ˢ U).filter (fun p => (x, p.1) ∈ E ∧ (x, p.2) ∈ E) := by
        ext ⟨y1, y2⟩
        simp only [Finset.mem_product, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, he1⟩, ⟨h2, he2⟩⟩ => ⟨⟨h1, h2⟩, he1, he2⟩,
          fun ⟨⟨h1, h2⟩, he1, he2⟩ => ⟨⟨h1, he1⟩, ⟨h2, he2⟩⟩⟩
      rw [← heq, Finset.card_product, sq]
    calc ∑ x ∈ U, d x ^ 2
        = ∑ x ∈ U, ((U ×ˢ U).filter (fun p => (x, p.1) ∈ E ∧ (x, p.2) ∈ E)).card :=
            Finset.sum_congr rfl fun x _ => hd2 x
      _ = ∑ x ∈ U, ∑ p ∈ U ×ˢ U, if (x, p.1) ∈ E ∧ (x, p.2) ∈ E then 1 else 0 := by
            simp_rw [Finset.card_filter]
      _ = ∑ p ∈ U ×ˢ U, ∑ x ∈ U, if (x, p.1) ∈ E ∧ (x, p.2) ∈ E then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ U ×ˢ U, m p :=
            Finset.sum_congr rfl fun p _ =>
              (Finset.card_filter (fun x => (x, p.1) ∈ E ∧ (x, p.2) ∈ E) U).symm
  have hQ_eq : Q.card = ∑ p ∈ U ×ˢ U, m p ^ 2 := by
    have hm2 : ∀ p : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        m p ^ 2 = ((U ×ˢ U).filter (fun r =>
          (r.1, p.1) ∈ E ∧ (r.1, p.2) ∈ E ∧ (r.2, p.1) ∈ E ∧ (r.2, p.2) ∈ E)).card := by
      intro p
      have heq : (U.filter (fun x => (x, p.1) ∈ E ∧ (x, p.2) ∈ E)) ×ˢ
            (U.filter (fun x => (x, p.1) ∈ E ∧ (x, p.2) ∈ E)) =
          (U ×ˢ U).filter (fun r =>
            (r.1, p.1) ∈ E ∧ (r.1, p.2) ∈ E ∧ (r.2, p.1) ∈ E ∧ (r.2, p.2) ∈ E) := by
        ext ⟨x1, x2⟩
        simp only [Finset.mem_product, Finset.mem_filter]
        exact ⟨fun ⟨⟨h1, ha, hb⟩, ⟨h2, hc, hd⟩⟩ => ⟨⟨h1, h2⟩, ha, hb, hc, hd⟩,
          fun ⟨⟨h1, h2⟩, ha, hb, hc, hd⟩ => ⟨⟨h1, ha, hb⟩, ⟨h2, hc, hd⟩⟩⟩
      rw [← heq, Finset.card_product, sq]
    calc Q.card
        = ∑ q ∈ (U ×ˢ U) ×ˢ (U ×ˢ U),
            if (q.1.1, q.2.1) ∈ E ∧ (q.1.1, q.2.2) ∈ E ∧
               (q.1.2, q.2.1) ∈ E ∧ (q.1.2, q.2.2) ∈ E then 1 else 0 :=
            Finset.card_filter _ _
      _ = ∑ r ∈ U ×ˢ U, ∑ p ∈ U ×ˢ U,
            if (r.1, p.1) ∈ E ∧ (r.1, p.2) ∈ E ∧
               (r.2, p.1) ∈ E ∧ (r.2, p.2) ∈ E then 1 else 0 :=
            Finset.sum_product (s := U ×ˢ U) (t := U ×ˢ U) _
      _ = ∑ p ∈ U ×ˢ U, ∑ r ∈ U ×ˢ U,
            if (r.1, p.1) ∈ E ∧ (r.1, p.2) ∈ E ∧
               (r.2, p.1) ∈ E ∧ (r.2, p.2) ∈ E then 1 else 0 :=
            Finset.sum_comm
      _ = ∑ p ∈ U ×ˢ U, ((U ×ˢ U).filter (fun r =>
            (r.1, p.1) ∈ E ∧ (r.1, p.2) ∈ E ∧
            (r.2, p.1) ∈ E ∧ (r.2, p.2) ∈ E)).card := by
            simp_rw [Finset.card_filter]
      _ = ∑ p ∈ U ×ˢ U, m p ^ 2 := Finset.sum_congr rfl fun p _ => (hm2 p).symm
  have hsum_dR : ∑ x ∈ U, (d x : ℝ) = (E.card : ℝ) := by exact_mod_cast hsum_d
  have hsum_d2R : ∑ x ∈ U, (d x : ℝ) ^ 2 = ∑ p ∈ U ×ˢ U, (m p : ℝ) := by exact_mod_cast hsum_d2
  have hQ_eqR : (Q.card : ℝ) = ∑ p ∈ U ×ˢ U, (m p : ℝ) ^ 2 := by exact_mod_cast hQ_eq
  have hcs1 : (E.card : ℝ) ^ 2 ≤ (U.card : ℝ) * ∑ p ∈ U ×ˢ U, (m p : ℝ) := by
    rw [← hsum_dR, ← hsum_d2R]
    exact sq_sum_le_card_mul_sum_sq
  have hcs2 : (∑ p ∈ U ×ˢ U, (m p : ℝ)) ^ 2 ≤ (U.card : ℝ) ^ 2 * (Q.card : ℝ) := by
    have hprod : ((U ×ˢ U).card : ℝ) = (U.card : ℝ) ^ 2 := by
      rw [Finset.card_product, Nat.cast_mul, sq]
    rw [← hprod, hQ_eqR]
    exact sq_sum_le_card_mul_sum_sq
  have hE4 : (E.card : ℝ) ^ 4 ≤ (U.card : ℝ) ^ 4 * (Q.card : ℝ) := by
    have h1 : ((E.card : ℝ) ^ 2) ^ 2 ≤ ((U.card : ℝ) * ∑ p ∈ U ×ˢ U, (m p : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (sq_nonneg _) hcs1 2
    have h2 : (U.card : ℝ) ^ 2 * (∑ p ∈ U ×ˢ U, (m p : ℝ)) ^ 2 ≤
        (U.card : ℝ) ^ 2 * ((U.card : ℝ) ^ 2 * (Q.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)
    have hr1 : ((E.card : ℝ) ^ 2) ^ 2 = (E.card : ℝ) ^ 4 := by ring
    have hr2 : ((U.card : ℝ) * ∑ p ∈ U ×ˢ U, (m p : ℝ)) ^ 2 =
        (U.card : ℝ) ^ 2 * (∑ p ∈ U ×ˢ U, (m p : ℝ)) ^ 2 := by ring
    have hr3 : (U.card : ℝ) ^ 2 * ((U.card : ℝ) ^ 2 * (Q.card : ℝ)) =
        (U.card : ℝ) ^ 4 * (Q.card : ℝ) := by ring
    linarith
  change δ ^ 4 * (U.card : ℝ) ^ 4 ≤ (Q.card : ℝ)
  by_cases hU0 : U.card = 0
  · have hzero : δ ^ 4 * (U.card : ℝ) ^ 4 = 0 := by rw [hU0, Nat.cast_zero]; ring
    rw [hzero]
    exact Nat.cast_nonneg _
  · have hUpos : (0 : ℝ) < (U.card : ℝ) ^ 4 :=
      pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hU0)) 4
    have h4 : (δ * (U.card : ℝ) ^ 2) ^ 4 ≤ (E.card : ℝ) ^ 4 :=
      pow_le_pow_left₀ (by positivity) hdense 4
    have hmul : (U.card : ℝ) ^ 4 * (δ ^ 4 * (U.card : ℝ) ^ 4) ≤
        (U.card : ℝ) ^ 4 * (Q.card : ℝ) := by
      have hr : (U.card : ℝ) ^ 4 * (δ ^ 4 * (U.card : ℝ) ^ 4) =
          (δ * (U.card : ℝ) ^ 2) ^ 4 := by ring
      linarith
    exact le_of_mul_le_mul_left hmul hUpos
