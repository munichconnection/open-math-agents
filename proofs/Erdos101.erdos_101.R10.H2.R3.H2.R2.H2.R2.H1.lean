import OMAReductions.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2
-- Credit: @Oceanswave
/-! Stereographic projection is injective on `S² \ {(0, 0, 1)}`, so two distinct projected points determine at most one half-circle normalized line; mapping each `n ∈ D` to its outer-strip endpoints `(e1, e2)` is injective on `D`. -/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R10_H2_R3_H2_R2_H2_R2.H1 := by
  classical
  intro U D hU _hcap hD t cut hcut hht
  let height : (Fin 3 → ℝ) → ℝ := fun u => (u 0 + t * u 1) / (1 - u 2)
  let inc : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Prop :=
    fun n u => n 0 * u 0 + n 1 * u 1 + n 2 * (1 - u 2) = 0
  have huniq : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∀ n ∈ D, ∀ m ∈ D,
      inc n u → inc n v → inc m u → inc m v → n = m := by
    intro u hu v hv huv n hn m hm hnu0 hnv0 hmu0 hmv0
    obtain ⟨hu_sq, hu2⟩ := hU u hu
    obtain ⟨hv_sq, hv2⟩ := hU v hv
    have hdu : 0 < 1 - u 2 := by linarith
    have hdv : 0 < 1 - v 2 := by linarith
    let xu : ℝ := u 0 / (1 - u 2)
    let yu : ℝ := u 1 / (1 - u 2)
    let xv : ℝ := v 0 / (1 - v 2)
    let yv : ℝ := v 1 / (1 - v 2)
    have hxu : xu * (1 - u 2) = u 0 := div_mul_cancel₀ _ hdu.ne'
    have hyu : yu * (1 - u 2) = u 1 := div_mul_cancel₀ _ hdu.ne'
    have hxv : xv * (1 - v 2) = v 0 := div_mul_cancel₀ _ hdv.ne'
    have hyv : yv * (1 - v 2) = v 1 := div_mul_cancel₀ _ hdv.ne'
    have hproj_ne : ¬ (xu = xv ∧ yu = yv) := by
      rintro ⟨hx_eq, hy_eq⟩
      have hru : (xu ^ 2 + yu ^ 2) * (1 - u 2) ^ 2 = (1 - u 2) * (1 + u 2) := by
        have h1 : (xu ^ 2 + yu ^ 2) * (1 - u 2) ^ 2 =
            (xu * (1 - u 2)) ^ 2 + (yu * (1 - u 2)) ^ 2 := by ring
        rw [h1, hxu, hyu]
        have h2 : u 0 ^ 2 + u 1 ^ 2 = 1 - u 2 ^ 2 := by linarith
        rw [h2]
        ring
      have hrv : (xv ^ 2 + yv ^ 2) * (1 - v 2) ^ 2 = (1 - v 2) * (1 + v 2) := by
        have h1 : (xv ^ 2 + yv ^ 2) * (1 - v 2) ^ 2 =
            (xv * (1 - v 2)) ^ 2 + (yv * (1 - v 2)) ^ 2 := by ring
        rw [h1, hxv, hyv]
        have h2 : v 0 ^ 2 + v 1 ^ 2 = 1 - v 2 ^ 2 := by linarith
        rw [h2]
        ring
      have hru' : (xu ^ 2 + yu ^ 2) * (1 - u 2) = 1 + u 2 := by
        refine mul_right_cancel₀ hdu.ne' ?_
        have h1 : ((xu ^ 2 + yu ^ 2) * (1 - u 2)) * (1 - u 2) =
            (xu ^ 2 + yu ^ 2) * (1 - u 2) ^ 2 := by ring
        have h2 : (1 + u 2) * (1 - u 2) = (1 - u 2) * (1 + u 2) := by ring
        linarith
      have hrv' : (xv ^ 2 + yv ^ 2) * (1 - v 2) = 1 + v 2 := by
        refine mul_right_cancel₀ hdv.ne' ?_
        have h1 : ((xv ^ 2 + yv ^ 2) * (1 - v 2)) * (1 - v 2) =
            (xv ^ 2 + yv ^ 2) * (1 - v 2) ^ 2 := by ring
        have h2 : (1 + v 2) * (1 - v 2) = (1 - v 2) * (1 + v 2) := by ring
        linarith
      rw [hx_eq, hy_eq] at hru'
      have hprod0 : (xv ^ 2 + yv ^ 2 + 1) * (u 2 - v 2) = 0 := by
        have hring : (xv ^ 2 + yv ^ 2 + 1) * (u 2 - v 2) =
            ((xv ^ 2 + yv ^ 2) * (1 - v 2) - (1 + v 2)) -
              ((xv ^ 2 + yv ^ 2) * (1 - u 2) - (1 + u 2)) := by ring
        linarith
      have hrpos : 0 < xv ^ 2 + yv ^ 2 + 1 := by positivity
      have hu2_eq : u 2 = v 2 :=
        sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left hrpos.ne')
      have hu0_eq : u 0 = v 0 := by rw [← hxu, ← hxv, hx_eq, hu2_eq]
      have hu1_eq : u 1 = v 1 := by rw [← hyu, ← hyv, hy_eq, hu2_eq]
      apply huv
      funext i
      fin_cases i
      · exact hu0_eq
      · exact hu1_eq
      · exact hu2_eq
    have haff : ∀ (k : Fin 3 → ℝ),
        (inc k u → k 0 * xu + k 1 * yu + k 2 = 0) ∧
        (inc k v → k 0 * xv + k 1 * yv + k 2 = 0) := by
      intro k
      constructor
      · intro hku
        have hmul : (k 0 * xu + k 1 * yu + k 2) * (1 - u 2) = 0 := by
          have h1 : (k 0 * xu + k 1 * yu + k 2) * (1 - u 2) =
              k 0 * (xu * (1 - u 2)) + k 1 * (yu * (1 - u 2)) + k 2 * (1 - u 2) := by ring
          rw [h1, hxu, hyu]
          exact hku
        exact (mul_eq_zero.mp hmul).resolve_right hdu.ne'
      · intro hkv
        have hmul : (k 0 * xv + k 1 * yv + k 2) * (1 - v 2) = 0 := by
          have h1 : (k 0 * xv + k 1 * yv + k 2) * (1 - v 2) =
              k 0 * (xv * (1 - v 2)) + k 1 * (yv * (1 - v 2)) + k 2 * (1 - v 2) := by ring
          rw [h1, hxv, hyv]
          exact hkv
        exact (mul_eq_zero.mp hmul).resolve_right hdv.ne'
    have hnu : n 0 * xu + n 1 * yu + n 2 = 0 := (haff n).1 hnu0
    have hnv : n 0 * xv + n 1 * yv + n 2 = 0 := (haff n).2 hnv0
    have hmu : m 0 * xu + m 1 * yu + m 2 = 0 := (haff m).1 hmu0
    have hmv : m 0 * xv + m 1 * yv + m 2 = 0 := (haff m).2 hmv0
    have hndiff : n 0 * (xu - xv) + n 1 * (yu - yv) = 0 := by linarith
    have hmdiff : m 0 * (xu - xv) + m 1 * (yu - yv) = 0 := by linarith
    have hdet : n 0 * m 1 - n 1 * m 0 = 0 := by
      by_cases hx : xu = xv
      · have hy : yu ≠ yv := fun hy => hproj_ne ⟨hx, hy⟩
        have hmul : (n 0 * m 1 - n 1 * m 0) * (yu - yv) = 0 := by
          have h1 : (n 0 * m 1 - n 1 * m 0) * (yu - yv) =
              n 0 * (m 0 * (xu - xv) + m 1 * (yu - yv)) -
                m 0 * (n 0 * (xu - xv) + n 1 * (yu - yv)) := by ring
          rw [h1, hmdiff, hndiff]
          ring
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hy)
      · have hmul : (n 0 * m 1 - n 1 * m 0) * (xu - xv) = 0 := by
          have h1 : (n 0 * m 1 - n 1 * m 0) * (xu - xv) =
              m 1 * (n 0 * (xu - xv) + n 1 * (yu - yv)) -
                n 1 * (m 0 * (xu - xv) + m 1 * (yu - yv)) := by ring
          rw [h1, hndiff, hmdiff]
          ring
        exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hx)
    have hn_unit : n 0 ^ 2 + n 1 ^ 2 = 1 := (hD n hn).1.1
    have hn_pos : 0 < n 0 ∨ (n 0 = 0 ∧ 0 < n 1) := (hD n hn).1.2
    have hm_unit : m 0 ^ 2 + m 1 ^ 2 = 1 := (hD m hm).1.1
    have hm_pos : 0 < m 0 ∨ (m 0 = 0 ∧ 0 < m 1) := (hD m hm).1.2
    have hdot_sq : (n 0 * m 0 + n 1 * m 1) ^ 2 = 1 := by
      have hlag : (n 0 * m 0 + n 1 * m 1) ^ 2 + (n 0 * m 1 - n 1 * m 0) ^ 2 =
          (n 0 ^ 2 + n 1 ^ 2) * (m 0 ^ 2 + m 1 ^ 2) := by ring
      rw [hdet, hn_unit, hm_unit] at hlag
      linarith
    have hdot_fac : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) = 0 := by
      have h1 : (n 0 * m 0 + n 1 * m 1 - 1) * (n 0 * m 0 + n 1 * m 1 + 1) =
          (n 0 * m 0 + n 1 * m 1) ^ 2 - 1 := by ring
      linarith
    have hdot1 : n 0 * m 0 + n 1 * m 1 = 1 := by
      rcases mul_eq_zero.mp hdot_fac with hpos1 | hneg1
      · linarith
      · exfalso
        have hsum_sq : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 = 0 := by
          have h1 : (n 0 + m 0) ^ 2 + (n 1 + m 1) ^ 2 =
              (n 0 ^ 2 + n 1 ^ 2) + (m 0 ^ 2 + m 1 ^ 2) + 2 * (n 0 * m 0 + n 1 * m 1) := by ring
          linarith
        have h0 : n 0 + m 0 = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)])
        have h1 : n 1 + m 1 = 0 :=
          sq_eq_zero_iff.mp (by linarith [sq_nonneg (n 0 + m 0), sq_nonneg (n 1 + m 1)])
        rcases hn_pos with hn0 | ⟨hn0, hn1⟩ <;> rcases hm_pos with hm0 | ⟨hm0, hm1⟩ <;> linarith
    have hdiff_sq : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 = 0 := by
      have h1 : (n 0 - m 0) ^ 2 + (n 1 - m 1) ^ 2 =
          (n 0 ^ 2 + n 1 ^ 2) + (m 0 ^ 2 + m 1 ^ 2) - 2 * (n 0 * m 0 + n 1 * m 1) := by ring
      linarith
    have hn0_eq : n 0 = m 0 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]))
    have hn1_eq : n 1 = m 1 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg (n 0 - m 0), sq_nonneg (n 1 - m 1)]))
    have hn2_eq : n 2 = m 2 := by
      rw [hn0_eq, hn1_eq] at hnu
      linarith
    funext i
    fin_cases i
    · exact hn0_eq
    · exact hn1_eq
    · exact hn2_eq
  have hpair_ex : ∀ n ∈ D,
      ∃ e : (Fin 3 → ℝ) × (Fin 3 → ℝ),
        e.1 ∈ U ∧ e.2 ∈ U ∧ height e.1 < cut 0 ∧ cut 2 ≤ height e.2 ∧ inc n e.1 ∧ inc n e.2 := by
    intro n hn
    have h0pos : 0 < (U.filter (fun u => inc n u ∧ height u < cut 0)).card := by
      have h0eq : (U.filter (fun u => inc n u ∧ height u < cut 0)).card = 1 := hht n hn 0
      omega
    obtain ⟨u₁, hu₁⟩ := Finset.card_pos.mp h0pos
    obtain ⟨hu₁U, hinc₁, hlt₁⟩ := Finset.mem_filter.mp hu₁
    let Fall := U.filter (fun u => inc n u)
    let F2 := U.filter (fun u => inc n u ∧ height u < cut 2)
    have hF2sub : F2 ⊆ Fall := by
      intro u hu
      have h := Finset.mem_filter.mp hu
      exact Finset.mem_filter.mpr ⟨h.1, h.2.1⟩
    have hdiff_pos : 0 < (Fall \ F2).card := by
      have hsplit : (Fall \ F2).card + F2.card = Fall.card :=
        Finset.card_sdiff_add_card_eq_card hF2sub
      have hFall4 : Fall.card = 4 := (hD n hn).2
      have hF23 : F2.card = 3 := hht n hn 2
      omega
    obtain ⟨u₂, hu₂⟩ := Finset.card_pos.mp hdiff_pos
    obtain ⟨hu₂Fall, hu₂not⟩ := Finset.mem_sdiff.mp hu₂
    obtain ⟨hu₂U, hinc₂⟩ := Finset.mem_filter.mp hu₂Fall
    have hge₂ : cut 2 ≤ height u₂ := le_of_not_gt fun hlt =>
      hu₂not (Finset.mem_filter.mpr ⟨hu₂U, hinc₂, hlt⟩)
    exact ⟨(u₁, u₂), hu₁U, hu₂U, hlt₁, hge₂, hinc₁, hinc₂⟩
  let ep : (Fin 3 → ℝ) → (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
    fun n => if h : n ∈ D then (hpair_ex n h).choose else (0, 0)
  have hep : ∀ n ∈ D, (ep n).1 ∈ U ∧ (ep n).2 ∈ U ∧
      height (ep n).1 < cut 0 ∧ cut 2 ≤ height (ep n).2 ∧ inc n (ep n).1 ∧ inc n (ep n).2 := by
    intro n hn
    dsimp only [ep]
    rw [dif_pos hn]
    exact (hpair_ex n hn).choose_spec
  let E : Finset ((Fin 3 → ℝ) × (Fin 3 → ℝ)) := D.image ep
  have hep_inj : Set.InjOn ep D := by
    intro n hn m hm hEq
    have hnD : n ∈ D := Finset.mem_coe.mp hn
    have hmD : m ∈ D := Finset.mem_coe.mp hm
    have hpn := hep n hnD
    have hpm := hep m hmD
    have hcut02 : cut 0 < cut 2 := hcut (by decide : (0 : Fin 3) < 2)
    have hne : (ep n).1 ≠ (ep n).2 := fun h => by
      have hlt : height (ep n).1 < height (ep n).2 := by linarith [hpn.2.2.1, hpn.2.2.2.1, hcut02]
      rw [h] at hlt
      exact lt_irrefl _ hlt
    have hmu : inc m (ep n).1 := by rw [hEq]; exact hpm.2.2.2.2.1
    have hmv : inc m (ep n).2 := by rw [hEq]; exact hpm.2.2.2.2.2
    exact huniq (ep n).1 hpn.1 (ep n).2 hpn.2.1 hne n hnD m hmD
      hpn.2.2.2.2.1 hpn.2.2.2.2.2 hmu hmv
  have hEcard : E.card = D.card := Finset.card_image_of_injOn hep_inj
  refine ⟨E, ?_, le_of_eq hEcard.symm, ?_⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    exact Finset.mem_product.mpr ⟨(hep n hn).1, (hep n hn).2.1⟩
  · intro e he
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp he
    have hp := hep n hn
    exact ⟨n, hn, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
