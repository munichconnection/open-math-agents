import OMAStatements.S_mo_194075

/-!
# Proof of MO 194075: Specht module as the unique common constituent of `M^λ` and `N^λ`

Proof outline:
1. Establish elementary identities for the row symmetrizer `a_T`, column antisymmetrizer `b_T`,
   and Young symmetrizer `c_T = a_T * b_T` in `ℚ[S_n]`, including `(c_T).coeff 1 = 1` from
   `R_T ∩ C_T = {1}`.
2. Prove the Von Neumann / Young dichotomy lemma by strong induction on rows using `T.antitone`:
   every `g ∈ S_n` either factors as `g = p * q` (`p ∈ R_T, q ∈ C_T`) or admits distinct `x, y`
   in the same row of `T` with `g⁻¹ x, g⁻¹ y` in the same column of `T`. Deduce
   `a_T * x * b_T ∈ ℚ • c_T` for all `x ∈ ℚ[S_n]`.
3. Compute the trace of right multiplication by `c_T` (`= n! ≠ 0`) and apply
   `LinearMap.isNilpotent_trace_of_isNilpotent` to prove `c_T ^ 2 = κ • c_T` with `κ ≠ 0`,
   yielding the nonzero idempotent `e_T = κ⁻¹ • c_T` generating `S^λ = A e_T`.
4. Using the positive-definite involution `starA (∑ c_g g) = ∑ c_g g⁻¹` and the `G`-invariant
   inner product `qInner x y = (starA x * y).coeff 1`, prove Maschke orthogonal complementation
   for left `A`-submodules of `A` and deduce irreducibility of `S^λ`.
5. Construct the canonical intertwiner `Φ : M^λ → N^λ` (`x ↦ x * b_T`, image `S^λ`), prove
   `dim_ℚ Hom_A(M^λ, N^λ) = 1`, establish direct-summand retractions and multiplicity `1` of
   `S^λ` in both `M^λ` and `N^λ`, and prove that `S^λ` is the unique simple `A`-module occurring
   in both `M^λ` and `N^λ`.
-/

namespace OMA.P_mo_194075

open OMA.S_mo_194075
open scoped Classical

private abbrev G (n : ℕ) := Equiv.Perm (Fin n)
private abbrev A (n : ℕ) := MonoidAlgebra ℚ (G n)

private noncomputable def rowFinset {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ rowSubgroup T)

private noncomputable def colFinset {n : ℕ} (T : YoungTableau n) : Finset (G n) :=
  Finset.univ.filter (fun g : G n => g ∈ colSubgroup T)

private lemma mem_rowFinset {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ rowFinset T ↔ g ∈ rowSubgroup T := by
  simp [rowFinset]

private lemma mem_colFinset {n : ℕ} (T : YoungTableau n) {g : G n} :
    g ∈ colFinset T ↔ g ∈ colSubgroup T := by
  simp [colFinset]

private lemma rowSymm_eq {n : ℕ} (T : YoungTableau n) :
    rowSymm T = ∑ p ∈ rowFinset T, MonoidAlgebra.single p (1 : ℚ) := by
  unfold rowSymm rowFinset
  congr 1

private lemma colAntiSymm_eq {n : ℕ} (T : YoungTableau n) :
    colAntiSymm T = ∑ q ∈ colFinset T, MonoidAlgebra.single q (Equiv.Perm.sign q : ℚ) := by
  unfold colAntiSymm colFinset
  congr 1

private lemma single_coeff {n : ℕ} (a a' : G n) (b : ℚ) :
    (MonoidAlgebra.single a b).coeff a' = if a = a' then b else 0 :=
  Finsupp.single_apply

private lemma sum_single_coeff {n : ℕ} (x : A n) :
    x = ∑ g : G n, MonoidAlgebra.single g (x.coeff g) := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, single_coeff]
  rw [Finset.sum_eq_single h]
  · simp
  · intro g _ hgh; simp [hgh]
  · intro hh; exact False.elim (hh (Finset.mem_univ h))

/-! ### Section 1: Basic identities for `rowSymm`, `colAntiSymm`, and `youngSymm` -/

private lemma single_mul_rowSymm {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T := by
  rw [rowSymm_eq, Finset.mul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => p * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem hp ((mem_rowFinset T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨p⁻¹ * r, (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((rowSubgroup T).inv_mem hp)
      ((mem_rowFinset T).mp hr)), by simp⟩
  · intro _ _; rfl

private lemma rowSymm_mul_single {n : ℕ} (T : YoungTableau n) {p : G n} (hp : p ∈ rowSubgroup T) :
    rowSymm T * MonoidAlgebra.single p (1 : ℚ) = rowSymm T := by
  rw [rowSymm_eq, Finset.sum_mul]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul]
  refine Finset.sum_bij (fun r _ => r * p) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((mem_rowFinset T).mp hr) hp)
  · intro r₁ _ r₂ _ h
    exact mul_right_cancel h
  · intro r hr
    refine ⟨r * p⁻¹, (mem_rowFinset T).mpr ((rowSubgroup T).mul_mem ((mem_rowFinset T).mp hr)
      ((rowSubgroup T).inv_mem hp)), by simp⟩
  · intro _ _; rfl

private lemma sign_mul_sign_self {n : ℕ} (q : G n) :
    ((Equiv.Perm.sign q : ℤ) : ℚ) * ((Equiv.Perm.sign q : ℤ) : ℚ) = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign q) with h | h <;> simp [h]

private lemma single_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) {q : G n} (hq : q ∈ colSubgroup T) :
    MonoidAlgebra.single q (1 : ℚ) * colAntiSymm T =
      ((Equiv.Perm.sign q : ℤ) : ℚ) • colAntiSymm T := by
  rw [colAntiSymm_eq, Finset.mul_sum, Finset.smul_sum]
  simp_rw [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single, smul_eq_mul]
  refine Finset.sum_bij (fun r _ => q * r) ?_ ?_ ?_ ?_
  · intro r hr
    exact (mem_colFinset T).mpr ((colSubgroup T).mul_mem hq ((mem_colFinset T).mp hr))
  · intro r₁ _ r₂ _ h
    exact mul_left_cancel h
  · intro r hr
    refine ⟨q⁻¹ * r, (mem_colFinset T).mpr ((colSubgroup T).mul_mem ((colSubgroup T).inv_mem hq)
      ((mem_colFinset T).mp hr)), by simp⟩
  · intro r _
    congr 1
    rw [map_mul, Units.val_mul, Int.cast_mul, ← mul_assoc, sign_mul_sign_self, one_mul]

private lemma rowSymm_mul_rowSymm {n : ℕ} (T : YoungTableau n) :
    rowSymm T * rowSymm T = ((rowFinset T).card : ℚ) • rowSymm T := by
  conv_lhs => arg 1; rw [rowSymm_eq]
  rw [Finset.sum_mul]
  have hterm : ∀ p ∈ rowFinset T, MonoidAlgebra.single p (1 : ℚ) * rowSymm T = rowSymm T :=
    fun p hp => single_mul_rowSymm T ((mem_rowFinset T).mp hp)
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℚ]

private lemma rowFinset_card_pos {n : ℕ} (T : YoungTableau n) : 0 < (rowFinset T).card :=
  Finset.card_pos.mpr ⟨1, (mem_rowFinset T).mpr (rowSubgroup T).one_mem⟩

private lemma eq_one_of_mem_row_and_col {n : ℕ} (T : YoungTableau n) {g : G n}
    (hr : g ∈ rowSubgroup T) (hc : g ∈ colSubgroup T) : g = 1 := by
  ext1 x
  apply T.toEquiv.symm.injective
  apply Subtype.ext
  exact Prod.ext (hr x) (hc x)

private lemma youngSymm_coeff_one {n : ℕ} (T : YoungTableau n) :
    (rowSymm T * colAntiSymm T).coeff 1 = 1 := by
  rw [rowSymm_eq, colAntiSymm_eq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single, one_mul]
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_sum, single_coeff]
  rw [Finset.sum_eq_single (1 : G n)]
  · rw [Finset.sum_eq_single (1 : G n)]
    · simp
    · intro q _ hq1
      simp [hq1]
    · intro h1
      exact False.elim (h1 ((mem_colFinset T).mpr (colSubgroup T).one_mem))
  · intro p hp hp1
    refine Finset.sum_eq_zero fun q hq => ?_
    have hne : p * q ≠ 1 := by
      intro heq
      have hpq : p = q⁻¹ := eq_inv_of_mul_eq_one_left heq
      have hp_col : p ∈ colSubgroup T := hpq ▸ (colSubgroup T).inv_mem ((mem_colFinset T).mp hq)
      exact hp1 (eq_one_of_mem_row_and_col T ((mem_rowFinset T).mp hp) hp_col)
    simp [hne]
  · intro h1
    exact False.elim (h1 ((mem_rowFinset T).mpr (rowSubgroup T).one_mem))

private lemma youngSymm_ne_zero {n : ℕ} (T : YoungTableau n) :
    rowSymm T * colAntiSymm T ≠ 0 := by
  intro h0
  have h1 := youngSymm_coeff_one T
  rw [h0, MonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h1
  norm_num at h1

/-! ### Section 2: Von Neumann / Young dichotomy lemma -/

private lemma card_row_eq {n : ℕ} (T : YoungTableau n) (i : Fin T.numRows) :
    (Finset.univ.filter (fun x : Fin n => rowOf T x = i)).card = T.rowLen i := by
  let S := Finset.univ.filter (fun x : Fin n => rowOf T x = i)
  have hcard : S.card = (Finset.range (T.rowLen i)).card := by
    refine Finset.card_bij (fun x _ => colOf T x) ?_ ?_ ?_
    · intro x hx
      have hrow : rowOf T x = i := (Finset.mem_filter.mp hx).2
      rw [Finset.mem_range, ← hrow]
      exact (T.toEquiv.symm x).2
    · intro x₁ hx₁ x₂ hx₂ hcol
      have hr1 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
      have hr2 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      exact Prod.ext (hr1.trans hr2.symm) hcol
    · intro j hj
      have hj' : j < T.rowLen i := Finset.mem_range.mp hj
      refine ⟨T.toEquiv ⟨(i, j), hj'⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [rowOf]⟩
      · simp [colOf]
  simpa using hcard

private lemma young_dichotomy {n : ℕ} (T : YoungTableau n) (g : G n) :
    (∃ p ∈ rowSubgroup T, ∃ q ∈ colSubgroup T, g = p * q) ∨
    (∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)) := by
  by_cases hcoll : ∃ x y : Fin n, x ≠ y ∧ rowOf T x = rowOf T y ∧ colOf T (g⁻¹ x) = colOf T (g⁻¹ y)
  · exact Or.inr hcoll
  · left
    push Not at hcoll
    have hinj : ∀ x y : Fin n, rowOf T x = rowOf T y → colOf T (g⁻¹ x) = colOf T (g⁻¹ y) → x = y := by
      intro x y hr hc
      by_contra hne
      exact hcoll x y hne hr hc
    let Row : Fin T.numRows → Finset (Fin n) :=
      fun i => Finset.univ.filter (fun x : Fin n => rowOf T x = i)
    have hrow_img : ∀ (k : ℕ) (hk : k < T.numRows),
        (Row ⟨k, hk⟩).image (fun x => colOf T (g⁻¹ x)) = Finset.range (T.rowLen ⟨k, hk⟩) := by
      intro k
      induction k using Nat.strong_induction_on with
      | h k ih =>
        intro hk
        let i : Fin T.numRows := ⟨k, hk⟩
        have hsub : (Row i).image (fun x => colOf T (g⁻¹ x)) ⊆ Finset.range (T.rowLen i) := by
          intro c hc
          rw [Finset.mem_range]
          rcases Finset.mem_image.mp hc with ⟨x, hx, rfl⟩
          by_contra hge
          push Not at hge
          set c := colOf T (g⁻¹ x)
          let Col_c : Finset (Fin n) := Finset.univ.filter (fun y : Fin n => colOf T y = c)
          let R_lt : Finset (Fin T.numRows) :=
            Finset.univ.filter (fun r : Fin T.numRows => r < i ∧ c < T.rowLen r)
          have hcol_card : Col_c.card = R_lt.card := by
            refine Finset.card_bij (fun y _ => rowOf T y) ?_ ?_ ?_
            · intro y hy
              have hyc : colOf T y = c := (Finset.mem_filter.mp hy).2
              have hclt : c < T.rowLen (rowOf T y) := hyc ▸ (T.toEquiv.symm y).2
              have hrlt : rowOf T y < i := by
                by_contra hnot
                push Not at hnot
                have hanti : T.rowLen (rowOf T y) ≤ T.rowLen i := T.antitone hnot
                omega
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrlt, hclt⟩
            · intro y₁ hy₁ y₂ hy₂ hreq
              have hc1 : colOf T y₁ = c := (Finset.mem_filter.mp hy₁).2
              have hc2 : colOf T y₂ = c := (Finset.mem_filter.mp hy₂).2
              apply T.toEquiv.symm.injective
              apply Subtype.ext
              exact Prod.ext hreq (hc1.trans hc2.symm)
            · intro r hr
              have hclt : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
              refine ⟨T.toEquiv ⟨(r, c), hclt⟩, ?_, ?_⟩
              · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [colOf]⟩
              · simp [rowOf]
          have hex_z : ∀ r ∈ R_lt, ∃ z ∈ Row r, colOf T (g⁻¹ z) = c := by
            intro r hr
            have hlt : r.1 < k := (Finset.mem_filter.mp hr).2.1
            have hclt : c < T.rowLen r := (Finset.mem_filter.mp hr).2.2
            have himg_r := ih r.1 hlt r.2
            have hmem : c ∈ (Row r).image (fun z => colOf T (g⁻¹ z)) := by
              rw [show r = ⟨r.1, r.2⟩ from rfl, himg_r]
              exact Finset.mem_range.mpr hclt
            exact Finset.mem_image.mp hmem
          let zOf : Fin T.numRows → Fin n := fun r =>
            if hr : r ∈ R_lt then Classical.choose (hex_z r hr) else x
          have hz_mem : ∀ r (hr : r ∈ R_lt), zOf r ∈ Row r ∧ colOf T (g⁻¹ (zOf r)) = c := by
            intro r hr
            simp only [zOf, dif_pos hr]
            exact Classical.choose_spec (hex_z r hr)
          let S_img : Finset (Fin n) := R_lt.image (fun r => g⁻¹ (zOf r))
          have hS_card : S_img.card = R_lt.card := by
            refine Finset.card_image_of_injOn fun r₁ hr₁ r₂ hr₂ heq => ?_
            have hz_eq : zOf r₁ = zOf r₂ := g⁻¹.injective heq
            have hr1 : rowOf T (zOf r₁) = r₁ := (Finset.mem_filter.mp (hz_mem r₁ hr₁).1).2
            have hr2 : rowOf T (zOf r₂) = r₂ := (Finset.mem_filter.mp (hz_mem r₂ hr₂).1).2
            rw [← hr1, ← hr2, hz_eq]
          have hnot_mem : g⁻¹ x ∉ S_img := by
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨r, hr, heq⟩
            have hxz : zOf r = x := g⁻¹.injective heq
            have hrx : rowOf T x = i := (Finset.mem_filter.mp hx).2
            have hrz : rowOf T (zOf r) = r := (Finset.mem_filter.mp (hz_mem r hr).1).2
            have hrlt : r < i := (Finset.mem_filter.mp hr).2.1
            rw [hxz, hrx] at hrz
            exact hrlt.ne' hrz
          have hS_sub : insert (g⁻¹ x) S_img ⊆ Col_c := by
            intro y hy
            rcases Finset.mem_insert.mp hy with rfl | hyS
            · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
            · rcases Finset.mem_image.mp hyS with ⟨r, hr, rfl⟩
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hz_mem r hr).2⟩
          have hle := Finset.card_le_card hS_sub
          rw [Finset.card_insert_of_notMem hnot_mem, hS_card, ← hcol_card] at hle
          omega
        have hcard_eq : ((Row i).image (fun x => colOf T (g⁻¹ x))).card =
            (Finset.range (T.rowLen i)).card := by
          rw [Finset.card_image_of_injOn, Finset.card_range]
          · exact card_row_eq T i
          · intro x₁ hx₁ x₂ hx₂ hcol
            have hr1 : rowOf T x₁ = i := (Finset.mem_filter.mp hx₁).2
            have hr2 : rowOf T x₂ = i := (Finset.mem_filter.mp hx₂).2
            exact hinj x₁ x₂ (hr1.trans hr2.symm) hcol
        exact Finset.eq_of_subset_of_card_le hsub hcard_eq.ge
    have hex_p : ∀ x : Fin n, ∃ z : Fin n, rowOf T z = rowOf T x ∧ colOf T (g⁻¹ z) = colOf T x := by
      intro x
      have hcol_lt : colOf T x < T.rowLen (rowOf T x) := (T.toEquiv.symm x).2
      have himg := hrow_img (rowOf T x).1 (rowOf T x).2
      have hmem : colOf T x ∈ (Row (rowOf T x)).image (fun z => colOf T (g⁻¹ z)) := by
        rw [show rowOf T x = ⟨(rowOf T x).1, (rowOf T x).2⟩ from rfl, himg]
        exact Finset.mem_range.mpr hcol_lt
      rcases Finset.mem_image.mp hmem with ⟨z, hz, hzc⟩
      exact ⟨z, (Finset.mem_filter.mp hz).2, hzc⟩
    choose pFun hp_row hp_col using hex_p
    have hp_inj : Function.Injective pFun := by
      intro x y hxy
      apply T.toEquiv.symm.injective
      apply Subtype.ext
      refine Prod.ext ?_ ?_
      · change rowOf T x = rowOf T y
        rw [← hp_row x, ← hp_row y, hxy]
      · change colOf T x = colOf T y
        rw [← hp_col x, ← hp_col y, hxy]
    let p : G n := Equiv.ofBijective pFun (Finite.injective_iff_bijective.mp hp_inj)
    have hp_mem : p ∈ rowSubgroup T := fun x => hp_row x
    let q : G n := p⁻¹ * g
    have hq_inv : q⁻¹ ∈ colSubgroup T := by
      intro x
      have hrew : q⁻¹ x = g⁻¹ (p x) := by simp [q]
      rw [hrew]
      exact hp_col x
    have hq_mem : q ∈ colSubgroup T := by
      simpa using (colSubgroup T).inv_mem hq_inv
    exact ⟨p, hp_mem, q, hq_mem, by simp [q]⟩

private lemma rowSymm_mul_single_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) (g : G n) :
    ∃ c : ℚ, rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
      c • (rowSymm T * colAntiSymm T) := by
  rcases young_dichotomy T g with ⟨p, hp, q, hq, rfl⟩ | ⟨x, y, hxy, hrow, hcol⟩
  · refine ⟨((Equiv.Perm.sign q : ℤ) : ℚ), ?_⟩
    have hsplit : MonoidAlgebra.single (p * q) (1 : ℚ) =
        MonoidAlgebra.single p (1 : ℚ) * MonoidAlgebra.single q (1 : ℚ) := by
      rw [MonoidAlgebra.single_mul_single, one_mul]
    rw [hsplit, ← mul_assoc, rowSymm_mul_single T hp, mul_assoc,
      single_mul_colAntiSymm T hq, mul_smul_comm]
  · refine ⟨0, ?_⟩
    rw [zero_smul]
    let t : G n := Equiv.swap x y
    let s : G n := Equiv.swap (g⁻¹ x) (g⁻¹ y)
    have ht_row : t ∈ rowSubgroup T := by
      intro z
      by_cases hzx : z = x
      · subst hzx; simp [t, hrow]
      · by_cases hzy : z = y
        · subst hzy; simp [t, hrow]
        · simp [t, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have hs_col : s ∈ colSubgroup T := by
      intro z
      by_cases hzx : z = g⁻¹ x
      · subst hzx; simp only [s, Equiv.swap_apply_left]; exact hcol.symm
      · by_cases hzy : z = g⁻¹ y
        · subst hzy; simp only [s, Equiv.swap_apply_right]; exact hcol
        · simp only [s, Equiv.swap_apply_of_ne_of_ne hzx hzy]
    have htg : t * g = g * s := by
      ext1 z
      change Equiv.swap x y (g z) = g (Equiv.swap (g⁻¹ x) (g⁻¹ y) z)
      by_cases h1 : z = g⁻¹ x
      · subst h1; simp
      · by_cases h2 : z = g⁻¹ y
        · subst h2; simp
        · have h1' : g z ≠ x := fun h => h1 (by simp [← h])
          have h2' : g z ≠ y := fun h => h2 (by simp [← h])
          rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne h1' h2']
    have hs_sign : ((Equiv.Perm.sign s : ℤ) : ℚ) = -1 := by
      have hne : g⁻¹ x ≠ g⁻¹ y := fun h => hxy (g⁻¹.injective h)
      dsimp only [s]
      rw [Equiv.Perm.sign_swap hne]
      norm_num
    have hneg : rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T =
        -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
      have hgs : MonoidAlgebra.single (g * s) (1 : ℚ) =
          MonoidAlgebra.single g (1 : ℚ) * MonoidAlgebra.single s (1 : ℚ) := by
        rw [MonoidAlgebra.single_mul_single, one_mul]
      calc rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T
          = (rowSymm T * MonoidAlgebra.single t (1 : ℚ)) *
              MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T := by
            rw [rowSymm_mul_single T ht_row]
        _ = rowSymm T * (MonoidAlgebra.single t (1 : ℚ) * MonoidAlgebra.single g (1 : ℚ)) *
              colAntiSymm T := by simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single (t * g) (1 : ℚ) * colAntiSymm T := by
            rw [MonoidAlgebra.single_mul_single, one_mul]
        _ = rowSymm T * MonoidAlgebra.single (g * s) (1 : ℚ) * colAntiSymm T := by rw [htg]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              (MonoidAlgebra.single s (1 : ℚ) * colAntiSymm T) := by
            rw [hgs]; simp only [mul_assoc]
        _ = rowSymm T * MonoidAlgebra.single g (1 : ℚ) *
              ((-1 : ℚ) • colAntiSymm T) := by
            rw [single_mul_colAntiSymm T hs_col, hs_sign]
        _ = -(rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) := by
            rw [mul_smul_comm, neg_one_smul]
    have h2 : (2 : ℚ) • (rowSymm T * MonoidAlgebra.single g (1 : ℚ) * colAntiSymm T) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg
    exact (smul_eq_zero.mp h2).resolve_left (by norm_num)

private lemma rowSymm_mul_any_mul_colAntiSymm {n : ℕ} (T : YoungTableau n) (x : A n) :
    ∃ c : ℚ, rowSymm T * x * colAntiSymm T = c • (rowSymm T * colAntiSymm T) := by
  have hx : x = ∑ g : G n, (x.coeff g) • MonoidAlgebra.single g (1 : ℚ) := by
    conv_lhs => rw [sum_single_coeff x]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  choose coef hcoef using rowSymm_mul_single_mul_colAntiSymm T
  refine ⟨∑ g : G n, x.coeff g * coef g, ?_⟩
  conv_lhs => rw [hx]
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [mul_smul_comm, smul_mul_assoc, hcoef g, smul_smul]

/-! ### Section 3: Nonzero idempotent `e_T` via trace -/

private lemma youngSymm_sq_coeff_ne_zero {n : ℕ} (T : YoungTableau n) :
    ∃ κ : ℚ, κ ≠ 0 ∧ (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
  obtain ⟨κ, hκ⟩ := rowSymm_mul_any_mul_colAntiSymm T (colAntiSymm T * rowSymm T)
  have hsq : (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T) := by
    simpa only [mul_assoc] using hκ
  refine ⟨κ, ?_, hsq⟩
  intro hκ0
  rw [hκ0, zero_smul] at hsq
  let cT : A n := rowSymm T * colAntiSymm T
  let ρ : A n →ₗ[ℚ] A n :=
    { toFun := fun x => x * cT
      map_add' := fun x y => add_mul x y cT
      map_smul' := fun r x => by simp }
  have hnil : IsNilpotent ρ := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    change (x * cT) * cT = 0
    rw [mul_assoc, hsq, mul_zero]
  have htr0 : LinearMap.trace ℚ (A n) ρ = 0 :=
    (LinearMap.isNilpotent_trace_of_isNilpotent hnil).eq_zero
  let b : Module.Basis (G n) ℚ (A n) := MonoidAlgebra.basis (G n) ℚ
  have htr_val : LinearMap.trace ℚ (A n) ρ = (Fintype.card (G n) : ℚ) := by
    rw [LinearMap.trace_eq_matrix_trace ℚ b ρ, Matrix.trace]
    have hdiag : ∀ g : G n, (LinearMap.toMatrix b b ρ) g g = 1 := by
      intro g
      rw [LinearMap.toMatrix_apply]
      have hbg : b g = MonoidAlgebra.single g (1 : ℚ) := rfl
      have hrepr : ∀ z : A n, b.repr z g = z.coeff g := fun _ => rfl
      rw [hrepr, hbg]
      change (MonoidAlgebra.single g (1 : ℚ) * cT).coeff g = 1
      rw [MonoidAlgebra.coeff_single_mul_apply, one_mul, inv_mul_cancel]
      exact youngSymm_coeff_one T
    simp only [Matrix.diag_apply, hdiag, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_pos : (0 : ℚ) < (Fintype.card (G n) : ℚ) := Nat.cast_pos.mpr Fintype.card_pos
  linarith

/-! ### Section 4: Positive-definite involution and Maschke orthogonal complementation -/

private noncomputable def starA {n : ℕ} (x : A n) : A n :=
  ∑ g : G n, MonoidAlgebra.single g⁻¹ (x.coeff g)

private lemma starA_coeff {n : ℕ} (x : A n) (g : G n) : (starA x).coeff g = x.coeff g⁻¹ := by
  unfold starA
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, single_coeff]
  rw [Finset.sum_eq_single g⁻¹]
  · simp
  · intro h _ hne
    have : h⁻¹ ≠ g := fun heq => hne (by rw [← heq, inv_inv])
    simp [this]
  · intro h; exact False.elim (h (Finset.mem_univ _))

private lemma starA_starA {n : ℕ} (x : A n) : starA (starA x) = x := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [starA_coeff]

private lemma starA_add {n : ℕ} (x y : A n) : starA (x + y) = starA x + starA y := by
  apply MonoidAlgebra.coeff_injective
  ext g
  simp [starA_coeff]

private lemma starA_single {n : ℕ} (g : G n) (c : ℚ) :
    starA (MonoidAlgebra.single g c) = MonoidAlgebra.single g⁻¹ c := by
  apply MonoidAlgebra.coeff_injective
  ext h
  rw [starA_coeff, single_coeff, single_coeff]
  by_cases hgh : g = h⁻¹
  · subst hgh; simp
  · have : g⁻¹ ≠ h := fun heq => hgh (by rw [← heq, inv_inv])
    simp [hgh, this]

private lemma starA_mul {n : ℕ} (x y : A n) : starA (x * y) = starA y * starA x := by
  have hstar_sum : ∀ (s : Finset (G n)) (f : G n → A n),
      starA (∑ g ∈ s, f g) = ∑ g ∈ s, starA (f g) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => apply MonoidAlgebra.coeff_injective; ext g; simp [starA_coeff]
    | insert a s ha ih => rw [Finset.sum_insert ha, starA_add, ih, Finset.sum_insert ha]
  conv_lhs => rw [sum_single_coeff x, sum_single_coeff y]
  rw [Finset.sum_mul, hstar_sum]
  simp_rw [Finset.mul_sum, hstar_sum, MonoidAlgebra.single_mul_single, starA_single, mul_inv_rev]
  rw [Finset.sum_comm]
  conv_rhs => rw [sum_single_coeff x, sum_single_coeff y]
  rw [hstar_sum, hstar_sum]
  simp_rw [starA_single]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [MonoidAlgebra.single_mul_single, mul_comm]

private noncomputable def qInner {n : ℕ} (x y : A n) : ℚ := (starA x * y).coeff 1

private lemma qInner_eq_sum {n : ℕ} (x y : A n) : qInner x y = ∑ g : G n, x.coeff g * y.coeff g := by
  unfold qInner starA
  conv_lhs => rw [sum_single_coeff y]
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum, MonoidAlgebra.single_mul_single]
  rw [MonoidAlgebra.coeff_sum]
  simp only [Finsupp.coe_finsetSum, Finset.sum_apply, MonoidAlgebra.coeff_sum, single_coeff]
  refine Finset.sum_congr rfl fun g _ => ?_
  rw [Finset.sum_eq_single g]
  · simp
  · intro h _ hhg
    have hne : g⁻¹ * h ≠ 1 := fun heq => hhg (by simpa using congrArg (g * ·) heq)
    simp [hne]
  · intro hg; exact False.elim (hg (Finset.mem_univ g))

private lemma qInner_self_eq_zero {n : ℕ} (x : A n) : qInner x x = 0 ↔ x = 0 := by
  rw [qInner_eq_sum]
  constructor
  · intro h0
    have hterm : ∀ g ∈ (Finset.univ : Finset (G n)), x.coeff g * x.coeff g = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ => mul_self_nonneg (x.coeff g)).mp h0
    apply MonoidAlgebra.coeff_injective
    ext g
    exact mul_self_eq_zero.mp (hterm g (Finset.mem_univ g))
  · rintro rfl
    simp

private lemma starA_mul_self_eq_zero {n : ℕ} {x : A n} (h : starA x * x = 0) : x = 0 := by
  apply (qInner_self_eq_zero x).mp
  unfold qInner
  rw [h, MonoidAlgebra.coeff_zero, Finsupp.zero_apply]

private lemma qInner_mul_left {n : ℕ} (a x y : A n) : qInner (a * x) y = qInner x (starA a * y) := by
  unfold qInner
  rw [starA_mul, mul_assoc]

private lemma exists_isCompl_submodule {n : ℕ} (M : Submodule (A n) (A n))
    (W : Submodule (A n) M) : ∃ W' : Submodule (A n) M, IsCompl W W' := by
  let W' : Submodule (A n) M :=
    { carrier := {m : M | ∀ w : W, qInner m.1 w.1.1 = 0}
      add_mem' := fun {m₁ m₂} hm₁ hm₂ w => by
        change qInner (m₁.1 + m₂.1) w.1.1 = 0
        rw [qInner_eq_sum]
        have h1 := hm₁ w; have h2 := hm₂ w
        rw [qInner_eq_sum] at h1 h2
        simp only [MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_mul,
          Finset.sum_add_distrib]
        linarith
      zero_mem' := fun w => by
        change qInner 0 w.1.1 = 0
        simp [qInner_eq_sum]
      smul_mem' := fun a {m} hm w => by
        change qInner (a * m.1) w.1.1 = 0
        rw [qInner_mul_left]
        exact hm ⟨starA a • w.1, W.smul_mem (starA a) w.2⟩ }
  refine ⟨W', ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro m hmW hmW'
    have h0 : qInner m.1 m.1 = 0 := hmW' ⟨m, hmW⟩
    exact Subtype.ext ((qInner_self_eq_zero m.1).mp h0)
  · rw [codisjoint_iff]
    let W_Q : Submodule ℚ M := W.restrictScalars ℚ
    let W'_Q : Submodule ℚ M := W'.restrictScalars ℚ
    have : FiniteDimensional ℚ (A n) := Module.Finite.of_basis (MonoidAlgebra.basis (G n) ℚ)
    have : FiniteDimensional ℚ M := inferInstance
    have : FiniteDimensional ℚ W_Q := inferInstance
    have hqInner_smul_right : ∀ (r : ℚ) (x y : A n), qInner x (r • y) = r * qInner x y := by
      intro r x y
      rw [qInner_eq_sum, qInner_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change x.coeff g * (r * y.coeff g) = r * (x.coeff g * y.coeff g)
      ring
    have hqInner_smul_left : ∀ (r : ℚ) (x y : A n), qInner (r • x) y = r * qInner x y := by
      intro r x y
      rw [qInner_eq_sum, qInner_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      change (r * x.coeff g) * y.coeff g = r * (x.coeff g * y.coeff g)
      ring
    let L : M →ₗ[ℚ] (W_Q →ₗ[ℚ] ℚ) :=
      { toFun := fun m =>
          { toFun := fun w => qInner m.1 w.1.1
            map_add' := fun w₁ w₂ => by
              simp only [qInner_eq_sum, Submodule.coe_add, MonoidAlgebra.coeff_add,
                Finsupp.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
            map_smul' := fun r w => by
              change qInner m.1 (r • w.1.1) = r * qInner m.1 w.1.1
              exact hqInner_smul_right r m.1 w.1.1 }
        map_add' := fun m₁ m₂ => by
          ext w
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, qInner_eq_sum,
            Submodule.coe_add, MonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, add_mul,
            Finset.sum_add_distrib]
        map_smul' := fun r m => by
          ext w
          change qInner (r • m.1) w.1.1 = r * qInner m.1 w.1.1
          exact hqInner_smul_left r m.1 w.1.1 }
    have hker : LinearMap.ker L = W'_Q := by
      ext m
      constructor
      · intro hm w
        exact LinearMap.congr_fun hm ⟨w.1, w.2⟩
      · intro hm
        rw [LinearMap.mem_ker]
        ext w
        exact hm ⟨w.1, w.2⟩
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [hker] at hrn
    have hr_le : Module.finrank ℚ (LinearMap.range L) ≤ Module.finrank ℚ W_Q := by
      calc Module.finrank ℚ (LinearMap.range L)
          ≤ Module.finrank ℚ (W_Q →ₗ[ℚ] ℚ) := Submodule.finrank_le _
        _ = Module.finrank ℚ W_Q := Subspace.dual_finrank_eq (K := ℚ) (V := W_Q)
    have hdisj_Q : W_Q ⊓ W'_Q = ⊥ := by
      ext m
      simp only [Submodule.mem_inf, Submodule.mem_bot]
      constructor
      · rintro ⟨h1, h2⟩
        have h0 : qInner m.1 m.1 = 0 := h2 ⟨m, h1⟩
        exact Subtype.ext ((qInner_self_eq_zero m.1).mp h0)
      · rintro rfl; exact ⟨W.zero_mem, W'.zero_mem⟩
    have hsup_dim := Submodule.finrank_sup_add_finrank_inf_eq W_Q W'_Q
    rw [hdisj_Q, finrank_bot, add_zero] at hsup_dim
    have htop_Q : W_Q ⊔ W'_Q = ⊤ :=
      Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) (by omega))
    rw [eq_top_iff]
    intro m _
    have hm : m ∈ W_Q ⊔ W'_Q := by rw [htop_Q]; trivial
    rcases Submodule.mem_sup.mp hm with ⟨w1, hw1, w2, hw2, rfl⟩
    exact Submodule.add_mem_sup hw1 hw2

private lemma exists_proj_of_isCompl {n : ℕ} {M : Submodule (A n) (A n)}
    {W W' : Submodule (A n) M} (hc : IsCompl W W') :
    ∃ π : M →ₗ[A n] W, ∀ w : W, π w.1 = w := by
  let e : (W × W') ≃ₗ[A n] M := Submodule.prodEquivOfIsCompl W W' hc
  refine ⟨LinearMap.fst (A n) W W' |>.comp e.symm.toLinearMap, fun w => ?_⟩
  have h1 : e (w, 0) = w.1 := by simp [e]
  have h2 : e.symm w.1 = (w, 0) := by rw [← h1, e.symm_apply_apply]
  simp [h2]

/-! ### Section 5: Simplicity, intertwiner dimension, direct summands, and uniqueness -/

private lemma finrank_hom_eq_one_of_span {n : ℕ}
    {X Y : Type*} [AddCommGroup X] [Module (A n) X]
    [AddCommGroup Y] [Module (A n) Y] [Module ℚ Y] [SMulCommClass (A n) ℚ Y]
    {v : X →ₗ[A n] Y} (hv : v ≠ 0) (hspan : ∀ w : X →ₗ[A n] Y, ∃ c : ℚ, w = c • v) :
    Module.finrank ℚ (X →ₗ[A n] Y) = 1 := by
  let e : ℚ ≃ₗ[ℚ] (X →ₗ[A n] Y) :=
    LinearEquiv.ofBijective
      { toFun := fun c => c • v
        map_add' := fun a b => add_smul a b v
        map_smul' := fun a b => by simp [mul_smul] }
      ⟨fun a b hab => by
          change a • v = b • v at hab
          have h0 : (a - b) • v = 0 := by rw [sub_smul, hab, sub_self]
          exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_right hv),
        fun w => by
          rcases hspan w with ⟨c, rfl⟩
          exact ⟨c, rfl⟩⟩
  rw [← e.finrank_eq, Module.finrank_self]

private lemma mem_span_singleton_left {n : ℕ} {z x : A n} :
    x ∈ Submodule.span (A n) {z} ↔ ∃ r : A n, r * z = x := by
  rw [Submodule.mem_span_singleton]
  rfl

private lemma specht_isSimple {n : ℕ} (T : YoungTableau n) {κ : ℚ} (hκ : κ ≠ 0)
    (hsq : (rowSymm T * colAntiSymm T) * (rowSymm T * colAntiSymm T) =
      κ • (rowSymm T * colAntiSymm T)) :
    IsSimpleModule (A n) (spechtModule T) := by
  let cT : A n := rowSymm T * colAntiSymm T
  let eT : A n := κ⁻¹ • cT
  have heT_idem : eT * eT = eT := by
    simp only [eT, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (κ⁻¹ * κ⁻¹) • (cT * cT) = κ⁻¹ • cT
    rw [hsq, smul_smul]
    congr 1
    field_simp [hκ]
  have heT_ne : eT ≠ 0 := by
    intro h0
    have : cT = 0 := by
      have := congrArg (κ • ·) h0
      rw [smul_zero, show κ • eT = (κ * κ⁻¹) • cT by simp [eT, smul_smul],
        mul_inv_cancel₀ hκ, one_smul] at this
      exact this
    exact youngSymm_ne_zero T this
  have heT_mem_S : eT ∈ spechtModule T := by
    refine mem_span_singleton_left.mpr ⟨κ⁻¹ • (1 : A n), ?_⟩
    change (κ⁻¹ • (1 : A n)) * cT = eT
    simp [eT]
  have hS_eq_eT : spechtModule T = Submodule.span (A n) {eT} := by
    apply le_antisymm
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      refine mem_span_singleton_left.mpr ⟨κ • (1 : A n), ?_⟩
      change (κ • (1 : A n)) * (κ⁻¹ • cT) = cT
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact heT_mem_S
  have hS_right_eT : ∀ s : spechtModule T, s.1 * eT = s.1 := by
    intro s
    have hs : s.1 ∈ Submodule.span (A n) {eT} := hS_eq_eT ▸ s.2
    rcases mem_span_singleton_left.mp hs with ⟨r, hr⟩
    rw [← hr, mul_assoc, heT_idem]
  have heT_sandwich : ∀ x : A n, ∃ α : ℚ, eT * x * eT = α • eT := by
    intro x
    obtain ⟨β, hβ⟩ := rowSymm_mul_any_mul_colAntiSymm T (colAntiSymm T * x * rowSymm T)
    refine ⟨κ⁻¹ * β, ?_⟩
    have hrew : eT * x * eT =
        (κ⁻¹ * κ⁻¹) • (rowSymm T * (colAntiSymm T * x * rowSymm T) * colAntiSymm T) := by
      simp only [eT, cT, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [hrew, hβ, smul_smul]
    simp only [eT, smul_smul]
    congr 1
    ring
  have hnt : Nontrivial (spechtModule T) :=
    ⟨⟨⟨eT, heT_mem_S⟩, 0, fun h => heT_ne (congrArg Subtype.val h)⟩⟩
  have hso : IsSimpleOrder (Submodule (A n) (spechtModule T)) := by
    have : Nontrivial (Submodule (A n) (spechtModule T)) := by
      refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
      have hmem : (⟨eT, heT_mem_S⟩ : spechtModule T) ∈ (⊥ : Submodule (A n) (spechtModule T)) := by
        rw [h]; trivial
      rw [Submodule.mem_bot] at hmem
      exact heT_ne (congrArg Subtype.val hmem)
    refine ⟨fun W => ?_⟩
    by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      have hex_nz : ∃ w : spechtModule T, w ∈ W ∧ eT * w.1 ≠ 0 := by
        by_contra hall
        push Not at hall
        have hW_bot : W = ⊥ := by
          rw [eq_bot_iff]
          intro w hw
          rw [Submodule.mem_bot]
          let y_sub : spechtModule T := (starA w.1) • w
          have hy_val : y_sub.1 = starA w.1 * w.1 := rfl
          have hy_mem : y_sub ∈ W := W.smul_mem (starA w.1) hw
          have hy_eT : eT * y_sub.1 = 0 := hall y_sub hy_mem
          have hy_right : y_sub.1 * eT = y_sub.1 := hS_right_eT y_sub
          have hy_sq : y_sub.1 * y_sub.1 = 0 := by
            calc y_sub.1 * y_sub.1 = (y_sub.1 * eT) * y_sub.1 := by rw [hy_right]
              _ = y_sub.1 * (eT * y_sub.1) := by rw [mul_assoc]
              _ = 0 := by rw [hy_eT, mul_zero]
          have hy_star : starA y_sub.1 = y_sub.1 := by
            rw [hy_val, starA_mul, starA_starA]
          have hy0 : y_sub.1 = 0 := starA_mul_self_eq_zero (by rwa [hy_star])
          rw [hy_val] at hy0
          exact Subtype.ext (starA_mul_self_eq_zero hy0)
        exact hW hW_bot
      rcases hex_nz with ⟨w, hwW, hew⟩
      obtain ⟨α, hα⟩ := heT_sandwich w.1
      have hα_eq : eT * w.1 = α • eT := by
        calc eT * w.1 = eT * (w.1 * eT) := by rw [hS_right_eT w]
          _ = eT * w.1 * eT := by rw [mul_assoc]
          _ = α • eT := hα
      have hα_ne : α ≠ 0 := by
        intro h0; rw [h0, zero_smul] at hα_eq; exact hew hα_eq
      have heT_in_W : (⟨eT, heT_mem_S⟩ : spechtModule T) ∈ W := by
        let ew : spechtModule T := eT • w
        have h1 : ew ∈ W := W.smul_mem eT hwW
        have h2 := W.smul_mem (α⁻¹ • (1 : A n)) h1
        have heq : (α⁻¹ • (1 : A n)) • ew = ⟨eT, heT_mem_S⟩ := by
          apply Subtype.ext
          change (α⁻¹ • (1 : A n)) * (eT * w.1) = eT
          rw [smul_mul_assoc, one_mul, hα_eq, smul_smul, inv_mul_cancel₀ hα_ne, one_smul]
        exact heq ▸ h2
      rw [eq_top_iff]
      intro s _
      have hs : s.1 ∈ Submodule.span (A n) {eT} := hS_eq_eT ▸ s.2
      rcases mem_span_singleton_left.mp hs with ⟨r, hr⟩
      have hs_eq : s = r • (⟨eT, heT_mem_S⟩ : spechtModule T) := Subtype.ext hr.symm
      rw [hs_eq]
      exact W.smul_mem r heT_in_W
  exact IsSimpleModule.mk

private noncomputable def phiMap {n : ℕ} (T : YoungTableau n) : permModule T →ₗ[A n] signPermModule T :=
  { toFun := fun m => ⟨m.1 * colAntiSymm T, mem_span_singleton_left.mpr ⟨m.1, rfl⟩⟩
    map_add' := fun m₁ m₂ => Subtype.ext (add_mul m₁.1 m₂.1 (colAntiSymm T))
    map_smul' := fun r m => Subtype.ext (mul_assoc r m.1 (colAntiSymm T)) }

private lemma hom_MN_span_phi {n : ℕ} (T : YoungTableau n) :
    phiMap T ≠ 0 ∧
    (LinearMap.range (phiMap T)).map (signPermModule T).subtype = spechtModule T ∧
    (∀ f : permModule T →ₗ[A n] signPermModule T, ∃ α : ℚ, f = α • phiMap T) := by
  let aT : A n := rowSymm T
  let bT : A n := colAntiSymm T
  let cT : A n := aT * bT
  let rCard : ℚ := ((rowFinset T).card : ℚ)
  have hrCard_eq : ((rowFinset T).card : ℚ) = rCard := rfl
  have hrCard_ne : rCard ≠ 0 := Nat.cast_ne_zero.mpr (rowFinset_card_pos T).ne'
  let eR : A n := rCard⁻¹ • aT
  have heR_idem : eR * eR = eR := by
    change (rCard⁻¹ • aT) * (rCard⁻¹ • aT) = rCard⁻¹ • aT
    rw [smul_mul_assoc, mul_smul_comm, smul_smul, rowSymm_mul_rowSymm T, hrCard_eq, smul_smul]
    congr 1
    field_simp [hrCard_ne]
  have heR_mem_M : eR ∈ permModule T := by
    refine mem_span_singleton_left.mpr ⟨rCard⁻¹ • (1 : A n), ?_⟩
    simp [eR, aT]
  have hM_right_eR : ∀ m : permModule T, m.1 * eR = m.1 := by
    intro m
    rcases mem_span_singleton_left.mp m.2 with ⟨r, hr⟩
    rw [← hr, mul_assoc]
    congr 1
    change aT * (rCard⁻¹ • aT) = aT
    rw [mul_smul_comm, rowSymm_mul_rowSymm T, hrCard_eq, smul_smul, inv_mul_cancel₀ hrCard_ne,
      one_smul]
  refine ⟨?_, ?_, ?_⟩
  · intro h0
    have h1 := congrArg (fun f : permModule T →ₗ[A n] signPermModule T => (f ⟨eR, heR_mem_M⟩).1) h0
    simp only [phiMap, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.zero_apply, ZeroMemClass.coe_zero,
      eR, smul_mul_assoc] at h1
    have hc0 : cT = 0 := (smul_eq_zero.mp h1).resolve_left (inv_ne_zero hrCard_ne)
    exact youngSymm_ne_zero T hc0
  · apply le_antisymm
    · rintro x hx
      rcases Submodule.mem_map.mp hx with ⟨y, hy, rfl⟩
      rcases LinearMap.mem_range.mp hy with ⟨m, rfl⟩
      rcases mem_span_singleton_left.mp m.2 with ⟨r, hr⟩
      refine mem_span_singleton_left.mpr ⟨r, ?_⟩
      change r * (aT * bT) = m.1 * bT
      rw [← mul_assoc, hr]
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      have haT_mem : aT ∈ permModule T := Submodule.subset_span (Set.mem_singleton aT)
      exact Submodule.mem_map.mpr ⟨phiMap T ⟨aT, haT_mem⟩, LinearMap.mem_range_self (phiMap T) _, rfl⟩
  · intro f
    have hfeR_mem : (f ⟨eR, heR_mem_M⟩).1 ∈ signPermModule T := (f ⟨eR, heR_mem_M⟩).2
    rcases mem_span_singleton_left.mp hfeR_mem with ⟨u, hu⟩
    have hfeR_left : eR * (f ⟨eR, heR_mem_M⟩).1 = (f ⟨eR, heR_mem_M⟩).1 := by
      have h1 : eR • (⟨eR, heR_mem_M⟩ : permModule T) = ⟨eR, heR_mem_M⟩ := Subtype.ext heR_idem
      have h2 := congrArg (fun m => (f m).1) h1
      rw [map_smul] at h2
      exact h2
    obtain ⟨β, hβ⟩ := rowSymm_mul_any_mul_colAntiSymm T u
    have hfeR_eq : (f ⟨eR, heR_mem_M⟩).1 = (rCard⁻¹ * β) • cT := by
      calc (f ⟨eR, heR_mem_M⟩).1 = eR * (f ⟨eR, heR_mem_M⟩).1 := hfeR_left.symm
        _ = (rCard⁻¹ • aT) * (u * bT) := by rw [← hu]
        _ = rCard⁻¹ • (aT * u * bT) := by simp only [smul_mul_assoc, mul_assoc]
        _ = (rCard⁻¹ * β) • cT := by rw [hβ, smul_smul]
    refine ⟨β, ?_⟩
    ext1 m
    apply Subtype.ext
    have hm : m = m.1 • (⟨eR, heR_mem_M⟩ : permModule T) := Subtype.ext (hM_right_eR m).symm
    conv_lhs => rw [hm]
    rw [map_smul]
    change m.1 * (f ⟨eR, heR_mem_M⟩).1 = β • (m.1 * bT)
    rw [hfeR_eq, mul_smul_comm, show m.1 * cT = (m.1 * aT) * bT by simp only [cT, mul_assoc]]
    have hma : m.1 * aT = rCard • m.1 := by
      have h1 := congrArg (rCard • ·) (hM_right_eR m)
      simpa only [eR, mul_smul_comm, smul_smul, mul_inv_cancel₀ hrCard_ne, one_smul] using h1
    rw [hma, smul_mul_assoc, smul_smul]
    congr 1
    field_simp [hrCard_ne]

private lemma main_for_tableau {n : ℕ} (T : YoungTableau n) :
    IsSimpleModule (A n) (spechtModule T) ∧
    Module.finrank ℚ (permModule T →ₗ[A n] signPermModule T) = 1 ∧
    (∃ Φ : permModule T →ₗ[A n] signPermModule T, Φ ≠ 0 ∧
      (LinearMap.range Φ).map (signPermModule T).subtype = spechtModule T) ∧
    Module.finrank ℚ (spechtModule T →ₗ[A n] permModule T) = 1 ∧
    (∃ (i : spechtModule T →ₗ[A n] permModule T) (p : permModule T →ₗ[A n] spechtModule T),
      p.comp i = LinearMap.id) ∧
    Module.finrank ℚ (spechtModule T →ₗ[A n] signPermModule T) = 1 ∧
    (∃ (j : spechtModule T →ₗ[A n] signPermModule T) (q : signPermModule T →ₗ[A n] spechtModule T),
      q.comp j = LinearMap.id) ∧
    (∀ (U : Type) [AddCommGroup U] [Module (A n) U] [IsSimpleModule (A n) U],
      ((∃ f : U →ₗ[A n] permModule T, f ≠ 0) ∧ (∃ g : U →ₗ[A n] signPermModule T, g ≠ 0)) ↔
        Nonempty (U ≃ₗ[A n] spechtModule T)) := by
  obtain ⟨κ, hκ, hsq⟩ := youngSymm_sq_coeff_ne_zero T
  have hS_simple : IsSimpleModule (A n) (spechtModule T) := specht_isSimple T hκ hsq
  let aT : A n := rowSymm T
  let bT : A n := colAntiSymm T
  let cT : A n := aT * bT
  let eT : A n := κ⁻¹ • cT
  have heT_idem : eT * eT = eT := by
    simp only [eT, smul_mul_assoc, mul_smul_comm, smul_smul]
    change (κ⁻¹ * κ⁻¹) • (cT * cT) = κ⁻¹ • cT
    rw [hsq, smul_smul]
    congr 1
    field_simp [hκ]
  have heT_ne : eT ≠ 0 := by
    intro h0
    have : cT = 0 := by
      have := congrArg (κ • ·) h0
      rw [smul_zero, show κ • eT = (κ * κ⁻¹) • cT by simp [eT, smul_smul],
        mul_inv_cancel₀ hκ, one_smul] at this
      exact this
    exact youngSymm_ne_zero T this
  have heT_mem_S : eT ∈ spechtModule T := by
    refine mem_span_singleton_left.mpr ⟨κ⁻¹ • (1 : A n), ?_⟩
    change (κ⁻¹ • (1 : A n)) * cT = eT
    simp [eT]
  have hS_eq_eT : spechtModule T = Submodule.span (A n) {eT} := by
    apply le_antisymm
    · rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
      refine mem_span_singleton_left.mpr ⟨κ • (1 : A n), ?_⟩
      change (κ • (1 : A n)) * (κ⁻¹ • cT) = cT
      rw [smul_mul_assoc, mul_smul_comm, one_mul, smul_smul, mul_inv_cancel₀ hκ, one_smul]
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      exact heT_mem_S
  have hS_right_eT : ∀ s : spechtModule T, s.1 * eT = s.1 := by
    intro s
    have hs : s.1 ∈ Submodule.span (A n) {eT} := hS_eq_eT ▸ s.2
    rcases mem_span_singleton_left.mp hs with ⟨r, hr⟩
    rw [← hr, mul_assoc, heT_idem]
  let Φ : permModule T →ₗ[A n] signPermModule T := phiMap T
  obtain ⟨hPhi_ne, hPhi_range, hHom_MN_span⟩ := hom_MN_span_phi T
  have hfinrank_MN : Module.finrank ℚ (permModule T →ₗ[A n] signPermModule T) = 1 :=
    finrank_hom_eq_one_of_span hPhi_ne hHom_MN_span
  have hS_le_N : spechtModule T ≤ signPermModule T := by
    rw [spechtModule, Submodule.span_le, Set.singleton_subset_iff]
    exact mem_span_singleton_left.mpr ⟨aT, rfl⟩
  let j : spechtModule T →ₗ[A n] signPermModule T := Submodule.inclusion hS_le_N
  have hj_ne : j ≠ 0 := by
    intro h0
    exact heT_ne (congrArg (fun f : spechtModule T →ₗ[A n] signPermModule T => (f ⟨eT, heT_mem_S⟩).1) h0)
  let q : signPermModule T →ₗ[A n] spechtModule T :=
    { toFun := fun y => ⟨y.1 * eT, hS_eq_eT.symm ▸ mem_span_singleton_left.mpr ⟨y.1, rfl⟩⟩
      map_add' := fun y₁ y₂ => Subtype.ext (add_mul y₁.1 y₂.1 eT)
      map_smul' := fun r y => Subtype.ext (mul_assoc r y.1 eT) }
  have hqj : q.comp j = LinearMap.id := by
    ext1 s
    exact Subtype.ext (hS_right_eT s)
  let i : spechtModule T →ₗ[A n] permModule T :=
    { toFun := fun s => ⟨s.1 * aT, mem_span_singleton_left.mpr ⟨s.1, rfl⟩⟩
      map_add' := fun s₁ s₂ => Subtype.ext (add_mul s₁.1 s₂.1 aT)
      map_smul' := fun r s => Subtype.ext (mul_assoc r s.1 aT) }
  have hi_ne : i ≠ 0 := by
    intro h0
    have h2 : eT * aT = 0 :=
      congrArg (fun f : spechtModule T →ₗ[A n] permModule T => (f ⟨eT, heT_mem_S⟩).1) h0
    have h3 : (eT * aT) * bT = 0 := by rw [h2, zero_mul]
    rw [mul_assoc] at h3
    have h4 : eT * cT = κ • eT := by
      calc eT * cT = eT * (κ • eT) := by simp [eT, smul_smul, mul_inv_cancel₀ hκ]
        _ = κ • (eT * eT) := mul_smul_comm _ _ _
        _ = κ • eT := by rw [heT_idem]
    rw [h4] at h3
    exact heT_ne ((smul_eq_zero.mp h3).resolve_left hκ)
  have hp_mem : ∀ m : permModule T, κ⁻¹ • (m.1 * bT) ∈ spechtModule T := by
    intro m
    rcases mem_span_singleton_left.mp m.2 with ⟨r, hr⟩
    refine mem_span_singleton_left.mpr ⟨κ⁻¹ • r, ?_⟩
    change (κ⁻¹ • r) * (aT * bT) = κ⁻¹ • (m.1 * bT)
    rw [smul_mul_assoc, ← mul_assoc, hr]
  let p : permModule T →ₗ[A n] spechtModule T :=
    { toFun := fun m => ⟨κ⁻¹ • (m.1 * bT), hp_mem m⟩
      map_add' := fun m₁ m₂ => Subtype.ext (by simp [add_mul, smul_add])
      map_smul' := fun r m => Subtype.ext (by simp [mul_assoc]) }
  have hpi : p.comp i = LinearMap.id := by
    ext1 s
    apply Subtype.ext
    change κ⁻¹ • ((s.1 * aT) * bT) = s.1
    rw [mul_assoc, ← mul_smul_comm]
    exact hS_right_eT s
  have hjp_eq : j.comp p = κ⁻¹ • Φ := by
    ext1 m
    rfl
  have hHom_SN_span : ∀ g : spechtModule T →ₗ[A n] signPermModule T, ∃ α : ℚ, g = α • j := by
    intro g
    obtain ⟨β, hβ⟩ := hHom_MN_span (g.comp p)
    refine ⟨κ * β, ?_⟩
    ext1 s
    have h1 := LinearMap.congr_fun hβ (i s)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h1
    have hpis : p (i s) = s := LinearMap.congr_fun hpi s
    rw [hpis] at h1
    have hPhi_i : Φ (i s) = κ • j s := by
      apply Subtype.ext
      change (s.1 * aT) * bT = κ • s.1
      have hsc : s.1 * cT = κ • s.1 := by
        have h2 := congrArg (κ • ·) (hS_right_eT s)
        simpa [eT, mul_smul_comm, smul_smul, mul_inv_cancel₀ hκ] using h2
      rw [mul_assoc]
      exact hsc
    rw [h1, hPhi_i, smul_smul, mul_comm]
    rfl
  have hfinrank_SN : Module.finrank ℚ (spechtModule T →ₗ[A n] signPermModule T) = 1 :=
    finrank_hom_eq_one_of_span hj_ne hHom_SN_span
  have hEnd_S : ∀ h : spechtModule T →ₗ[A n] spechtModule T, ∃ α : ℚ, h = α • LinearMap.id := by
    intro h
    obtain ⟨α, hα⟩ := hHom_SN_span (j.comp h)
    refine ⟨α, ?_⟩
    ext1 s
    apply Subtype.ext
    have h1 := congrArg Subtype.val (LinearMap.congr_fun hα s)
    exact h1
  have hHom_SM_span : ∀ f : spechtModule T →ₗ[A n] permModule T, ∃ α : ℚ, f = α • i := by
    intro f
    obtain ⟨α, hα⟩ := hEnd_S (p.comp f)
    refine ⟨α, ?_⟩
    let g : spechtModule T →ₗ[A n] permModule T := f - α • i
    have hpg : p.comp g = 0 := by
      ext1 s
      simp only [g, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, map_sub,
        LinearMap.zero_apply]
      have h1 := LinearMap.congr_fun hα s
      have h2 := LinearMap.congr_fun hpi s
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h1 h2
      rw [LinearMap.map_smul_of_tower, h1, h2, sub_self]
    have hg0 : g = 0 := by
      by_contra hgnz
      have hg_inj : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker g) with hbot | htop
        · exact hbot
        · exfalso; apply hgnz; ext1 s
          have : s ∈ LinearMap.ker g := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      let W : Submodule (A n) (permModule T) := LinearMap.range g
      obtain ⟨W', hcompl⟩ := exists_isCompl_submodule (permModule T) W
      obtain ⟨π, hπ⟩ := exists_proj_of_isCompl hcompl
      let eg : spechtModule T ≃ₗ[A n] W := LinearEquiv.ofInjective g hg_inj
      let ψ : permModule T →ₗ[A n] signPermModule T := j.comp (eg.symm.toLinearMap.comp π)
      obtain ⟨β, hβ⟩ := hHom_MN_span ψ
      have h1 := LinearMap.congr_fun hβ (g ⟨eT, heT_mem_S⟩)
      have h2 : π (g ⟨eT, heT_mem_S⟩) = eg ⟨eT, heT_mem_S⟩ :=
        hπ ⟨g ⟨eT, heT_mem_S⟩, LinearMap.mem_range_self g _⟩
      have hPhi_g : phiMap T (g ⟨eT, heT_mem_S⟩) = 0 := by
        have hpg0 := LinearMap.congr_fun hpg ⟨eT, heT_mem_S⟩
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hpg0
        have hjp := LinearMap.congr_fun hjp_eq (g ⟨eT, heT_mem_S⟩)
        simp only [LinearMap.comp_apply, LinearMap.smul_apply, hpg0, map_zero] at hjp
        exact (smul_eq_zero.mp hjp.symm).resolve_left (inv_ne_zero hκ)
      simp only [ψ, LinearMap.comp_apply, h2, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply,
        LinearMap.smul_apply, hPhi_g, smul_zero] at h1
      exact heT_ne (congrArg Subtype.val h1)
    exact sub_eq_zero.mp hg0
  have hfinrank_SM : Module.finrank ℚ (spechtModule T →ₗ[A n] permModule T) = 1 :=
    finrank_hom_eq_one_of_span hi_ne hHom_SM_span
  have huniq : ∀ (U : Type) [AddCommGroup U] [Module (A n) U] [IsSimpleModule (A n) U],
      ((∃ f : U →ₗ[A n] permModule T, f ≠ 0) ∧ (∃ g : U →ₗ[A n] signPermModule T, g ≠ 0)) ↔
        Nonempty (U ≃ₗ[A n] spechtModule T) := by
    intro U _ _ _
    constructor
    · rintro ⟨⟨f, hf⟩, ⟨g, hg⟩⟩
      have hf_inj : Function.Injective f := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker f) with hbot | htop
        · exact hbot
        · exfalso; apply hf; ext1 u
          have : u ∈ LinearMap.ker f := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      have hg_inj : Function.Injective g := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker g) with hbot | htop
        · exact hbot
        · exfalso; apply hg; ext1 u
          have : u ∈ LinearMap.ker g := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      let W : Submodule (A n) (permModule T) := LinearMap.range f
      obtain ⟨W', hcompl⟩ := exists_isCompl_submodule (permModule T) W
      obtain ⟨π, hπ⟩ := exists_proj_of_isCompl hcompl
      let ef : U ≃ₗ[A n] W := LinearEquiv.ofInjective f hf_inj
      let ψ : permModule T →ₗ[A n] signPermModule T := g.comp (ef.symm.toLinearMap.comp π)
      have hex_u₀ : ∃ u₀ : U, u₀ ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hf (LinearMap.ext fun u => by rw [hall u, map_zero]; rfl)
      obtain ⟨u₀, hu₀⟩ := hex_u₀
      have hψ_f : ψ (f u₀) = g u₀ := by
        have h1 : π (f u₀) = ef u₀ := hπ ⟨f u₀, LinearMap.mem_range_self f u₀⟩
        simp [ψ, h1]
      obtain ⟨β, hβ⟩ := hHom_MN_span ψ
      have hqg_ne : q.comp g ≠ 0 := by
        intro h0
        have h1 := LinearMap.congr_fun h0 u₀
        simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h1
        have h2 : g u₀ ∈ LinearMap.range Φ := by
          rw [← hψ_f, hβ, LinearMap.smul_apply]
          have hsm : β • phiMap T (f u₀) = (β • (1 : A n)) • Φ (f u₀) := by
            change β • Φ (f u₀) = (β • (1 : A n)) • Φ (f u₀)
            rw [smul_assoc, one_smul]
          rw [hsm]
          exact Submodule.smul_mem _ (β • (1 : A n)) (LinearMap.mem_range_self Φ (f u₀))
        rcases LinearMap.mem_range.mp h2 with ⟨m, hm⟩
        have hΦ_eq : Φ m = κ • j (p m) := by
          have := LinearMap.congr_fun hjp_eq m
          simp only [LinearMap.comp_apply, LinearMap.smul_apply] at this
          have h3 := congrArg (κ • ·) this
          simpa [smul_smul, mul_inv_cancel₀ hκ] using h3.symm
        rw [← hm, hΦ_eq, LinearMap.map_smul_of_tower] at h1
        have hqjp := LinearMap.congr_fun hqj (p m)
        simp only [LinearMap.comp_apply, LinearMap.id_apply] at hqjp
        rw [hqjp] at h1
        have hpm0 : p m = 0 := (smul_eq_zero.mp h1).resolve_left hκ
        rw [hpm0, map_zero, smul_zero] at hΦ_eq
        rw [hΦ_eq] at hm
        exact hu₀ (hg_inj (by rw [← hm, map_zero]))
      have hqg_inj : Function.Injective (q.comp g) := by
        rw [← LinearMap.ker_eq_bot]
        rcases eq_bot_or_eq_top (LinearMap.ker (q.comp g)) with hbot | htop
        · exact hbot
        · exfalso; apply hqg_ne; ext1 u
          have : u ∈ LinearMap.ker (q.comp g) := by rw [htop]; trivial
          exact LinearMap.mem_ker.mp this
      have hqg_surj : Function.Surjective (q.comp g) := by
        rw [← LinearMap.range_eq_top]
        rcases eq_bot_or_eq_top (LinearMap.range (q.comp g)) with hbot | htop
        · exfalso; apply hqg_ne; ext1 u
          have hmem : (q.comp g) u ∈ (⊥ : Submodule (A n) (spechtModule T)) := by
            rw [← hbot]; exact LinearMap.mem_range_self _ u
          rw [Submodule.mem_bot] at hmem
          exact hmem
        · exact htop
      exact ⟨LinearEquiv.ofBijective (q.comp g) ⟨hqg_inj, hqg_surj⟩⟩
    · rintro ⟨e⟩
      refine ⟨⟨i.comp e.toLinearMap, ?_⟩, ⟨j.comp e.toLinearMap, ?_⟩⟩
      · intro h0
        apply hi_ne
        ext1 s
        have := LinearMap.congr_fun h0 (e.symm s)
        simpa using this
      · intro h0
        apply hj_ne
        ext1 s
        have := LinearMap.congr_fun h0 (e.symm s)
        simpa using this
  exact ⟨hS_simple, hfinrank_MN, ⟨Φ, hPhi_ne, hPhi_range⟩, hfinrank_SM, ⟨i, p, hpi⟩,
    hfinrank_SN, ⟨j, q, hqj⟩, huniq⟩

end OMA.P_mo_194075

theorem OMA.solution : type_of% @OMA.S_mo_194075.main :=
  fun _n T => OMA.P_mo_194075.main_for_tableau T
