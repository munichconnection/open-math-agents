import OMAStatements.S_mo_116940

/-!
# Proof of mo-116940

Suppose the Jacobian determinant `det (∂fᵢ / ∂xⱼ)` vanishes in `PS n = ℂ[[x₁, ..., xₙ]]`.
Because `PS n` is an integral domain, there is a nonzero vector `g : Fin n → PS n` in the
kernel of the Jacobian matrix, yielding a `ℂ`-derivation `D = ∑ j, gⱼ ∂/∂xⱼ` with `D fᵢ = 0`
for all `i`. By coefficient truncation, `D` vanishes on the whole image `R_sub` of the
substitution homomorphism `φ : h ↦ h(f₁, ..., fₙ)`. Because `√(f₁, ..., fₙ)` is the
maximal ideal of `PS n`, every coordinate `xⱼ` satisfies a nonzero polynomial over `R_sub`
via explicit reduction and Cayley-Hamilton; differentiating a minimal nonzero polynomial
for `xⱼ₀` over `R_sub` gives `g j₀ = 0`, a contradiction.
-/

namespace OMA.P_mo_116940

open MvPowerSeries

private abbrev PS (n : ℕ) := MvPowerSeries (Fin n) ℂ

private lemma coeff_prod_pow_eq_zero {n : ℕ} {f : Fin n → PS n}
    (hf : ∀ i, constantCoeff (f i) = 0) :
    ∀ (M : ℕ) (k : Fin n → ℕ) (v : Fin n →₀ ℕ),
      ∑ i, k i = M → ∑ i, v i < M → coeff v (∏ i, f i ^ k i) = 0 := by
  intro M
  induction M with
  | zero =>
    intro k v _ hv
    omega
  | succ M ih =>
    intro k v hkM hv
    have hkne : ∑ i, k i ≠ 0 := by omega
    obtain ⟨i₀, -, hi₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hkne
    let k' : Fin n → ℕ := fun i => if i = i₀ then k i - 1 else k i
    have hk'sum : ∑ i, k' i = M := by
      have h1 := Finset.sum_erase_add Finset.univ k' (Finset.mem_univ i₀)
      have h2 := Finset.sum_erase_add Finset.univ k (Finset.mem_univ i₀)
      have heq : ∑ i ∈ Finset.univ.erase i₀, k' i = ∑ i ∈ Finset.univ.erase i₀, k i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        simp [k', Finset.ne_of_mem_erase hi]
      have hsub : ∑ i, k' i + 1 = ∑ i, k i := by
        rw [← h1, ← h2, heq]
        dsimp [k']
        rw [if_pos rfl]
        omega
      omega
    have hprod_eq : ∏ i, f i ^ k i = f i₀ * ∏ i, f i ^ k' i := by
      have h1 := Finset.mul_prod_erase Finset.univ (fun i => f i ^ k i) (Finset.mem_univ i₀)
      have h2 := Finset.mul_prod_erase Finset.univ (fun i => f i ^ k' i) (Finset.mem_univ i₀)
      have heq : ∏ i ∈ Finset.univ.erase i₀, f i ^ k i =
          ∏ i ∈ Finset.univ.erase i₀, f i ^ k' i := by
        refine Finset.prod_congr rfl fun i hi => ?_
        simp [k', Finset.ne_of_mem_erase hi]
      rw [← h1, ← h2, heq, ← mul_assoc]
      congr 1
      dsimp [k']
      rw [if_pos rfl, ← pow_succ']
      congr 1
      omega
    rw [hprod_eq, coeff_mul]
    refine Finset.sum_eq_zero fun ab hab => ?_
    have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    by_cases ha : ab.1 = 0
    · rw [ha, coeff_zero_eq_constantCoeff, hf i₀, zero_mul]
    · have ha_pos : 0 < ∑ i, ab.1 i := by
        obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp ha
        have hi' : 0 < ab.1 i := Nat.pos_of_ne_zero (by simpa using hi)
        have hle : ab.1 i ≤ ∑ j, ab.1 j :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      have hv_sum : ∑ i, v i = ∑ i, ab.1 i + ∑ i, ab.2 i := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finsupp.add_apply, hadd]
      have hb_lt : ∑ i, ab.2 i < M := by omega
      rw [ih k' ab.2 hk'sum hb_lt, mul_zero]

private lemma coeff_finsuppProd_eq_zero_of_lt {n : ℕ} {f : Fin n → PS n}
    (hf : ∀ i, constantCoeff (f i) = 0) (α v : Fin n →₀ ℕ)
    (hv : ∑ i, v i < ∑ i, α i) :
    coeff v (α.prod fun i k => f i ^ k) = 0 := by
  have hprod : (α.prod fun i k => f i ^ k) = ∏ i : Fin n, f i ^ α i := by
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  rw [hprod]
  exact coeff_prod_pow_eq_zero hf (∑ i, α i) α v rfl hv

private noncomputable def hist {n d : ℕ} (l : Fin d → Fin n) : Fin n →₀ ℕ :=
  ∑ t : Fin d, Finsupp.single (l t) 1

private lemma hist_sum {n d : ℕ} (l : Fin d → Fin n) : ∑ i, hist l i = d := by
  induction d with
  | zero => simp [hist]
  | succ d ih =>
    have hsplit : hist l = hist (fun t : Fin d => l t.castSucc) +
        Finsupp.single (l (Fin.last d)) 1 := by
      simp [hist, Fin.sum_univ_castSucc]
    have hadd : ∀ i : Fin n, (hist l) i =
        (hist (fun t : Fin d => l t.castSucc)) i + (Finsupp.single (l (Fin.last d)) 1) i := by
      intro i
      rw [hsplit, Finsupp.add_apply]
    simp_rw [hadd, Finset.sum_add_distrib, ih]
    simp

private lemma prod_eq_hist_prod {n : ℕ} (f : Fin n → PS n) :
    ∀ (d : ℕ) (l : Fin d → Fin n),
      ∏ t : Fin d, f (l t) = (hist l).prod fun i k => f i ^ k := by
  intro d
  induction d with
  | zero =>
    intro l
    simp [hist]
  | succ d ih =>
    intro l
    rw [Fin.prod_univ_castSucc, ih (fun t => l t.castSucc)]
    have hsplit : hist l = hist (fun t : Fin d => l t.castSucc) +
        Finsupp.single (l (Fin.last d)) 1 := by
      simp [hist, Fin.sum_univ_castSucc]
    rw [hsplit, Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
    simp

private lemma coeff_prod_fin_eq_zero_of_lt {n : ℕ} {f : Fin n → PS n}
    (hf : ∀ i, constantCoeff (f i) = 0) {d : ℕ} (l : Fin d → Fin n) (v : Fin n →₀ ℕ)
    (hv : ∑ i, v i < d) : coeff v (∏ t : Fin d, f (l t)) = 0 := by
  rw [prod_eq_hist_prod]
  refine coeff_finsuppProd_eq_zero_of_lt hf (hist l) v ?_
  simpa [hist_sum] using hv

private noncomputable def remFun {n : ℕ} (q_step : PS n → Fin n → PS n) (h : PS n) :
    ∀ d : ℕ, (Fin d → Fin n) → PS n
  | 0, _ => h
  | d + 1, l => q_step (remFun q_step h d fun t => l t.castSucc) (l (Fin.last d))

theorem main_proof :
    ∀ (n : ℕ) (f : Fin n → MvPowerSeries (Fin n) ℂ),
      (∀ i, constantCoeff (f i) = 0) →
      (Ideal.span (Set.range f)).radical =
        IsLocalRing.maximalIdeal (MvPowerSeries (Fin n) ℂ) →
      Matrix.det (Matrix.of fun i j : Fin n => pderiv ℂ j (f i)) ≠ 0 := by
  classical
  intro n f hf hrad hdet
  have : IsDomain (PS n) := NoZeroDivisors.to_isDomain (PS n)
  rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨g, hg_ne, hg_mul⟩
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hg_ne
  change g j₀ ≠ 0 at hj₀
  let D : PS n → PS n := fun h => ∑ j : Fin n, g j * pderiv ℂ j h
  have hD_add : ∀ u v : PS n, D (u + v) = D u + D v := by
    intro u v
    simp [D, map_add, mul_add, Finset.sum_add_distrib]
  have hD_C : ∀ c : ℂ, D (C c) = 0 := by
    intro c
    simp [D]
  have hD_mul : ∀ u v : PS n, D (u * v) = u * D v + v * D u := by
    intro u v
    simp only [D, Derivation.leibniz, smul_eq_mul, mul_add, Finset.sum_add_distrib]
    congr 1 <;> rw [Finset.mul_sum] <;> refine Finset.sum_congr rfl fun j _ => ?_ <;> ring
  have hD_pow : ∀ (u : PS n) (m : ℕ), D (u ^ m) = (m : PS n) * u ^ (m - 1) * D u := by
    intro u m
    induction m with
    | zero => simp [D]
    | succ m ih =>
      rw [pow_succ, hD_mul, ih]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one, Nat.cast_succ, pow_succ]
        ring
  have hD_f : ∀ i : Fin n, D (f i) = 0 := by
    intro i
    have hi := congrFun hg_mul i
    simpa [D, Matrix.mulVec, dotProduct, mul_comm] using hi
  have hD_X : ∀ j : Fin n, D (X j) = g j := by
    intro j
    simp [D, pderiv_X, Pi.single_apply]
  have hD_aeval : ∀ p : MvPolynomial (Fin n) ℂ, D (MvPolynomial.aeval f p) = 0 := by
    intro p
    induction p using MvPolynomial.induction_on with
    | C a =>
      simpa [MvPowerSeries.algebraMap_apply] using hD_C a
    | add p q hp hq =>
      rw [map_add, hD_add, hp, hq, add_zero]
    | mul_X p i hp =>
      rw [map_mul, MvPolynomial.aeval_X, hD_mul, hp, hD_f i, mul_zero, mul_zero, add_zero]
  have hf_subst : HasSubst f := hasSubst_of_constantCoeff_zero hf
  let φ := substAlgHom (R := ℂ) hf_subst
  have hD_subst : ∀ u : PS n, D (φ u) = 0 := by
    intro u
    ext e
    rw [map_zero]
    let N : ℕ := (∑ i, e i) + 1
    let S_d : Finset (Fin n →₀ ℕ) :=
      (Finset.univ : Finset (Fin n → Fin (N + 1))).image
        (fun a => Finsupp.equivFunOnFinite.symm fun i => (a i : ℕ))
    let p : MvPolynomial (Fin n) ℂ :=
      ∑ d ∈ S_d, if ∑ i, d i ≤ N then MvPolynomial.monomial d (coeff d u) else 0
    have hp_agree : ∀ d : Fin n →₀ ℕ, ∑ i, d i ≤ N → coeff d (p : PS n) = coeff d u := by
      intro d hd
      have hd_mem : d ∈ S_d := by
        rw [Finset.mem_image]
        refine ⟨fun i => ⟨d i, ?_⟩, Finset.mem_univ _, ?_⟩
        · have hle : d i ≤ ∑ j, d j :=
            Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
          omega
        · ext i
          rfl
      rw [MvPolynomial.coeff_coe]
      dsimp [p]
      rw [MvPolynomial.coeff_sum, Finset.sum_eq_single d]
      · simp [hd]
      · intro b _ hbd
        split_ifs
        · simp [MvPolynomial.coeff_monomial, hbd]
        · simp
      · intro hnot
        exact False.elim (hnot hd_mem)
    have hsubst_agree : ∀ v : Fin n →₀ ℕ, ∑ i, v i ≤ N →
        coeff v (φ u) = coeff v (MvPolynomial.aeval f p) := by
      intro v hv
      rw [← subst_coe (R := ℂ) (a := f) p, substAlgHom_apply, coeff_subst hf_subst u v,
        coeff_subst hf_subst (p : PS n) v]
      refine finsum_congr fun d => ?_
      by_cases hd : ∑ i, d i ≤ N
      · rw [hp_agree d hd]
      · have hlt : ∑ i, v i < ∑ i, d i := by omega
        rw [coeff_finsuppProd_eq_zero_of_lt hf d v hlt, smul_zero, smul_zero]
    have hdiff : coeff e (D (φ u)) = coeff e (D (MvPolynomial.aeval f p)) := by
      simp only [D, map_sum, coeff_mul]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun ab hab => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      rw [coeff_pderiv, coeff_pderiv]
      have hdeg : ∑ i, (ab.2 + Finsupp.single j (1 : ℕ)) i ≤ N := by
        have h1 : ∀ i, ab.2 i ≤ e i := by
          intro i
          rw [← hadd, Finsupp.add_apply]
          omega
        have h2 : ∑ i, ab.2 i ≤ ∑ i, e i := Finset.sum_le_sum fun i _ => h1 i
        have h3 : ∑ i, (ab.2 + Finsupp.single j (1 : ℕ)) i = (∑ i, ab.2 i) + 1 := by
          have : ∀ i, (ab.2 + Finsupp.single j (1 : ℕ)) i =
              ab.2 i + Finsupp.single j (1 : ℕ) i :=
            fun i => Finsupp.add_apply _ _ i
          simp_rw [this, Finset.sum_add_distrib]
          simp
        omega
      rw [hsubst_agree (ab.2 + Finsupp.single j (1 : ℕ)) hdeg]
    rw [hdiff, hD_aeval p, map_zero]
  have hk_exists : ∀ i : Fin n, ∃ k : ℕ, 0 < k ∧ (X i) ^ k ∈ Ideal.span (Set.range f) := by
    intro i
    have hXi_max : X i ∈ IsLocalRing.maximalIdeal (PS n) := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, isUnit_iff_constantCoeff]
      simp [isUnit_iff_ne_zero]
    rw [← hrad, Ideal.mem_radical_iff] at hXi_max
    rcases hXi_max with ⟨k, hk⟩
    have hk_pos : 0 < k := by
      by_contra h0
      have hk0 : k = 0 := by omega
      rw [hk0, pow_zero] at hk
      rw [Ideal.mem_span_range_iff_exists_fun] at hk
      rcases hk with ⟨a, ha⟩
      have h0_eq := congrArg constantCoeff ha
      simp [hf] at h0_eq
    exact ⟨k, hk_pos, hk⟩
  choose k hk_pos hk_mem using hk_exists
  choose a_rep ha_rep using fun i => (Ideal.mem_span_range_iff_exists_fun).mp (hk_mem i)
  let B : Finset (Fin n →₀ ℕ) :=
    (Fintype.piFinset fun i => Finset.range (k i)).image
      (fun a : ∀ i, ℕ => Finsupp.equivFunOnFinite.symm a)
  have hmem_B : ∀ d : Fin n →₀ ℕ, d ∈ B ↔ ∀ i, d i < k i := by
    intro d
    rw [Finset.mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩ i
      rw [Fintype.mem_piFinset] at ha
      simpa using Finset.mem_range.mp (ha i)
    · intro hd
      refine ⟨d, ?_, ?_⟩
      · rw [Fintype.mem_piFinset]
        intro i
        exact Finset.mem_range.mpr (hd i)
      · ext i
        rfl
  have h0B : (0 : Fin n →₀ ℕ) ∈ B := (hmem_B 0).mpr fun i => by simpa using hk_pos i
  let v_step (u : PS n) (i : Fin n) : PS n := fun d : Fin n →₀ ℕ =>
    if ∀ j < i, d j < k j then coeff (d + Finsupp.single i (k i)) u else 0
  let q_step : PS n → Fin n → PS n := fun u r =>
    ∑ i : Fin n, v_step u i * a_rep i r
  have hstep_eq : ∀ u : PS n,
      u = (∑ e ∈ B, C (coeff e u) * monomial e 1) + ∑ r : Fin n, q_step u r * f r := by
    intro u
    have hv_sum : ∑ r : Fin n, q_step u r * f r = ∑ i : Fin n, v_step u i * (X i) ^ (k i) := by
      simp only [q_step, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← ha_rep i, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      ring
    rw [hv_sum]
    ext d'
    rw [map_add, map_sum, map_sum]
    have hlow : ∑ e ∈ B, coeff d' (C (coeff e u) * monomial e 1) =
        if d' ∈ B then coeff d' u else 0 := by
      split_ifs with hd'
      · rw [Finset.sum_eq_single d']
        · simp [coeff_C_mul]
        · intro e _ hed
          simp [coeff_C_mul, coeff_monomial_ne hed.symm]
        · intro hnot
          exact False.elim (hnot hd')
      · refine Finset.sum_eq_zero fun e he => ?_
        have hne : e ≠ d' := by
          intro heq
          subst heq
          exact hd' he
        simp [coeff_C_mul, coeff_monomial_ne hne.symm]
    have hhigh : ∑ i : Fin n, coeff d' (v_step u i * (X i) ^ (k i)) =
        if d' ∈ B then 0 else coeff d' u := by
      have hX_pow : ∀ i : Fin n, (X i : PS n) ^ (k i) = monomial (Finsupp.single i (k i)) 1 := by
        intro i
        rw [X, monomial_pow, one_pow, Finsupp.smul_single, smul_eq_mul, mul_one]
      simp_rw [hX_pow]
      simp_rw [coeff_mul_monomial, mul_one]
      split_ifs with hd'
      · refine Finset.sum_eq_zero fun i _ => ?_
        have hlt : d' i < k i := (hmem_B d').mp hd' i
        have hnot_le : ¬ Finsupp.single i (k i) ≤ d' := by
          intro hle
          have := hle i
          simp only [Finsupp.single_eq_same] at this
          omega
        rw [if_neg hnot_le]
      · have hne : (Finset.univ.filter fun i : Fin n => k i ≤ d' i).Nonempty := by
          by_contra h_empty
          rw [Finset.not_nonempty_iff_eq_empty] at h_empty
          exact hd' ((hmem_B d').mpr fun i => by
            by_contra! hle
            have hmem : i ∈ Finset.univ.filter fun i : Fin n => k i ≤ d' i :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩
            rw [h_empty] at hmem
            exact Finset.notMem_empty i hmem)
        let S_idx := Finset.univ.filter fun i : Fin n => k i ≤ d' i
        let i₀ := S_idx.min' hne
        have hi₀_mem : i₀ ∈ S_idx := Finset.min'_mem S_idx hne
        have hi₀_spec : k i₀ ≤ d' i₀ := (Finset.mem_filter.mp hi₀_mem).2
        have hi₀_min : ∀ j < i₀, d' j < k j := by
          intro j hj
          by_contra! hle
          have hj_mem : j ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hle⟩
          exact not_le_of_gt hj (Finset.min'_le S_idx j hj_mem)
        rw [Finset.sum_eq_single i₀]
        · have hle_single : Finsupp.single i₀ (k i₀) ≤ d' := by
            intro j
            by_cases hj : j = i₀
            · subst hj; simpa using hi₀_spec
            · simp [hj]
          rw [if_pos hle_single]
          have hcond : ∀ j < i₀, (d' - Finsupp.single i₀ (k i₀)) j < k j := by
            intro j hj
            rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), tsub_zero]
            exact hi₀_min j hj
          dsimp [v_step]
          change (if ∀ j < i₀, (d' - Finsupp.single i₀ (k i₀)) j < k j then
              coeff ((d' - Finsupp.single i₀ (k i₀)) + Finsupp.single i₀ (k i₀)) u else 0) =
            coeff d' u
          rw [if_pos hcond, tsub_add_cancel_of_le hle_single]
        · intro i _ hii₀
          split_ifs with hle
          · have hki : k i ≤ d' i := by simpa using hle i
            have hi_mem : i ∈ S_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hki⟩
            have hi₀_le : i₀ ≤ i := Finset.min'_le S_idx i hi_mem
            have hi₀_lt : i₀ < i := lt_of_le_of_ne hi₀_le hii₀.symm
            have hnot_cond : ¬ ∀ j < i, (d' - Finsupp.single i (k i)) j < k j := by
              intro hc
              have hlt := hc i₀ hi₀_lt
              rw [Finsupp.tsub_apply, Finsupp.single_eq_of_ne hii₀.symm, tsub_zero] at hlt
              exact not_lt_of_ge hi₀_spec hlt
            dsimp [v_step]
            change (if ∀ j < i, (d' - Finsupp.single i (k i)) j < k j then
                coeff ((d' - Finsupp.single i (k i)) + Finsupp.single i (k i)) u else 0) = 0
            rw [if_neg hnot_cond]
          · rfl
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ i₀))
    rw [hlow, hhigh]
    split_ifs <;> simp
  have hrep : ∀ h : PS n, ∃ c : B → PS n, h = ∑ e : B, φ (c e) * monomial e.1 1 := by
    intro h
    let rem := remFun q_step h
    have hrem_exp : ∀ N : ℕ,
        h = (∑ d ∈ Finset.range N, ∑ l : Fin d → Fin n,
              (∑ e ∈ B, C (coeff e (rem d l)) * monomial e 1) * ∏ t : Fin d, f (l t)) +
            ∑ l : Fin N → Fin n, rem N l * ∏ t : Fin N, f (l t) := by
      intro N
      induction N with
      | zero =>
        simp [rem, remFun]
      | succ N ih =>
        rw [ih, Finset.sum_range_succ, add_assoc]
        congr 1
        have hstep_N : ∑ l : Fin N → Fin n, rem N l * ∏ t : Fin N, f (l t) =
            (∑ l : Fin N → Fin n,
              (∑ e ∈ B, C (coeff e (rem N l)) * monomial e 1) * ∏ t : Fin N, f (l t)) +
            ∑ l : Fin (N + 1) → Fin n, rem (N + 1) l * ∏ t : Fin (N + 1), f (l t) := by
          have hexp : ∀ l : Fin N → Fin n, rem N l * ∏ t : Fin N, f (l t) =
              (∑ e ∈ B, C (coeff e (rem N l)) * monomial e 1) * ∏ t : Fin N, f (l t) +
              ∑ r : Fin n, q_step (rem N l) r * f r * ∏ t : Fin N, f (l t) := by
            intro l
            conv_lhs => rw [hstep_eq (rem N l)]
            rw [add_mul]
            congr 1
            rw [Finset.sum_mul]
          simp_rw [hexp, Finset.sum_add_distrib]
          congr 1
          let snocFun (l : Fin N → Fin n) (r : Fin n) (i : Fin (N + 1)) : Fin n :=
            if h : i.val < N then l ⟨i.val, h⟩ else r
          let eqv : Fin n × (Fin N → Fin n) ≃ (Fin (N + 1) → Fin n) :=
            { toFun := fun p => snocFun p.2 p.1
              invFun := fun l => (l (Fin.last N), fun t => l t.castSucc)
              left_inv := fun ⟨r, l⟩ =>
                Prod.ext (by simp [snocFun]) (funext fun t => by simp [snocFun, t.isLt])
              right_inv := fun l => by
                funext i
                dsimp [snocFun]
                split_ifs with h
                · exact congrArg l (Fin.ext rfl)
                · have hi : i = Fin.last N := Fin.ext (by simp; omega)
                  rw [hi] }
          rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← eqv.sum_comp]
          refine Finset.sum_congr rfl fun ⟨r, l⟩ _ => ?_
          have hsnoc : eqv (r, l) = snocFun l r := rfl
          rw [hsnoc]
          have hcast : (fun t : Fin N => snocFun l r t.castSucc) = l := by
            ext t; simp [snocFun, t.isLt]
          have hlast : snocFun l r (Fin.last N) = r := by simp [snocFun]
          have hrem_eq : rem (N + 1) (snocFun l r) = q_step (rem N l) r := by
            dsimp [rem, remFun]
            rw [hcast, hlast]
          have hprod_eq : ∏ t : Fin (N + 1), f (snocFun l r t) = f r * ∏ t : Fin N, f (l t) := by
            have hcast_f : (fun t : Fin N => f (snocFun l r t.castSucc)) = fun t => f (l t) := by
              ext t; simp [snocFun, t.isLt]
            rw [Fin.prod_univ_castSucc, hcast_f, hlast, mul_comm]
          rw [hrem_eq, hprod_eq, ← mul_assoc]
        exact hstep_N
    let cFun (e : Fin n →₀ ℕ) : PS n := fun α =>
      ∑ l : Fin (∑ i, α i) → Fin n, if hist l = α then coeff e (rem (∑ i, α i) l) else 0
    refine ⟨fun e => cFun e.1, ?_⟩
    ext u
    let N : ℕ := (∑ i, u i) + 1
    have hu_eq := congrArg (coeff u) (hrem_exp N)
    rw [map_add] at hu_eq
    have htail_zero : coeff u (∑ l : Fin N → Fin n, rem N l * ∏ t : Fin N, f (l t)) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [coeff_mul]
      refine Finset.sum_eq_zero fun ab hab => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
      have hlt : ∑ i, ab.2 i < N := by
        have hle : ∀ i, ab.2 i ≤ u i := fun i => by rw [← hadd, Finsupp.add_apply]; omega
        have hsum : ∑ i, ab.2 i ≤ ∑ i, u i := Finset.sum_le_sum fun i _ => hle i
        omega
      rw [coeff_prod_fin_eq_zero_of_lt hf l ab.2 hlt, mul_zero]
    rw [htail_zero, add_zero] at hu_eq
    have hB_sum : ∑ e : B, φ (cFun e.1) * monomial e.1 1 =
        ∑ e ∈ B, φ (cFun e) * monomial e 1 :=
      Finset.sum_coe_sort B (fun e => φ (cFun e) * monomial e 1)
    rw [hu_eq, hB_sum, map_sum]
    simp_rw [map_sum]
    have hmain_lhs : ∑ d ∈ Finset.range N, ∑ l : Fin d → Fin n,
        coeff u ((∑ e ∈ B, C (coeff e (rem d l)) * monomial e 1) * ∏ t : Fin d, f (l t)) =
        ∑ e ∈ B, ∑ d ∈ Finset.range N, ∑ l : Fin d → Fin n,
          coeff e (rem d l) *
            if e ≤ u then coeff (u - e) (∏ t : Fin d, f (l t)) else 0 := by
      have hterm : ∀ d (l : Fin d → Fin n) (e : Fin n →₀ ℕ),
          coeff u (C (coeff e (rem d l)) * monomial e 1 * ∏ t : Fin d, f (l t)) =
          coeff e (rem d l) * if e ≤ u then coeff (u - e) (∏ t : Fin d, f (l t)) else 0 := by
        intro d l e
        rw [mul_assoc, coeff_C_mul, mul_comm (monomial e 1), coeff_mul_monomial, mul_one]
      simp_rw [Finset.sum_mul, map_sum, hterm]
      have hswap : ∀ d,
          ∑ l : Fin d → Fin n, ∑ e ∈ B,
            coeff e (rem d l) * (if e ≤ u then coeff (u - e) (∏ t : Fin d, f (l t)) else 0) =
          ∑ e ∈ B, ∑ l : Fin d → Fin n,
            coeff e (rem d l) * (if e ≤ u then coeff (u - e) (∏ t : Fin d, f (l t)) else 0) :=
        fun _ => Finset.sum_comm
      simp_rw [hswap]
      exact Finset.sum_comm
    rw [hmain_lhs]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [coeff_mul_monomial, mul_one]
    split_ifs with heu
    · let w := u - e
      have hw_lt : ∑ i, w i < N := by
        have hle : ∀ i, w i ≤ u i := fun i => Nat.sub_le _ _
        have hsum : ∑ i, w i ≤ ∑ i, u i := Finset.sum_le_sum fun i _ => hle i
        omega
      rw [substAlgHom_apply, coeff_subst hf_subst (cFun e) w]
      let S_fin : Finset (Fin n →₀ ℕ) :=
        (Finset.range N).biUnion fun d => (Finset.univ : Finset (Fin d → Fin n)).image hist
      have hsupp : Function.support (fun α => coeff α (cFun e) •
          coeff w (α.prod fun i k => f i ^ k)) ⊆ S_fin := by
        intro α hα
        rw [Function.mem_support] at hα
        by_cases hlt : ∑ i, α i < N
        · rw [Finset.mem_coe]
          dsimp [S_fin]
          rw [Finset.mem_biUnion]
          by_cases hex : ∃ l : Fin (∑ i, α i) → Fin n, hist l = α
          · rcases hex with ⟨l, hl⟩
            exact ⟨∑ i, α i, Finset.mem_range.mpr hlt,
              Finset.mem_image.mpr ⟨l, Finset.mem_univ _, hl⟩⟩
          · exfalso
            apply hα
            have hc0 : coeff α (cFun e) = 0 := by
              change ∑ l : Fin (∑ i, α i) → Fin n,
                (if hist l = α then coeff e (rem (∑ i, α i) l) else 0) = 0
              refine Finset.sum_eq_zero fun l _ => ?_
              rw [if_neg (fun heq => hex ⟨l, heq⟩)]
            rw [hc0, zero_smul]
        · exfalso
          apply hα
          have hle : ∑ i, w i < ∑ i, α i := by omega
          rw [coeff_finsuppProd_eq_zero_of_lt hf α w hle, smul_zero]
      rw [finsum_eq_sum_of_support_subset _ hsupp]
      have hdisj : Set.PairwiseDisjoint (Finset.range N : Set ℕ)
          (fun d => (Finset.univ : Finset (Fin d → Fin n)).image hist) := by
        intro d₁ _ d₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro α h₁ h₂
        rw [Finset.mem_image] at h₁ h₂
        rcases h₁ with ⟨l₁, _, rfl⟩
        rcases h₂ with ⟨l₂, _, h_eq⟩
        have hs1 := hist_sum l₁
        have hs2 := hist_sum l₂
        rw [h_eq, hs1] at hs2
        exact hne hs2
      rw [Finset.sum_biUnion hdisj]
      refine Finset.sum_congr rfl fun d _ => ?_
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
        (t := (Finset.univ : Finset (Fin d → Fin n)).image hist)
        (fun l _ => Finset.mem_image.mpr ⟨l, Finset.mem_univ _, rfl⟩)
        (fun l => coeff e (rem d l) * coeff w (∏ t : Fin d, f (l t)))
      rw [← hfib]
      refine Finset.sum_congr rfl fun α hα => ?_
      rw [Finset.mem_image] at hα
      rcases hα with ⟨l₀, _, rfl⟩
      have hd_eq : ∑ i, hist l₀ i = d := hist_sum l₀
      have hsum_α : cFun e (hist l₀) =
          ∑ l : Fin d → Fin n, if hist l = hist l₀ then coeff e (rem d l) else 0 := by
        dsimp [cFun]
        have hcast : ∀ (m : ℕ), m = d →
            (∑ l : Fin m → Fin n, if hist l = hist l₀ then coeff e (rem m l) else 0) =
            (∑ l : Fin d → Fin n, if hist l = hist l₀ then coeff e (rem d l) else 0) := by
          intro m hm
          cases hm
          rfl
        exact hcast _ hd_eq
      rw [Finset.sum_filter,
        show coeff (hist l₀) (cFun e) = cFun e (hist l₀) from rfl, hsum_α,
        smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      split_ifs with heq
      · rw [← heq, ← prod_eq_hist_prod]
      · rw [zero_mul]
    · simp
  let R_sub := φ.range
  have hchar_mat : ∀ e : B, ∃ a : B → PS n,
      (X j₀ : PS n) * monomial e.1 1 = ∑ e' : B, φ (a e') * monomial e'.1 1 :=
    fun e => hrep ((X j₀ : PS n) * monomial e.1 1)
  choose a_mat ha_mat using hchar_mat
  let M : Matrix B B R_sub := Matrix.of fun e e' => ⟨φ (a_mat e e'), a_mat e e', rfl⟩
  let P : Polynomial R_sub := M.charpoly
  have hP_monic : P.Monic := Matrix.charpoly_monic M
  have hP_ne : P ≠ 0 := hP_monic.ne_zero
  have hP_eval : Polynomial.eval (X j₀ : PS n) (P.map R_sub.subtype) = 0 := by
    let ev : Polynomial R_sub →+* PS n := (Polynomial.evalRingHom (X j₀ : PS n)).comp
      (Polynomial.mapRingHom R_sub.subtype)
    change ev P = 0
    have hev_det : ev M.charpoly =
        (Matrix.scalar B (X j₀ : PS n) - M.map R_sub.subtype).det := by
      dsimp [Matrix.charpoly]
      rw [RingHom.map_det ev M.charmatrix]
      congr 1
      funext e e'
      simp [ev, Matrix.charmatrix, Matrix.scalar_apply, Matrix.diagonal_apply, apply_ite]
      rfl
    rw [hev_det]
    let v : B → PS n := fun e => monomial e.1 1
    have hmul : (Matrix.scalar B (X j₀ : PS n) - M.map R_sub.subtype).mulVec v = 0 := by
      funext e
      simp only [Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.scalar_apply,
        Matrix.diagonal_apply, Matrix.map_apply, sub_mul, Finset.sum_sub_distrib, Pi.zero_apply]
      have hdiag : ∑ x : B, (if e = x then (X j₀ : PS n) else 0) * v x =
          (X j₀ : PS n) * v e := by
        rw [Finset.sum_eq_single e]
        · simp
        · intro x _ hxe
          simp [hxe.symm]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ e))
      rw [hdiag, sub_eq_zero]
      dsimp [v, M]
      exact ha_mat e
    have hadj := congrArg (fun w =>
      (Matrix.scalar B (X j₀ : PS n) - M.map R_sub.subtype).adjugate.mulVec w) hmul
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.mulVec_zero,
      Matrix.smul_mulVec, Matrix.one_mulVec] at hadj
    have h0 := congrFun hadj ⟨0, h0B⟩
    have hv0 : v ⟨0, h0B⟩ = 1 := by
      dsimp [v]
      simp
    simpa [hv0] using h0
  let P_nat : ℕ → Prop := fun d => ∃ Q : Polynomial R_sub,
    Q ≠ 0 ∧ Q.natDegree = d ∧ Polynomial.eval (X j₀ : PS n) (Q.map R_sub.subtype) = 0
  have hex_d : ∃ d, P_nat d := ⟨P.natDegree, P, hP_ne, rfl, hP_eval⟩
  let d_min := Nat.find hex_d
  rcases Nat.find_spec hex_d with ⟨Q, hQ_ne, hQ_deg, hQ_eval⟩
  have hQ_pos : 0 < Q.natDegree := by
    by_contra h0
    have hd0 : Q.natDegree = 0 := by omega
    rw [Polynomial.eq_C_of_natDegree_eq_zero hd0] at hQ_ne hQ_eval
    have hc_ne : Q.coeff 0 ≠ 0 := by simpa using hQ_ne
    rw [Polynomial.map_C, Polynomial.eval_C] at hQ_eval
    exact hc_ne (Subtype.ext hQ_eval)
  let Q' := Polynomial.derivative Q
  have : CharZero (PS n) := ⟨fun a b hab => by
    simpa using congrArg constantCoeff hab⟩
  have : CharZero R_sub := ⟨fun a b hab => by
    have : (a : PS n) = (b : PS n) := congrArg Subtype.val hab
    exact Nat.cast_injective this⟩
  have hQ'_ne : Q' ≠ 0 := by
    intro hzero
    have hc := congrArg (fun S : Polynomial R_sub => S.coeff (Q.natDegree - 1)) hzero
    rw [Polynomial.coeff_derivative, Polynomial.coeff_zero,
      Nat.sub_add_cancel hQ_pos] at hc
    have hnat_eq : ((Q.natDegree - 1 : ℕ) : R_sub) + 1 = ((Q.natDegree : ℕ) : R_sub) := by
      exact_mod_cast Nat.sub_add_cancel hQ_pos
    rw [hnat_eq] at hc
    have hnat : ((Q.natDegree : ℕ) : R_sub) ≠ 0 := by exact_mod_cast hQ_pos.ne'
    have hlead : Q.coeff Q.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hQ_ne
    exact (mul_ne_zero hlead hnat) hc
  have hQ'_deg : Q'.natDegree < d_min := by
    rw [show d_min = Q.natDegree from hQ_deg.symm]
    exact Polynomial.natDegree_derivative_lt hQ_pos.ne'
  have hQ'_eval : Polynomial.eval (X j₀ : PS n) (Q'.map R_sub.subtype) ≠ 0 := by
    intro hev
    exact Nat.find_min hex_d hQ'_deg ⟨Q', hQ'_ne, rfl, hev⟩
  have hD_poly : ∀ Q₀ : Polynomial R_sub,
      D (Polynomial.eval (X j₀ : PS n) (Q₀.map R_sub.subtype)) =
        Polynomial.eval (X j₀ : PS n) ((Polynomial.derivative Q₀).map R_sub.subtype) * g j₀ := by
    intro Q₀
    induction Q₀ using Polynomial.induction_on' with
    | add p q hp hq =>
      simp only [Polynomial.map_add, Polynomial.eval_add, Polynomial.derivative_add, hD_add,
        add_mul, hp, hq]
    | monomial m c =>
      rcases c.2 with ⟨u, hu⟩
      have hDc : D (c : PS n) = 0 := by rw [← hu]; exact hD_subst u
      simp only [Polynomial.map_monomial, Polynomial.eval_monomial, Polynomial.derivative_monomial]
      have hsub : (R_sub.subtype c : PS n) = (c : PS n) := rfl
      rw [hsub, hD_mul, hDc, mul_zero, add_zero, hD_pow, hD_X]
      cases m with
      | zero => simp
      | succ m =>
        simp only [Nat.succ_sub_one]
        have hsub2 : (R_sub.subtype (c * ((m + 1 : ℕ) : R_sub)) : PS n) =
            (c : PS n) * ((m : PS n) + 1) := by
          rw [map_mul, map_natCast, Nat.cast_succ]
          rfl
        rw [Nat.cast_succ, hsub2]
        ring
  have hD_Q := hD_poly Q
  have hD0 : D 0 = 0 := by simp [D]
  rw [hQ_eval, hD0] at hD_Q
  rcases mul_eq_zero.mp hD_Q.symm with hzero | hg0
  · exact hQ'_eval hzero
  · exact hj₀ hg0

end OMA.P_mo_116940

theorem OMA.solution : type_of% @OMA.S_mo_116940.main :=
  OMA.P_mo_116940.main_proof
