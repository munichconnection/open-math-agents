import OMAStatements.S_mo_278333

namespace OMA.P278333

open MeasureTheory Filter
open scoped ENNReal Topology InnerProductSpace

section LpHelpers

private lemma ofReal_norm_sq_Lp {Ω E : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup E] (f : Lp E 2 μ) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ ω, ‖f ω‖ₑ ^ (2 : ℕ) ∂μ := by
  have hp0 : (2 : ℝ≥0∞) ≠ 0 := two_ne_zero
  have hpt : (2 : ℝ≥0∞) ≠ ∞ := ENNReal.ofNat_ne_top
  have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [Lp.norm_def, ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top f)]
  rw [eLpNorm_eq_eLpNorm' hp0 hpt, eLpNorm', ht, one_div]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2 : ℝ)⁻¹ * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]
  simp only [ENNReal.rpow_two]

private lemma ofReal_norm_sq_lp {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    (v : lp H 2) :
    ENNReal.ofReal (‖v‖ ^ 2) = ∑' i : ℕ, ‖v i‖ₑ ^ (2 : ℕ) := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hnorm : ‖v‖ ^ 2 = ∑' i : ℕ, ‖v i‖ ^ 2 := by
    have h := lp.norm_rpow_eq_tsum hp v
    simpa only [ht, Real.rpow_two] using h
  have hsum : Summable fun i : ℕ => ‖v i‖ ^ 2 := by
    have h := (lp.memℓp v).summable hp
    simpa only [ht, Real.rpow_two] using h
  rw [hnorm, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hsum]
  refine tsum_congr fun i => ?_
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private noncomputable def lpProj (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] (i : ℕ) : lp H 2 →L[ℂ] H i :=
  LinearMap.mkContinuous
    { toFun := fun v => v i
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun v => (lp.norm_apply_le_norm two_ne_zero v i).trans_eq (one_mul _).symm)

private lemma lpProj_apply {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] (i : ℕ) (v : lp H 2) : lpProj H i v = v i :=
  rfl

private noncomputable def lpSingleCLM (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] (i : ℕ) : H i →L[ℂ] lp H 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => lp.single 2 i x
      map_add' := fun x y => lp.single_add 2 i x y
      map_smul' := fun c x => by
        ext j
        simp only [lp.single_apply, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply]
        by_cases h : j = i
        · subst h; simp only [Pi.single_eq_same]
        · simp only [Pi.single_eq_of_ne h, smul_zero] }
    1
    (fun x => by
      rw [one_mul]
      have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
      have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
      have hsq : ‖lp.single 2 i x‖ ^ 2 = ‖x‖ ^ 2 := by
        have h := lp.norm_rpow_eq_tsum hp (lp.single 2 i x)
        simp only [ht, Real.rpow_two, lp.single_apply] at h
        rw [h]
        rw [← tsum_ite_eq i (fun _ => ‖x‖ ^ 2)]
        refine tsum_congr fun j => ?_
        by_cases hj : j = i
        · subst hj; simp only [Pi.single_eq_same, ↓reduceIte]
        · simp only [Pi.single_eq_of_ne hj, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
            not_false_eq_true, zero_pow, hj, ↓reduceIte]
      have hsq2 : ‖lp.single 2 i x‖ = ‖x‖ := by
        nlinarith [norm_nonneg (lp.single 2 i x), norm_nonneg x]
      exact hsq2.le)

private lemma lpSingleCLM_norm {H : ℕ → Type*} [∀ i, NormedAddCommGroup (H i)]
    [∀ i, NormedSpace ℂ (H i)] (i : ℕ) (x : H i) :
    ‖lpSingleCLM H i x‖ = ‖x‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
  have hsq : ‖lpSingleCLM H i x‖ ^ 2 = ‖x‖ ^ 2 := by
    change ‖lp.single 2 i x‖ ^ 2 = ‖x‖ ^ 2
    have h := lp.norm_rpow_eq_tsum hp (lp.single 2 i x)
    simp only [ht, Real.rpow_two, lp.single_apply] at h
    rw [h, ← tsum_ite_eq i (fun _ => ‖x‖ ^ 2)]
    refine tsum_congr fun j => ?_
    by_cases hj : j = i
    · subst hj; simp only [Pi.single_eq_same, ↓reduceIte]
    · simp only [Pi.single_eq_of_ne hj, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, hj, ↓reduceIte]
  nlinarith [norm_nonneg (lpSingleCLM H i x), norm_nonneg x]

private noncomputable def coordMap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (i : ℕ) : Lp (lp H 2) 2 μ →L[ℂ] Lp (H i) 2 μ :=
  (lpProj H i).compLpL 2 μ

private lemma coordMap_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (i : ℕ) (s : Lp (lp H 2) 2 μ) :
    ∀ᵐ ω ∂μ, (coordMap μ H i s) ω = (s ω) i :=
  (lpProj H i).coeFn_compLpL s

private lemma norm_sq_eq_tsum_coordMap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (s : Lp (lp H 2) 2 μ) :
    ENNReal.ofReal (‖s‖ ^ 2) = ∑' i : ℕ, ENNReal.ofReal (‖coordMap μ H i s‖ ^ 2) := by
  rw [ofReal_norm_sq_Lp s]
  have hae : (fun ω => ‖s ω‖ₑ ^ (2 : ℕ)) = (fun ω => ∑' i : ℕ, ‖(s ω) i‖ₑ ^ (2 : ℕ)) := by
    ext ω
    rw [← ofReal_norm_sq_lp (s ω), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [hae, lintegral_tsum]
  · refine tsum_congr fun i => ?_
    rw [ofReal_norm_sq_Lp (coordMap μ H i s)]
    refine lintegral_congr_ae ?_
    filter_upwards [coordMap_ae μ H i s] with ω hω
    rw [hω]
  · intro i
    exact (((lpProj H i).comp_memLp s).1.enorm.pow_const 2)

private lemma memℓp_coordMap {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (s : Lp (lp H 2) 2 μ) :
    Memℓp (fun i : ℕ => coordMap μ H i s) 2 := by
  have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simp only [ht, Real.rpow_two]
  have hsum := norm_sq_eq_tsum_coordMap μ H s
  have hne : (∑' i : ℕ, ENNReal.ofReal (‖coordMap μ H i s‖ ^ 2)) ≠ ∞ := by
    rw [← hsum]
    exact ENNReal.ofReal_ne_top
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using ENNReal.summable_toReal hne

private noncomputable def forwardLI {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)] :
    Lp (lp H 2) 2 μ →ₗᵢ[ℂ] lp (fun i : ℕ => Lp (H i) 2 μ) 2 where
  toFun s := ⟨fun i => coordMap μ H i s, memℓp_coordMap μ H s⟩
  map_add' s t := by
    apply lp.ext
    funext i
    simp only [lp.coeFn_add, Pi.add_apply, map_add]
  map_smul' c s := by
    apply lp.ext
    funext i
    simp only [lp.coeFn_smul, Pi.smul_apply, map_smul, RingHom.id_apply]
  norm_map' s := by
    have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
    have ht : (2 : ℝ≥0∞).toReal = 2 := by simp
    change ‖(⟨fun i => coordMap μ H i s, memℓp_coordMap μ H s⟩ :
      lp (fun i => Lp (H i) 2 μ) 2)‖ = ‖s‖
    have h1 : ‖(⟨fun i => coordMap μ H i s, memℓp_coordMap μ H s⟩ :
        lp (fun i => Lp (H i) 2 μ) 2)‖ ^ 2 = ∑' i, ‖coordMap μ H i s‖ ^ 2 := by
      have h := lp.norm_rpow_eq_tsum hp
        (⟨fun i => coordMap μ H i s, memℓp_coordMap μ H s⟩ : lp (fun i => Lp (H i) 2 μ) 2)
      simpa only [ht, Real.rpow_two] using h
    have h2 : ENNReal.ofReal (∑' i, ‖coordMap μ H i s‖ ^ 2) = ENNReal.ofReal (‖s‖ ^ 2) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _)
        (by
          have hm := memℓp_coordMap μ H s
          rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at hm
          simpa only [ht, Real.rpow_two] using hm)]
      exact (norm_sq_eq_tsum_coordMap μ H s).symm
    have h3 := congrArg ENNReal.toReal h2
    rw [ENNReal.toReal_ofReal (tsum_nonneg fun _ => sq_nonneg _),
      ENNReal.toReal_ofReal (sq_nonneg _), ← h1] at h3
    nlinarith [norm_nonneg (⟨fun i => coordMap μ H i s, memℓp_coordMap μ H s⟩ :
      lp (fun i => Lp (H i) 2 μ) 2), norm_nonneg s]

private noncomputable def singleLpLI {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
    (i : ℕ) : Lp (H i) 2 μ →ₗᵢ[ℂ] Lp (lp H 2) 2 μ where
  toLinearMap := ((lpSingleCLM H i).compLpL 2 μ).toLinearMap
  norm_map' f := by
    change ‖(lpSingleCLM H i).compLpL 2 μ f‖ = ‖f‖
    have h1 : ENNReal.ofReal (‖(lpSingleCLM H i).compLpL 2 μ f‖ ^ 2) =
        ENNReal.ofReal (‖f‖ ^ 2) := by
      rw [ofReal_norm_sq_Lp, ofReal_norm_sq_Lp]
      refine lintegral_congr_ae ?_
      filter_upwards [(lpSingleCLM H i).coeFn_compLpL f] with ω hω
      rw [hω, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), lpSingleCLM_norm,
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h2 := congrArg ENNReal.toReal h1
    rw [ENNReal.toReal_ofReal (sq_nonneg _), ENNReal.toReal_ofReal (sq_nonneg _)] at h2
    nlinarith [norm_nonneg ((lpSingleCLM H i).compLpL 2 μ f), norm_nonneg f]

private lemma singleLpLI_orthog {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)] :
    OrthogonalFamily ℂ (fun i : ℕ => Lp (H i) 2 μ) (singleLpLI μ H) := by
  intro i j hij x y
  rw [L2.inner_def]
  refine integral_eq_zero_of_ae ?_
  filter_upwards [(lpSingleCLM H i).coeFn_compLpL x,
    (lpSingleCLM H j).coeFn_compLpL y] with ω hx hy
  change ⟪((lpSingleCLM H i).compLpL 2 μ x) ω, ((lpSingleCLM H j).compLpL 2 μ y) ω⟫_ℂ = 0
  rw [hx, hy]
  change ⟪lp.single 2 i (x ω), lp.single 2 j (y ω)⟫_ℂ = 0
  rw [lp.inner_single_left, lp.single_apply_ne 2 j (y ω) hij, inner_zero_right]

private noncomputable def lpSwapEquiv {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] :
    Lp (lp H 2) 2 μ ≃ₗᵢ[ℂ] lp (fun i : ℕ => Lp (H i) 2 μ) 2 := by
  refine LinearIsometryEquiv.ofSurjective (forwardLI μ H) ?_
  intro f
  have hV := singleLpLI_orthog μ H
  refine ⟨hV.linearIsometry f, ?_⟩
  apply lp.ext
  funext j
  change coordMap μ H j (∑' i : ℕ, singleLpLI μ H i (f i)) = f j
  rw [(coordMap μ H j).map_tsum (hV.summable_of_lp f)]
  rw [← tsum_ite_eq j (fun _ => f j)]
  refine tsum_congr fun i => ?_
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    ext1
    filter_upwards [coordMap_ae μ H i (singleLpLI μ H i (f i)),
      (lpSingleCLM H i).coeFn_compLpL (f i)] with ω h1 h2
    have h1' : (coordMap μ H i (singleLpLI μ H i (f i))) ω = ((singleLpLI μ H i (f i)) ω) i := h1
    have h2' : ((singleLpLI μ H i (f i)) ω) = lp.single 2 i ((f i) ω) := h2
    rw [h1', h2', lp.single_apply_self]
  · rw [if_neg hij]
    ext1
    filter_upwards [coordMap_ae μ H j (singleLpLI μ H i (f i)),
      (lpSingleCLM H i).coeFn_compLpL (f i), Lp.coeFn_zero (H j) 2 μ] with ω h1 h2 h0
    have h1' : (coordMap μ H j (singleLpLI μ H i (f i))) ω = ((singleLpLI μ H i (f i)) ω) j := h1
    have h2' : ((singleLpLI μ H i (f i)) ω) = lp.single 2 i ((f i) ω) := h2
    rw [h1', h2', lp.single_apply_ne 2 i ((f i) ω) (Ne.symm hij), h0, Pi.zero_apply]

private lemma lpSwapEquiv_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (H : ℕ → Type*) [∀ i, NormedAddCommGroup (H i)] [∀ i, InnerProductSpace ℂ (H i)]
    [∀ i, CompleteSpace (H i)] (s : Lp (lp H 2) 2 μ) (i : ℕ) :
    ∀ᵐ ω ∂μ, (lpSwapEquiv μ H s i) ω = (s ω) i := by
  change ∀ᵐ ω ∂μ, (coordMap μ H i s) ω = (s ω) i
  exact coordMap_ae μ H i s

end LpHelpers

section VariableDimension

private noncomputable def indicatorFun {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] (A : Set Ω) (hA : MeasurableSet A) (g : Lp E 2 μ) :
    Lp E 2 μ :=
  ((Lp.memLp g).indicator hA).toLp (A.indicator g)

private lemma indicatorFun_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] (A : Set Ω) (hA : MeasurableSet A) (g : Lp E 2 μ) :
    ∀ᵐ ω ∂μ, (indicatorFun μ A hA g) ω = A.indicator g ω :=
  ((Lp.memLp g).indicator hA).coeFn_toLp

private lemma indicatorFun_add {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] (A : Set Ω) (hA : MeasurableSet A) (g₁ g₂ : Lp E 2 μ) :
    indicatorFun μ A hA (g₁ + g₂) = indicatorFun μ A hA g₁ + indicatorFun μ A hA g₂ := by
  ext1
  filter_upwards [indicatorFun_ae μ A hA (g₁ + g₂), indicatorFun_ae μ A hA g₁,
    indicatorFun_ae μ A hA g₂,
    Lp.coeFn_add (indicatorFun μ A hA g₁) (indicatorFun μ A hA g₂),
    Lp.coeFn_add g₁ g₂] with ω h12 h1 h2 hadd hsum
  rw [h12, hadd, Pi.add_apply, h1, h2]
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, hsum, Pi.add_apply]
  · simp only [Set.indicator_of_notMem hω, add_zero]

private lemma indicatorFun_smul {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] (A : Set Ω) (hA : MeasurableSet A)
    (c : ℂ) (g : Lp E 2 μ) :
    indicatorFun μ A hA (c • g) = c • indicatorFun μ A hA g := by
  ext1
  filter_upwards [indicatorFun_ae μ A hA (c • g), indicatorFun_ae μ A hA g,
    Lp.coeFn_smul c (indicatorFun μ A hA g), Lp.coeFn_smul c g] with ω hcs hg hsmul hsm
  rw [hcs, hsmul, Pi.smul_apply, hg]
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, hsm, Pi.smul_apply]
  · simp only [Set.indicator_of_notMem hω, smul_zero]

private lemma indicatorFun_norm_le {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] (A : Set Ω) (hA : MeasurableSet A) (g : Lp E 2 μ) :
    ‖indicatorFun μ A hA g‖ ≤ ‖g‖ := by
  rw [Lp.norm_def, Lp.norm_def]
  refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top g) ?_
  rw [eLpNorm_congr_ae (indicatorFun_ae μ A hA g)]
  refine eLpNorm_mono_ae (.of_forall fun ω => ?_)
  by_cases hω : ω ∈ A
  · simp only [Set.indicator_of_mem hω, le_refl]
  · simp only [Set.indicator_of_notMem hω, norm_zero, norm_nonneg]

private noncomputable def indicatorOp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set Ω) (hA : MeasurableSet A) :
    Lp E 2 μ →L[ℂ] Lp E 2 μ :=
  LinearMap.mkContinuous
    { toFun := indicatorFun μ A hA
      map_add' := indicatorFun_add μ A hA
      map_smul' := indicatorFun_smul μ A hA }
    1
    (fun g => (indicatorFun_norm_le μ A hA g).trans_eq (one_mul _).symm)

private lemma indicatorOp_ae {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A : Set Ω) (hA : MeasurableSet A) (g : Lp E 2 μ) :
    ∀ᵐ ω ∂μ, (indicatorOp μ A hA g) ω = A.indicator g ω :=
  indicatorFun_ae μ A hA g

private noncomputable def sliceOp {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (δ : Ω → ℕ∞) (hδ : Measurable δ) (k : ℕ) :
    Lp OMA.S_mo_278333.SeqL2 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (indicatorOp μ {ω : Ω | (δ ω : ℕ∞) ≤ k} (hδ trivial)).comp
    (coordMap μ (fun _ : ℕ => ℂ) k)

private lemma mem_directIntegralSubmodule_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (δ : Ω → ℕ∞) (hδ : Measurable δ) (s : Lp OMA.S_mo_278333.SeqL2 2 μ) :
    s ∈ OMA.S_mo_278333.directIntegralSubmodule μ δ ↔
      ∀ k : ℕ, s ∈ (sliceOp μ δ hδ k).ker := by
  change (∀ᵐ ω ∂μ, ∀ k : ℕ, (δ ω : ℕ∞) ≤ k → (s ω) k = 0) ↔
    ∀ k : ℕ, sliceOp μ δ hδ k s = 0
  rw [ae_all_iff]
  refine forall_congr' fun k => ?_
  rw [Lp.ext_iff]
  let A : Set Ω := {ω : Ω | (δ ω : ℕ∞) ≤ k}
  let g := coordMap μ (fun _ : ℕ => ℂ) k s
  constructor
  · intro hk
    filter_upwards [hk, indicatorOp_ae μ A (hδ trivial) g,
      coordMap_ae μ (fun _ : ℕ => ℂ) k s, Lp.coeFn_zero ℂ 2 μ] with ω hω hind hcm h0
    rw [h0, Pi.zero_apply]
    have hsl : (sliceOp μ δ hδ k s) ω = (indicatorOp μ A (hδ trivial) g) ω := rfl
    rw [hsl, hind]
    by_cases hle : ω ∈ A
    · have hle' : (δ ω : ℕ∞) ≤ k := hle
      rw [Set.indicator_of_mem hle, hcm, hω hle']
    · rw [Set.indicator_of_notMem hle]
  · intro hk
    filter_upwards [hk, indicatorOp_ae μ A (hδ trivial) g,
      coordMap_ae μ (fun _ : ℕ => ℂ) k s, Lp.coeFn_zero ℂ 2 μ] with ω hω hind hcm h0 hle
    have hsl : (sliceOp μ δ hδ k s) ω = (indicatorOp μ A (hδ trivial) g) ω := rfl
    have hval : (indicatorOp μ A (hδ trivial) g) ω = 0 := by
      rw [← hsl, hω, h0, Pi.zero_apply]
    have hmem : ω ∈ A := hle
    rw [hind, Set.indicator_of_mem hmem, hcm] at hval
    exact hval

private lemma completeSpace_directIntegralSubmodule {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (δ : Ω → ℕ∞) (hδ : Measurable δ) :
    CompleteSpace (OMA.S_mo_278333.directIntegralSubmodule μ δ) := by
  have hclosed : IsClosed (OMA.S_mo_278333.directIntegralSubmodule μ δ :
      Set (Lp OMA.S_mo_278333.SeqL2 2 μ)) := by
    have heq : (OMA.S_mo_278333.directIntegralSubmodule μ δ :
        Set (Lp OMA.S_mo_278333.SeqL2 2 μ)) =
        ⋂ k : ℕ, ((sliceOp μ δ hδ k).ker : Set (Lp OMA.S_mo_278333.SeqL2 2 μ)) := by
      ext s
      simp only [SetLike.mem_coe, Set.mem_iInter]
      exact mem_directIntegralSubmodule_iff μ δ hδ s
    rw [heq]
    exact isClosed_iInter fun k => (sliceOp μ δ hδ k).isClosed_ker
  exact hclosed.completeSpace_coe

private noncomputable def sliceOp2 {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (hd : ∀ i, Measurable (d i)) (p : ℕ × ℕ) :
    Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ →L[ℂ] Lp ℂ 2 μ :=
  (sliceOp μ (d p.1) (hd p.1) p.2).comp (coordMap μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) p.1)

private lemma mem_sumDirectIntegralSubmodule_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (hd : ∀ i, Measurable (d i))
    (s : Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ) :
    s ∈ OMA.S_mo_278333.sumDirectIntegralSubmodule μ d ↔
      ∀ p : ℕ × ℕ, s ∈ (sliceOp2 μ d hd p).ker := by
  change (∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((s ω) i) k = 0) ↔
    ∀ p : ℕ × ℕ, sliceOp2 μ d hd p s = 0
  have hae1 : (∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((s ω) i) k = 0) ↔
      ∀ i : ℕ, coordMap μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) i s ∈
        OMA.S_mo_278333.directIntegralSubmodule μ (d i) := by
    rw [ae_all_iff]
    refine forall_congr' fun i => ?_
    change (∀ᵐ ω ∂μ, ∀ k : ℕ, (d i ω : ℕ∞) ≤ k → ((s ω) i) k = 0) ↔
      ∀ᵐ ω ∂μ, ∀ k : ℕ, (d i ω : ℕ∞) ≤ k → ((coordMap μ _ i s) ω) k = 0
    constructor
    · intro h
      filter_upwards [h, coordMap_ae μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) i s] with ω hω hcm k hk
      rw [hcm]
      exact hω k hk
    · intro h
      filter_upwards [h, coordMap_ae μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) i s] with ω hω hcm k hk
      rw [← hcm]
      exact hω k hk
  rw [hae1]
  simp_rw [mem_directIntegralSubmodule_iff μ (d _) (hd _)]
  constructor
  · intro h p
    exact h p.1 p.2
  · intro h i k
    exact h (i, k)

private lemma completeSpace_sumDirectIntegralSubmodule {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (d : ℕ → Ω → ℕ∞) (hd : ∀ i, Measurable (d i)) :
    CompleteSpace (OMA.S_mo_278333.sumDirectIntegralSubmodule μ d) := by
  have hclosed : IsClosed (OMA.S_mo_278333.sumDirectIntegralSubmodule μ d :
      Set (Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ)) := by
    have heq : (OMA.S_mo_278333.sumDirectIntegralSubmodule μ d :
        Set (Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ)) =
        ⋂ p : ℕ × ℕ, ((sliceOp2 μ d hd p).ker :
          Set (Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ)) := by
      ext s
      simp only [SetLike.mem_coe, Set.mem_iInter]
      exact mem_sumDirectIntegralSubmodule_iff μ d hd s
    rw [heq]
    exact isClosed_iInter fun p => (sliceOp2 μ d hd p).isClosed_ker
  exact hclosed.completeSpace_coe

private lemma lpSwap_mem_iff {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (s : Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ) :
    s ∈ OMA.S_mo_278333.sumDirectIntegralSubmodule μ d ↔
      ∀ i : ℕ, lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s i ∈
        OMA.S_mo_278333.directIntegralSubmodule μ (d i) := by
  change (∀ᵐ ω ∂μ, ∀ i k : ℕ, (d i ω : ℕ∞) ≤ k → ((s ω) i) k = 0) ↔
    ∀ i : ℕ, ∀ᵐ ω ∂μ, ∀ k : ℕ, (d i ω : ℕ∞) ≤ k →
      ((lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s i) ω) k = 0
  rw [ae_all_iff]
  refine forall_congr' fun i => ?_
  constructor
  · intro h
    filter_upwards [h, lpSwapEquiv_ae μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s i]
      with ω hω hsw k hk
    rw [hsw]
    exact hω k hk
  · intro h
    filter_upwards [h, lpSwapEquiv_ae μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s i]
      with ω hω hsw k hk
    rw [← hsw]
    exact hω k hk

private lemma diLift_mem {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (f : lp (fun _ : ℕ => Lp OMA.S_mo_278333.SeqL2 2 μ) 2)
    (hf : ∀ i : ℕ, f i ∈ OMA.S_mo_278333.directIntegralSubmodule μ (d i)) :
    Memℓp (fun i => (⟨f i, hf i⟩ : OMA.S_mo_278333.directIntegralSubmodule μ (d i))) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable (fun i => ‖f i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp f)
  exact (memℓp_gen_iff hp).mpr hsum

private noncomputable def diLift {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (f : lp (fun _ : ℕ => Lp OMA.S_mo_278333.SeqL2 2 μ) 2)
    (hf : ∀ i : ℕ, f i ∈ OMA.S_mo_278333.directIntegralSubmodule μ (d i)) :
    lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2 :=
  ⟨fun i => ⟨f i, hf i⟩, diLift_mem μ d f hf⟩

private lemma diLift_norm {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) (f : lp (fun _ : ℕ => Lp OMA.S_mo_278333.SeqL2 2 μ) 2)
    (hf : ∀ i : ℕ, f i ∈ OMA.S_mo_278333.directIntegralSubmodule μ (d i)) :
    ‖diLift μ d f hf‖ = ‖f‖ := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsq : ‖diLift μ d f hf‖ ^ (2 : ℝ≥0∞).toReal = ‖f‖ ^ (2 : ℝ≥0∞).toReal := by
    rw [lp.norm_rpow_eq_tsum hp, lp.norm_rpow_eq_tsum hp]
    rfl
  exact Real.rpow_left_injOn hp.ne' (norm_nonneg _) (norm_nonneg _) hsq

private lemma diDrop_mem {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞)
    (g : lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2) :
    Memℓp (fun i => (g i : Lp OMA.S_mo_278333.SeqL2 2 μ)) 2 := by
  have hp : 0 < (2 : ℝ≥0∞).toReal := by simp
  have hsum : Summable (fun i => ‖g i‖ ^ (2 : ℝ≥0∞).toReal) :=
    (memℓp_gen_iff hp).mp (lp.memℓp g)
  exact (memℓp_gen_iff hp).mpr hsum

private noncomputable def diDrop {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞)
    (g : lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2) :
    lp (fun _ : ℕ => Lp OMA.S_mo_278333.SeqL2 2 μ) 2 :=
  ⟨fun i => (g i : Lp OMA.S_mo_278333.SeqL2 2 μ), diDrop_mem μ d g⟩

private noncomputable def directIntegralFwd {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) :
    OMA.S_mo_278333.sumDirectIntegralSubmodule μ d →ₗᵢ[ℂ]
      lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2 where
  toFun s := diLift μ d (lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s.1)
    ((lpSwap_mem_iff μ d s.1).mp s.2)
  map_add' s t := by
    apply lp.ext
    funext i
    apply Subtype.ext
    change lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) (s.1 + t.1) i =
      lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s.1 i +
        lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) t.1 i
    rw [map_add]
    rfl
  map_smul' c s := by
    apply lp.ext
    funext i
    apply Subtype.ext
    change lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) (c • s.1) i =
      c • lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s.1 i
    rw [map_smul]
    rfl
  norm_map' s := by
    change ‖diLift μ d (lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s.1) _‖ = ‖s‖
    rw [diLift_norm, (lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2)).norm_map s.1]
    rfl

private noncomputable def directIntegralSwapEquiv {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : ℕ → Ω → ℕ∞) :
    OMA.S_mo_278333.sumDirectIntegralSubmodule μ d ≃ₗᵢ[ℂ]
      lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2 := by
  refine LinearIsometryEquiv.ofSurjective (directIntegralFwd μ d) ?_
  intro g
  let Φ := lpSwapEquiv μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2)
  let g' := diDrop μ d g
  have hs : Φ.symm g' ∈ OMA.S_mo_278333.sumDirectIntegralSubmodule μ d := by
    rw [lpSwap_mem_iff μ d (Φ.symm g')]
    intro i
    change Φ (Φ.symm g') i ∈ OMA.S_mo_278333.directIntegralSubmodule μ (d i)
    rw [Φ.apply_symm_apply g']
    exact (g i).2
  refine ⟨⟨Φ.symm g', hs⟩, ?_⟩
  apply lp.ext
  funext i
  apply Subtype.ext
  change Φ (Φ.symm g') i = (g i : Lp OMA.S_mo_278333.SeqL2 2 μ)
  rw [Φ.apply_symm_apply g']
  rfl

end VariableDimension

theorem main_proof :
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (H : ℕ → Type) [∀ i : ℕ, NormedAddCommGroup (H i)]
      [∀ i : ℕ, InnerProductSpace ℂ (H i)] [∀ i : ℕ, CompleteSpace (H i)],
      ∃ Φ : Lp (lp H 2) 2 μ ≃ₗᵢ[ℂ] lp (fun i : ℕ => Lp (H i) 2 μ) 2,
        ∀ (s : Lp (lp H 2) 2 μ) (i : ℕ), ∀ᵐ ω ∂μ, (Φ s i) ω = (s ω) i) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [SigmaFinite μ]
      (d : ℕ → Ω → ℕ∞), (∀ i : ℕ, Measurable (d i)) →
      CompleteSpace (OMA.S_mo_278333.sumDirectIntegralSubmodule μ d) ∧
      (∀ i : ℕ, CompleteSpace (OMA.S_mo_278333.directIntegralSubmodule μ (d i))) ∧
      ∃ Ψ : OMA.S_mo_278333.sumDirectIntegralSubmodule μ d ≃ₗᵢ[ℂ]
          lp (fun i : ℕ => OMA.S_mo_278333.directIntegralSubmodule μ (d i)) 2,
        ∀ (s : OMA.S_mo_278333.sumDirectIntegralSubmodule μ d) (i : ℕ), ∀ᵐ ω ∂μ,
          (((Ψ s i : OMA.S_mo_278333.directIntegralSubmodule μ (d i)) :
            Lp OMA.S_mo_278333.SeqL2 2 μ) ω) =
            ((s : Lp (lp (fun _ : ℕ => OMA.S_mo_278333.SeqL2) 2) 2 μ) ω) i) := by
  refine ⟨?_, ?_⟩
  · intro Ω _ μ _ H _ _ _
    exact ⟨lpSwapEquiv μ H, lpSwapEquiv_ae μ H⟩
  · intro Ω _ μ _ d hd
    refine ⟨completeSpace_sumDirectIntegralSubmodule μ d hd,
      fun i => completeSpace_directIntegralSubmodule μ (d i) (hd i),
      directIntegralSwapEquiv μ d, fun s i => ?_⟩
    exact lpSwapEquiv_ae μ (fun _ : ℕ => OMA.S_mo_278333.SeqL2) s.1 i

end OMA.P278333

theorem OMA.solution : type_of% @OMA.S_mo_278333.main := OMA.P278333.main_proof
