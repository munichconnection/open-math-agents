import OMAStatements.S_mo_132316

open MeasureTheory ProbabilityTheory OMA.S_mo_132316
open scoped ENNReal ProbabilityTheory

private theorem withDensity_compProd {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    (μ ν : Measure A) [SFinite μ] [SFinite ν]
    (P Q : Kernel A B) [IsSFiniteKernel P] [IsSFiniteKernel Q]
    (u : A → ℝ≥0∞) (w : A → B → ℝ≥0∞) (hu : Measurable u)
    (hw : Measurable fun xy : A × B => w xy.1 xy.2)
    (hμ : μ = ν.withDensity u) (hP : ∀ x, P x = (Q x).withDensity (w x)) :
    μ.compProd P = (ν.compProd Q).withDensity (fun xy => u xy.1 * w xy.1 xy.2) := by
  refine Measure.ext_of_lintegral _ (fun f hf => ?_)
  have huw : Measurable (fun xy : A × B => u xy.1 * w xy.1 xy.2) := (hu.comp measurable_fst).mul hw
  have hwf : Measurable (fun xy : A × B => w xy.1 xy.2 * f xy) := hw.mul hf
  have hSection (x : A) (f : A × B → ℝ≥0∞) (hf : Measurable f) : Measurable fun y => f (x,y) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [Measure.lintegral_compProd hf]
  calc
    (∫⁻ x, ∫⁻ y, f (x,y) ∂(P x) ∂μ) = ∫⁻ x, ∫⁻ y, w x y * f (x,y) ∂(Q x) ∂μ := by
      apply lintegral_congr
      intro x
      rw [hP x, lintegral_withDensity_eq_lintegral_mul _ (hSection x _ hw) (hSection x f hf)]
      rfl
    _ = ∫⁻ x, u x * (∫⁻ y, w x y * f (x,y) ∂(Q x)) ∂ν := by
      rw [hμ, lintegral_withDensity_eq_lintegral_mul _ hu (hwf.lintegral_kernel_prod_right' (κ := Q))]
      rfl
    _ = ∫⁻ x, ∫⁻ y, (u x * w x y) * f (x,y) ∂(Q x) ∂ν := by
      apply lintegral_congr
      intro x
      rw [← lintegral_const_mul (u x) (hSection x _ hwf)]
      simp only [mul_assoc]
    _ = ∫⁻ xy, f xy ∂((ν.compProd Q).withDensity fun xy => u xy.1 * w xy.1 xy.2) := by
      rw [lintegral_withDensity_eq_lintegral_mul _ huw hf, Measure.lintegral_compProd (huw.mul hf)]
      rfl

private theorem pathLaw_prob {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
    (K : ∀ n, Kernel (History E n) E) [∀ n, IsMarkovKernel (K n)] (n : ℕ) :
    IsProbabilityMeasure (pathLaw μ K n) := by
  induction n with
  | zero => change IsProbabilityMeasure μ; infer_instance
  | succ n ih =>
    letI := ih
    rw [pathLaw]
    change IsProbabilityMeasure ((pathLaw μ K n).compProd (K n))
    infer_instance

private theorem weight_measurable {E : Type*} [MeasurableSpace E]
    (w₀ : E → ℝ≥0∞) (w : ∀ n, History E n → E → ℝ≥0∞)
    (h₀ : Measurable w₀) (h : ∀ n, Measurable fun xy : History E n × E => w n xy.1 xy.2)
    (n : ℕ) : Measurable (pathWeight w₀ w n) := by
  induction n with
  | zero => exact h₀
  | succ n ih =>
    rw [pathWeight]
    exact (ih.comp measurable_fst).mul (h n)

private theorem path_density {E : Type*} [MeasurableSpace E]
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (P Q : ∀ n, Kernel (History E n) E) [∀ n, IsMarkovKernel (P n)] [∀ n, IsMarkovKernel (Q n)]
    (w₀ : E → ℝ≥0∞) (w : ∀ n, History E n → E → ℝ≥0∞)
    (h₀ : Measurable w₀) (hs : ∀ n, Measurable fun xy : History E n × E => w n xy.1 xy.2)
    (hμ : μ = ν.withDensity w₀) (hKernel : ∀ n h, P n h = (Q n h).withDensity (w n h))
    (n : ℕ) : pathLaw μ P n = (pathLaw ν Q n).withDensity (pathWeight w₀ w n) := by
  induction n with
  | zero => exact hμ
  | succ n ih =>
    letI := pathLaw_prob μ P n
    letI := pathLaw_prob ν Q n
    simpa only [pathLaw, pathWeight] using withDensity_compProd (pathLaw μ P n) (pathLaw ν Q n) (P n) (Q n) _ _
      (weight_measurable w₀ w h₀ hs n) (hs n) ih (hKernel n)

private theorem density_ratio {E : Type*} [MeasurableSpace E] (ρ : Measure E) (p q : E → ℝ≥0∞)
    (hp : Measurable p) (hq : Measurable q) (hSupport : ∀ x, q x = 0 → p x = 0) (hFinite : ∀ x, q x ≠ ∞) :
    (ρ.withDensity q).withDensity (fun x => p x / q x) = ρ.withDensity p := by
  change (ρ.withDensity q).withDensity (p / q) = ρ.withDensity p
  rw [← withDensity_mul ρ hq (hp.div hq)]
  congr 1
  funext x
  change q x * (p x / q x) = p x
  exact ENNReal.mul_div_cancel' (hSupport x) (fun h => (hFinite x h).elim)

private theorem pushforward_density {A B : Type*} [MeasurableSpace A] [mB : MeasurableSpace B]
    (μ ν : Measure A) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (R : A → B) (w : A → ℝ≥0∞) (hR : Measurable R) (hw : Measurable w) (hμ : μ = ν.withDensity w) :
    μ.map R = (ν.map R).withDensity ((μ.map R).rnDeriv (ν.map R)) ∧
    (fun x => (μ.map R).rnDeriv (ν.map R) (R x)) =ᵐ[ν] ν⁻[w | mB.comap R] := by
  have hAbs : μ ≪ ν := hμ ▸ withDensity_absolutelyContinuous _ _
  refine ⟨(Measure.withDensity_rnDeriv_eq _ _ (hAbs.map hR)).symm, ?_⟩
  have hRN : μ.rnDeriv ν =ᵐ[ν] w := hμ ▸ Measure.rnDeriv_withDensity ν hw
  exact (rnDeriv_map hAbs hR).trans (condLExp_congr_ae hRN)

theorem OMA.solution : type_of% @OMA.S_mo_132316.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E _ μ ν _ _ P Q _ _ w₀ w h₀ hs hμ hKernel n
    let _ := pathLaw_prob ν Q n
    have he := path_density μ ν P Q w₀ w h₀ hs hμ hKernel n
    refine ⟨he, ?_⟩
    rw [he]
    exact Measure.rnDeriv_withDensity _ (weight_measurable w₀ w h₀ hs n)
  · intro E _ ρ p q hp hq hSupport hFinite
    exact density_ratio ρ p q hp hq hSupport hFinite
  · intro A B _ _ μ ν _ _ R w hR hw hμ
    exact pushforward_density μ ν R w hR hw hμ
