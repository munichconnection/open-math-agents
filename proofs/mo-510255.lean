import OMAStatements.S_mo_510255
import Mathlib.Algebra.Group.ULift
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma

open Filter MeasureTheory OMA.S_mo_510255
open scoped Topology

universe u

/-- Use a copy of the real line in the universe quantified by the statement. -/
private abbrev LiftedReal := ULift.{u} ℝ

private noncomputable def realCharacter (w : ℝ) : Dual LiftedReal.{u} :=
  ⟨⟨fun x => Real.fourierChar (x.down * w),
      Real.continuous_fourierChar.comp
        (Homeomorph.ulift.continuous.mul continuous_const)⟩,
    fun x y => by
      change Real.fourierChar ((x.down + y.down) * w) =
        Real.fourierChar (x.down * w) * Real.fourierChar (y.down * w)
      simp only [add_mul, AddChar.map_add_eq_mul]⟩

private theorem realCharacter_kernel (w x : ℝ) :
    fourierKernel (realCharacter.{u} w) (ULift.up x) =
      (Real.fourierChar (-(x * w)) : ℂ) := by
  exact congrArg (fun z : Circle => (z : ℂ))
    (Real.fourierChar.map_neg_eq_inv (x * w)).symm

private theorem dirac_transform_norm (χ : Dual LiftedReal.{u}) :
    ‖fourierStieltjes (VectorMeasure.dirac (ULift.up (1 : ℝ)) (1 : ℂ)) χ‖ = 1 := by
  rw [fourierStieltjes, complexIntegral, VectorMeasure.integral_dirac]
  change ‖fourierKernel χ (ULift.up 1) * (1 : ℂ)‖ = 1
  rw [mul_one]
  exact Circle.norm_coe _

private theorem dirac_no_integrable_second_transform :
    ¬ HasSecondTransformOfEqualNorm (volume.map (ULift.up : ℝ → LiftedReal.{u}))
      (VectorMeasure.dirac (ULift.up (1 : ℝ)) (1 : ℂ)) := by
  rintro ⟨h, _, hTransform, _⟩
  have hLimit := (Real.tendsto_integral_exp_smul_cocompact (fun x => h (ULift.up x))).norm
  simp only [norm_zero] at hLimit
  have hNorm (w : ℝ) :
      ‖∫ x : ℝ, Real.fourierChar (-(x * w)) • h (ULift.up x)‖ = 1 := by
    let χ := realCharacter.{u} w
    let e : ℝ ≃ᵐ LiftedReal.{u} := Homeomorph.ulift.symm.toMeasurableEquiv
    have hIntegral := integral_map_equiv (μ := volume) e (fun x => fourierKernel χ x * h x)
    change (∫ x, fourierKernel χ x * h x ∂(volume.map ULift.up)) =
      (∫ x : ℝ, fourierKernel χ (ULift.up x) * h (ULift.up x)) at hIntegral
    calc
      _ = ‖∫ x : ℝ, fourierKernel χ (ULift.up x) * h (ULift.up x)‖ := by
        congr 1
        apply integral_congr_ae
        refine Eventually.of_forall fun x => ?_
        change (Real.fourierChar (-(x * w)) : ℂ) * h (ULift.up x) =
          fourierKernel χ (ULift.up x) * h (ULift.up x)
        exact congrArg (fun z : ℂ => z * h (ULift.up x)) (realCharacter_kernel.{u} w x).symm
      _ = 1 := by
        rw [← hIntegral, hTransform]
        exact dirac_transform_norm _
  simp_rw [hNorm] at hLimit
  exact one_ne_zero (tendsto_const_nhds_iff.mp (hLimit.mono_left atTop_le_cocompact))

private theorem second_question_fails_on_real :
    ¬ (∀ m : Measure LiftedReal.{u}, m.IsAddHaarMeasure → m.Regular →
      ∀ μ : ComplexMeasure LiftedReal.{u}, IsFiniteMeasure μ.variation → μ.variation.Regular →
        HasSecondTransformOfEqualNorm m μ) := by
  intro h
  let μ : ComplexMeasure LiftedReal.{u} := VectorMeasure.dirac (ULift.up 1) 1
  have hVariation : μ.variation = Measure.dirac (ULift.up 1) := by
    simp [μ]
  have hFinite : IsFiniteMeasure μ.variation := by
    rw [hVariation]
    infer_instance
  have hRegular : μ.variation.Regular := by
    rw [hVariation]
    infer_instance
  let m : Measure LiftedReal.{u} := volume.map ULift.up
  let e : ℝ ≃+ LiftedReal.{u} := AddEquiv.ulift.symm
  have he : Continuous e := Homeomorph.ulift.symm.continuous
  have heInv : Continuous e.symm := Homeomorph.ulift.continuous
  have hHaar : m.IsAddHaarMeasure := e.isAddHaarMeasure_map volume he heInv
  have hmRegular : m.Regular := Measure.Regular.map Homeomorph.ulift.symm
  exact dirac_no_integrable_second_transform (h m hHaar hmRegular μ hFinite hRegular)

local instance : LocallyCompactSpace LiftedReal.{u} :=
  Homeomorph.ulift.locallyCompactSpace_iff.mpr inferInstance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_510255.main) := by
  intro h
  exact second_question_fails_on_real (h LiftedReal).2

