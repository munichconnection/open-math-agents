import OMAStatements.S_mo_300009

/-!
# Counterexample to MathOverflow 300009

For any prime `p`, let `F := PadicAlgCl p` and equip `RatFunc F` with the Gauss valuation `v`
with parameter `c := (p : ℝ) ^ (-Real.sqrt 2 / 2)`. Let `K := Valuation.Completion v`.
Since `Real.sqrt 2` is irrational, `|Fˣ| ∩ c ^ ℤ = {1}`, so the residue field of `O_K` is
perfect of characteristic `p`, `O_K` is `p`-adically complete and `p`-torsionfree of rank 1, and
`K` contains all `p`-power roots of unity and compatible `p`-power roots of `p`. However, `K` is
not perfectoid: `X` (and `u * X` for suitable `u ∈ F`) has norm avoiding `|Fˣ| * c ^ (p * ℤ)` and
exceeding `‖p‖` (or `‖ϖ ^ p‖`), so Frobenius fails to be surjective on `O_K ⧸ p O_K` and on
`O_K ⧸ ϖ ^ p O_K`.
-/

namespace OMA.P300009

open Polynomial Valuation
open scoped NNReal

section Construction

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def cParam : ℝ := (p : ℝ) ^ (-Real.sqrt 2 / 2)

lemma one_lt_p_real : (1 : ℝ) < (p : ℝ) :=
  Nat.one_lt_cast.mpr hp.1.one_lt

lemma p_real_pos : (0 : ℝ) < (p : ℝ) :=
  zero_lt_one.trans (one_lt_p_real p)

lemma sqrt_two_div_two_bounds : (1 : ℝ) / 2 < Real.sqrt 2 / 2 ∧ Real.sqrt 2 / 2 < 1 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  have h2 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  constructor <;> linarith

lemma cParam_pos : 0 < cParam p := by
  rw [cParam]
  exact Real.rpow_pos_of_pos (p_real_pos p) _

lemma cParam_lt_one : cParam p < 1 := by
  rw [cParam]
  have ⟨_, _⟩ := sqrt_two_div_two_bounds
  have hexp : -Real.sqrt 2 / 2 < 0 := by linarith
  calc
    (p : ℝ) ^ (-Real.sqrt 2 / 2) < (p : ℝ) ^ (0 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (one_lt_p_real p) hexp
    _ = 1 := Real.rpow_zero _

lemma p_inv_lt_cParam : (p : ℝ)⁻¹ < cParam p := by
  rw [cParam]
  have ⟨_, _⟩ := sqrt_two_div_two_bounds
  have hexp : (-1 : ℝ) < -Real.sqrt 2 / 2 := by linarith
  calc
    (p : ℝ)⁻¹ = (p : ℝ) ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
    _ < (p : ℝ) ^ (-Real.sqrt 2 / 2) :=
      Real.rpow_lt_rpow_of_exponent_lt (one_lt_p_real p) hexp

noncomputable def padicAlgClAbs : AbsoluteValue (PadicAlgCl p) ℝ where
  toFun := norm
  nonneg' := norm_nonneg
  eq_zero' _ := norm_eq_zero
  add_le' := norm_add_le
  map_mul' := norm_mul

noncomputable def polyAbs : AbsoluteValue (PadicAlgCl p)[X] ℝ where
  toFun := Polynomial.gaussNorm (padicAlgClAbs p) (cParam p)
  nonneg' g := Polynomial.gaussNorm_nonneg (v := padicAlgClAbs p) (c := cParam p) (p := g)
    (cParam_pos p).le
  eq_zero' g :=
    Polynomial.gaussNorm_eq_zero_iff (v := padicAlgClAbs p) (c := cParam p) (p := g)
      (fun _ hx => (AbsoluteValue.eq_zero _).mp hx) (cParam_pos p)
  add_le' f g := by
    have hna : IsNonarchimedean (padicAlgClAbs p) := PadicAlgCl.isNonarchimedean p
    have h := Polynomial.isNonarchimedean_gaussNorm (padicAlgClAbs p) hna (cParam_pos p).le f g
    exact le_trans h (max_le_add_of_nonneg
      (Polynomial.gaussNorm_nonneg (v := padicAlgClAbs p) (c := cParam p) (p := f)
        (cParam_pos p).le)
      (Polynomial.gaussNorm_nonneg (v := padicAlgClAbs p) (c := cParam p) (p := g)
        (cParam_pos p).le))
  map_mul' f g :=
    Polynomial.gaussNorm_mul (PadicAlgCl.isNonarchimedean p) (cParam_pos p) f g

lemma polyAbs_nonarchimedean : IsNonarchimedean (polyAbs p) :=
  Polynomial.isNonarchimedean_gaussNorm (padicAlgClAbs p) (PadicAlgCl.isNonarchimedean p)
    (cParam_pos p).le

lemma polyAbs_apply (g : (PadicAlgCl p)[X]) :
    polyAbs p g = g.gaussNorm (padicAlgClAbs p) (cParam p) := rfl

lemma gaussNorm_pos {g : (PadicAlgCl p)[X]} (hg : g ≠ 0) :
    0 < g.gaussNorm (padicAlgClAbs p) (cParam p) :=
  (polyAbs p).pos hg

noncomputable def polyNN : (PadicAlgCl p)[X] →*₀ ℝ≥0 where
  toFun g := ⟨polyAbs p g, (polyAbs p).nonneg g⟩
  map_zero' := by ext; change polyAbs p 0 = 0; simp
  map_one' := by
    ext
    change polyAbs p 1 = 1
    rw [polyAbs_apply, ← Polynomial.C_1, Polynomial.gaussNorm_C]
    simp [padicAlgClAbs]
  map_mul' f g := by ext; exact (polyAbs p).map_mul f g

lemma polyNN_nonZeroDivisors :
    nonZeroDivisors (PadicAlgCl p)[X] ≤ (nonZeroDivisors ℝ≥0).comap (polyNN p) := by
  intro g hg
  change polyNN p g ∈ nonZeroDivisors ℝ≥0
  rw [mem_nonZeroDivisors_iff_ne_zero] at hg ⊢
  intro h0
  apply hg
  rw [← (polyAbs p).eq_zero]
  exact congrArg Subtype.val h0

noncomputable def ratFuncValHom : RatFunc (PadicAlgCl p) →*₀ ℝ≥0 :=
  RatFunc.liftMonoidWithZeroHom (polyNN p) (polyNN_nonZeroDivisors p)

lemma ratFuncValHom_div (f : (PadicAlgCl p)[X]) {g : (PadicAlgCl p)[X]} (_hg : g ≠ 0) :
    ratFuncValHom p (algebraMap _ _ f / algebraMap _ _ g) = polyNN p f / polyNN p g := by
  rw [ratFuncValHom, RatFunc.liftMonoidWithZeroHom_apply_div]

lemma ratFuncValHom_add_le (x y : RatFunc (PadicAlgCl p)) :
    ratFuncValHom p (x + y) ≤ max (ratFuncValHom p x) (ratFuncValHom p y) := by
  induction x using RatFunc.induction_on with
  | f f₁ g₁ hg₁ =>
    induction y using RatFunc.induction_on with
    | f f₂ g₂ hg₂ =>
      have hg₁' : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g₁ ≠ 0 :=
        RatFunc.algebraMap_ne_zero hg₁
      have hg₂' : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g₂ ≠ 0 :=
        RatFunc.algebraMap_ne_zero hg₂
      have hg₁₂ : g₁ * g₂ ≠ 0 := mul_ne_zero hg₁ hg₂
      have hadd :
          algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) f₁ / algebraMap _ _ g₁ +
            algebraMap _ _ f₂ / algebraMap _ _ g₂ =
          algebraMap _ _ (f₁ * g₂ + g₁ * f₂) / algebraMap _ _ (g₁ * g₂) := by
        rw [div_add_div _ _ hg₁' hg₂', ← map_mul, ← map_mul, ← map_mul, ← map_add]
      rw [hadd, ratFuncValHom_div p _ hg₁₂, ratFuncValHom_div p _ hg₁, ratFuncValHom_div p _ hg₂]
      rw [← NNReal.coe_le_coe, NNReal.coe_max]
      have hpg₁ : 0 < polyAbs p g₁ := (polyAbs p).pos hg₁
      have hpg₂ : 0 < polyAbs p g₂ := (polyAbs p).pos hg₂
      have hpg₁₂ : 0 < polyAbs p (g₁ * g₂) := (polyAbs p).pos hg₁₂
      change polyAbs p (f₁ * g₂ + g₁ * f₂) / polyAbs p (g₁ * g₂) ≤
        max (polyAbs p f₁ / polyAbs p g₁) (polyAbs p f₂ / polyAbs p g₂)
      rw [div_le_iff₀ hpg₁₂, max_mul_of_nonneg _ _ hpg₁₂.le, (polyAbs p).map_mul g₁ g₂]
      have h1 : polyAbs p f₁ / polyAbs p g₁ * (polyAbs p g₁ * polyAbs p g₂) =
          polyAbs p (f₁ * g₂) := by
        rw [(polyAbs p).map_mul]
        field_simp [hpg₁.ne']
      have h2 : polyAbs p f₂ / polyAbs p g₂ * (polyAbs p g₁ * polyAbs p g₂) =
          polyAbs p (g₁ * f₂) := by
        rw [(polyAbs p).map_mul]
        field_simp [hpg₂.ne']
      rw [h1, h2]
      exact polyAbs_nonarchimedean p (f₁ * g₂) (g₁ * f₂)

noncomputable def ratFuncVal : Valuation (RatFunc (PadicAlgCl p)) ℝ≥0 where
  toFun := ratFuncValHom p
  map_zero' := (ratFuncValHom p).map_zero
  map_one' := (ratFuncValHom p).map_one
  map_mul' := (ratFuncValHom p).map_mul
  map_add_le_max' := ratFuncValHom_add_le p

abbrev KSpace := Valuation.Completion (ratFuncVal p)

noncomputable def embF : PadicAlgCl p →+* KSpace p :=
  (UniformSpace.Completion.coeRingHom).comp <|
    (WithVal.equiv (ratFuncVal p)).symm.toRingHom.comp
      (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)))

lemma ratFuncVal_algebraMap_poly (g : (PadicAlgCl p)[X]) :
    (ratFuncVal p (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g) : ℝ) =
      g.gaussNorm (padicAlgClAbs p) (cParam p) := by
  have h1 : algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) g =
      algebraMap _ _ g / algebraMap _ _ (1 : (PadicAlgCl p)[X]) := by
    rw [map_one, div_one]
  rw [h1]
  change (ratFuncValHom p (algebraMap _ _ g / algebraMap _ _ 1) : ℝ) = _
  rw [ratFuncValHom_div p g one_ne_zero, NNReal.coe_div]
  change (polyAbs p g : ℝ) / (polyAbs p 1 : ℝ) = _
  rw [polyAbs_apply, polyAbs_apply, ← Polynomial.C_1, Polynomial.gaussNorm_C]
  simp [padicAlgClAbs]

lemma valuation_embF (u : PadicAlgCl p) :
    ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) (embF p u) : ℝ≥0) : ℝ) = ‖u‖ := by
  have hcoe : embF p u =
      ((WithVal.toVal (ratFuncVal p)
        (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : KSpace p) := rfl
  have hval : Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) (embF p u) =
      Valued.v (WithVal.toVal (ratFuncVal p)
        (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) := by
    rw [hcoe]
    exact Valued.valuedCompletion_apply _
  rw [hval, WithVal.valued_toVal]
  change (ratFuncVal p
    (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) (Polynomial.C u)) : ℝ) = ‖u‖
  rw [ratFuncVal_algebraMap_poly, Polynomial.gaussNorm_C]
  rfl

noncomputable instance instRankOneK : Valuation.RankOne (Valued.v : Valuation (KSpace p) ℝ≥0) where
  hom' := MonoidWithZeroHom.ValueGroup₀.embedding
  strictMono' := MonoidWithZeroHom.ValueGroup₀.embedding_strictMono
  exists_val_nontrivial := by
    refine ⟨embF p (p : PadicAlgCl p), ?_, ?_⟩
    · intro h0
      have h : ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) (embF p (p : PadicAlgCl p)) : ℝ≥0) : ℝ) = 0 :=
        congrArg NNReal.toReal h0
      rw [valuation_embF, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
        PadicAlgCl.norm_extends, Padic.norm_p] at h
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (p_real_pos p)
      linarith
    · intro h1
      have h : ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) (embF p (p : PadicAlgCl p)) : ℝ≥0) : ℝ) = 1 :=
        congrArg NNReal.toReal h1
      rw [valuation_embF, ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),
        PadicAlgCl.norm_extends, Padic.norm_p] at h
      have hlt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (one_lt_p_real p)
      linarith

noncomputable abbrev normInstanceK : NormedField (KSpace p) :=
  Valued.toNormedField (KSpace p) ℝ≥0

lemma norm_raw_eq_val (x : KSpace p) :
    (normInstanceK p).norm x = ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ) := by
  change (Valued.v (R := KSpace p) (Γ₀ := ℝ≥0)).norm x =
    ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ)
  rw [Valuation.norm_def]
  change ((MonoidWithZeroHom.ValueGroup₀.embedding
    ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0)).restrict x) : ℝ≥0) : ℝ) = _
  rw [Valuation.embedding_restrict]

noncomputable instance instNontriviallyNormedFieldK :
    NontriviallyNormedField (KSpace p) :=
  { Valued.toNormedField (KSpace p) ℝ≥0 with
    non_trivial := by
      refine ⟨(embF p (p : PadicAlgCl p))⁻¹, ?_⟩
      change 1 < (normInstanceK p).norm (embF p (p : PadicAlgCl p))⁻¹
      rw [@norm_inv _ (normInstanceK p).toNormedDivisionRing, norm_raw_eq_val, valuation_embF,
        ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p,
        inv_inv]
      exact one_lt_p_real p }

noncomputable abbrev OK : ValuationSubring (KSpace p) :=
  (NormedField.valuation (K := KSpace p)).valuationSubring

lemma norm_K_eq_val (x : KSpace p) :
    ‖x‖ = ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0) x : ℝ≥0) : ℝ) :=
  norm_raw_eq_val p x

instance instIsUltrametricDistK : IsUltrametricDist (KSpace p) := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => ?_
  rw [norm_K_eq_val, norm_K_eq_val, norm_K_eq_val]
  exact_mod_cast (Valued.v (R := KSpace p) (Γ₀ := ℝ≥0)).map_add_le_max' x y

lemma complete_K : CompleteSpace (KSpace p) :=
  UniformSpace.Completion.completeSpace (WithVal (ratFuncVal p))

noncomputable instance instAlgebraQpK : Algebra ℚ_[p] (KSpace p) :=
  RingHom.toAlgebra ((embF p).comp (algebraMap ℚ_[p] (PadicAlgCl p)))

lemma algebraMap_QpK_norm (x : ℚ_[p]) : ‖algebraMap ℚ_[p] (KSpace p) x‖ = ‖x‖ := by
  rw [norm_K_eq_val]
  change ((Valued.v (R := KSpace p) (Γ₀ := ℝ≥0)
    (embF p (algebraMap ℚ_[p] (PadicAlgCl p) x)) : ℝ≥0) : ℝ) = ‖x‖
  rw [valuation_embF, PadicAlgCl.norm_extends]

end Construction

section ValueGroupAndResidueField

variable (p : ℕ) [hp : Fact p.Prime]

lemma padicAlgCl_norm_eq_p_rpow {u : PadicAlgCl p} (hu : u ≠ 0) :
    ∃ q : ℚ, ‖u‖ = (p : ℝ) ^ (q : ℝ) := by
  have hspec : ‖u‖ = spectralNorm ℚ_[p] (PadicAlgCl p) u := rfl
  rw [hspec, spectralNorm.spectralNorm_eq_norm_coeff_zero_rpow]
  set m := minpoly ℚ_[p] u
  have hm_irred : Irreducible m := minpoly.irreducible (Algebra.IsIntegral.isIntegral u)
  have ha0 : m.coeff 0 ≠ 0 := by
    intro h0
    have hX : Polynomial.X ∣ m := Polynomial.X_dvd_iff.mpr h0
    rcases hX with ⟨q, hq⟩
    rcases hm_irred.isUnit_or_isUnit hq with hunitX | hunitq
    · exact Polynomial.not_isUnit_X hunitX
    · have hzero : Polynomial.aeval u m = 0 := minpoly.aeval ℚ_[p] u
      rw [hq, map_mul, Polynomial.aeval_X] at hzero
      have hq_ne : Polynomial.aeval u q ≠ 0 :=
        (hunitq.map (Polynomial.aeval u).toRingHom).ne_zero
      exact hu (mul_eq_zero.mp hzero |>.resolve_right hq_ne)
  rw [Padic.norm_eq_zpow_neg_valuation ha0]
  refine ⟨(-(m.coeff 0).valuation : ℚ) / (m.natDegree : ℚ), ?_⟩
  rw [← Real.rpow_intCast (p : ℝ) (-(m.coeff 0).valuation),
    ← Real.rpow_mul (p_real_pos p).le]
  congr 1
  push_cast
  ring

lemma value_group_ratFunc {x : RatFunc (PadicAlgCl p)} (hx : x ≠ 0) :
    ∃ (u : PadicAlgCl p) (m : ℤ), u ≠ 0 ∧ (ratFuncVal p x : ℝ) = ‖u‖ * cParam p ^ m := by
  have hf_ne : x.num ≠ 0 := RatFunc.num_ne_zero hx
  have hg_ne : x.denom ≠ 0 := RatFunc.denom_ne_zero x
  obtain ⟨i₀, hi₀⟩ := Polynomial.exists_eq_gaussNorm (padicAlgClAbs p) (cParam p) x.num
  obtain ⟨j₀, hj₀⟩ := Polynomial.exists_eq_gaussNorm (padicAlgClAbs p) (cParam p) x.denom
  have hfi : x.num.coeff i₀ ≠ 0 := by
    intro h0
    have hpos : 0 < x.num.gaussNorm (padicAlgClAbs p) (cParam p) := gaussNorm_pos p hf_ne
    change x.num.gaussNorm (padicAlgClAbs p) (cParam p) =
        ‖x.num.coeff i₀‖ * cParam p ^ i₀ at hi₀
    rw [h0, norm_zero, zero_mul] at hi₀
    linarith
  have hgj : x.denom.coeff j₀ ≠ 0 := by
    intro h0
    have hpos : 0 < x.denom.gaussNorm (padicAlgClAbs p) (cParam p) := gaussNorm_pos p hg_ne
    change x.denom.gaussNorm (padicAlgClAbs p) (cParam p) =
        ‖x.denom.coeff j₀‖ * cParam p ^ j₀ at hj₀
    rw [h0, norm_zero, zero_mul] at hj₀
    linarith
  refine ⟨x.num.coeff i₀ / x.denom.coeff j₀, (i₀ : ℤ) - (j₀ : ℤ), div_ne_zero hfi hgj, ?_⟩
  have hrat : x = algebraMap _ _ x.num / algebraMap _ _ x.denom := (RatFunc.num_div_denom x).symm
  conv_lhs => rw [hrat]
  change (ratFuncValHom p (algebraMap _ _ x.num / algebraMap _ _ x.denom) : ℝ) = _
  rw [ratFuncValHom_div p x.num hg_ne, NNReal.coe_div]
  change (polyAbs p x.num : ℝ) / (polyAbs p x.denom : ℝ) = _
  rw [polyAbs_apply, polyAbs_apply, hi₀, hj₀, norm_div]
  change (‖x.num.coeff i₀‖ * cParam p ^ i₀) / (‖x.denom.coeff j₀‖ * cParam p ^ j₀) =
    (‖x.num.coeff i₀‖ / ‖x.denom.coeff j₀‖) * cParam p ^ ((i₀ : ℤ) - (j₀ : ℤ))
  rw [zpow_sub₀ (cParam_pos p).ne', zpow_natCast, zpow_natCast]
  ring

lemma exists_withVal_approx (y : KSpace p) {r : ℝ} (hr : 0 < r) :
    ∃ x : WithVal (ratFuncVal p), ‖(x : KSpace p) - y‖ < r := by
  have hd : DenseRange ((↑) : WithVal (ratFuncVal p) → KSpace p) :=
    UniformSpace.Completion.denseRange_coe
  obtain ⟨x, hx⟩ := Metric.denseRange_iff.mp hd y r hr
  exact ⟨x, by simpa [dist_eq_norm, norm_sub_rev] using hx⟩

lemma value_group_K {y : KSpace p} (hy : y ≠ 0) :
    ∃ (u : PadicAlgCl p) (m : ℤ), u ≠ 0 ∧ ‖y‖ = ‖u‖ * cParam p ^ m := by
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  obtain ⟨x, hx⟩ := exists_withVal_approx p y hy_pos
  have hx_ne_norm : ‖(x : KSpace p)‖ = ‖y‖ := by
    have hneq : ‖(x : KSpace p) - y‖ ≠ ‖y‖ := hx.ne
    have htri : ‖(x : KSpace p)‖ = max ‖(x : KSpace p) - y‖ ‖y‖ := by
      have hadd : (x : KSpace p) = ((x : KSpace p) - y) + y := by ring
      nth_rw 1 [hadd]
      exact IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq
    rw [htri, max_eq_right hx.le]
  have hx0 : x.ofVal ≠ 0 := by
    intro h0
    have h0' : x = 0 := (WithVal.equiv (ratFuncVal p)).injective h0
    rw [h0', UniformSpace.Completion.coe_zero, norm_zero] at hx_ne_norm
    linarith
  obtain ⟨u, m, hu, hval⟩ := value_group_ratFunc p hx0
  refine ⟨u, m, hu, ?_⟩
  rw [← hx_ne_norm, norm_K_eq_val,
    Valued.valuedCompletion_apply (K := WithVal (ratFuncVal p)) (Γ₀ := ℝ≥0) x,
    ← WithVal.apply_ofVal (v := ratFuncVal p) x]
  exact hval

lemma value_group_K_rpow {y : KSpace p} (hy : y ≠ 0) :
    ∃ (q : ℚ) (m : ℤ), ‖y‖ = (p : ℝ) ^ (q : ℝ) * cParam p ^ m := by
  obtain ⟨u, m, hu, hnorm⟩ := value_group_K p hy
  obtain ⟨q, hq⟩ := padicAlgCl_norm_eq_p_rpow p hu
  exact ⟨q, m, by rw [hnorm, hq]⟩

lemma irrational_split {q : ℚ} {m : ℤ}
    (h : (p : ℝ) ^ (q : ℝ) * cParam p ^ m = 1) : q = 0 ∧ m = 0 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := p_real_pos p
  have hp_gt : (1 : ℝ) < (p : ℝ) := one_lt_p_real p
  have hpow : (p : ℝ) ^ ((q : ℝ) + (-Real.sqrt 2 / 2) * (m : ℝ)) = (p : ℝ) ^ (0 : ℝ) := by
    rw [Real.rpow_add hp_pos, Real.rpow_mul hp_pos.le, Real.rpow_intCast, Real.rpow_zero]
    exact h
  have hexp : (q : ℝ) + (-Real.sqrt 2 / 2) * (m : ℝ) = 0 :=
    (Real.rpow_right_inj hp_pos hp_gt.ne').mp hpow
  have hm0 : m = 0 := by
    by_contra hm
    have hm_real : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    have hsqrt : Real.sqrt 2 = (((2 * q / m : ℚ) : ℝ)) := by
      push_cast
      field_simp [hm_real]
      linarith
    exact irrational_sqrt_two ⟨(2 * q / m : ℚ), hsqrt.symm⟩
  refine ⟨?_, hm0⟩
  rw [hm0, Int.cast_zero, mul_zero, add_zero, Rat.cast_eq_zero] at hexp
  exact hexp

lemma gaussNorm_unique_index {f : (PadicAlgCl p)[X]} (hf : f ≠ 0) :
    ∃ i₀ : ℕ,
      f.gaussNorm (padicAlgClAbs p) (cParam p) = ‖f.coeff i₀‖ * cParam p ^ i₀ ∧
      f.coeff i₀ ≠ 0 ∧
      ∀ i : ℕ, i ≠ i₀ →
        ‖f.coeff i‖ * cParam p ^ i < f.gaussNorm (padicAlgClAbs p) (cParam p) := by
  obtain ⟨i₀, hi₀⟩ := Polynomial.exists_eq_gaussNorm (padicAlgClAbs p) (cParam p) f
  have hpos : 0 < f.gaussNorm (padicAlgClAbs p) (cParam p) := gaussNorm_pos p hf
  have hfi0 : f.coeff i₀ ≠ 0 := by
    intro h0
    change f.gaussNorm (padicAlgClAbs p) (cParam p) = ‖f.coeff i₀‖ * cParam p ^ i₀ at hi₀
    rw [h0, norm_zero, zero_mul] at hi₀
    linarith
  refine ⟨i₀, hi₀, hfi0, fun i hi => ?_⟩
  have hle : ‖f.coeff i‖ * cParam p ^ i ≤ f.gaussNorm (padicAlgClAbs p) (cParam p) :=
    Polynomial.le_gaussNorm (padicAlgClAbs p) f (cParam_pos p).le i
  refine lt_of_le_of_ne hle fun heq => hi ?_
  change f.gaussNorm (padicAlgClAbs p) (cParam p) = ‖f.coeff i₀‖ * cParam p ^ i₀ at hi₀
  have hfi : f.coeff i ≠ 0 := by
    intro h0
    rw [h0, norm_zero, zero_mul] at heq
    linarith
  obtain ⟨qi, hqi⟩ := padicAlgCl_norm_eq_p_rpow p hfi
  obtain ⟨qi0, hqi0⟩ := padicAlgCl_norm_eq_p_rpow p hfi0
  have hrat : (p : ℝ) ^ ((qi - qi0 : ℚ) : ℝ) * cParam p ^ ((i : ℤ) - (i₀ : ℤ)) = 1 := by
    have heq' : ‖f.coeff i‖ * cParam p ^ i = ‖f.coeff i₀‖ * cParam p ^ i₀ := heq.trans hi₀
    rw [hqi, hqi0] at heq'
    push_cast
    rw [Real.rpow_sub (p_real_pos p), zpow_sub₀ (cParam_pos p).ne', zpow_natCast, zpow_natCast]
    have hc_ne : cParam p ^ i₀ ≠ 0 := (pow_pos (cParam_pos p) i₀).ne'
    have hp_ne : (p : ℝ) ^ (qi0 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (p_real_pos p) _).ne'
    calc
      (p : ℝ) ^ (qi : ℝ) / (p : ℝ) ^ (qi0 : ℝ) * (cParam p ^ i / cParam p ^ i₀)
        = ((p : ℝ) ^ (qi : ℝ) * cParam p ^ i) / ((p : ℝ) ^ (qi0 : ℝ) * cParam p ^ i₀) := by ring
      _ = 1 := by rw [heq', div_self (mul_ne_zero hp_ne hc_ne)]
  have hsplit := (irrational_split p hrat).2
  omega

lemma mem_maximalIdeal_iff
    (y : (NormedField.valuation (K := KSpace p)).valuationSubring) :
    y ∈ IsLocalRing.maximalIdeal (NormedField.valuation (K := KSpace p)).valuationSubring ↔
      ‖(y : KSpace p)‖ < 1 := by
  let O_K : ValuationSubring (KSpace p) := (NormedField.valuation (K := KSpace p)).valuationSubring
  rw [IsLocalRing.mem_maximalIdeal]
  constructor
  · intro hnu
    have hle : ‖(y : KSpace p)‖ ≤ 1 := by
      have hy := y.2
      change NormedField.valuation (y : KSpace p) ≤ 1 at hy
      exact_mod_cast hy
    refine lt_of_le_of_ne hle fun heq => hnu ?_
    have hy_ne : (y : KSpace p) ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at heq
      norm_num at heq
    have hinv_le : (y : KSpace p)⁻¹ ∈ O_K := by
      change NormedField.valuation (y : KSpace p)⁻¹ ≤ 1
      change (‖(y : KSpace p)⁻¹‖₊ : ℝ≥0) ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, norm_inv, heq, inv_one]
    refine isUnit_iff_exists_inv.mpr ⟨⟨(y : KSpace p)⁻¹, hinv_le⟩, ?_⟩
    ext
    exact mul_inv_cancel₀ hy_ne
  · intro hlt hu
    obtain ⟨z, hz⟩ := isUnit_iff_exists_inv.mp hu
    have h1 : ‖(y : KSpace p)‖ * ‖(z : KSpace p)‖ = 1 := by
      have := congrArg (fun t : O_K => ‖(t : KSpace p)‖) hz
      simpa using this
    have hz_le : ‖(z : KSpace p)‖ ≤ 1 := by
      have hzm := z.2
      change NormedField.valuation (z : KSpace p) ≤ 1 at hzm
      exact_mod_cast hzm
    have hprod_lt : ‖(y : KSpace p)‖ * ‖(z : KSpace p)‖ < 1 := by
      calc
        ‖(y : KSpace p)‖ * ‖(z : KSpace p)‖ ≤ ‖(y : KSpace p)‖ * 1 :=
          mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)
        _ < 1 * 1 := mul_lt_mul_of_pos_right hlt zero_lt_one
        _ = 1 := one_mul 1
    linarith

lemma p_mem_maximalIdeal :
    (p : (NormedField.valuation (K := KSpace p)).valuationSubring) ∈
      IsLocalRing.maximalIdeal (NormedField.valuation (K := KSpace p)).valuationSubring := by
  rw [mem_maximalIdeal_iff]
  have hp_eq : ((p : (NormedField.valuation (K := KSpace p)).valuationSubring) : KSpace p) =
      algebraMap ℚ_[p] (KSpace p) (p : ℚ_[p]) := by
    simp
  rw [hp_eq, algebraMap_QpK_norm, Padic.norm_p]
  exact inv_lt_one_of_one_lt₀ (one_lt_p_real p)

lemma residueField_charP :
    CharP (IsLocalRing.ResidueField (NormedField.valuation (K := KSpace p)).valuationSubring) p := by
  let O_K : ValuationSubring (KSpace p) := (NormedField.valuation (K := KSpace p)).valuationSubring
  refine (CharP.charP_iff_prime_eq_zero hp.1).mpr ?_
  have h0 : IsLocalRing.residue O_K (p : O_K) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr (p_mem_maximalIdeal p)
  simpa using h0

lemma residueField_perfect :
    PerfectRing
      (IsLocalRing.ResidueField (NormedField.valuation (K := KSpace p)).valuationSubring) p := by
  let O_K : ValuationSubring (KSpace p) := (NormedField.valuation (K := KSpace p)).valuationSubring
  have : CharP (IsLocalRing.ResidueField O_K) p := residueField_charP p
  have : ExpChar (IsLocalRing.ResidueField O_K) p := expChar_prime (IsLocalRing.ResidueField O_K) p
  refine PerfectRing.ofSurjective (IsLocalRing.ResidueField O_K) p fun r => ?_
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective r
  by_cases hy_lt : ‖(y : KSpace p)‖ < 1
  · refine ⟨0, ?_⟩
    have hy0 : IsLocalRing.residue O_K y = 0 :=
      (Ideal.Quotient.eq_zero_iff_mem).mpr ((mem_maximalIdeal_iff p y).mpr hy_lt)
    change (0 : IsLocalRing.ResidueField O_K) ^ p = IsLocalRing.residue O_K y
    rw [zero_pow hp.1.ne_zero, hy0]
  · have hy_le : ‖(y : KSpace p)‖ ≤ 1 := by
      have hym := y.2
      change NormedField.valuation (y : KSpace p) ≤ 1 at hym
      exact_mod_cast hym
    have hy_one : ‖(y : KSpace p)‖ = 1 := le_antisymm hy_le (not_lt.mp hy_lt)
    obtain ⟨x, hx_approx⟩ := exists_withVal_approx p (y : KSpace p) zero_lt_one
    have hx_norm : ‖(x : KSpace p)‖ = 1 := by
      have hneq : ‖(x : KSpace p) - (y : KSpace p)‖ ≠ ‖(y : KSpace p)‖ := by
        rw [hy_one]
        exact hx_approx.ne
      have hadd : (x : KSpace p) = ((x : KSpace p) - (y : KSpace p)) + (y : KSpace p) := by ring
      rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hneq, hy_one, max_eq_right hx_approx.le]
    have hx_ne : x.ofVal ≠ 0 := by
      intro h0
      have h0' : x = 0 := (WithVal.equiv (ratFuncVal p)).injective h0
      rw [h0', UniformSpace.Completion.coe_zero, norm_zero] at hx_norm
      norm_num at hx_norm
    set f := x.ofVal.num
    set g := x.ofVal.denom
    have hf_ne : f ≠ 0 := RatFunc.num_ne_zero hx_ne
    have hg_ne : g ≠ 0 := RatFunc.denom_ne_zero x.ofVal
    have hval_fg : f.gaussNorm (padicAlgClAbs p) (cParam p) =
        g.gaussNorm (padicAlgClAbs p) (cParam p) := by
      have hdiv : f.gaussNorm (padicAlgClAbs p) (cParam p) /
          g.gaussNorm (padicAlgClAbs p) (cParam p) = 1 := by
        rw [← hx_norm, norm_K_eq_val,
          Valued.valuedCompletion_apply (K := WithVal (ratFuncVal p)) (Γ₀ := ℝ≥0) x,
          ← WithVal.apply_ofVal (v := ratFuncVal p) x]
        have hrat : x.ofVal = algebraMap _ _ f / algebraMap _ _ g :=
          (RatFunc.num_div_denom x.ofVal).symm
        conv_rhs => rw [hrat]
        change _ = (ratFuncValHom p (algebraMap _ _ f / algebraMap _ _ g) : ℝ)
        rw [ratFuncValHom_div p f hg_ne, NNReal.coe_div]
        change _ = (polyAbs p f : ℝ) / (polyAbs p g : ℝ)
        rw [polyAbs_apply, polyAbs_apply]
      have hg_pos : 0 < g.gaussNorm (padicAlgClAbs p) (cParam p) := gaussNorm_pos p hg_ne
      exact (div_eq_one_iff_eq hg_pos.ne').mp hdiv
    obtain ⟨i₀, hi₀, hfi₀, hflt⟩ := gaussNorm_unique_index p hf_ne
    obtain ⟨j₀, hj₀, hgj₀, hglt⟩ := gaussNorm_unique_index p hg_ne
    obtain ⟨qf, hqf⟩ := padicAlgCl_norm_eq_p_rpow p hfi₀
    obtain ⟨qg, hqg⟩ := padicAlgCl_norm_eq_p_rpow p hgj₀
    have hsplit_fg : (p : ℝ) ^ ((qf - qg : ℚ) : ℝ) * cParam p ^ ((i₀ : ℤ) - (j₀ : ℤ)) = 1 := by
      have heq : ‖f.coeff i₀‖ * cParam p ^ i₀ = ‖g.coeff j₀‖ * cParam p ^ j₀ := by
        rw [← hi₀, ← hj₀, hval_fg]
      rw [hqf, hqg] at heq
      push_cast
      rw [Real.rpow_sub (p_real_pos p), zpow_sub₀ (cParam_pos p).ne', zpow_natCast, zpow_natCast]
      have hc_ne : cParam p ^ j₀ ≠ 0 := (pow_pos (cParam_pos p) j₀).ne'
      have hp_ne : (p : ℝ) ^ (qg : ℝ) ≠ 0 := (Real.rpow_pos_of_pos (p_real_pos p) _).ne'
      calc
        (p : ℝ) ^ (qf : ℝ) / (p : ℝ) ^ (qg : ℝ) * (cParam p ^ i₀ / cParam p ^ j₀)
          = ((p : ℝ) ^ (qf : ℝ) * cParam p ^ i₀) / ((p : ℝ) ^ (qg : ℝ) * cParam p ^ j₀) := by ring
        _ = 1 := by rw [heq, div_self (mul_ne_zero hp_ne hc_ne)]
    have ⟨hq_eq, hij_eq⟩ := irrational_split p hsplit_fg
    have hij : i₀ = j₀ := by omega
    subst hij
    set u : PadicAlgCl p := f.coeff i₀ / g.coeff i₀
    have hu_norm : ‖u‖ = 1 := by
      rw [norm_div, hqf, hqg, show qf = qg from sub_eq_zero.mp hq_eq, div_self
        (Real.rpow_pos_of_pos (p_real_pos p) _).ne']
    have hxu_lt : ‖(x : KSpace p) - embF p u‖ < 1 := by
      have hdiff_rat : x.ofVal - algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u =
          algebraMap _ _ (f - Polynomial.C u * g) / algebraMap _ _ g := by
        have halg : algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u =
            algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) (Polynomial.C u) := rfl
        have hx_fg : x.ofVal = algebraMap _ _ f / algebraMap _ _ g :=
          (RatFunc.num_div_denom x.ofVal).symm
        rw [hx_fg, halg]
        field_simp [RatFunc.algebraMap_ne_zero hg_ne]
        rw [_root_.map_sub, _root_.map_mul]
        ring
      have hnorm_diff : ‖(x : KSpace p) - embF p u‖ =
          (f - Polynomial.C u * g).gaussNorm (padicAlgClAbs p) (cParam p) /
            g.gaussNorm (padicAlgClAbs p) (cParam p) := by
        have hcoe_diff : (x : KSpace p) - embF p u =
            ((WithVal.toVal (ratFuncVal p)
              (x.ofVal - algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : KSpace p) := by
          change (x : KSpace p) - ((WithVal.toVal (ratFuncVal p)
            (algebraMap (PadicAlgCl p) (RatFunc (PadicAlgCl p)) u)) : KSpace p) = _
          rw [← UniformSpace.Completion.coe_sub, ← WithVal.toVal_sub, WithVal.toVal_ofVal]
        rw [hcoe_diff, norm_K_eq_val, Valued.valuedCompletion_apply, WithVal.valued_toVal,
          hdiff_rat]
        change (ratFuncValHom p (algebraMap _ _ (f - Polynomial.C u * g) /
            algebraMap _ _ g) : ℝ) = _
        rw [ratFuncValHom_div p _ hg_ne, NNReal.coe_div]
        change (polyAbs p _ : ℝ) / (polyAbs p _ : ℝ) = _
        rw [polyAbs_apply, polyAbs_apply]
      rw [hnorm_diff, div_lt_one (gaussNorm_pos p hg_ne)]
      obtain ⟨k, hk⟩ :=
        Polynomial.exists_eq_gaussNorm (padicAlgClAbs p) (cParam p) (f - Polynomial.C u * g)
      change (f - Polynomial.C u * g).gaussNorm (padicAlgClAbs p) (cParam p) =
          ‖(f - Polynomial.C u * g).coeff k‖ * cParam p ^ k at hk
      rw [hk]
      by_cases hki : k = i₀
      · subst hki
        have hc0 : (f - Polynomial.C u * g).coeff k = 0 := by
          simp [u, div_mul_cancel₀ _ hgj₀]
        rw [hc0, norm_zero, zero_mul]
        exact gaussNorm_pos p hg_ne
      · have h1 : ‖f.coeff k‖ * cParam p ^ k < g.gaussNorm (padicAlgClAbs p) (cParam p) := by
          rw [← hval_fg]
          exact hflt k hki
        have h2 : ‖u * g.coeff k‖ * cParam p ^ k < g.gaussNorm (padicAlgClAbs p) (cParam p) := by
          rw [norm_mul, hu_norm, one_mul]
          exact hglt k hki
        have hna : ‖(f - Polynomial.C u * g).coeff k‖ ≤
            max ‖f.coeff k‖ ‖u * g.coeff k‖ := by
          rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul, sub_eq_add_neg]
          simpa [norm_neg] using PadicAlgCl.isNonarchimedean p (f.coeff k) (-(u * g.coeff k))
        calc
          ‖(f - Polynomial.C u * g).coeff k‖ * cParam p ^ k
            ≤ max ‖f.coeff k‖ ‖u * g.coeff k‖ * cParam p ^ k :=
              mul_le_mul_of_nonneg_right hna (pow_nonneg (cParam_pos p).le k)
          _ = max (‖f.coeff k‖ * cParam p ^ k) (‖u * g.coeff k‖ * cParam p ^ k) :=
              max_mul_of_nonneg _ _ (pow_nonneg (cParam_pos p).le k)
          _ < g.gaussNorm (padicAlgClAbs p) (cParam p) := max_lt h1 h2
    have hyu_lt : ‖(y : KSpace p) - embF p u‖ < 1 := by
      have hsub : (y : KSpace p) - embF p u =
          ((x : KSpace p) - embF p u) - ((x : KSpace p) - (y : KSpace p)) := by ring
      rw [hsub]
      calc
        ‖((x : KSpace p) - embF p u) - ((x : KSpace p) - (y : KSpace p))‖
          ≤ max ‖(x : KSpace p) - embF p u‖ ‖(x : KSpace p) - (y : KSpace p)‖ := by
            rw [sub_eq_add_neg]
            have hna := IsUltrametricDist.norm_add_le_max
              ((x : KSpace p) - embF p u) (-((x : KSpace p) - (y : KSpace p)))
            rw [norm_neg] at hna
            exact hna
        _ < 1 := max_lt hxu_lt hx_approx
    obtain ⟨w, hw⟩ := IsAlgClosed.exists_pow_nat_eq u hp.1.pos
    have hw_norm : ‖w‖ = 1 := by
      have hpow : ‖w‖ ^ p = 1 := by
        rw [← norm_pow, hw, hu_norm]
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : ‖w‖ ^ p < 1 := pow_lt_one₀ (norm_nonneg w) hlt hp.1.ne_zero
        linarith
      · have : 1 < ‖w‖ ^ p := one_lt_pow₀ hgt hp.1.ne_zero
        linarith
    have hw_mem : embF p w ∈ O_K := by
      change NormedField.valuation (embF p w) ≤ 1
      change ‖embF p w‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, NNReal.coe_one, coe_nnnorm, norm_K_eq_val, valuation_embF, hw_norm]
    let w_O : O_K := ⟨embF p w, hw_mem⟩
    refine ⟨IsLocalRing.residue O_K w_O, ?_⟩
    rw [frobenius_def, ← map_pow]
    have hdiff_mem : w_O ^ p - y ∈ IsLocalRing.maximalIdeal O_K := by
      rw [mem_maximalIdeal_iff]
      have hcoe : ((w_O ^ p - y : O_K) : KSpace p) = embF p u - (y : KSpace p) := by
        change (embF p w) ^ p - (y : KSpace p) = embF p u - (y : KSpace p)
        rw [← map_pow, hw]
      rw [hcoe, ← norm_neg, neg_sub]
      exact hyu_lt
    exact (Ideal.Quotient.eq).mpr hdiff_mem

end ValueGroupAndResidueField

section CompletenessAndRoots

variable (p : ℕ) [hp : Fact p.Prime]

lemma isAdicComplete_OK :
    let O_K : ValuationSubring (KSpace p) := (NormedField.valuation (K := KSpace p)).valuationSubring
    IsAdicComplete (Ideal.span {(p : O_K)}) O_K := by
  let O_K : ValuationSubring (KSpace p) := (NormedField.valuation (K := KSpace p)).valuationSubring
  let I : Ideal O_K := Ideal.span {(p : O_K)}
  have hp_norm : ‖(p : KSpace p)‖ = (p : ℝ)⁻¹ := by
    have hp_eq : (p : KSpace p) = algebraMap ℚ_[p] (KSpace p) (p : ℚ_[p]) := by simp
    rw [hp_eq, algebraMap_QpK_norm, Padic.norm_p]
  have mem_I_pow : ∀ (n : ℕ) (z : O_K),
      z ∈ (I ^ n • (⊤ : Submodule O_K O_K)) ↔ ‖(z : KSpace p)‖ ≤ ((p : ℝ)⁻¹) ^ n := by
    intro n z
    rw [smul_eq_mul, Ideal.mul_top, Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    constructor
    · rintro ⟨u, hu⟩
      have hcoe := congrArg (fun t : O_K => ‖(t : KSpace p)‖) hu
      push_cast at hcoe
      rw [norm_mul, norm_pow, hp_norm] at hcoe
      have hu_le : ‖(u : KSpace p)‖ ≤ 1 := by
        have hum := u.2
        change NormedField.valuation (u : KSpace p) ≤ 1 at hum
        exact_mod_cast hum
      rw [hcoe]
      exact mul_le_of_le_one_right (pow_nonneg (inv_nonneg.mpr (p_real_pos p).le) n) hu_le
    · intro hle
      have hp_ne : ((p : KSpace p) ^ n) ≠ 0 := by
        apply pow_ne_zero
        intro h0
        rw [h0, norm_zero] at hp_norm
        have : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (p_real_pos p)
        linarith
      have hdiv_le : ‖(z : KSpace p) / ((p : KSpace p) ^ n)‖ ≤ 1 := by
        rw [norm_div, norm_pow, hp_norm, div_le_one (pow_pos (inv_pos.mpr (p_real_pos p)) n)]
        exact hle
      have hdiv_mem : (z : KSpace p) / ((p : KSpace p) ^ n) ∈ O_K := by
        change NormedField.valuation _ ≤ 1
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact hdiv_le
      refine ⟨⟨_, hdiv_mem⟩, ?_⟩
      ext
      change (z : KSpace p) = ((p : KSpace p) ^ n) * ((z : KSpace p) / ((p : KSpace p) ^ n))
      field_simp [hp_ne]
  refine { haus' := fun x hx => ?_, prec' := fun f hf => ?_ }
  · have hzero : ‖(x : KSpace p)‖ = 0 := by
      refine le_antisymm ?_ (norm_nonneg _)
      refine le_of_tendsto_of_tendsto tendsto_const_nhds
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (p_real_pos p).le)
          (inv_lt_one_of_one_lt₀ (one_lt_p_real p))) ?_
      filter_upwards with n
      exact (mem_I_pow n x).mp ((SModEq.zero).mp (hx n))
    ext
    exact norm_eq_zero.mp hzero
  · have hnorm_diff : ∀ {m n : ℕ}, m ≤ n →
        ‖((f m : O_K) : KSpace p) - ((f n : O_K) : KSpace p)‖ ≤ ((p : ℝ)⁻¹) ^ m := by
      intro m n hmn
      have hs := (SModEq.sub_mem).mp (hf hmn)
      exact (mem_I_pow m (f m - f n)).mp hs
    have hcauchy : CauchySeq (fun n => ((f n : O_K) : KSpace p)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp
        (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (p_real_pos p).le)
          (inv_lt_one_of_one_lt₀ (one_lt_p_real p))) ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [dist_eq_norm]
      have h1 := hN N le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr (p_real_pos p).le) N)] at h1
      have hNm : ‖((f N : O_K) : KSpace p) - ((f m : O_K) : KSpace p)‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        hnorm_diff hm
      have hNn : ‖((f N : O_K) : KSpace p) - ((f n : O_K) : KSpace p)‖ ≤ ((p : ℝ)⁻¹) ^ N :=
        hnorm_diff hn
      have hsub : ((f m : O_K) : KSpace p) - ((f n : O_K) : KSpace p) =
          (-(((f N : O_K) : KSpace p) - ((f m : O_K) : KSpace p))) +
          (((f N : O_K) : KSpace p) - ((f n : O_K) : KSpace p)) := by ring
      rw [hsub]
      calc
        ‖(-(((f N : O_K) : KSpace p) - ((f m : O_K) : KSpace p))) +
            (((f N : O_K) : KSpace p) - ((f n : O_K) : KSpace p))‖
          ≤ max ‖((f N : O_K) : KSpace p) - ((f m : O_K) : KSpace p)‖
              ‖((f N : O_K) : KSpace p) - ((f n : O_K) : KSpace p)‖ := by
            have hna := IsUltrametricDist.norm_add_le_max
              (-(((f N : O_K) : KSpace p) - ((f m : O_K) : KSpace p)))
              (((f N : O_K) : KSpace p) - ((f n : O_K) : KSpace p))
            rw [norm_neg] at hna
            exact hna
        _ ≤ ((p : ℝ)⁻¹) ^ N := max_le hNm hNn
        _ < ε := h1
    have : CompleteSpace (KSpace p) := complete_K p
    obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_le : ‖L‖ ≤ 1 := by
      refine le_of_tendsto (hL.norm) ?_
      filter_upwards with n
      have hfn := (f n).2
      change NormedField.valuation ((f n : O_K) : KSpace p) ≤ 1 at hfn
      exact_mod_cast hfn
    have hL_mem : L ∈ O_K := by
      change NormedField.valuation L ≤ 1
      change ‖L‖₊ ≤ 1
      exact_mod_cast hL_le
    refine ⟨⟨L, hL_mem⟩, fun n => ?_⟩
    rw [SModEq.sub_mem, mem_I_pow]
    have htend : Filter.Tendsto (fun m => ‖((f n : O_K) : KSpace p) - ((f m : O_K) : KSpace p)‖)
        Filter.atTop (nhds ‖((f n : O_K) : KSpace p) - L‖) :=
      (tendsto_const_nhds.sub hL).norm
    refine le_of_tendsto htend ?_
    filter_upwards [Filter.eventually_ge_atTop n] with m hmn
    exact hnorm_diff hmn

lemma roots_of_unity_K (m : ℕ) :
    ∃ ζ : KSpace p, IsPrimitiveRoot ζ (p ^ m) := by
  have hm_pos : 0 < p ^ m := pow_pos hp.1.pos m
  have : NeZero ((p ^ m : ℕ) : PadicAlgCl p) := by
    rw [neZero_iff, Nat.cast_ne_zero]
    exact hm_pos.ne'
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic (p ^ m) (PadicAlgCl p))
    (Polynomial.degree_cyclotomic_pos (p ^ m) (PadicAlgCl p) hm_pos).ne'
  have hz_prim : IsPrimitiveRoot z (p ^ m) :=
    (Polynomial.isRoot_cyclotomic_iff.mp hz)
  refine ⟨embF p z, hz_prim.map_of_injective (embF p).injective⟩

noncomputable def pPowerRootF (p : ℕ) [hp : Fact p.Prime] : ℕ → PadicAlgCl p
  | 0 => (p : PadicAlgCl p)
  | m + 1 => (IsAlgClosed.exists_pow_nat_eq (pPowerRootF p m) hp.1.pos).choose

lemma pPowerRootF_spec (m : ℕ) : (pPowerRootF p (m + 1)) ^ p = pPowerRootF p m :=
  (IsAlgClosed.exists_pow_nat_eq (pPowerRootF p m) hp.1.pos).choose_spec

lemma pPowerRootF_pow_pow (m : ℕ) : (pPowerRootF p m) ^ (p ^ m) = (p : PadicAlgCl p) := by
  induction m with
  | zero => simp [pPowerRootF]
  | succ m ih =>
    rw [pow_succ', pow_mul, pPowerRootF_spec, ih]

lemma pPowerRootF_norm (m : ℕ) :
    ‖pPowerRootF p m‖ = (p : ℝ) ^ (-1 / (p : ℝ) ^ m) := by
  have hpow : ‖pPowerRootF p m‖ ^ (p ^ m) = (p : ℝ)⁻¹ := by
    rw [← norm_pow, pPowerRootF_pow_pow,
      ← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)), PadicAlgCl.norm_extends, Padic.norm_p]
  have hpm_pos : (0 : ℝ) < (p : ℝ) ^ m := pow_pos (p_real_pos p) m
  have h1 : ((p : ℝ) ^ (-1 / (p : ℝ) ^ m)) ^ (p ^ m : ℕ) = (p : ℝ)⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (p_real_pos p).le]
    push_cast
    rw [div_mul_cancel₀ _ hpm_pos.ne', Real.rpow_neg_one]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.rpow_pos_of_pos (p_real_pos p) _).le
    (pow_ne_zero m hp.1.ne_zero)).mp (hpow.trans h1.symm)

lemma p_power_roots_K :
    ∃ r : ℕ → KSpace p, r 0 = (p : KSpace p) ∧ ∀ m : ℕ, (r (m + 1)) ^ p = r m := by
  refine ⟨fun m => embF p (pPowerRootF p m), ?_, fun m => ?_⟩
  · change embF p (p : PadicAlgCl p) = (p : KSpace p)
    exact map_natCast (embF p) p
  · rw [← map_pow, pPowerRootF_spec]

end CompletenessAndRoots

section NotPerfectoid

variable (p : ℕ) [hp : Fact p.Prime]

noncomputable def xEl : KSpace p :=
  ((WithVal.toVal (ratFuncVal p)
    (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X)) : KSpace p)

lemma norm_xEl : ‖xEl p‖ = cParam p := by
  have h1 : ‖xEl p‖ = ((Valued.v (xEl p) : ℝ≥0) : ℝ) := norm_K_eq_val p (xEl p)
  have h2 : ((Valued.v (xEl p) : ℝ≥0) : ℝ) =
      (ratFuncVal p (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X) : ℝ) := by
    have h2' : Valued.v (xEl p) =
        Valued.v (WithVal.toVal (ratFuncVal p)
          (algebraMap (PadicAlgCl p)[X] (RatFunc (PadicAlgCl p)) Polynomial.X)) :=
      Valued.valuedCompletion_apply _
    rw [h2', WithVal.valued_toVal]
  rw [h1, h2, ratFuncVal_algebraMap_poly]
  have hX : (Polynomial.X : (PadicAlgCl p)[X]) = Polynomial.monomial 1 1 := rfl
  rw [hX, Polynomial.gaussNorm_monomial]
  simp [padicAlgClAbs]

lemma norm_sub_pow_ge_of_c1 {a z : KSpace p} {q : ℚ}
    (ha : ‖a‖ = (p : ℝ) ^ (q : ℝ) * cParam p) : ‖a‖ ≤ ‖a - z ^ p‖ := by
  have hne : ‖a‖ ≠ ‖z ^ p‖ := by
    intro heq
    by_cases hz : z = 0
    · rw [hz, zero_pow hp.1.ne_zero, norm_zero, ha] at heq
      have hpos : 0 < (p : ℝ) ^ (q : ℝ) * cParam p :=
        mul_pos (Real.rpow_pos_of_pos (p_real_pos p) _) (cParam_pos p)
      linarith
    · obtain ⟨qz, mz, hzm⟩ := value_group_K_rpow p hz
      rw [ha, norm_pow, hzm, mul_pow] at heq
      have h1 : (p : ℝ) ^ ((q - (p : ℚ) * qz : ℚ) : ℝ) * cParam p ^ ((1 : ℤ) - (p : ℤ) * mz) = 1 := by
        have hzp_eq : ((p : ℝ) ^ (qz : ℝ)) ^ p * (cParam p ^ mz) ^ p =
            (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) * cParam p ^ ((p : ℤ) * mz) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (p_real_pos p).le, ← zpow_natCast, ← zpow_mul]
          congr 2 <;> ring
        rw [hzp_eq] at heq
        have hsub_eq : (p : ℝ) ^ ((q - (p : ℚ) * qz : ℚ) : ℝ) =
            (p : ℝ) ^ (q : ℝ) / (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) := by
          push_cast
          rw [Real.rpow_sub (p_real_pos p)]
        rw [hsub_eq, zpow_sub₀ (cParam_pos p).ne', zpow_one]
        have hp_ne : (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) ≠ 0 :=
          (Real.rpow_pos_of_pos (p_real_pos p) _).ne'
        have hc_ne : cParam p ^ ((p : ℤ) * mz) ≠ 0 := (zpow_pos (cParam_pos p) _).ne'
        calc
          (p : ℝ) ^ (q : ℝ) / (p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) *
              (cParam p / cParam p ^ ((p : ℤ) * mz))
            = ((p : ℝ) ^ (q : ℝ) * cParam p) /
                ((p : ℝ) ^ ((p : ℝ) * (qz : ℝ)) * cParam p ^ ((p : ℤ) * mz)) := by ring
          _ = 1 := by rw [heq, div_self (mul_ne_zero hp_ne hc_ne)]
      have hm1 : (1 : ℤ) - (p : ℤ) * mz = 0 := (irrational_split p h1).2
      have hdvd : (p : ℤ) ∣ 1 := ⟨mz, by linarith⟩
      exact hp.1.not_dvd_one (Int.natCast_dvd_natCast.mp (by simpa using hdvd))
  have hadd : a - z ^ p = a + (-z ^ p) := sub_eq_add_neg _ _
  have hne' : ‖a‖ ≠ ‖-z ^ p‖ := by simpa [norm_neg] using hne
  rw [hadd, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hne']
  exact le_max_left _ _

lemma frobenius_not_surj_mod_span
    {ϖ : OK p}
    (hϖ_pos : 0 < ‖(ϖ : KSpace p)‖) (hϖ_lt : ‖(ϖ : KSpace p)‖ < 1) :
    ¬ Function.Surjective (fun x : OK p ⧸ Ideal.span {ϖ} => x ^ p) := by
  have exists_target : ∃ (a : OK p) (q : ℚ),
      ‖(a : KSpace p)‖ = (p : ℝ) ^ (q : ℝ) * cParam p ∧ ‖(ϖ : KSpace p)‖ < ‖(a : KSpace p)‖ := by
    by_cases hlt : ‖(ϖ : KSpace p)‖ < cParam p
    · have hx_le : ‖xEl p‖ ≤ 1 := (norm_xEl p).symm ▸ (cParam_lt_one p).le
      have hx_mem : xEl p ∈ OK p := by
        change NormedField.valuation (xEl p) ≤ 1
        change ‖xEl p‖₊ ≤ 1
        exact_mod_cast hx_le
      refine ⟨⟨xEl p, hx_mem⟩, 0, ?_, ?_⟩
      · simp [norm_xEl p]
      · simpa [norm_xEl p] using hlt
    · have hge : cParam p ≤ ‖(ϖ : KSpace p)‖ := not_lt.mp hlt
      have htend : Filter.Tendsto (fun m : ℕ => (p : ℝ) ^ (1 / (p : ℝ) ^ m))
          Filter.atTop (nhds 1) := by
        have hexp : Filter.Tendsto (fun m : ℕ => (1 / (p : ℝ) ^ m)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt (one_lt_p_real p))
        have hrp : Filter.Tendsto (fun t : ℝ => (p : ℝ) ^ t) (nhds 0) (nhds 1) := by
          simpa using (continuousAt_const.rpow (continuousAt_id (x := (0 : ℝ)))
            (Or.inl (p_real_pos p).ne')).tendsto
        exact hrp.comp hexp
      have hinv_gt : 1 < (‖(ϖ : KSpace p)‖)⁻¹ := one_lt_inv₀ hϖ_pos |>.mpr hϖ_lt
      obtain ⟨m, hm⟩ := (Filter.tendsto_atTop'.mp htend) _ (isOpen_Iio.mem_nhds hinv_gt)
      specialize hm m le_rfl
      set t : ℝ := (p : ℝ) ^ (1 / (p : ℝ) ^ m)
      have ht_gt : 1 < t := by
        rw [show t = (p : ℝ) ^ (1 / (p : ℝ) ^ m) from rfl]
        exact Real.one_lt_rpow (one_lt_p_real p) (one_div_pos.mpr (pow_pos (p_real_pos p) m))
      have ht_lt : t < (‖(ϖ : KSpace p)‖)⁻¹ := hm
      have hpow_gt : ∃ k : ℕ, ‖(ϖ : KSpace p)‖ < cParam p * t ^ k := by
        have harch : ∃ k : ℕ, ‖(ϖ : KSpace p)‖ / cParam p < t ^ k :=
          pow_unbounded_of_one_lt _ ht_gt
        obtain ⟨k, hk⟩ := harch
        refine ⟨k, ?_⟩
        rw [div_lt_iff₀ (cParam_pos p)] at hk
        linarith
      classical
      let k := Nat.find hpow_gt
      have hk_gt : ‖(ϖ : KSpace p)‖ < cParam p * t ^ k := Nat.find_spec hpow_gt
      have hk_pos : 0 < k := by
        by_contra h0
        have hk0 : k = 0 := Nat.eq_zero_of_not_pos h0
        rw [hk0, pow_zero, mul_one] at hk_gt
        linarith
      have hk_prev : cParam p * t ^ (k - 1) ≤ ‖(ϖ : KSpace p)‖ := by
        by_contra hnot
        have hlt' : ‖(ϖ : KSpace p)‖ < cParam p * t ^ (k - 1) := not_le.mp hnot
        exact Nat.find_min hpow_gt (Nat.sub_lt hk_pos zero_lt_one) hlt'
      have hk_lt_one : cParam p * t ^ k < 1 := by
        calc
          cParam p * t ^ k = (cParam p * t ^ (k - 1)) * t := by
            rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hk_pos]
          _ ≤ ‖(ϖ : KSpace p)‖ * t := mul_le_mul_of_nonneg_right hk_prev (by positivity)
          _ < ‖(ϖ : KSpace p)‖ * (‖(ϖ : KSpace p)‖)⁻¹ := mul_lt_mul_of_pos_left ht_lt hϖ_pos
          _ = 1 := mul_inv_cancel₀ hϖ_pos.ne'
      set uF : PadicAlgCl p := (pPowerRootF p m)⁻¹ ^ k
      have huF_norm : ‖uF‖ = t ^ k := by
        rw [norm_pow, norm_inv, pPowerRootF_norm]
        have h1 : ((p : ℝ) ^ (-1 / (p : ℝ) ^ m))⁻¹ = t := by
          rw [← Real.rpow_neg (p_real_pos p).le]
          congr 1
          ring
        rw [h1]
      set aK : KSpace p := embF p uF * xEl p
      have haK_norm : ‖aK‖ = (p : ℝ) ^ (((k : ℚ) / (p ^ m : ℚ) : ℚ) : ℝ) * cParam p := by
        rw [norm_mul, norm_K_eq_val, valuation_embF, huF_norm, norm_xEl]
        have htpow : t ^ k = (p : ℝ) ^ (((k : ℚ) / (p ^ m : ℚ) : ℚ) : ℝ) := by
          rw [show t = (p : ℝ) ^ (1 / (p : ℝ) ^ m) from rfl, ← Real.rpow_natCast,
            ← Real.rpow_mul (p_real_pos p).le]
          congr 1
          push_cast
          ring
        rw [htpow]
      have haK_le : ‖aK‖ ≤ 1 := by
        rw [norm_mul, norm_K_eq_val, valuation_embF, huF_norm, norm_xEl, mul_comm]
        exact hk_lt_one.le
      have haK_mem : aK ∈ OK p := by
        change NormedField.valuation aK ≤ 1
        rw [NormedField.valuation_apply, ← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
        exact haK_le
      refine ⟨⟨aK, haK_mem⟩, (k : ℚ) / (p ^ m : ℚ), haK_norm, ?_⟩
      rw [norm_mul, norm_K_eq_val p (embF p uF), valuation_embF, huF_norm, norm_xEl, mul_comm]
      exact hk_gt
  obtain ⟨a, q, hqa, hgt⟩ := exists_target
  intro hsurj
  obtain ⟨z_quot, hz_eq⟩ := hsurj (Ideal.Quotient.mk _ a)
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective z_quot
  dsimp only at hz_eq
  rw [← map_pow] at hz_eq
  have hmem : z ^ p - a ∈ Ideal.span {ϖ} := (Ideal.Quotient.eq).mp hz_eq
  obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp hmem
  have hu_le : ‖(u : KSpace p)‖ ≤ 1 := by
    have hum := u.2
    change NormedField.valuation (u : KSpace p) ≤ 1 at hum
    exact_mod_cast hum
  have hdiff_le : ‖(a : KSpace p) - (z : KSpace p) ^ p‖ ≤ ‖(ϖ : KSpace p)‖ := by
    have hcoe := congrArg (fun t : OK p => ‖(t : KSpace p)‖) hu
    push_cast at hcoe
    rw [norm_mul] at hcoe
    rw [norm_sub_rev, hcoe]
    exact mul_le_of_le_one_right (norm_nonneg _) hu_le
  have hdiff_ge := norm_sub_pow_ge_of_c1 p (z := (z : KSpace p)) hqa
  linarith

end NotPerfectoid

theorem proof_main :
    ∀ (p : ℕ) [Fact p.Prime],
      ∃ (K : Type) (_ : NontriviallyNormedField K) (_ : IsUltrametricDist K)
        (_ : Algebra ℚ_[p] K),
        let O_K : ValuationSubring K := (NormedField.valuation (K := K)).valuationSubring
        CompleteSpace K ∧
        (∀ x : ℚ_[p], ‖algebraMap ℚ_[p] K x‖ = ‖x‖) ∧
        IsAdicComplete (Ideal.span {(p : O_K)}) O_K ∧
        (∀ x : O_K, (p : O_K) * x = 0 → x = 0) ∧
        CharP (IsLocalRing.ResidueField O_K) p ∧
        PerfectRing (IsLocalRing.ResidueField O_K) p ∧
        (∀ m : ℕ, ∃ ζ : K, IsPrimitiveRoot ζ (p ^ m)) ∧
        (∃ r : ℕ → K, r 0 = (p : K) ∧ ∀ m : ℕ, (r (m + 1)) ^ p = r m) ∧
        ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {(p : O_K)} => x ^ p) ∧
        (∀ ϖ : O_K, 0 < ‖(ϖ : K)‖ → ‖(ϖ : K)‖ < 1 →
          (p : O_K) ∈ Ideal.span {ϖ ^ p} →
          ¬ Function.Surjective (fun x : O_K ⧸ Ideal.span {ϖ ^ p} => x ^ p)) := by
  intro p hp
  refine ⟨KSpace p, instNontriviallyNormedFieldK p, instIsUltrametricDistK p, instAlgebraQpK p, ?_⟩
  refine ⟨complete_K p, algebraMap_QpK_norm p, isAdicComplete_OK p, ?_,
    residueField_charP p, residueField_perfect p, roots_of_unity_K p, p_power_roots_K p, ?_, ?_⟩
  · intro x hx
    have hpx : (p : KSpace p) * (x : KSpace p) = 0 := by
      have hval := congrArg (fun t : OK p => (t : KSpace p)) hx
      simpa using hval
    have hp_ne : (p : KSpace p) ≠ 0 := by
      have hnorm := algebraMap_QpK_norm p (p : ℚ_[p])
      intro h0
      have hp_eq : (p : KSpace p) = algebraMap ℚ_[p] (KSpace p) (p : ℚ_[p]) := by simp
      rw [← hp_eq, h0, norm_zero, Padic.norm_p] at hnorm
      have hpos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (p_real_pos p)
      linarith
    ext
    exact mul_eq_zero.mp hpx |>.resolve_left hp_ne
  · have hp_pos : 0 < ‖((p : OK p) : KSpace p)‖ := by
      have hp_eq : ((p : OK p) : KSpace p) =
          algebraMap ℚ_[p] (KSpace p) (p : ℚ_[p]) := by simp
      rw [hp_eq, algebraMap_QpK_norm, Padic.norm_p]
      exact inv_pos.mpr (p_real_pos p)
    have hp_lt : ‖((p : OK p) : KSpace p)‖ < 1 := by
      have hp_eq : ((p : OK p) : KSpace p) =
          algebraMap ℚ_[p] (KSpace p) (p : ℚ_[p]) := by simp
      rw [hp_eq, algebraMap_QpK_norm, Padic.norm_p]
      exact inv_lt_one_of_one_lt₀ (one_lt_p_real p)
    exact frobenius_not_surj_mod_span p hp_pos hp_lt
  · intro ϖ hϖ_pos hϖ_lt _
    have hpow_pos : 0 < ‖((ϖ ^ p : OK p) : KSpace p)‖ := by
      rw [SubmonoidClass.coe_pow, norm_pow]
      exact pow_pos hϖ_pos p
    have hpow_lt : ‖((ϖ ^ p : OK p) : KSpace p)‖ < 1 := by
      rw [SubmonoidClass.coe_pow, norm_pow]
      exact pow_lt_one₀ hϖ_pos.le hϖ_lt hp.1.ne_zero
    exact frobenius_not_surj_mod_span p hpow_pos hpow_lt

end OMA.P300009

theorem OMA.solution : type_of% @OMA.S_mo_300009.main := OMA.P300009.proof_main
