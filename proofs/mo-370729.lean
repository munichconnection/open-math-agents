import OMAStatements.S_mo_370729

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Filter

section Proof

private noncomputable def bumpChi (t : ℝ) : ℝ := max 0 (1 - |t|)

private lemma bumpChi_continuous : Continuous bumpChi :=
  continuous_const.max (continuous_const.sub continuous_abs)

private lemma bumpChi_zero : bumpChi 0 = 1 := by simp [bumpChi]

private lemma bumpChi_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : bumpChi t = 0 := by
  simp [bumpChi, sub_nonpos.mpr ht]

private lemma bumpChi_nonneg (t : ℝ) : 0 ≤ bumpChi t := le_max_left _ _

private lemma bumpChi_half {t : ℝ} (ht : |t| ≤ 1 / 2) : 1 / 2 ≤ bumpChi t := by
  refine le_max_of_le_right ?_
  linarith

private noncomputable def xi (n : ℕ) : ℝ := Real.sqrt 2 / (n + 1 : ℝ)

private lemma rat_sub_xi_ne_zero (n : ℕ) (x : ℚ) : (x : ℝ) - xi n ≠ 0 := by
  intro h
  have heq : Real.sqrt 2 = (((x * (n + 1 : ℚ)) : ℚ) : ℝ) := by
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    have h1 : (x : ℝ) = Real.sqrt 2 / (n + 1 : ℝ) := sub_eq_zero.mp h
    push_cast
    calc Real.sqrt 2 = Real.sqrt 2 / (n + 1 : ℝ) * (n + 1 : ℝ) := by field_simp [hn]
      _ = (x : ℝ) * (n + 1 : ℝ) := by rw [← h1]
  exact irrational_sqrt_two.ne_rat (x * (n + 1 : ℚ)) heq

private noncomputable def phiN (n : ℕ) (p : ℚ × ℝ) : ℝ :=
  bumpChi (3 * (n + 1 : ℝ) ^ 2 * ((p.1 : ℝ) - xi n)) *
    bumpChi ((p.2 - ((n + 1 : ℝ) + |(p.1 : ℝ) - xi n|)) / (|(p.1 : ℝ) - xi n| / 2))

private lemma phiN_continuous (n : ℕ) : Continuous (phiN n) := by
  have h1 : Continuous (fun p : ℚ × ℝ => (p.1 : ℝ) - xi n) :=
    (Rat.continuous_coe_real.comp continuous_fst).sub continuous_const
  have hne : ∀ p : ℚ × ℝ, |(p.1 : ℝ) - xi n| / 2 ≠ 0 := fun p => by
    have h := abs_ne_zero.mpr (rat_sub_xi_ne_zero n p.1)
    positivity
  refine (bumpChi_continuous.comp (continuous_const.mul h1)).mul ?_
  refine bumpChi_continuous.comp ?_
  exact ((continuous_snd.sub (continuous_const.add h1.abs)).div
    (h1.abs.div_const 2) hne)

private lemma phiN_nonneg (n : ℕ) (p : ℚ × ℝ) : 0 ≤ phiN n p :=
  mul_nonneg (bumpChi_nonneg _) (bumpChi_nonneg _)

private lemma phiN_eq_zero_outside (n : ℕ) (p : ℚ × ℝ)
    (hp : ¬ ((n + 1 : ℝ) < p.2 ∧ p.2 < (n + 1 : ℝ) + 1 / 2)) : phiN n p = 0 := by
  by_cases h1 : 1 ≤ |3 * (n + 1 : ℝ) ^ 2 * ((p.1 : ℝ) - xi n)|
  · simp [phiN, bumpChi_eq_zero h1]
  · rw [not_le] at h1
    have h3 : 3 * (n + 1 : ℝ) ^ 2 > 0 := by positivity
    have hdiff : |(p.1 : ℝ) - xi n| < 1 / 3 := by
      have habs : 3 * (n + 1 : ℝ) ^ 2 * |(p.1 : ℝ) - xi n| < 1 := by
        simpa [abs_mul, abs_of_pos h3] using h1
      have hge : (3 : ℝ) ≤ 3 * (n + 1 : ℝ) ^ 2 := by
        have h1n : (1 : ℝ) ≤ (n + 1 : ℝ) := by norm_cast; omega
        nlinarith
      nlinarith [abs_nonneg ((p.1 : ℝ) - xi n)]
    have hrpos : 0 < |(p.1 : ℝ) - xi n| := abs_pos.mpr (rat_sub_xi_ne_zero n p.1)
    by_cases h2 : 1 ≤ |(p.2 - ((n + 1 : ℝ) + |(p.1 : ℝ) - xi n|)) / (|(p.1 : ℝ) - xi n| / 2)|
    · simp [phiN, bumpChi_eq_zero h2]
    · exfalso
      apply hp
      rw [not_le, abs_div, abs_of_pos (half_pos hrpos), div_lt_one (half_pos hrpos), abs_lt] at h2
      constructor <;> linarith

private noncomputable def phiFun (p : ℚ × ℝ) : ℝ :=
  ∑' n : ℕ, phiN n p

private lemma phiFun_eq_finset_sum (N : ℕ) {p : ℚ × ℝ} (hp : p.2 < (N + 1 : ℝ)) :
    phiFun p = ∑ n ∈ Finset.range N, phiN n p := by
  refine tsum_eq_sum fun n hn => ?_
  rw [Finset.mem_range, not_lt] at hn
  apply phiN_eq_zero_outside
  intro hmem
  have hle : (N + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hn
  linarith [hmem.1]

private lemma phiFun_continuous : Continuous phiFun := by
  rw [continuous_iff_continuousAt]
  intro p₀
  obtain ⟨N, hN⟩ := exists_nat_gt p₀.2
  have hopen : IsOpen ((Set.univ : Set ℚ) ×ˢ Set.Iio (N + 1 : ℝ)) :=
    isOpen_univ.prod isOpen_Iio
  have hmem : p₀ ∈ (Set.univ : Set ℚ) ×ˢ Set.Iio (N + 1 : ℝ) :=
    ⟨Set.mem_univ _, by rw [Set.mem_Iio]; linarith⟩
  have hsum_cont : Continuous (fun p : ℚ × ℝ => ∑ n ∈ Finset.range N, phiN n p) :=
    continuous_finsetSum _ fun n _ => phiN_continuous n
  refine (hsum_cont.continuousAt).congr ?_
  filter_upwards [hopen.mem_nhds hmem] with p hp
  exact (phiFun_eq_finset_sum N hp.2).symm

private lemma phiFun_int_eq_zero (x : ℚ) (m : ℤ) : phiFun (x, (m : ℝ)) = 0 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (m : ℝ)
  rw [phiFun_eq_finset_sum N (by linarith)]
  refine Finset.sum_eq_zero fun n _ => ?_
  apply phiN_eq_zero_outside
  rintro ⟨hlt1, hlt2⟩
  dsimp only at hlt1 hlt2
  have hm1 : (n + 1 : ℤ) < m := by exact_mod_cast hlt1
  have hm2 : (m : ℝ) < (n + 1 : ℤ) + 1 := by
    push_cast
    linarith
  have hm3 : m < (n + 1 : ℤ) + 1 := by exact_mod_cast hm2
  omega

private lemma phiFun_ge_phiN (n : ℕ) (p : ℚ × ℝ) : phiN n p ≤ phiFun p := by
  obtain ⟨N, hN⟩ := exists_nat_gt (max p.2 (n : ℝ))
  have hpN : p.2 < (N + 1 : ℝ) := by
    linarith [le_max_left p.2 (n : ℝ)]
  have hnN : n ∈ Finset.range N := by
    rw [Finset.mem_range]
    have hlt : (n : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN
    exact_mod_cast hlt
  rw [phiFun_eq_finset_sum N hpN]
  exact Finset.single_le_sum (fun m _ => phiN_nonneg m p) hnN

private lemma not_preservesColimits_tensorLeft_rat :
    ¬ PreservesColimits (tensorLeft (TopCat.of ℚ)) := by
  intro hPres
  let A : TopCat.{0} := TopCat.of ℤ
  let B : TopCat.{0} := TopCat.of ℝ
  let f₀ : A ⟶ B := TopCat.ofHom ⟨((↑) : ℤ → ℝ), continuous_of_discreteTopology⟩
  let g₀ : A ⟶ B := TopCat.ofHom (ContinuousMap.const ℤ (0 : ℝ))
  have hcond : (TopCat.of ℚ ◁ f₀) ≫ (tensorLeft (TopCat.of ℚ)).map (coequalizer.π f₀ g₀) =
      (TopCat.of ℚ ◁ g₀) ≫ (tensorLeft (TopCat.of ℚ)).map (coequalizer.π f₀ g₀) := by
    change (tensorLeft (TopCat.of ℚ)).map f₀ ≫ (tensorLeft (TopCat.of ℚ)).map (coequalizer.π f₀ g₀) =
      (tensorLeft (TopCat.of ℚ)).map g₀ ≫ (tensorLeft (TopCat.of ℚ)).map (coequalizer.π f₀ g₀)
    rw [← Functor.map_comp, ← Functor.map_comp, coequalizer.condition]
  let hc' : IsColimit (Cofork.ofπ ((tensorLeft (TopCat.of ℚ)).map (coequalizer.π f₀ g₀)) hcond) :=
    isColimitCoforkMapOfIsColimit (tensorLeft (TopCat.of ℚ)) (coequalizer.condition f₀ g₀)
      (coequalizerIsCoequalizer f₀ g₀)
  let φ : TopCat.of ℚ ⊗ B ⟶ TopCat.of ℝ := TopCat.ofHom ⟨phiFun, phiFun_continuous⟩
  have heq : (TopCat.of ℚ ◁ f₀) ≫ φ = (TopCat.of ℚ ◁ g₀) ≫ φ := by
    ext ⟨x, m⟩
    have h1 : phiFun (x, (m : ℝ)) = 0 := phiFun_int_eq_zero x m
    have h2 : phiFun (x, (0 : ℝ)) = 0 := by simpa using phiFun_int_eq_zero x 0
    simp only [TopCat.hom_comp, ContinuousMap.coe_comp, f₀, g₀]
    exact h1.trans h2.symm
  let c' : Cofork (TopCat.of ℚ ◁ f₀) (TopCat.of ℚ ◁ g₀) := Cofork.ofπ φ heq
  let ψ : TopCat.of ℚ ⊗ coequalizer f₀ g₀ ⟶ TopCat.of ℝ := hc'.desc c'
  have hfac : (TopCat.of ℚ ◁ coequalizer.π f₀ g₀) ≫ ψ = φ := by
    simpa [ψ, c'] using hc'.fac c' WalkingParallelPair.one
  have hψ_apply : ∀ (x : ℚ) (y : ℝ), ψ (x, coequalizer.π f₀ g₀ y) = phiFun (x, y) := by
    intro x y
    exact congrArg (fun k : TopCat.of ℚ ⊗ B ⟶ TopCat.of ℝ => k (x, y)) hfac
  have hψ0 : ψ (0, coequalizer.π f₀ g₀ 0) < 1 / 2 := by
    rw [hψ_apply 0 0]
    have h0 : phiFun (0, (0 : ℝ)) = 0 := by simpa using phiFun_int_eq_zero 0 0
    rw [h0]
    norm_num
  have hpre_open : IsOpen (ψ ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
    isOpen_Iio.preimage ψ.hom.continuous
  obtain ⟨U, O, hU, hO, h0U, hπ0O, hUO⟩ :=
    isOpen_prod_iff.mp hpre_open 0 (coequalizer.π f₀ g₀ 0) hψ0
  obtain ⟨δ, hδpos, hδ⟩ := Metric.isOpen_iff.mp hU 0 h0U
  have htend : Tendsto (fun n : ℕ => Real.sqrt 2 / (n + 1 : ℝ) + 1 / (6 * (n + 1 : ℝ) ^ 2))
      atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => Real.sqrt 2 / (n + 1 : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have h2 : Tendsto (fun n : ℕ => 1 / (6 * (n + 1 : ℝ) ^ 2)) atTop (nhds 0) := by
      refine tendsto_const_nhds.div_atTop ?_
      exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).const_mul_atTop (by norm_num)
    simpa using h1.add h2
  obtain ⟨n, hn⟩ := (htend.eventually (Iio_mem_nhds hδpos)).exists
  have hπn1 : coequalizer.π f₀ g₀ (n + 1 : ℝ) = coequalizer.π f₀ g₀ 0 := by
    have hcnd := congrArg (fun k : A ⟶ coequalizer f₀ g₀ => k ((n + 1 : ℕ) : ℤ))
      (coequalizer.condition f₀ g₀)
    simpa [f₀, g₀] using hcnd
  have hnO : (n + 1 : ℝ) ∈ coequalizer.π f₀ g₀ ⁻¹' O := by
    rw [Set.mem_preimage, hπn1]
    exact hπ0O
  have hpreO_open : IsOpen (coequalizer.π f₀ g₀ ⁻¹' O) :=
    hO.preimage (coequalizer.π f₀ g₀).hom.continuous
  obtain ⟨r, hrpos, hr⟩ := Metric.isOpen_iff.mp hpreO_open (n + 1 : ℝ) hnO
  let ε : ℝ := min r (1 / (6 * (n + 1 : ℝ) ^ 2))
  have hεpos : 0 < ε := lt_min hrpos (by positivity)
  obtain ⟨x, ⟨q, rfl⟩, hx⟩ :=
    Metric.mem_closure_iff.mp ((Rat.denseRange_cast (𝕜 := ℝ)).closure_range ▸ Set.mem_univ (xi n))
      ε hεpos
  have hq_dist : |(q : ℝ) - xi n| < ε := by
    simpa [Real.dist_eq, abs_sub_comm] using hx
  have hq_r : |(q : ℝ) - xi n| < r := lt_of_lt_of_le hq_dist (min_le_left _ _)
  have hq_6 : |(q : ℝ) - xi n| < 1 / (6 * (n + 1 : ℝ) ^ 2) :=
    lt_of_lt_of_le hq_dist (min_le_right _ _)
  have hqU : q ∈ U := by
    apply hδ
    rw [Metric.mem_ball, dist_zero_right]
    have hq_abs : |(q : ℝ)| < δ := by
      have hxi_nonneg : 0 ≤ xi n := by dsimp only [xi]; positivity
      dsimp only [xi] at hq_6 hxi_nonneg ⊢
      calc |(q : ℝ)| = |((q : ℝ) - Real.sqrt 2 / (n + 1 : ℝ)) + Real.sqrt 2 / (n + 1 : ℝ)| := by ring_nf
        _ ≤ |(q : ℝ) - Real.sqrt 2 / (n + 1 : ℝ)| + |Real.sqrt 2 / (n + 1 : ℝ)| := abs_add_le _ _
        _ < 1 / (6 * (n + 1 : ℝ) ^ 2) + Real.sqrt 2 / (n + 1 : ℝ) := by
            rw [abs_of_nonneg hxi_nonneg]
            linarith
        _ < δ := by linarith
    have hq_norm : ‖q‖ = |(q : ℝ)| := (Real.ext_cauchy rfl).symm
    linarith
  let y : ℝ := (n + 1 : ℝ) + |(q : ℝ) - xi n|
  have hyO : coequalizer.π f₀ g₀ y ∈ O := by
    apply hr
    rw [Metric.mem_ball, Real.dist_eq]
    simpa [y, abs_of_nonneg (abs_nonneg ((q : ℝ) - xi n))] using hq_r
  have hlt : phiFun (q, y) < 1 / 2 := by
    rw [← hψ_apply q y]
    exact hUO (Set.mk_mem_prod hqU hyO)
  have hge : 1 / 2 ≤ phiFun (q, y) := by
    refine le_trans ?_ (phiFun_ge_phiN n (q, y))
    have hb1 : 1 / 2 ≤ bumpChi (3 * (n + 1 : ℝ) ^ 2 * ((q : ℝ) - xi n)) := by
      apply bumpChi_half
      have hpos3 : 0 ≤ 3 * (n + 1 : ℝ) ^ 2 := by positivity
      rw [abs_mul, abs_of_nonneg hpos3]
      calc 3 * (n + 1 : ℝ) ^ 2 * |(q : ℝ) - xi n|
          ≤ 3 * (n + 1 : ℝ) ^ 2 * (1 / (6 * (n + 1 : ℝ) ^ 2)) := by gcongr
        _ = 1 / 2 := by field_simp; norm_num
    have hb2 : bumpChi ((y - ((n + 1 : ℝ) + |(q : ℝ) - xi n|)) / (|(q : ℝ) - xi n| / 2)) = 1 := by
      simp [y, bumpChi_zero]
    simp only [phiN, hb2, mul_one]
    exact hb1
  linarith

private lemma unitInterval_closed : Nonempty (Closed (TopCat.of (Set.Icc (0 : ℝ) 1))) := by
  let I₀ : TopCat.{0} := TopCat.of (Set.Icc (0 : ℝ) 1)
  let R : TopCat.{0} ⥤ TopCat.{0} :=
    { obj := fun Y => TopCat.of C(I₀, Y)
      map := fun {Y₁ Y₂} f => TopCat.ofHom ⟨f.hom.comp, ContinuousMap.continuous_postcomp f.hom⟩
      map_id := fun _ => by ext g x; rfl
      map_comp := fun _ _ => by ext g x; rfl }
  let swapHom (Z : TopCat.{0}) : C(Z × I₀, ↑((tensorLeft I₀).obj Z)) :=
    ⟨Prod.swap, continuous_swap⟩
  let swapHom' (Z : TopCat.{0}) : C(↑((tensorLeft I₀).obj Z), Z × I₀) :=
    ⟨Prod.swap, continuous_swap⟩
  let adj : tensorLeft I₀ ⊣ R := Adjunction.mkOfHomEquiv
    { homEquiv := fun Z Y =>
        { toFun := fun f => TopCat.ofHom (ContinuousMap.curry (f.hom.comp (swapHom Z)))
          invFun := fun g => TopCat.ofHom ((ContinuousMap.uncurry g.hom).comp (swapHom' Z))
          left_inv := fun f => by ext ⟨x, z⟩; rfl
          right_inv := fun g => by ext z x; rfl }
      homEquiv_naturality_left_symm := fun {Z' Z Y} f g => by ext ⟨x, z'⟩; rfl
      homEquiv_naturality_right := fun {Z Y Y'} f g => by ext z x; rfl }
  exact ⟨⟨R, adj⟩⟩

private lemma over_punit_not_monoidalClosed
    [CartesianMonoidalCategory (Over (TopCat.of PUnit.{1}))] :
    IsEmpty (MonoidalClosed (Over (TopCat.of PUnit.{1}))) := by
  refine ⟨fun h => ?_⟩
  let e : Over (TopCat.of PUnit.{1}) ≌ TopCat.{0} :=
    Over.equivalenceOfIsTerminal TopCat.isTerminalPUnit.{0}
  let X₀ : Over (TopCat.of PUnit.{1}) := e.inverse.obj (TopCat.of ℚ)
  have _ : PreservesColimits (tensorLeft X₀) :=
    Adjunction.leftAdjoint_preservesColimits (h.closed X₀).adj
  let _ : e.functor.Monoidal := Functor.Monoidal.ofChosenFiniteProducts e.functor
  have hiso : tensorLeft (TopCat.of ℚ) ≅ e.inverse ⋙ tensorLeft X₀ ⋙ e.functor := by
    refine NatIso.ofComponents
      (fun Y => tensorIso (e.counitIso.symm.app (TopCat.of ℚ)) (e.counitIso.symm.app Y) ≪≫
        Functor.Monoidal.μIso e.functor X₀ (e.inverse.obj Y))
      (fun {Y₁ Y₂} f => ?_)
    dsimp only [Functor.comp_obj, Functor.comp_map]
    simp only [Iso.trans_hom, tensorIso_hom, Functor.Monoidal.μIso_hom]
    have h1 : (TopCat.of ℚ ◁ f) ≫ (e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₂) =
        (e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₁) ≫
          (e.functor.obj X₀ ◁ e.functor.map (e.inverse.map f)) := by
      have hw1 : (TopCat.of ℚ ◁ f) ≫ (e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₂) =
          e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ (f ≫ e.counitIso.symm.hom.app Y₂) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom, Category.id_comp]
      have hw2 : (e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₁) ≫
          (e.functor.obj X₀ ◁ e.functor.map (e.inverse.map f)) =
          e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ (e.counitIso.symm.hom.app Y₁ ≫ e.functor.map (e.inverse.map f)) := by
        rw [← id_tensorHom, tensorHom_comp_tensorHom]
        have hcid : e.counitIso.symm.hom.app (TopCat.of ℚ) ≫ 𝟙 (e.functor.obj X₀) =
            e.counitIso.symm.hom.app (TopCat.of ℚ) := Category.comp_id _
        rw [hcid]
      have hnat : f ≫ e.counitIso.symm.hom.app Y₂ =
          e.counitIso.symm.hom.app Y₁ ≫ e.functor.map (e.inverse.map f) :=
        e.counitIso.symm.hom.naturality f
      rw [hw1, hw2, hnat]
    have h2 := Functor.LaxMonoidal.μ_natural_right e.functor X₀ (e.inverse.map f)
    change (TopCat.of ℚ ◁ f) ≫ ((e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₂) ≫
        Functor.LaxMonoidal.μ e.functor X₀ (e.inverse.obj Y₂)) =
      ((e.counitIso.symm.hom.app (TopCat.of ℚ) ⊗ₘ e.counitIso.symm.hom.app Y₁) ≫
        Functor.LaxMonoidal.μ e.functor X₀ (e.inverse.obj Y₁)) ≫
      e.functor.map (X₀ ◁ e.inverse.map f)
    rw [← Category.assoc, h1, Category.assoc, h2, ← Category.assoc]
  have _ : PreservesColimits (e.inverse ⋙ tensorLeft X₀ ⋙ e.functor) :=
    comp_preservesColimits e.inverse (tensorLeft X₀ ⋙ e.functor)
  exact not_preservesColimits_tensorLeft_rat (preservesColimits_of_natIso hiso.symm)

end Proof

theorem OMA.solution : type_of% @OMA.S_mo_370729.main := by
  refine ⟨?_, ⟨TopCat.of PUnit.{1}, ?_⟩, unitInterval_closed⟩
  · refine ⟨fun h => ?_⟩
    have _ : Functor.IsLeftAdjoint (tensorLeft (TopCat.of ℚ)) :=
      ⟨(h.closed _).rightAdj, ⟨(h.closed _).adj⟩⟩
    exact not_preservesColimits_tensorLeft_rat
      (Adjunction.leftAdjoint_preservesColimits (h.closed (TopCat.of ℚ)).adj)
  · exact @over_punit_not_monoidalClosed
      (CartesianMonoidalCategory.ofHasFiniteProducts (C := Over (TopCat.of PUnit.{1})))
