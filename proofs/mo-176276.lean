import OMAStatements.S_mo_176276

namespace OMA.P176276

open TensorProduct

abbrev Var := Bool ⊕ ℕ
abbrev P := MvPolynomial Var ℤ

noncomputable def x₀ : P := MvPolynomial.X (Sum.inl true)
noncomputable def y₀ : P := MvPolynomial.X (Sum.inl false)
noncomputable def s₀ (n : ℕ) : P := MvPolynomial.X (Sum.inr n)
noncomputable def u₀ (n : ℕ) : P := y₀ ^ (n + 2) * s₀ n
noncomputable def v₀ (n : ℕ) : P := x₀ ^ (n + 2) * s₀ n

noncomputable def A : Subring P :=
  Subring.closure ({x₀, y₀} ∪ Set.range u₀ ∪ Set.range v₀)

noncomputable def x : A := ⟨x₀, Subring.subset_closure (by simp)⟩
noncomputable def y : A := ⟨y₀, Subring.subset_closure (by simp)⟩
noncomputable def u (n : ℕ) : A := ⟨u₀ n, Subring.subset_closure (by simp)⟩
noncomputable def v (n : ℕ) : A := ⟨v₀ n, Subring.subset_closure (by simp)⟩

noncomputable def I : Ideal A := Ideal.span ({x, y} : Set A)

lemma x_ne_zero : x ≠ 0 := by
  intro h
  have h0 : x₀ = 0 := congrArg Subtype.val h
  exact MvPolynomial.X_ne_zero (R := ℤ) (Sum.inl true) h0

lemma y_ne_zero : y ≠ 0 := by
  intro h
  have h0 : y₀ = 0 := congrArg Subtype.val h
  exact MvPolynomial.X_ne_zero (R := ℤ) (Sum.inl false) h0

lemma x_mem_I : x ∈ I := Ideal.subset_span (by simp)
lemma y_mem_I : y ∈ I := Ideal.subset_span (by simp)

noncomputable def aPartial (k : ℕ) : A :=
  ∑ n ∈ Finset.range k, x ^ (n + 1) * u n

noncomputable def bPartial (k : ℕ) : A :=
  ∑ n ∈ Finset.range k, y ^ (n + 1) * v n

private lemma sum_Ico_pow_mem {m k : ℕ} (_hmk : m ≤ k) (g : ℕ → A) (z : A) (hz : z ∈ I) :
    (∑ n ∈ Finset.Ico m k, z ^ (n + 1) * g n) ∈ I ^ m := by
  refine Ideal.sum_mem _ fun n hn => ?_
  have hmn : m ≤ n := (Finset.mem_Ico.mp hn).1
  have h1 : z ^ (n + 1) ∈ I ^ (n + 1) := Ideal.pow_mem_pow hz (n + 1)
  have h2 : I ^ (n + 1) ≤ I ^ m := Ideal.pow_le_pow_right (by omega)
  exact Ideal.mul_mem_right _ _ (h2 h1)

noncomputable def aSeq : AdicCompletion.AdicCauchySequence I A where
  val := aPartial
  property {m k} hmk := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsplit : aPartial k = aPartial m + ∑ n ∈ Finset.Ico m k, x ^ (n + 1) * u n :=
      (Finset.sum_range_add_sum_Ico (fun n => x ^ (n + 1) * u n) hmk).symm
    have hsub : aPartial m - aPartial k = -(∑ n ∈ Finset.Ico m k, x ^ (n + 1) * u n) := by
      rw [hsplit]; ring
    rw [hsub]
    exact (I ^ m).neg_mem (sum_Ico_pow_mem hmk u x x_mem_I)

noncomputable def bSeq : AdicCompletion.AdicCauchySequence I A where
  val := bPartial
  property {m k} hmk := by
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hsplit : bPartial k = bPartial m + ∑ n ∈ Finset.Ico m k, y ^ (n + 1) * v n :=
      (Finset.sum_range_add_sum_Ico (fun n => y ^ (n + 1) * v n) hmk).symm
    have hsub : bPartial m - bPartial k = -(∑ n ∈ Finset.Ico m k, y ^ (n + 1) * v n) := by
      rw [hsplit]; ring
    rw [hsub]
    exact (I ^ m).neg_mem (sum_Ico_pow_mem hmk v y y_mem_I)

noncomputable def aHat : AdicCompletion I A := AdicCompletion.mk I A aSeq
noncomputable def bHat : AdicCompletion I A := AdicCompletion.mk I A bSeq

lemma x_mul_aPartial (k : ℕ) : x * aPartial k = y * bPartial k := by
  apply Subtype.ext
  simp only [aPartial, bPartial, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    SubmonoidClass.coe_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  change x₀ * (x₀ ^ (n + 1) * u₀ n) = y₀ * (y₀ ^ (n + 1) * v₀ n)
  simp only [u₀, v₀]
  ring

lemma x_mul_aHat_eq :
    algebraMap A (AdicCompletion I A) x * aHat = algebraMap A (AdicCompletion I A) y * bHat := by
  apply AdicCompletion.ext_evalₐ
  intro k
  rw [map_mul, map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.algebraMap_apply,
    AdicCompletion.evalₐ_of, AdicCompletion.evalₐ_of]
  change (Ideal.Quotient.mk (I ^ k)) x * AdicCompletion.evalₐ I k (AdicCompletion.mk I A aSeq) =
    (Ideal.Quotient.mk (I ^ k)) y * AdicCompletion.evalₐ I k (AdicCompletion.mk I A bSeq)
  rw [AdicCompletion.evalₐ_mk, AdicCompletion.evalₐ_mk, ← map_mul, ← map_mul]
  change Ideal.Quotient.mk (I ^ k) (x * aPartial k) = Ideal.Quotient.mk (I ^ k) (y * bPartial k)
  rw [x_mul_aPartial k]

noncomputable def relSet : Set (AdicCompletion I A × AdicCompletion I A) :=
  {w | ∃ p q : A, p * x + q * y = 0 ∧
    w = (algebraMap A (AdicCompletion I A) p, algebraMap A (AdicCompletion I A) q)}

noncomputable def R : Submodule (AdicCompletion I A) (AdicCompletion I A × AdicCompletion I A) :=
  Submodule.span (AdicCompletion I A) relSet

abbrev Q := (AdicCompletion I A × AdicCompletion I A) ⧸ R.restrictScalars A

noncomputable def mkQ' : (AdicCompletion I A × AdicCompletion I A) →ₗ[A] Q :=
  (R.restrictScalars A).mkQ

lemma mkQ'_pair_eq (r₁ s₁ r₂ s₂ : A) (c : AdicCompletion I A)
    (h : r₁ * x + s₁ * y = r₂ * x + s₂ * y) :
    mkQ' (c • (algebraMap A (AdicCompletion I A) r₁, algebraMap A (AdicCompletion I A) s₁)) =
      mkQ' (c • (algebraMap A (AdicCompletion I A) r₂, algebraMap A (AdicCompletion I A) s₂)) := by
  rw [← sub_eq_zero, ← map_sub, mkQ', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  change c • (algebraMap A (AdicCompletion I A) r₁, algebraMap A (AdicCompletion I A) s₁) -
    c • (algebraMap A (AdicCompletion I A) r₂, algebraMap A (AdicCompletion I A) s₂) ∈ R
  rw [← smul_sub]
  refine R.smul_mem c (Submodule.subset_span ⟨r₁ - r₂, s₁ - s₂, ?_, ?_⟩)
  · linear_combination h
  · ext <;> simp [map_sub]

private noncomputable def rOf (i : I) : A := (Ideal.mem_span_pair.mp i.2).choose
private noncomputable def sOf (i : I) : A := (Ideal.mem_span_pair.mp i.2).choose_spec.choose

private lemma hrsOf (i : I) : rOf i * x + sOf i * y = i.1 :=
  (Ideal.mem_span_pair.mp i.2).choose_spec.choose_spec

noncomputable def bilin : I →ₗ[A] (AdicCompletion I A →ₗ[A] Q) where
  toFun i :=
    { toFun := fun c => mkQ' (c • (algebraMap A _ (rOf i), algebraMap A _ (sOf i)))
      map_add' := fun c₁ c₂ => by rw [add_smul, map_add]
      map_smul' := fun a c => by
        simp only [RingHom.id_apply]
        rw [smul_assoc]
        exact map_smul mkQ' a _ }
  map_add' i₁ i₂ := by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hsum : rOf (i₁ + i₂) * x + sOf (i₁ + i₂) * y =
        (rOf i₁ + rOf i₂) * x + (sOf i₁ + sOf i₂) * y := by
      rw [hrsOf (i₁ + i₂)]
      change (i₁.1 + i₂.1) = _
      rw [← hrsOf i₁, ← hrsOf i₂]
      ring
    rw [mkQ'_pair_eq _ _ _ _ c hsum]
    have heq : c • (algebraMap A (AdicCompletion I A) (rOf i₁ + rOf i₂),
        algebraMap A (AdicCompletion I A) (sOf i₁ + sOf i₂)) =
        c • (algebraMap A (AdicCompletion I A) (rOf i₁), algebraMap A (AdicCompletion I A) (sOf i₁)) +
        c • (algebraMap A (AdicCompletion I A) (rOf i₂), algebraMap A (AdicCompletion I A) (sOf i₂)) := by
      ext <;> simp [map_add, mul_add]
    rw [heq, map_add]
  map_smul' a i := by
    apply LinearMap.ext
    intro c
    simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply]
    have hsmul : rOf (a • i) * x + sOf (a • i) * y = (a * rOf i) * x + (a * sOf i) * y := by
      rw [hrsOf (a • i)]
      change a * i.1 = _
      rw [← hrsOf i]
      ring
    rw [mkQ'_pair_eq _ _ _ _ c hsmul]
    have heq : c • (algebraMap A (AdicCompletion I A) (a * rOf i),
        algebraMap A (AdicCompletion I A) (a * sOf i)) =
        a • (c • (algebraMap A (AdicCompletion I A) (rOf i), algebraMap A (AdicCompletion I A) (sOf i))) := by
      ext <;> simp [map_mul, Algebra.smul_def, mul_left_comm]
    rw [heq, map_smul]

private lemma x₀_pow_mul_s₀ (k n : ℕ) :
    x₀ ^ k * (y₀ ^ (n + 2) * s₀ n) =
      MvPolynomial.monomial
        (Finsupp.single (Sum.inl true) k + Finsupp.single (Sum.inl false) (n + 2) +
          Finsupp.single (Sum.inr n) 1) (1 : ℤ) := by
  simp only [x₀, y₀, s₀, MvPolynomial.X]
  rw [MvPolynomial.monomial_pow, MvPolynomial.monomial_pow, one_pow, one_pow,
    MvPolynomial.monomial_mul, MvPolynomial.monomial_mul, one_mul, one_mul]
  refine congrArg (fun m => MvPolynomial.monomial m (1 : ℤ)) ?_
  ext v
  rcases v with b | m
  · cases b <;> simp
  · simp [eq_comm]

private lemma closure_inv (N : ℕ) :
    ∀ a ∈ A, ∀ μ ∈ (a : P).support, 1 ≤ μ (Sum.inr N) →
      N + 2 ≤ μ (Sum.inl true) ∨ N + 2 ≤ μ (Sum.inl false) := by
  intro a ha
  refine Subring.closure_induction ?_ ?_ ?_ ?_ ?_ ?_ ha
  · intro z hz μ hμ hN
    rcases hz with (hz | hz) | hz
    · rcases hz with rfl | rfl
      · have hmu : Finsupp.single (Sum.inl true) 1 = μ := by
          simpa [x₀, MvPolynomial.X] using hμ
        subst hmu
        simp at hN
      · have hmu : Finsupp.single (Sum.inl false) 1 = μ := by
          simpa [y₀, MvPolynomial.X] using hμ
        subst hmu
        simp at hN
    · rcases hz with ⟨n, rfl⟩
      have hu : u₀ n = MvPolynomial.monomial
          (Finsupp.single (Sum.inl false) (n + 2) + Finsupp.single (Sum.inr n) 1) (1 : ℤ) := by
        simpa [u₀, zero_add] using x₀_pow_mul_s₀ 0 n
      rw [hu] at hμ
      have hmu := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
      subst hmu
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hN ⊢
      have hn : n = N := by
        by_contra hne
        simp [hne] at hN
      subst hn
      right
      simp
    · rcases hz with ⟨n, rfl⟩
      have hv : v₀ n = MvPolynomial.monomial
          (Finsupp.single (Sum.inl true) (n + 2) + Finsupp.single (Sum.inr n) 1) (1 : ℤ) := by
        simp only [v₀, x₀, s₀, MvPolynomial.X]
        rw [MvPolynomial.monomial_pow, one_pow, MvPolynomial.monomial_mul, one_mul]
        refine congrArg (fun m => MvPolynomial.monomial m (1 : ℤ)) ?_
        ext v
        rcases v with b | m
        · cases b <;> simp
        · simp
      rw [hv] at hμ
      have hmu := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hμ)
      subst hmu
      simp only [Finsupp.add_apply, Finsupp.single_apply] at hN ⊢
      have hn : n = N := by
        by_contra hne
        simp [hne] at hN
      subst hn
      left
      simp
  · intro μ hμ
    simp at hμ
  · intro μ hμ
    simp only [MvPolynomial.support_one, Finset.mem_singleton] at hμ
    subst hμ
    intro hN
    simp at hN
  · intro a b _ _ iha ihb μ hμ hN
    rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
    · exact iha μ h1 hN
    · exact ihb μ h2 hN
  · intro a _ iha μ hμ hN
    rw [MvPolynomial.support_neg] at hμ
    exact iha μ hμ hN
  · intro a b _ _ iha ihb μ hμ hN
    obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul a b hμ)
    simp only [Finsupp.add_apply] at hN ⊢
    by_cases h1 : 1 ≤ μ₁ (Sum.inr N)
    · rcases iha μ₁ hμ₁ h1 with hl | hr
      · left; omega
      · right; omega
    · have h2 : 1 ≤ μ₂ (Sum.inr N) := by omega
      rcases ihb μ₂ hμ₂ h2 with hl | hr
      · left; omega
      · right; omega

private lemma pow_I_deg (k : ℕ) :
    ∀ r ∈ I ^ k, ∀ μ ∈ (r : P).support, k ≤ μ (Sum.inl true) + μ (Sum.inl false) := by
  induction k with
  | zero =>
    intro r _ μ _
    omega
  | succ k ih =>
    intro r hr μ hμ
    rw [pow_succ] at hr
    revert μ
    refine Submodule.mul_induction_on' ?_ ?_ hr
    · intro a ha b hb μ hμ
      obtain ⟨r₁, r₂, hr₁₂⟩ := Ideal.mem_span_pair.mp hb
      have hab : (a : P) * (b : P) = (a : P) * (r₁ : P) * x₀ + (a : P) * (r₂ : P) * y₀ := by
        have := congrArg Subtype.val hr₁₂
        simp only [Subring.coe_add, Subring.coe_mul] at this
        rw [← this]
        change (a : P) * ((r₁ : P) * x₀ + (r₂ : P) * y₀) = _
        ring
      rw [Subring.coe_mul, hab] at hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with hL | hR
      · obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ :=
          Finset.mem_add.mp (MvPolynomial.support_mul ((a : P) * (r₁ : P)) x₀ hL)
        obtain ⟨μa, hμa, μr, _, rfl⟩ :=
          Finset.mem_add.mp (MvPolynomial.support_mul (a : P) (r₁ : P) hμ₁)
        have hka := ih a ha μa hμa
        have hx₀ : μ₂ = Finsupp.single (Sum.inl true) 1 :=
          (by simpa [x₀, MvPolynomial.X] using hμ₂ : Finsupp.single (Sum.inl true) 1 = μ₂).symm
        subst hx₀
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs at * <;> omega
      · obtain ⟨μ₁, hμ₁, μ₂, hμ₂, rfl⟩ :=
          Finset.mem_add.mp (MvPolynomial.support_mul ((a : P) * (r₂ : P)) y₀ hR)
        obtain ⟨μa, hμa, μr, _, rfl⟩ :=
          Finset.mem_add.mp (MvPolynomial.support_mul (a : P) (r₂ : P) hμ₁)
        have hka := ih a ha μa hμa
        have hy₀ : μ₂ = Finsupp.single (Sum.inl false) 1 :=
          (by simpa [y₀, MvPolynomial.X] using hμ₂ : Finsupp.single (Sum.inl false) 1 = μ₂).symm
        subst hy₀
        simp only [Finsupp.add_apply, Finsupp.single_apply]
        split_ifs at * <;> omega
    · intro x y _ _ ihx ihy μ hμ
      rcases Finset.mem_union.mp (MvPolynomial.support_add hμ) with h1 | h2
      · exact ihx μ h1
      · exact ihy μ h2

private lemma p_div_y (p q : A) (hpq : p * x + q * y = 0) :
    ∀ μ ∈ (p : P).support, 1 ≤ μ (Sum.inl false) := by
  intro μ hμ
  by_contra h0
  have hμf : μ (Sum.inl false) = 0 := by omega
  have heq : (p : P) * x₀ + (q : P) * y₀ = 0 := by
    have := congrArg Subtype.val hpq
    simpa [x, y] using this
  let μ' := μ + Finsupp.single (Sum.inl true) 1
  have hc0 : MvPolynomial.coeff μ' ((p : P) * x₀ + (q : P) * y₀) = 0 := by
    rw [heq, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_add] at hc0
  have hcp : MvPolynomial.coeff μ' ((p : P) * x₀) = MvPolynomial.coeff μ (p : P) := by
    simp [μ', x₀, MvPolynomial.coeff_mul_X]
  have hcq : MvPolynomial.coeff μ' ((q : P) * y₀) = 0 := by
    by_contra hne
    have hmem : μ' ∈ ((q : P) * y₀).support := MvPolynomial.mem_support_iff.mpr hne
    obtain ⟨μ₁, _, μ₂, hμ₂, hadd⟩ := Finset.mem_add.mp (MvPolynomial.support_mul (q : P) y₀ hmem)
    have hy₀ : μ₂ = Finsupp.single (Sum.inl false) 1 :=
      (by simpa [y₀, MvPolynomial.X] using hμ₂ : Finsupp.single (Sum.inl false) 1 = μ₂).symm
    subst hy₀
    have hval := congrArg (fun f : Var →₀ ℕ => f (Sum.inl false)) hadd
    simp [μ', hμf] at hval
  rw [hcp, hcq, add_zero] at hc0
  exact (MvPolynomial.mem_support_iff.mp hμ) hc0

private noncomputable def mStar (N : ℕ) : Var →₀ ℕ :=
  Finsupp.single (Sum.inl true) (N + 1) +
    Finsupp.single (Sum.inl false) (N + 2) +
    Finsupp.single (Sum.inr N) 1

private lemma coeff_aPartial_mStar (N : ℕ) :
    MvPolynomial.coeff (mStar N) (aPartial (2 * N + 4) : P) = 1 := by
  simp only [aPartial, AddSubmonoidClass.coe_finsetSum, Subring.coe_mul,
    SubmonoidClass.coe_pow]
  rw [MvPolynomial.coeff_sum]
  have hN : N ∈ Finset.range (2 * N + 4) := Finset.mem_range.mpr (by omega)
  rw [Finset.sum_eq_single N]
  · have hterm : (x₀ : P) ^ (N + 1) * u₀ N = MvPolynomial.monomial (mStar N) (1 : ℤ) := by
      simpa [u₀, mStar] using x₀_pow_mul_s₀ (N + 1) N
    change MvPolynomial.coeff (mStar N) (x₀ ^ (N + 1) * u₀ N) = 1
    rw [hterm, MvPolynomial.coeff_monomial, if_pos rfl]
  · intro n _ hne
    have hterm : (x₀ : P) ^ (n + 1) * u₀ n =
        MvPolynomial.monomial
          (Finsupp.single (Sum.inl true) (n + 1) + Finsupp.single (Sum.inl false) (n + 2) +
            Finsupp.single (Sum.inr n) 1) (1 : ℤ) := by
      simpa [u₀] using x₀_pow_mul_s₀ (n + 1) n
    change MvPolynomial.coeff (mStar N) (x₀ ^ (n + 1) * u₀ n) = 0
    rw [hterm, MvPolynomial.coeff_monomial, if_neg]
    intro hmeq
    have hval := congrArg (fun f : Var →₀ ℕ => f (Sum.inr n)) hmeq
    simp [mStar, Ne.symm hne] at hval
  · intro habs
    exact absurd hN habs

end OMA.P176276

open OMA.P176276 OMA.S_mo_176276 TensorProduct in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176276.main) := by
  classical
  intro hmain
  let S : Finset A := {x, y}
  have hS : ∀ s ∈ S, s ∈ nonZeroDivisors A := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl
    · exact mem_nonZeroDivisors_of_ne_zero x_ne_zero
    · exact mem_nonZeroDivisors_of_ne_zero y_ne_zero
  have hspan : Ideal.span (S : Set A) = I := by
    simp [S, I]
  have hinj := hmain A I ⟨S, hS, hspan⟩
  let canMap : I ⊗[A] AdicCompletion I A →ₗ[A] AdicCompletion I A :=
    LinearMap.mul' A (AdicCompletion I A) ∘ₗ
      LinearMap.rTensor (AdicCompletion I A)
        (Algebra.linearMap A (AdicCompletion I A) ∘ₗ I.subtype)
  let ix : I := ⟨x, x_mem_I⟩
  let iy : I := ⟨y, y_mem_I⟩
  let z : I ⊗[A] AdicCompletion I A := ix ⊗ₜ[A] aHat - iy ⊗ₜ[A] bHat
  have hcan : canMap z = 0 := by
    simp only [z, canMap, map_sub, LinearMap.comp_apply, LinearMap.rTensor_tmul,
      Algebra.linearMap_apply, Submodule.coe_subtype, LinearMap.mul'_apply]
    change algebraMap A (AdicCompletion I A) x * aHat -
      algebraMap A (AdicCompletion I A) y * bHat = 0
    rw [x_mul_aHat_eq, sub_self]
  have hz0 : z = 0 := hinj (by change canMap z = canMap 0; rw [hcan, map_zero])
  have hlift0 : TensorProduct.lift bilin z = 0 := by rw [hz0, map_zero]
  have hzx : bilin ix aHat = mkQ' (aHat, 0) := by
    calc bilin ix aHat
        = mkQ' (aHat • (algebraMap A _ (rOf ix), algebraMap A _ (sOf ix))) := rfl
      _ = mkQ' (aHat • (algebraMap A _ 1, algebraMap A _ 0)) := by
          refine mkQ'_pair_eq _ _ 1 0 aHat ?_
          rw [hrsOf ix]
          simp [ix]
      _ = mkQ' (aHat, 0) := by simp [Prod.smul_mk]
  have hzy : bilin iy bHat = mkQ' (0, bHat) := by
    calc bilin iy bHat
        = mkQ' (bHat • (algebraMap A _ (rOf iy), algebraMap A _ (sOf iy))) := rfl
      _ = mkQ' (bHat • (algebraMap A _ 0, algebraMap A _ 1)) := by
          refine mkQ'_pair_eq _ _ 0 1 bHat ?_
          rw [hrsOf iy]
          simp [iy]
      _ = mkQ' (0, bHat) := by simp [Prod.smul_mk]
  have hliftz : TensorProduct.lift bilin z = mkQ' (aHat, -bHat) := by
    simp only [z, map_sub, TensorProduct.lift.tmul, hzx, hzy]
    rw [← map_sub]
    congr 1
    ext <;> simp
  rw [hliftz] at hlift0
  have hmemR : (aHat, -bHat) ∈ R := by
    rw [mkQ', Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hlift0
    exact hlift0
  obtain ⟨c, hcsupp, hcval⟩ := Submodule.mem_span_set.mp hmemR
  have hrel : ∀ w ∈ c.support, ∃ p q : A, p * x + q * y = 0 ∧
      w = (algebraMap A (AdicCompletion I A) p, algebraMap A (AdicCompletion I A) q) :=
    fun w hw => hcsupp hw
  choose p q hpq hw_eq using hrel
  have haHat_eq : aHat = ∑ w ∈ c.support.attach,
      c w.1 * algebraMap A (AdicCompletion I A) (p w.1 w.2) := by
    have h1 := congrArg Prod.fst hcval
    simp only [Finsupp.sum, Prod.fst_sum, ← Finset.sum_attach c.support] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hwe := congrArg Prod.fst (hw_eq w.1 w.2)
    change (c w.1 • w.1).1 = _
    rw [Prod.smul_fst, hwe, smul_eq_mul]
  let N : ℕ := 1 + c.support.attach.sup fun w =>
    ((p w.1 w.2 : P).vars).sup fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k
  have hN_not_mem : ∀ w (hw : w ∈ c.support), Sum.inr N ∉ (p w hw : P).vars := by
    intro w hw hmem
    have hle1 : N ≤ ((p w hw : P).vars).sup
        (fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k) :=
      Finset.le_sup (f := fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k) hmem
    have hle2 : ((p w hw : P).vars).sup
        (fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k) ≤
        c.support.attach.sup (fun w => ((p w.1 w.2 : P).vars).sup
          (fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k)) :=
      Finset.le_sup (f := fun w : {x // x ∈ c.support} => ((p w.1 w.2 : P).vars).sup
        (fun var => match var with | Sum.inl _ => 0 | Sum.inr k => k))
        (Finset.mem_attach _ ⟨w, hw⟩)
    omega
  let K := 2 * N + 4
  have hd_ex : ∀ w : {x // x ∈ c.support},
      ∃ d : A, Ideal.Quotient.mk (I ^ K) d = AdicCompletion.evalₐ I K (c w.1) :=
    fun w => Ideal.Quotient.mk_surjective (AdicCompletion.evalₐ I K (c w.1))
  choose d hd_eq using hd_ex
  have heval := congrArg (AdicCompletion.evalₐ I K) haHat_eq
  rw [show aHat = AdicCompletion.mk I A aSeq from rfl, AdicCompletion.evalₐ_mk, map_sum] at heval
  have heval_rhs : (∑ w ∈ c.support.attach,
      AdicCompletion.evalₐ I K (c w.1 * algebraMap A (AdicCompletion I A) (p w.1 w.2))) =
      Ideal.Quotient.mk (I ^ K) (∑ w ∈ c.support.attach, d w * p w.1 w.2) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [map_mul, AdicCompletion.algebraMap_apply, AdicCompletion.evalₐ_of, ← hd_eq w, ← map_mul]
    rfl
  rw [heval_rhs] at heval
  change Ideal.Quotient.mk (I ^ K) (aPartial K) =
    Ideal.Quotient.mk (I ^ K) (∑ w ∈ c.support.attach, d w * p w.1 w.2) at heval
  have hdiff_mem : aPartial K - (∑ w ∈ c.support.attach, d w * p w.1 w.2) ∈ I ^ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, ← heval, sub_self]
  have hcoeff_diff : MvPolynomial.coeff (mStar N)
      ((aPartial K - ∑ w ∈ c.support.attach, d w * p w.1 w.2 : A) : P) = 0 := by
    by_contra hne
    have hmem : mStar N ∈ ((aPartial K - ∑ w ∈ c.support.attach, d w * p w.1 w.2 : A) : P).support :=
      MvPolynomial.mem_support_iff.mpr hne
    have hdeg := pow_I_deg K _ hdiff_mem (mStar N) hmem
    simp [mStar, K] at hdeg
    omega
  have hcoeff_dp : ∀ w : {x // x ∈ c.support},
      MvPolynomial.coeff (mStar N) ((d w : P) * (p w.1 w.2 : P)) = 0 := by
    intro w
    rw [MvPolynomial.coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    by_cases h1 : x.1 ∈ (d w : P).support
    · by_cases h2 : x.2 ∈ (p w.1 w.2 : P).support
      · exfalso
        rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
        have hN2 : x.2 (Sum.inr N) = 0 := by
          by_contra hne
          apply hN_not_mem w.1 w.2
          exact (MvPolynomial.mem_vars_iff_mem_support (Sum.inr N)).mpr
            ⟨x.2, h2, Finsupp.mem_support_iff.mpr hne⟩
        have hN1 : 1 ≤ x.1 (Sum.inr N) := by
          have := congrArg (fun f : Var →₀ ℕ => f (Sum.inr N)) hx
          simp [mStar, hN2] at this
          omega
        have hinv := closure_inv N (d w) (d w).2 x.1 h1 hN1
        have hp2 := p_div_y (p w.1 w.2) (q w.1 w.2) (hpq w.1 w.2) x.2 h2
        rcases hinv with hl | hr
        · have := congrArg (fun f : Var →₀ ℕ => f (Sum.inl true)) hx
          simp [mStar] at this
          omega
        · have := congrArg (fun f : Var →₀ ℕ => f (Sum.inl false)) hx
          simp [mStar] at this
          omega
      · simp [MvPolynomial.notMem_support_iff.mp h2]
    · simp [MvPolynomial.notMem_support_iff.mp h1]
  have hcoeff_sum : MvPolynomial.coeff (mStar N)
      ((∑ w ∈ c.support.attach, d w * p w.1 w.2 : A) : P) = 0 := by
    simp only [AddSubmonoidClass.coe_finsetSum, Subring.coe_mul]
    rw [MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun w _ => hcoeff_dp w
  have h1 : (1 : ℤ) = 0 := by
    rw [← coeff_aPartial_mStar N]
    rw [AddSubgroupClass.coe_sub, MvPolynomial.coeff_sub] at hcoeff_diff
    rw [hcoeff_sum, sub_zero] at hcoeff_diff
    exact hcoeff_diff
  norm_num at h1
