import OMAStatements.S_mo_194400

namespace MO194400

open OMA.S_mo_194400

section PermAndOrbit

private def permNat (p : ℕ) (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) : Fin p → ℕ :=
  fun i => a (π⁻¹ i)

private lemma permNat_mul (p : ℕ) (π₁ π₂ : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    permNat p (π₁ * π₂) a = permNat p π₁ (permNat p π₂ a) := by
  ext i
  simp [permNat, mul_inv_rev]

private lemma permNat_inv (p : ℕ) (π : Equiv.Perm (Fin p)) (a b : Fin p → ℕ) :
    permNat p π a = b ↔ a = permNat p π⁻¹ b := by
  constructor
  · intro h; subst h; ext i; simp [permNat]
  · intro h; subst h; ext i; simp [permNat]

private def toZ {p : ℕ} (a : Fin p → ℕ) : Fin p → ℤ := fun i => (a i : ℤ)

private lemma toZ_inj {p : ℕ} : Function.Injective (@toZ p) := by
  intro a b h
  ext i
  exact Nat.cast_injective (congrFun h i)

private lemma toZ_add {p : ℕ} (a b : Fin p → ℕ) : toZ (a + b) = toZ a + toZ b := by
  ext i
  simp [toZ]

private lemma toZ_perm {p : ℕ} (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    toZ (permNat p π a) = permAddEquiv p π (toZ a) := rfl

private noncomputable def orbFinset (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    Finset (Fin p → ℕ) :=
  open Classical in
  (Finset.univ.filter (fun π : Equiv.Perm (Fin p) => π ∈ G)).image (fun π => permNat p π a)

private lemma mem_orbFinset_self (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    a ∈ orbFinset p G a := by
  classical
  refine Finset.mem_image.mpr ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, G.one_mem⟩, rfl⟩

private lemma permNat_mem_orbFinset {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} {π : Equiv.Perm (Fin p)} (hπ : π ∈ G) (hb : b ∈ orbFinset p G a) :
    permNat p π b ∈ orbFinset p G a := by
  classical
  rcases Finset.mem_image.mp hb with ⟨σ, hσ, rfl⟩
  rw [Finset.mem_filter] at hσ
  refine Finset.mem_image.mpr ⟨π * σ, Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, G.mul_mem hπ hσ.2⟩, permNat_mul p π σ a⟩

private lemma orbFinset_eq_of_mem {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} (hb : b ∈ orbFinset p G a) :
    orbFinset p G b = orbFinset p G a := by
  classical
  ext c
  constructor
  · intro hc
    rcases Finset.mem_image.mp hc with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    exact permNat_mem_orbFinset hπ.2 hb
  · intro hc
    rcases Finset.mem_image.mp hb with ⟨σ, hσ, rfl⟩
    rcases Finset.mem_image.mp hc with ⟨τ, hτ, rfl⟩
    rw [Finset.mem_filter] at hσ hτ
    refine Finset.mem_image.mpr ⟨τ * σ⁻¹, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, G.mul_mem hτ.2 (G.inv_mem hσ.2)⟩, ?_⟩
    rw [permNat_mul]
    congr 1
    ext i
    simp [permNat]

private lemma orbSum_eq_sum {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    orbSum p G a = ∑ b ∈ orbFinset p G a, AddMonoidAlgebra.single (toZ b) (1 : ℤ) := by
  classical
  rfl

private lemma orbSum_eq_of_mem {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {a b : Fin p → ℕ} (hb : b ∈ orbFinset p G a) :
    orbSum p G b = orbSum p G a := by
  rw [orbSum_eq_sum, orbSum_eq_sum, orbFinset_eq_of_mem hb]

private lemma coeff_orbSum {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a b : Fin p → ℕ) :
    (orbSum p G a).coeff (toZ b) = if b ∈ orbFinset p G a then 1 else 0 := by
  classical
  rw [orbSum_eq_sum, AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  simp_rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, toZ_inj.eq_iff]
  rw [Finset.sum_ite_eq']

private lemma orbSum_mem_invSubalgebra (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p)))
    (a : Fin p → ℕ) : orbSum p G a ∈ invSubalgebra p G := by
  intro π hπ
  rw [orbSum_eq_sum, map_sum]
  simp_rw [laurentRename, AddMonoidAlgebra.domCongr_single, ← toZ_perm]
  refine Finset.sum_bij (fun b _ => permNat p π b) ?_ ?_ ?_ ?_
  · intro b hb; exact permNat_mem_orbFinset hπ hb
  · intro b₁ _ b₂ _ h
    ext i
    have := congrFun h (π i)
    simpa [permNat] using this
  · intro c hc
    refine ⟨permNat p π⁻¹ c, permNat_mem_orbFinset (G.inv_mem hπ) hc, ?_⟩
    ext i
    simp [permNat]
  · intro b _; rfl

end PermAndOrbit

section EsymmAndNonneg

private def indNat {p : ℕ} (t : Finset (Fin p)) : Fin p → ℕ :=
  fun i => if i ∈ t then 1 else 0

private lemma indNat_inj {p : ℕ} : Function.Injective (@indNat p) := by
  intro s t h
  ext i
  have := congrFun h i
  dsimp [indNat] at this
  split_ifs at this with h1 h2 <;> simp_all

private lemma esymmLaurent_eq_sum (p k : ℕ) :
    esymmLaurent p k =
      ∑ t ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        AddMonoidAlgebra.single (toZ (indNat t)) (1 : ℤ) := by
  dsimp [esymmLaurent, polyToLaurent]
  rw [MvPolynomial.esymm, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [map_prod]
  simp_rw [MvPolynomial.aeval_X]
  have hprod : ∀ (s : Finset (Fin p)),
      (∏ i ∈ s, AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℤ)) =
        AddMonoidAlgebra.single (∑ i ∈ s, Pi.single i (1 : ℤ)) (1 : ℤ) := by
    intro s
    induction s using Finset.cons_induction with
    | empty =>
      simp
      rfl
    | cons a s' ha ih =>
      rw [Finset.prod_cons, Finset.sum_cons, ih, AddMonoidAlgebra.single_mul_single, one_mul]
  rw [hprod]
  congr 1
  ext i
  simp [toZ, indNat, Pi.single_apply]

private lemma esymmLaurent_mem_invSubalgebra (p k : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    esymmLaurent p k ∈ invSubalgebra p G := by
  intro π _
  dsimp [esymmLaurent]
  have hcomp : ((laurentRename p π).toAlgHom.comp (polyToLaurent p)) = (polyToLaurent p).comp
      (MvPolynomial.rename π : MvPolynomial (Fin p) ℤ →ₐ[ℤ] MvPolynomial (Fin p) ℤ) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, AlgHom.comp_apply]
    dsimp [polyToLaurent]
    rw [MvPolynomial.aeval_X, MvPolynomial.rename_X, MvPolynomial.aeval_X]
    dsimp [laurentRename]
    rw [AddMonoidAlgebra.domCongr_single]
    congr 1
    ext j
    simp [permAddEquiv, Pi.single_apply, Equiv.symm_apply_eq]
  have h1 := AlgHom.congr_fun hcomp (MvPolynomial.esymm (Fin p) ℤ k)
  change laurentRename p π (polyToLaurent p (MvPolynomial.esymm (Fin p) ℤ k)) =
      polyToLaurent p (MvPolynomial.rename π (MvPolynomial.esymm (Fin p) ℤ k)) at h1
  rw [h1, MvPolynomial.rename_esymm]

private lemma esymmLaurent_top (p : ℕ) :
    esymmLaurent p p = AddMonoidAlgebra.single (fun _ : Fin p => (1 : ℤ)) (1 : ℤ) := by
  have hpc : (Finset.univ : Finset (Fin p)).powersetCard p = {Finset.univ} := by
    have hself := Finset.powersetCard_self (Finset.univ : Finset (Fin p))
    simpa [Finset.card_univ, Fintype.card_fin] using hself
  rw [esymmLaurent_eq_sum, hpc, Finset.sum_singleton]
  congr 1
  ext i
  simp [toZ, indNat]

private lemma sigmaInv_mul_esymmLaurent (p : ℕ) :
    sigmaInv p * esymmLaurent p p = 1 := by
  rw [esymmLaurent_top]
  dsimp [sigmaInv]
  rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have h0 : (fun _ : Fin p => (-1 : ℤ)) + (fun _ : Fin p => (1 : ℤ)) = 0 := by
    ext i
    simp
  rw [h0]
  rfl

private lemma sigmaInv_mem_invSubalgebra (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    sigmaInv p ∈ invSubalgebra p G := by
  intro π _
  dsimp [sigmaInv, laurentRename]
  rw [AddMonoidAlgebra.domCongr_single]
  rfl

private lemma genSet_subset_invSubalgebra (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    genSet p G ⊆ (invSubalgebra p G : Set (AddMonoidAlgebra ℤ (Fin p → ℤ))) := by
  rintro x ((rfl | ⟨k, _, rfl⟩) | ⟨a, _, rfl⟩)
  · exact sigmaInv_mem_invSubalgebra p G
  · exact esymmLaurent_mem_invSubalgebra p k G
  · exact orbSum_mem_invSubalgebra p G a

private def IsNonneg {p : ℕ} (F : AddMonoidAlgebra ℤ (Fin p → ℤ)) : Prop :=
  ∀ v ∈ F.coeff.support, ∀ i : Fin p, 0 ≤ v i

private lemma isNonneg_orbSum {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) (a : Fin p → ℕ) :
    IsNonneg (orbSum p G a) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, orbSum_eq_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply] at hv
  obtain ⟨b, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with hbv
  · rw [← hbv]
    exact Int.natCast_nonneg _
  · exact absurd rfl hne

private lemma isNonneg_esymmLaurent (p k : ℕ) : IsNonneg (esymmLaurent p k) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, esymmLaurent_eq_sum, AddMonoidAlgebra.coeff_sum,
    Finsupp.coe_finsetSum, Finset.sum_apply] at hv
  obtain ⟨t, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hne
  split_ifs at hne with htv
  · rw [← htv]
    exact Int.natCast_nonneg _
  · exact absurd rfl hne

private lemma isNonneg_sub {p : ℕ} {F₁ F₂ : AddMonoidAlgebra ℤ (Fin p → ℤ)}
    (h₁ : IsNonneg F₁) (h₂ : IsNonneg F₂) : IsNonneg (F₁ - F₂) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, sub_ne_zero] at hv
  by_cases h1 : F₁.coeff v = 0
  · exact h₂ v (Finsupp.mem_support_iff.mpr (by intro h0; apply hv; rw [h1, h0])) i
  · exact h₁ v (Finsupp.mem_support_iff.mpr h1) i

private lemma isNonneg_mul {p : ℕ} {F₁ F₂ : AddMonoidAlgebra ℤ (Fin p → ℤ)}
    (h₁ : IsNonneg F₁) (h₂ : IsNonneg F₂) : IsNonneg (F₁ * F₂) := by
  intro v hv i
  rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hv
  obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hv
  obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  dsimp only at hne2
  split_ifs at hne2 with hab
  · rw [← hab, Pi.add_apply]
    exact add_nonneg (h₁ a ha i) (h₂ b hb i)
  · exact absurd rfl hne2

private def toNatVec {p : ℕ} (v : Fin p → ℤ) : Fin p → ℕ := fun i => (v i).toNat

private lemma toZ_toNatVec {p : ℕ} {v : Fin p → ℤ} (hv : ∀ i, 0 ≤ v i) :
    toZ (toNatVec v) = v := by
  ext i
  simp [toZ, toNatVec, Int.toNat_of_nonneg (hv i)]

private lemma inv_coeff_perm {p : ℕ} {G : Subgroup (Equiv.Perm (Fin p))}
    {F : AddMonoidAlgebra ℤ (Fin p → ℤ)} (hF : F ∈ invSubalgebra p G)
    {π : Equiv.Perm (Fin p)} (hπ : π ∈ G) (a : Fin p → ℕ) :
    F.coeff (toZ (permNat p π a)) = F.coeff (toZ a) := by
  have h1 := hF π hπ
  change laurentRename p π F = F at h1
  have h2 := congrArg (fun x : AddMonoidAlgebra ℤ (Fin p → ℤ) =>
    x.coeff (toZ (permNat p π a))) h1
  dsimp [laurentRename] at h2
  rw [AddMonoidAlgebra.coeff_domCongr] at h2
  have heq : (permAddEquiv p π).symm (toZ (permNat p π a)) = toZ a := by
    ext i
    simp [permAddEquiv, toZ, permNat]
  rw [heq] at h2
  exact h2.symm

private lemma nonneg_inv_mem_adjoin_of_bound {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    (P : (Fin p → ℕ) → Prop)
    (hOrb : ∀ a : Fin p → ℕ, P a → orbSum p G a ∈ Algebra.adjoin ℤ (genSet p G)) :
    ∀ (N : ℕ) (F : AddMonoidAlgebra ℤ (Fin p → ℤ)),
      F.coeff.support.card ≤ N →
      F ∈ invSubalgebra p G →
      IsNonneg F →
      (∀ v ∈ F.coeff.support, P (toNatVec v)) →
      F ∈ Algebra.adjoin ℤ (genSet p G) := by
  intro N
  induction N with
  | zero =>
    intro F hcard _ _ _
    have hempty : F.coeff.support = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    have hF0 : F = 0 := AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hempty)
    rw [hF0]
    exact Subalgebra.zero_mem _
  | succ N ih =>
    intro F hcard hF_inv hF_nn hF_P
    by_cases h0 : F = 0
    · rw [h0]; exact Subalgebra.zero_mem _
    have hsupp : F.coeff.support.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      exact h0 (AddMonoidAlgebra.coeff_injective (Finsupp.support_eq_empty.mp hempty))
    obtain ⟨v₀, hv₀⟩ := hsupp
    let a₀ := toNatVec v₀
    let c := F.coeff v₀
    have hc_ne : c ≠ 0 := Finsupp.mem_support_iff.mp hv₀
    have hv₀_eq : toZ a₀ = v₀ := toZ_toNatVec (hF_nn v₀ hv₀)
    let F' : AddMonoidAlgebra ℤ (Fin p → ℤ) := F - c • orbSum p G a₀
    have hF'_inv : F' ∈ invSubalgebra p G :=
      (invSubalgebra p G).sub_mem hF_inv ((invSubalgebra p G).smul_mem (orbSum_mem_invSubalgebra p G a₀) c)
    have hF'_nn : IsNonneg F' :=
      isNonneg_sub hF_nn (by
        intro v hv i
        rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_smul_apply, smul_eq_mul] at hv
        exact isNonneg_orbSum G a₀ v (Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hv)) i)
    have hF'_supp : F'.coeff.support ⊆ F.coeff.support.erase v₀ := by
      intro w hw
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_smul,
        Finsupp.sub_apply, Finsupp.smul_apply, smul_eq_mul] at hw
      have hw_nn : ∀ i, 0 ≤ w i := hF'_nn w (Finsupp.mem_support_iff.mpr hw)
      let b := toNatVec w
      have hwb : toZ b = w := toZ_toNatVec hw_nn
      rw [← hwb, coeff_orbSum] at hw
      by_cases horb : b ∈ orbFinset p G a₀
      · rw [if_pos horb, mul_one] at hw
        exfalso
        apply hw
        classical
        rcases Finset.mem_image.mp horb with ⟨π, hπ, hπ_eq⟩
        rw [Finset.mem_filter] at hπ
        rw [← hπ_eq, inv_coeff_perm hF_inv hπ.2 a₀, hv₀_eq]
        exact sub_self _
      · rw [if_neg horb, mul_zero, sub_zero, hwb] at hw
        refine Finset.mem_erase.mpr ⟨?_, Finsupp.mem_support_iff.mpr hw⟩
        intro heq
        apply horb
        have hba : b = a₀ := toZ_inj (hwb.trans (heq.trans hv₀_eq.symm))
        rw [hba]
        exact mem_orbFinset_self p G a₀
    have hF'_card : F'.coeff.support.card ≤ N := by
      have h1 := Finset.card_le_card hF'_supp
      rw [Finset.card_erase_of_mem hv₀] at h1
      omega
    have hF'_P : ∀ v ∈ F'.coeff.support, P (toNatVec v) := fun v hv =>
      hF_P v (Finset.erase_subset v₀ _ (hF'_supp hv))
    have hF'_mem := ih F' hF'_card hF'_inv hF'_nn hF'_P
    have hOrb_mem : orbSum p G a₀ ∈ Algebra.adjoin ℤ (genSet p G) :=
      hOrb a₀ (hF_P v₀ hv₀)
    have hEq : F = F' + c • orbSum p G a₀ := by
      dsimp [F']
      abel
    rw [hEq]
    exact (Algebra.adjoin ℤ (genSet p G)).add_mem hF'_mem
      ((Algebra.adjoin ℤ (genSet p G)).smul_mem hOrb_mem c)

end EsymmAndNonneg

section GobelInduction

private def degNat {p : ℕ} (a : Fin p → ℕ) : ℕ := ∑ i : Fin p, a i

private def sqNorm {p : ℕ} (a : Fin p → ℕ) : ℕ := ∑ i : Fin p, (a i) ^ 2

private lemma sqNorm_perm {p : ℕ} (π : Equiv.Perm (Fin p)) (a : Fin p → ℕ) :
    sqNorm (permNat p π a) = sqNorm a := by
  dsimp [sqNorm, permNat]
  exact Fintype.sum_equiv π⁻¹ _ _ fun _ => rfl

private lemma sqNorm_add_ind_le {p : ℕ} (u : Fin p → ℕ) {S T : Finset (Fin p)} {t : ℕ}
    (hS : ∀ i ∈ S, t + 1 ≤ u i) (hnotS : ∀ i ∉ S, u i ≤ t) (hcard : S.card = T.card) :
    sqNorm (u + indNat T) + 2 * (T \ S).card ≤ sqNorm (u + indNat S) := by
  have hsdiff_card : (S \ T).card = (T \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S T
    have h2 := Finset.card_sdiff_add_card_inter T S
    rw [Finset.inter_comm] at h2
    omega
  have hdiff : ∀ i : Fin p,
      ((u + indNat T) i) ^ 2 + (if i ∈ T \ S then 2 * t + 3 else 0) +
        (if i ∈ S \ T then 2 * (u i) + 1 else 0) =
      ((u + indNat S) i) ^ 2 + (if i ∈ T \ S then 2 * (u i) + 1 + 2 * t + 3 else 0) := by
    intro i
    dsimp [indNat]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;>
      simp [hiS, hiT, Finset.mem_sdiff] <;> ring
  have hpoint : ∀ i : Fin p,
      ((u + indNat T) i) ^ 2 + (if i ∈ T \ S then 2 else 0) +
        (if i ∈ S \ T then 2 * t + 3 else 0) ≤
      ((u + indNat S) i) ^ 2 + (if i ∈ T \ S then 2 * t + 3 else 0) := by
    intro i
    dsimp [indNat]
    by_cases hiS : i ∈ S <;> by_cases hiT : i ∈ T <;> simp [hiS, hiT, Finset.mem_sdiff]
    · have := hS i hiS; nlinarith
    · have := hnotS i hiS; nlinarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hpoint i
  simp only [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
    smul_eq_mul, Pi.add_apply] at hsum
  dsimp [sqNorm]
  rw [hsdiff_card] at hsum
  linarith

private lemma pigeonhole_gap {p : ℕ} {a : Fin p → ℕ}
    (hdeg : p * (p - 1) / 2 < degNat a) (hz : ∃ i₀ : Fin p, a i₀ = 0) :
    ∃ t : ℕ, (∀ i : Fin p, a i ≠ t + 1) ∧ (∃ j : Fin p, t + 2 ≤ a j) := by
  by_contra hno
  push Not at hno
  have hp_pos : 0 < p := by
    rcases hz with ⟨i₀, _⟩
    exact Fin.pos i₀
  have hne : (Finset.univ : Finset (Fin p)).Nonempty :=
    ⟨⟨0, hp_pos⟩, Finset.mem_univ _⟩
  let M : ℕ := (Finset.univ : Finset (Fin p)).sup' hne a
  have hle_M : ∀ i : Fin p, a i ≤ M := fun i => Finset.le_sup' a (Finset.mem_univ i)
  have hreach : ∀ k : ℕ, k ≤ M → ∃ i : Fin p, a i = k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases hk0 : k = 0
      · subst hk0; exact hz
      · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
        by_cases hkM : k' + 1 = M
        · obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne a
          exact ⟨j, by omega⟩
        · have hge : k' + 2 ≤ M := by omega
          obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' hne a
          by_contra hnot
          push Not at hnot
          have hlt := hno k' hnot j
          omega
  have hinj_card : M + 1 ≤ p := by
    choose f hf using fun r : Fin (M + 1) => hreach r.1 (Nat.lt_succ_iff.mp r.2)
    have hf_inj : Function.Injective f := by
      intro r₁ r₂ heq
      ext
      have := congrArg a heq
      rw [hf r₁, hf r₂] at this
      exact this
    have hcard := Fintype.card_le_of_injective f hf_inj
    simpa using hcard
  let sRep : Finset (Fin p) :=
    Finset.univ.image (fun r : Fin (M + 1) => Classical.choose (hreach r.1 (Nat.lt_succ_iff.mp r.2)))
  have hsRep_card : sRep.card = M + 1 := by
    rw [Finset.card_image_of_injective]
    · simp
    · intro r₁ r₂ heq
      ext
      have h1 := Classical.choose_spec (hreach r₁.1 (Nat.lt_succ_iff.mp r₁.2))
      have h2 := Classical.choose_spec (hreach r₂.1 (Nat.lt_succ_iff.mp r₂.2))
      have := congrArg a heq
      rw [h1, h2] at this
      exact this
  have hsRep_sum : ∑ i ∈ sRep, a i = M * (M + 1) / 2 := by
    rw [Finset.sum_image]
    · have hfn : ∀ r ∈ (Finset.univ : Finset (Fin (M + 1))),
          a (Classical.choose (hreach r.1 (Nat.lt_succ_iff.mp r.2))) = r.1 := fun r _ =>
        Classical.choose_spec (hreach r.1 (Nat.lt_succ_iff.mp r.2))
      rw [Finset.sum_congr rfl hfn, Fin.sum_univ_eq_sum_range (fun x : ℕ => x) (M + 1),
        Finset.sum_range_id]
      simp [Nat.mul_comm]
    · intro r₁ _ r₂ _ heq
      ext
      have h1 := Classical.choose_spec (hreach r₁.1 (Nat.lt_succ_iff.mp r₁.2))
      have h2 := Classical.choose_spec (hreach r₂.1 (Nat.lt_succ_iff.mp r₂.2))
      have := congrArg a heq
      rw [h1, h2] at this
      exact this
  have hcomp_sum : ∑ i ∈ (Finset.univ \ sRep), a i ≤ (p - (M + 1)) * M := by
    calc ∑ i ∈ (Finset.univ \ sRep), a i
        ≤ ∑ _ ∈ (Finset.univ \ sRep), M := Finset.sum_le_sum fun i _ => hle_M i
      _ = (Finset.univ \ sRep).card * M := by simp
      _ = (p - (M + 1)) * M := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
            Fintype.card_fin, hsRep_card]
  have hdeg_le : degNat a ≤ M * (M + 1) / 2 + (p - (M + 1)) * M := by
    dsimp [degNat]
    rw [← Finset.sum_sdiff (Finset.subset_univ sRep), hsRep_sum]
    omega
  have harith : 2 * (M * (M + 1) / 2 + (p - (M + 1)) * M) ≤ p * (p - 1) := by
    have hdiv : 2 * (M * (M + 1) / 2) = M * (M + 1) := by
      have : Even (M * (M + 1)) := Nat.even_mul_succ_self M
      rcases this with ⟨q, hq⟩
      omega
    have hle1 : M ≤ p - 1 := by omega
    zify [hle1, show M + 1 ≤ p from hinj_card, hp_pos]
    nlinarith [show (M : ℤ) ≤ (p : ℤ) - 1 by omega]
  omega

private lemma orbSum_all_pos_eq {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    {a : Fin p → ℕ} (ha : ∀ i : Fin p, 1 ≤ a i) :
    orbSum p G a = esymmLaurent p p * orbSum p G (fun i => a i - 1) := by
  let a' : Fin p → ℕ := fun i => a i - 1
  rw [esymmLaurent_top, orbSum_eq_sum, orbSum_eq_sum, Finset.mul_sum]
  have hbij : ∀ b ∈ orbFinset p G a',
      AddMonoidAlgebra.single (fun _ : Fin p => (1 : ℤ)) (1 : ℤ) *
        AddMonoidAlgebra.single (toZ b) (1 : ℤ) =
      AddMonoidAlgebra.single (toZ (fun i => b i + 1)) (1 : ℤ) := by
    intro b _
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
    congr 1
    ext i
    simp [toZ, add_comm]
  rw [Finset.sum_congr rfl hbij]
  symm
  refine Finset.sum_bij (fun b _ => fun i => b i + 1) ?_ ?_ ?_ ?_
  · intro b hb
    classical
    rcases Finset.mem_image.mp hb with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
    ext i
    simp only [permNat, a']
    exact (Nat.sub_add_cancel (ha (π⁻¹ i))).symm
  · intro b₁ _ b₂ _ h
    ext i
    exact Nat.succ.inj (congrFun h i)
  · intro c hc
    classical
    rcases Finset.mem_image.mp hc with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    refine ⟨fun i => permNat p π a i - 1, ?_, ?_⟩
    · refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
      ext i
      rfl
    · ext i
      exact Nat.sub_add_cancel (ha (π⁻¹ i))
  · intro _ _; rfl

private lemma esymm_mul_orbSum_diff_bound {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p)))
    {a : Fin p → ℕ} {t : ℕ} (hgap : ∀ i : Fin p, a i ≠ t + 1)
    (S : Finset (Fin p)) (hS_eq : S = Finset.univ.filter (fun i => t + 2 ≤ a i))
    (k : ℕ) (hk : k = S.card) :
    let a' : Fin p → ℕ := fun i => if i ∈ S then a i - 1 else a i
    let diff := esymmLaurent p k * orbSum p G a' - orbSum p G a
    IsNonneg diff ∧ ∀ v ∈ diff.coeff.support, sqNorm (toNatVec v) < sqNorm a := by
  intro a' diff
  have hdiff_nn : IsNonneg diff :=
    isNonneg_sub (isNonneg_mul (isNonneg_esymmLaurent p k) (isNonneg_orbSum G a'))
      (isNonneg_orbSum G a)
  refine ⟨hdiff_nn, fun v hv => ?_⟩
  have hv_nn := hdiff_nn v hv
  let c := toNatVec v
  have hvc : toZ c = v := toZ_toNatVec hv_nn
  have htc : toNatVec (toZ c) = c := by ext i; simp [toNatVec, toZ]
  rw [← hvc] at hv ⊢
  rw [htc]
  by_contra hge
  push Not at hge
  have ha'_le : ∀ w ∈ orbFinset p G a', ∀ i : Fin p, w i ≤ t ∨ t + 1 ≤ w i := by
    intro w hw i
    classical
    rcases Finset.mem_image.mp hw with ⟨π, _, rfl⟩
    dsimp [permNat, a']
    split_ifs with hmem
    · right
      rw [hS_eq, Finset.mem_filter] at hmem
      omega
    · left
      rw [hS_eq, Finset.mem_filter] at hmem
      push Not at hmem
      have hne := hgap (π.symm i)
      have hlt := hmem (Finset.mem_univ _)
      change a (π.symm i) < t + 2 at hlt
      omega
  have hw_set : ∀ w ∈ orbFinset p G a',
      (Finset.univ.filter (fun i => t + 1 ≤ w i)).card = k ∧
        w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) ∈ orbFinset p G a := by
    intro w hw
    classical
    rcases Finset.mem_image.mp hw with ⟨π, hπ, rfl⟩
    rw [Finset.mem_filter] at hπ
    have hset : Finset.univ.filter (fun i => t + 1 ≤ permNat p π a' i) = S.image π := by
      ext i
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and, permNat]
      constructor
      · intro hi
        refine ⟨π.symm i, ?_, by simp⟩
        rw [hS_eq, Finset.mem_filter]
        refine ⟨Finset.mem_univ _, ?_⟩
        by_contra hnot
        dsimp [a'] at hi
        rw [if_neg (by rw [hS_eq, Finset.mem_filter]; exact fun h => hnot h.2)] at hi
        have hne := hgap (π.symm i)
        change ¬ t + 2 ≤ a (π.symm i) at hnot
        change t + 1 ≤ a (π.symm i) at hi
        omega
      · rintro ⟨j, hj, rfl⟩
        dsimp [a']
        rw [Equiv.symm_apply_apply, if_pos hj]
        rw [hS_eq, Finset.mem_filter] at hj
        omega
    refine ⟨?_, ?_⟩
    · rw [hset, Finset.card_image_of_injective _ π.injective, ← hk]
    · rw [hset]
      refine Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπ.2⟩, ?_⟩
      ext i
      simp only [Pi.add_apply, permNat, indNat, Finset.mem_image]
      dsimp [a']
      by_cases hi : π.symm i ∈ S
      · rw [if_pos hi, if_pos ⟨π.symm i, hi, by simp⟩]
        rw [hS_eq, Finset.mem_filter] at hi
        omega
      · rw [if_neg hi, if_neg (by rintro ⟨j, hj, heq⟩; apply hi; rw [← heq, Equiv.symm_apply_apply]; exact hj),
          add_zero]
  have hmul_coeff : (esymmLaurent p k * orbSum p G a').coeff (toZ c) =
      ∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ∑ w ∈ orbFinset p G a', if w + indNat T = c then (1 : ℤ) else 0 := by
    rw [esymmLaurent_eq_sum, orbSum_eq_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, AddMonoidAlgebra.single_mul_single, one_mul, ← toZ_add,
      AddMonoidAlgebra.coeff_sum, Finsupp.coe_finsetSum, Finset.sum_apply,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply, toZ_inj.eq_iff]
    refine Finset.sum_congr rfl fun T _ => Finset.sum_congr rfl fun w _ => ?_
    rw [add_comm (indNat T) w]
  have hsq_eq_of_mem : ∀ b ∈ orbFinset p G a, sqNorm b = sqNorm a := by
    intro b hb
    classical
    rcases Finset.mem_image.mp hb with ⟨π, _, rfl⟩
    exact sqNorm_perm π a
  have hterm_zero : ∀ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      ∀ w ∈ orbFinset p G a',
      T ≠ Finset.univ.filter (fun i => t + 1 ≤ w i) → w + indNat T ≠ c := by
    intro T hT w hw hne heq
    let Sw := Finset.univ.filter (fun i => t + 1 ≤ w i)
    obtain ⟨hSw_card, hSw_orb⟩ := hw_set w hw
    have hcard_eq : Sw.card = T.card := by rw [hSw_card, (Finset.mem_powersetCard.mp hT).2]
    have hS : ∀ i ∈ Sw, t + 1 ≤ w i := fun i hi => (Finset.mem_filter.mp hi).2
    have hnotS : ∀ i ∉ Sw, w i ≤ t := by
      intro i hi
      rcases ha'_le w hw i with h | h
      · exact h
      · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩) hi
    have hle := sqNorm_add_ind_le w hS hnotS hcard_eq
    have hTS_ne : (T \ Sw).Nonempty := by
      by_contra hnone
      rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hnone
      exact hne (Finset.eq_of_subset_of_card_le hnone hcard_eq.le)
    have hTS_pos : 0 < (T \ Sw).card := hTS_ne.card_pos
    rw [heq, hsq_eq_of_mem _ hSw_orb] at hle
    omega
  have hterm_eq : ∀ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
      ∀ w ∈ orbFinset p G a',
      (if w + indNat T = c then (1 : ℤ) else 0) =
        if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
            w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
        then 1 else 0 := by
    intro T hT w hw
    by_cases h1 : T = Finset.univ.filter (fun i => t + 1 ≤ w i)
    · subst h1; simp
    · rw [if_neg (hterm_zero T hT w hw h1), if_neg (fun h => h1 h.1)]
  have hsum_collapse : (esymmLaurent p k * orbSum p G a').coeff (toZ c) =
      if c ∈ orbFinset p G a then 1 else 0 := by
    rw [hmul_coeff]
    have h1 : (∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
        ∑ w ∈ orbFinset p G a', if w + indNat T = c then (1 : ℤ) else 0) =
        ∑ w ∈ orbFinset p G a',
          ∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
            if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
                w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
            then (1 : ℤ) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w hw => Finset.sum_congr rfl fun T hT => hterm_eq T hT w hw
    rw [h1]
    have h2 : ∀ w ∈ orbFinset p G a',
        (∑ T ∈ (Finset.univ : Finset (Fin p)).powersetCard k,
          if T = Finset.univ.filter (fun i => t + 1 ≤ w i) ∧
              w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
          then (1 : ℤ) else 0) =
        if w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c then 1 else 0 := by
      intro w hw
      by_cases hc_eq : w + indNat (Finset.univ.filter (fun i => t + 1 ≤ w i)) = c
      · rw [if_pos hc_eq]
        have hmem_pc : Finset.univ.filter (fun i => t + 1 ≤ w i) ∈
            (Finset.univ : Finset (Fin p)).powersetCard k :=
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (hw_set w hw).1⟩
        simp only [hc_eq, and_true, Finset.sum_ite_eq', if_pos hmem_pc]
      · rw [if_neg hc_eq]
        exact Finset.sum_eq_zero fun T _ => if_neg (fun h => hc_eq h.2)
    rw [Finset.sum_congr rfl h2]
    by_cases hc_orb : c ∈ orbFinset p G a
    · rw [if_pos hc_orb]
      obtain ⟨π, hπG, hc_eq⟩ : ∃ π ∈ G, permNat p π a = c := by
        classical
        rcases Finset.mem_image.mp hc_orb with ⟨π, hπ, heq⟩
        exact ⟨π, (Finset.mem_filter.mp hπ).2, heq⟩
      let w₀ := permNat p π a'
      have hw₀ : w₀ ∈ orbFinset p G a' := by
        classical
        exact Finset.mem_image.mpr ⟨π, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hπG⟩, rfl⟩
      have hw₀_set : Finset.univ.filter (fun i => t + 1 ≤ w₀ i) =
          Finset.univ.filter (fun i => t + 2 ≤ permNat p π a i) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hi_iff : π⁻¹ i ∈ S ↔ t + 2 ≤ a (π⁻¹ i) := by
          rw [hS_eq, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
        change (t + 1 ≤ if π⁻¹ i ∈ S then a (π⁻¹ i) - 1 else a (π⁻¹ i)) ↔
          t + 2 ≤ a (π⁻¹ i)
        by_cases hi : π⁻¹ i ∈ S
        · rw [if_pos hi]; have h2 := hi_iff.mp hi; omega
        · rw [if_neg hi]; have h2 : ¬ (t + 2 ≤ a (π⁻¹ i)) := fun h => hi (hi_iff.mpr h)
          have hne := hgap (π⁻¹ i); omega
      have hw₀_add : w₀ + indNat (Finset.univ.filter (fun i => t + 1 ≤ w₀ i)) = c := by
        rw [← hc_eq, hw₀_set]
        ext i
        change (if π⁻¹ i ∈ S then a (π⁻¹ i) - 1 else a (π⁻¹ i)) +
          (if i ∈ Finset.univ.filter (fun i => t + 2 ≤ permNat p π a i) then 1 else 0) =
          a (π⁻¹ i)
        have hmem : i ∈ Finset.univ.filter (fun i => t + 2 ≤ permNat p π a i) ↔ π⁻¹ i ∈ S := by
          rw [Finset.mem_filter, and_iff_right (Finset.mem_univ _), hS_eq, Finset.mem_filter,
            and_iff_right (Finset.mem_univ _)]
          rfl
        by_cases hi : π⁻¹ i ∈ S
        · rw [if_pos hi, if_pos (hmem.mpr hi)]
          have h2 : t + 2 ≤ a (π⁻¹ i) := by
            rw [hS_eq, Finset.mem_filter] at hi; exact hi.2
          omega
        · rw [if_neg hi, if_neg (mt hmem.mp hi), add_zero]
      rw [Finset.sum_eq_single w₀]
      · exact if_pos hw₀_add
      · intro w hw hwne
        rw [if_neg]
        intro heq
        apply hwne
        have heq_set : Finset.univ.filter (fun i => t + 1 ≤ w i) =
            Finset.univ.filter (fun i => t + 1 ≤ w₀ i) := by
          ext i
          have hi := congrFun heq i
          have hwi := congrFun hw₀_add i
          simp only [Pi.add_apply, indNat, Finset.mem_filter, Finset.mem_univ, true_and] at hi hwi ⊢
          rcases ha'_le w hw i with h1 | h1 <;> rcases ha'_le w₀ hw₀ i with h2 | h2
          · exact iff_of_false (by omega) (by omega)
          · rw [if_neg (by omega)] at hi
            rw [if_pos h2] at hwi
            omega
          · rw [if_pos h1] at hi
            rw [if_neg (by omega)] at hwi
            omega
          · exact iff_of_true h1 h2
        ext i
        have hi := congrFun heq i
        have hwi := congrFun hw₀_add i
        simp only [Pi.add_apply, indNat, heq_set] at hi
        simp only [Pi.add_apply, indNat] at hwi
        omega
      · intro hmem; exact (hmem hw₀).elim
    · rw [if_neg hc_orb]
      refine Finset.sum_eq_zero fun w hw => ?_
      rw [if_neg]
      intro heq
      apply hc_orb
      rw [← heq]
      exact (hw_set w hw).2
  have hzero : diff.coeff (toZ c) = 0 := by
    dsimp [diff]
    rw [hsum_collapse, coeff_orbSum, sub_self]
  exact (Finsupp.mem_support_iff.mp hv) hzero

private lemma orbSum_mem_adjoin {p : ℕ} (G : Subgroup (Equiv.Perm (Fin p))) :
    ∀ (N : ℕ) (a : Fin p → ℕ), sqNorm a ≤ N → orbSum p G a ∈ Algebra.adjoin ℤ (genSet p G) := by
  intro N
  induction N using Nat.strong_induction_on with
  | h N ih =>
    intro a ha_sq
    by_cases hdeg : degNat a ≤ p * (p - 1) / 2
    · exact Algebra.subset_adjoin (Or.inr ⟨a, hdeg, rfl⟩)
    · push Not at hdeg
      have hp_pos : 0 < p := by
        by_contra hp0
        have hp : p = 0 := by omega
        subst hp
        simp [degNat] at hdeg
      by_cases hall : ∀ i : Fin p, 1 ≤ a i
      · let a' : Fin p → ℕ := fun i => a i - 1
        have hsq' : sqNorm a' < sqNorm a := by
          dsimp [sqNorm, a']
          refine Finset.sum_lt_sum (fun i _ => Nat.pow_le_pow_left (Nat.sub_le _ _) 2) ?_
          refine ⟨⟨0, hp_pos⟩, Finset.mem_univ _, ?_⟩
          have h1 := hall ⟨0, hp_pos⟩
          zify [h1]
          nlinarith
        have ha'_mem := ih (sqNorm a') (lt_of_lt_of_le hsq' ha_sq) a' le_rfl
        have hep_mem : esymmLaurent p p ∈ Algebra.adjoin ℤ (genSet p G) :=
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨p, ⟨hp_pos, le_rfl⟩, rfl⟩))
        rw [orbSum_all_pos_eq G hall]
        exact (Algebra.adjoin ℤ (genSet p G)).mul_mem hep_mem ha'_mem
      · push Not at hall
        rcases hall with ⟨i₀, hi₀⟩
        have hi₀_eq : a i₀ = 0 := by omega
        obtain ⟨t, hgap, j, hj⟩ := pigeonhole_gap hdeg ⟨i₀, hi₀_eq⟩
        let S : Finset (Fin p) := Finset.univ.filter (fun i => t + 2 ≤ a i)
        let k : ℕ := S.card
        have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
        have hk_le : k ≤ p := (Finset.card_le_univ S).trans (by simp)
        let a' : Fin p → ℕ := fun i => if i ∈ S then a i - 1 else a i
        have hsq' : sqNorm a' < sqNorm a := by
          dsimp [sqNorm, a']
          refine Finset.sum_lt_sum ?_ ?_
          · intro i _
            split_ifs
            · exact Nat.pow_le_pow_left (Nat.sub_le _ _) 2
            · exact le_rfl
          · refine ⟨j, Finset.mem_univ _, ?_⟩
            have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
            rw [if_pos hjS]
            have hj1 : 1 ≤ a j := by omega
            zify [hj1]
            nlinarith
        have ha'_mem := ih (sqNorm a') (lt_of_lt_of_le hsq' ha_sq) a' le_rfl
        have hek_mem : esymmLaurent p k ∈ Algebra.adjoin ℤ (genSet p G) :=
          Algebra.subset_adjoin (Or.inl (Or.inr ⟨k, ⟨hk_pos, hk_le⟩, rfl⟩))
        let diff := esymmLaurent p k * orbSum p G a' - orbSum p G a
        have hdiff_inv : diff ∈ invSubalgebra p G :=
          (invSubalgebra p G).sub_mem
            ((invSubalgebra p G).mul_mem (esymmLaurent_mem_invSubalgebra p k G)
              (orbSum_mem_invSubalgebra p G a'))
            (orbSum_mem_invSubalgebra p G a)
        obtain ⟨hdiff_nn, hdiff_bd⟩ := esymm_mul_orbSum_diff_bound G hgap S rfl k rfl
        have hdiff_mem : diff ∈ Algebra.adjoin ℤ (genSet p G) :=
          nonneg_inv_mem_adjoin_of_bound G (fun c => sqNorm c < sqNorm a)
            (fun c hc => ih (sqNorm c) (lt_of_lt_of_le hc ha_sq) c le_rfl)
            diff.coeff.support.card diff le_rfl hdiff_inv hdiff_nn hdiff_bd
        have hEq : orbSum p G a = esymmLaurent p k * orbSum p G a' - diff := by
          dsimp [diff]
          abel
        rw [hEq]
        exact (Algebra.adjoin ℤ (genSet p G)).sub_mem
          ((Algebra.adjoin ℤ (genSet p G)).mul_mem hek_mem ha'_mem) hdiff_mem

end GobelInduction

section MainTheorems

private lemma adjoin_genSet_eq_invSubalgebra (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G := by
  apply le_antisymm
  · exact Algebra.adjoin_le (genSet_subset_invSubalgebra p G)
  · intro F hF
    let M : ℕ := ∑ v ∈ F.coeff.support, ∑ i : Fin p, (v i).natAbs
    have hshift : ∀ v ∈ F.coeff.support, ∀ i : Fin p, 0 ≤ v i + (M : ℤ) := by
      intro v hv i
      have hle : (v i).natAbs ≤ ∑ j : Fin p, (v j).natAbs :=
        Finset.single_le_sum (f := fun j : Fin p => (v j).natAbs) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hle2 : (∑ j : Fin p, (v j).natAbs) ≤ M :=
        Finset.single_le_sum (f := fun w : Fin p → ℤ => ∑ j : Fin p, (w j).natAbs)
          (fun _ _ => Nat.zero_le _) hv
      have hle_z : ((v i).natAbs : ℤ) ≤ (M : ℤ) := Int.ofNat_le.mpr (hle.trans hle2)
      omega
    have hep_pow : (esymmLaurent p p) ^ M =
        AddMonoidAlgebra.single (fun _ : Fin p => (M : ℤ)) (1 : ℤ) := by
      rw [esymmLaurent_top]
      induction M with
      | zero =>
        simp
        rfl
      | succ m ihm =>
        rw [pow_succ, ihm, AddMonoidAlgebra.single_mul_single, one_mul]
        congr 1
    let F' := (esymmLaurent p p) ^ M * F
    have hF'_inv : F' ∈ invSubalgebra p G :=
      (invSubalgebra p G).mul_mem ((invSubalgebra p G).pow_mem (esymmLaurent_mem_invSubalgebra p p G) M) hF
    have hF'_nn : IsNonneg F' := by
      intro w hw i
      dsimp [F'] at hw
      rw [hep_pow, Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul] at hw
      obtain ⟨a, ha, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
      obtain ⟨b, hb, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
      dsimp only at hne2
      split_ifs at hne2 with hab
      · have ha_eq : a = fun _ : Fin p => (M : ℤ) := by
          rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at ha
          split_ifs at ha with hae
          · exact hae.symm
          · exact absurd rfl ha
        rw [← hab, Pi.add_apply, ha_eq]
        linarith [hshift b hb i]
      · exact absurd rfl hne2
    have hF'_mem : F' ∈ Algebra.adjoin ℤ (genSet p G) :=
      nonneg_inv_mem_adjoin_of_bound G (fun _ => True)
        (fun a _ => orbSum_mem_adjoin G (sqNorm a) a le_rfl)
        F'.coeff.support.card F' le_rfl hF'_inv hF'_nn (fun _ _ => trivial)
    have hF_eq : F = (sigmaInv p) ^ M * F' := by
      dsimp [F']
      rw [← mul_assoc, ← mul_pow, sigmaInv_mul_esymmLaurent, one_pow, one_mul]
    rw [hF_eq]
    exact (Algebra.adjoin ℤ (genSet p G)).mul_mem
      ((Algebra.adjoin ℤ (genSet p G)).pow_mem (Algebra.subset_adjoin (Or.inl (Or.inl rfl))) M)
      hF'_mem

private lemma finite_genSet (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))) :
    Set.Finite (genSet p G) := by
  refine ((Set.finite_singleton _).union ((Set.finite_Icc 1 p).image _)).union ?_
  have hpi : Set.Finite (Set.univ.pi fun _ : Fin p => Set.Iic (p * (p - 1) / 2)) :=
    Set.Finite.pi fun _ => Set.finite_Iic _
  have hsub : {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} ⊆
      Set.univ.pi fun _ : Fin p => Set.Iic (p * (p - 1) / 2) := by
    intro a ha i _
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans ha
  have hdom : Set.Finite {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} :=
    hpi.subset hsub
  have himg : {x | ∃ a : Fin p → ℕ, (∑ i : Fin p, a i) ≤ p * (p - 1) / 2 ∧ x = orbSum p G a} =
      (orbSum p G) '' {a : Fin p → ℕ | (∑ i : Fin p, a i) ≤ p * (p - 1) / 2} := by
    ext x
    simp [eq_comm]
  rw [himg]
  exact hdom.image _

theorem main_proof : type_of% @OMA.S_mo_194400.main := by
  have hgen : ∀ (p : ℕ) (G : Subgroup (Equiv.Perm (Fin p))),
      Set.Finite (genSet p G) ∧
      Algebra.adjoin ℤ (genSet p G) = invSubalgebra p G ∧
      Subalgebra.FG (invSubalgebra p G) := by
    intro p G
    have hfin := finite_genSet p G
    have hadj := adjoin_genSet_eq_invSubalgebra p G
    refine ⟨hfin, hadj, ⟨hfin.toFinset, ?_⟩⟩
    simpa [Set.Finite.coe_toFinset] using hadj
  refine ⟨hgen, fun p hp => ?_⟩
  let G := Subgroup.zpowers (cyclicShift p hp)
  obtain ⟨hfin, hadj, hfg⟩ := hgen p G
  refine ⟨sigmaInv_mul_esymmLaurent p, hfin, hadj, hfg, fun f => ?_⟩
  constructor
  · intro hf
    exact hf (cyclicShift p hp) (Subgroup.mem_zpowers (cyclicShift p hp))
  · intro hf π hπ
    rw [Subgroup.mem_zpowers_iff] at hπ
    rcases hπ with ⟨k, rfl⟩
    have hpow_nat : ∀ n : ℕ, laurentRename p ((cyclicShift p hp) ^ n) f = f := by
      intro n
      induction n with
      | zero =>
        ext v
        dsimp [laurentRename]
        rw [AddMonoidAlgebra.coeff_domCongr]
        rfl
      | succ n ihn =>
        rw [pow_succ']
        have hcomp : laurentRename p (cyclicShift p hp * (cyclicShift p hp) ^ n) f =
            laurentRename p (cyclicShift p hp) (laurentRename p ((cyclicShift p hp) ^ n) f) := by
          dsimp [laurentRename]
          ext v
          rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr,
            AddMonoidAlgebra.coeff_domCongr]
          congr 1
        rw [hcomp, ihn, hf]
    have hinv : laurentRename p (cyclicShift p hp)⁻¹ f = f := by
      have h1 := congrArg (laurentRename p (cyclicShift p hp)⁻¹) hf
      have hcomp : laurentRename p (cyclicShift p hp)⁻¹ (laurentRename p (cyclicShift p hp) f) = f := by
        dsimp [laurentRename]
        ext v
        rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr]
        congr 1
        ext i
        simp [permAddEquiv]
      rw [hcomp] at h1
      exact h1.symm
    have hpow_inv_nat : ∀ n : ℕ, laurentRename p ((cyclicShift p hp)⁻¹ ^ n) f = f := by
      intro n
      induction n with
      | zero =>
        ext v
        dsimp [laurentRename]
        rw [AddMonoidAlgebra.coeff_domCongr]
        rfl
      | succ n ihn =>
        rw [pow_succ']
        have hcomp : laurentRename p ((cyclicShift p hp)⁻¹ * (cyclicShift p hp)⁻¹ ^ n) f =
            laurentRename p (cyclicShift p hp)⁻¹ (laurentRename p ((cyclicShift p hp)⁻¹ ^ n) f) := by
          dsimp [laurentRename]
          ext v
          rw [AddMonoidAlgebra.coeff_domCongr, AddMonoidAlgebra.coeff_domCongr,
            AddMonoidAlgebra.coeff_domCongr]
          congr 1
        rw [hcomp, ihn, hinv]
    cases k with
    | ofNat n => exact hpow_nat n
    | negSucc n =>
      rw [zpow_negSucc, ← inv_pow]
      exact hpow_inv_nat (n + 1)

end MainTheorems

end MO194400

theorem OMA.solution : type_of% @OMA.S_mo_194400.main :=
  MO194400.main_proof
