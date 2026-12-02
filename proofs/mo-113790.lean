import OMAStatements.S_mo_113790

open Filter Set Topology
open scoped Pointwise Uniformity

open OMA.S_mo_113790

namespace OMA.S_mo_113790_Proof

section OpenMapping

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [UniformSpace E] [IsUniformAddGroup E] [ContinuousSMul 𝕜 E]
  [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F] [IsTopologicalAddGroup F] [ContinuousSMul 𝕜 F]

private lemma closure_image_mem_nhds_zero [BaireSpace F]
    (f : E →L[𝕜] F) (hf : Function.Surjective f) {V : Set E} (hV : V ∈ 𝓝 (0 : E)) :
    closure (f '' V) ∈ 𝓝 (0 : F) := by
  obtain ⟨V', hV'_nhds, -, hV'_neg, hV'_add⟩ := exists_closed_nhds_zero_neg_eq_add_subset hV
  have hcover : (⋃ k : ℕ, closure (f '' (((k + 1 : ℕ) : 𝕜) • V'))) = Set.univ := by
    refine Set.eq_univ_of_forall fun w => ?_
    obtain ⟨x, rfl⟩ := hf w
    have htend : Tendsto (fun k : ℕ => ((((k + 1 : ℕ) : 𝕜))⁻¹) • x) atTop (𝓝 (0 : E)) := by
      have h0 : Tendsto (fun k : ℕ => ((((k + 1 : ℕ) : 𝕜))⁻¹)) atTop (𝓝 (0 : 𝕜)) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        have hnorm : (fun k : ℕ => ‖((((k + 1 : ℕ) : 𝕜))⁻¹)‖) =
            fun k : ℕ => (((k + 1 : ℕ) : ℝ))⁻¹ := by
          ext k
          rw [norm_inv, RCLike.norm_natCast]
        rw [hnorm]
        exact tendsto_inv_atTop_zero.comp
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      simpa using h0.smul_const x
    obtain ⟨k, hk⟩ := (htend.eventually hV'_nhds).exists
    refine Set.mem_iUnion.mpr ⟨k, subset_closure ⟨x, ?_, rfl⟩⟩
    have hc : (((k + 1 : ℕ) : 𝕜)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    refine ⟨((((k + 1 : ℕ) : 𝕜))⁻¹) • x, hk, ?_⟩
    dsimp only
    rw [smul_smul, mul_inv_cancel₀ hc, one_smul]
  have : Nonempty F := ⟨0⟩
  obtain ⟨k, w₀, hw₀⟩ := nonempty_interior_of_iUnion_of_closed (fun _ => isClosed_closure) hcover
  set c : 𝕜 := ((k + 1 : ℕ) : 𝕜)
  have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
  have himg : f '' (c • V') = c • (f '' V') := by
    ext y
    simp only [Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨f x, ⟨x, hx, rfl⟩, (map_smul f c x).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨c • x, ⟨x, hx, rfl⟩, map_smul f c x⟩
  rw [himg] at hw₀
  let e := Homeomorph.smulOfNeZero (G₀ := 𝕜) (α := F) c hc
  have he_img : c • (f '' V') = e '' (f '' V') := by
    ext y
    simp [e, Set.mem_smul_set]
  have hcl_smul : closure (c • (f '' V')) = e '' closure (f '' V') := by
    rw [he_img, e.image_closure]
  have hint_smul : interior (closure (c • (f '' V'))) = e '' interior (closure (f '' V')) := by
    rw [hcl_smul, e.image_interior]
  rw [hint_smul] at hw₀
  obtain ⟨y₀, hy₀, -⟩ := hw₀
  have hy₀_mem : y₀ ∈ closure (f '' V') := interior_subset hy₀
  have hnhds_y₀ : closure (f '' V') ∈ 𝓝 y₀ := mem_interior_iff_mem_nhds.mp hy₀
  have hnhds_zero : (-y₀ + ·) '' closure (f '' V') ∈ 𝓝 (0 : F) := by
    have h1 := (isOpenMap_add_left (-y₀)).image_mem_nhds hnhds_y₀
    simpa using h1
  refine Filter.mem_of_superset hnhds_zero ?_
  rintro _ ⟨u, hu, rfl⟩
  have hsub_mem : u - y₀ ∈ closure (f '' V' - f '' V') := by
    have hprod : (u, y₀) ∈ closure ((f '' V') ×ˢ (f '' V')) := by
      rw [closure_prod_eq]
      exact ⟨hu, hy₀_mem⟩
    have him := image_closure_subset_closure_image
      (continuous_sub : Continuous fun p : F × F => p.1 - p.2) ⟨(u, y₀), hprod, rfl⟩
    refine closure_mono ?_ him
    rintro _ ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact Set.sub_mem_sub ha hb
  dsimp only
  have hsub_eq : -y₀ + u = u - y₀ := by abel
  rw [hsub_eq]
  refine closure_mono ?_ hsub_mem
  rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
  refine ⟨a + (-b), hV'_add (Set.add_mem_add ha ?_), ?_⟩
  · rw [← hV'_neg]
    exact Set.neg_mem_neg.mpr hb
  · simp [sub_eq_add_neg]

private lemma frechet_isOpenMap [FirstCountableTopology E] [CompleteSpace E]
    [FirstCountableTopology F] [BaireSpace F] [T2Space F]
    (f : E →L[𝕜] F) (hf : Function.Surjective f) : IsOpenMap f := by
  rw [IsTopologicalAddGroup.isOpenMap_iff_nhds_zero, Filter.le_map_iff]
  intro U hU
  obtain ⟨B, hB⟩ := (𝓝 (0 : E)).exists_antitone_basis
  obtain ⟨C, hC⟩ := (𝓝 (0 : F)).exists_antitone_basis
  let Vseq : ∀ n : ℕ, { s : Set E // s ∈ 𝓝 (0 : E) ∧ IsClosed s ∧ -s = s ∧ s ⊆ B n } :=
    Nat.rec
      (let h := exists_closed_nhds_zero_neg_eq_add_subset (Filter.inter_mem hU (hB.mem 0))
       ⟨Classical.choose h,
        (Classical.choose_spec h).1,
        (Classical.choose_spec h).2.1,
        (Classical.choose_spec h).2.2.1,
        fun x hx => by
          have h0 : (0 : E) ∈ Classical.choose h := mem_of_mem_nhds (Classical.choose_spec h).1
          have := (Classical.choose_spec h).2.2.2 (Set.add_mem_add hx h0)
          simpa using this.2⟩)
      (fun n prev =>
        let h := exists_closed_nhds_zero_neg_eq_add_subset
          (Filter.inter_mem prev.2.1 (hB.mem (n + 1)))
        ⟨Classical.choose h,
         (Classical.choose_spec h).1,
         (Classical.choose_spec h).2.1,
         (Classical.choose_spec h).2.2.1,
         fun x hx => by
           have h0 : (0 : E) ∈ Classical.choose h := mem_of_mem_nhds (Classical.choose_spec h).1
           have := (Classical.choose_spec h).2.2.2 (Set.add_mem_add hx h0)
           simpa using this.2⟩)
  let V : ℕ → Set E := fun n => (Vseq n).1
  have hV_nhds : ∀ n, V n ∈ 𝓝 (0 : E) := fun n => (Vseq n).2.1
  have hV_closed : ∀ n, IsClosed (V n) := fun n => (Vseq n).2.2.1
  have hV_neg : ∀ n, -(V n) = V n := fun n => (Vseq n).2.2.2.1
  have hV_B : ∀ n, V n ⊆ B n := fun n => (Vseq n).2.2.2.2
  have hV0_U : V 0 ⊆ U := fun x hx => by
    have hspec := Classical.choose_spec
      (exists_closed_nhds_zero_neg_eq_add_subset (Filter.inter_mem hU (hB.mem 0)))
    have h0 : (0 : E) ∈ V 0 := mem_of_mem_nhds (hV_nhds 0)
    have := hspec.2.2.2 (Set.add_mem_add hx h0)
    simpa using this.1
  have hV_add : ∀ n, V (n + 1) + V (n + 1) ⊆ V n := fun n => by
    have hspec := Classical.choose_spec
      (exists_closed_nhds_zero_neg_eq_add_subset (Filter.inter_mem (Vseq n).2.1 (hB.mem (n + 1))))
    exact fun x hx => (hspec.2.2.2 hx).1
  have hV_anti : Antitone V := antitone_nat_of_succ_le fun n x hx => by
    have h0 : (0 : E) ∈ V (n + 1) := mem_of_mem_nhds (hV_nhds (n + 1))
    simpa using hV_add n (Set.add_mem_add hx h0)
  let W : ℕ → Set F := fun n => closure (f '' V n)
  have hW_nhds : ∀ n, W n ∈ 𝓝 (0 : F) := fun n =>
    closure_image_mem_nhds_zero f hf (hV_nhds n)
  refine Filter.mem_of_superset (hW_nhds 1) fun w hw => ?_
  have step : ∀ (k : ℕ) (y : F), y ∈ W (k + 1) →
      ∃ x ∈ V (k + 1), y - f x ∈ W (k + 2) ∧ y - f x ∈ C k := by
    intro k y hy
    have hnh : { z : F | y - z ∈ W (k + 2) ∩ C k } ∈ 𝓝 y := by
      have hcont : ContinuousAt (fun z : F => y - z) y :=
        (continuous_const.sub continuous_id).continuousAt
      have h0 : W (k + 2) ∩ C k ∈ 𝓝 (y - y) := by
        simpa using Filter.inter_mem (hW_nhds (k + 2)) (hC.mem k)
      exact hcont.preimage_mem_nhds h0
    obtain ⟨z, hz_nh, hz_im⟩ := mem_closure_iff_nhds.mp hy _ hnh
    obtain ⟨x, hx, rfl⟩ := hz_im
    exact ⟨x, hx, hz_nh.1, hz_nh.2⟩
  let R : ∀ n : ℕ, { y : F // y ∈ W (n + 1) } :=
    Nat.rec ⟨w, hw⟩ fun n rn =>
      ⟨rn.1 - f (Classical.choose (step n rn.1 rn.2)),
        (Classical.choose_spec (step n rn.1 rn.2)).2.1⟩
  let x : ℕ → E := fun n => Classical.choose (step n (R n).1 (R n).2)
  have hx : ∀ n, x n ∈ V (n + 1) := fun n => (Classical.choose_spec (step n (R n).1 (R n).2)).1
  have hR_succ : ∀ n, (R (n + 1)).1 = (R n).1 - f (x n) := fun _ => rfl
  have hR_C : ∀ n, (R (n + 1)).1 ∈ C n := fun n =>
    (Classical.choose_spec (step n (R n).1 (R n).2)).2.2
  let s : ℕ → E := fun n => ∑ k ∈ Finset.range n, x k
  have htail : ∀ m n, s (n + m) - s n ∈ V n := by
    intro m
    induction m with
    | zero =>
      intro n
      simpa using mem_of_mem_nhds (hV_nhds n)
    | succ m ih =>
      intro n
      have hsplit : s (n + (m + 1)) - s n = x n + (s ((n + 1) + m) - s (n + 1)) := by
        have h1 : s (n + 1) = s n + x n := Finset.sum_range_succ x n
        have h2 : n + (m + 1) = (n + 1) + m := by omega
        rw [h2, h1]
        abel
      rw [hsplit]
      exact hV_add n (Set.add_mem_add (hx n) (ih (n + 1)))
  have hcauchy : CauchySeq s := by
    rw [CauchySeq, IsUniformAddGroup.cauchy_map_iff_tendsto_swapped]
    refine ⟨inferInstance, hB.toHasBasis.tendsto_right_iff.mpr fun N _ => ?_⟩
    rw [Filter.prod_atTop_atTop_eq, Filter.eventually_atTop]
    refine ⟨(N, N), fun p hp => ?_⟩
    have hp1 : N ≤ p.1 := hp.1
    have hp2 : N ≤ p.2 := hp.2
    rcases le_total p.1 p.2 with h12 | h21
    · have hmem : s p.2 - s p.1 ∈ V p.1 := by
        have heq : p.2 = p.1 + (p.2 - p.1) := (Nat.add_sub_cancel' h12).symm
        rw [heq]
        exact htail (p.2 - p.1) p.1
      exact hV_B N (hV_anti hp1 hmem)
    · have hmem : s p.1 - s p.2 ∈ V p.2 := by
        have heq : p.1 = p.2 + (p.1 - p.2) := (Nat.add_sub_cancel' h21).symm
        rw [heq]
        exact htail (p.1 - p.2) p.2
      have hneg : s p.2 - s p.1 ∈ V p.2 := by
        rw [← hV_neg p.2]
        have : s p.2 - s p.1 = -(s p.1 - s p.2) := by abel
        rw [this]
        exact Set.neg_mem_neg.mpr hmem
      exact hV_B N (hV_anti hp2 hneg)
  obtain ⟨x₀, hx₀⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hx₀_V0 : x₀ ∈ V 0 := by
    refine (hV_closed 0).mem_of_tendsto hx₀ (Filter.Eventually.of_forall fun m => ?_)
    have hm := htail m 0
    simpa [s] using hm
  have hR_eq : ∀ n, (R n).1 = w - f (s n) := by
    intro n
    induction n with
    | zero => simp [R, s]
    | succ n ih =>
      rw [hR_succ, ih, show s (n + 1) = s n + x n from Finset.sum_range_succ x n, map_add]
      abel
  have hR_tendsto : Tendsto (fun n => (R n).1) atTop (𝓝 (0 : F)) := by
    refine hC.toHasBasis.tendsto_right_iff.mpr fun k _ => ?_
    rw [Filter.eventually_atTop]
    refine ⟨k + 1, fun n hn => ?_⟩
    obtain ⟨m, hm⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [hm]
    exact hC.antitone (by omega) (hR_C m)
  have hf_tendsto₁ : Tendsto (fun n => f (s n)) atTop (𝓝 (f x₀)) :=
    (f.continuous.tendsto x₀).comp hx₀
  have hf_tendsto₂ : Tendsto (fun n => f (s n)) atTop (𝓝 w) := by
    have heq : (fun n => f (s n)) = fun n => w - (R n).1 := by
      ext n
      rw [hR_eq n]
      abel
    rw [heq]
    simpa using tendsto_const_nhds.sub hR_tendsto
  have hfx₀ : f x₀ = w := tendsto_nhds_unique hf_tendsto₁ hf_tendsto₂
  exact ⟨x₀, hV0_U hx₀_V0, hfx₀⟩

end OpenMapping

section ClosedRange

variable {𝕜 X Y Z : Type} [RCLike 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [IsUniformAddGroup Y] [ContinuousSMul 𝕜 Y]
    [TopologicalSpace.MetrizableSpace Y] [CompleteSpace Y]
  [AddCommGroup Z] [Module 𝕜 Z] [UniformSpace Z] [IsUniformAddGroup Z] [ContinuousSMul 𝕜 Z]
    [T2Space Z] [TopologicalSpace.MetrizableSpace Z] [CompleteSpace Z]

private lemma isClosed_range_comp (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z)
    (hT : IsUpperSemiFredholm T) (hS : IsUpperSemiFredholm S) :
    IsClosed (LinearMap.range ((S.comp T) : X →ₗ[𝕜] Z) : Set Z) := by
  let M : Submodule 𝕜 Y := LinearMap.range (T : X →ₗ[𝕜] Y) ⊔ LinearMap.ker (S : Y →ₗ[𝕜] Z)
  have : FiniteDimensional 𝕜 (LinearMap.ker (S : Y →ₗ[𝕜] Z)) := hS.1
  have hM : IsClosed (M : Set Y) :=
    Submodule.isClosed_sup_finiteDimensional _ _ hT.2
  let W : Submodule 𝕜 Z := LinearMap.range (S : Y →ₗ[𝕜] Z)
  have : IsUniformAddGroup W := W.toAddSubgroup.isUniformAddGroup
  have : TopologicalSpace.PseudoMetrizableSpace W :=
    Topology.IsInducing.subtypeVal.pseudoMetrizableSpace
  have hW_complete : CompleteSpace W := completeSpace_coe_iff_isComplete.mpr hS.2.isComplete
  have hW_ucg : (𝓤 W).IsCountablyGenerated := by
    rw [uniformity_eq_comap_nhds_zero]
    exact Filter.comap.isCountablyGenerated _ _
  have hW_cpm : TopologicalSpace.IsCompletelyPseudoMetrizableSpace W :=
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace.of_completeSpace_pseudometrizable
  have hW_baire : BaireSpace W := BaireSpace.of_completelyPseudoMetrizable
  let S_tilde : Y →L[𝕜] W := S.codRestrict W (fun y => ⟨y, rfl⟩)
  have hS_tilde_surj : Function.Surjective S_tilde := by
    rintro ⟨z, y, rfl⟩
    exact ⟨y, rfl⟩
  have hS_tilde_open : IsOpenMap S_tilde := frechet_isOpenMap S_tilde hS_tilde_surj
  have hcompl_eq : S_tilde '' ((M : Set Y)ᶜ) = (S_tilde '' (M : Set Y))ᶜ := by
    ext w
    constructor
    · rintro ⟨y, hyM, rfl⟩ ⟨m, hmM, hSm⟩
      have hker : y - m ∈ LinearMap.ker (S : Y →ₗ[𝕜] Z) := by
        have hval : S m = S y := congrArg Subtype.val hSm
        show S (y - m) = 0
        rw [map_sub, hval, sub_self]
      have hy_in : y ∈ M := by
        have : y = m + (y - m) := by abel
        rw [this]
        exact M.add_mem hmM (Submodule.mem_sup_right hker)
      exact hyM hy_in
    · intro hw
      obtain ⟨y, rfl⟩ := hS_tilde_surj w
      refine ⟨y, fun hyM => hw ⟨y, hyM, rfl⟩, rfl⟩
  have hSM_closed_in_W : IsClosed (S_tilde '' (M : Set Y)) := by
    rw [← isOpen_compl_iff, ← hcompl_eq]
    exact hS_tilde_open _ hM.isOpen_compl
  have hSM_closed_in_Z : IsClosed ((Subtype.val : W → Z) '' (S_tilde '' (M : Set Y))) :=
    hS.2.isClosedEmbedding_subtypeVal.isClosed_iff_image_isClosed.mp hSM_closed_in_W
  have himg_eq :
      ((Subtype.val : W → Z) '' (S_tilde '' (M : Set Y))) =
        (LinearMap.range ((S.comp T) : X →ₗ[𝕜] Z) : Set Z) := by
    ext z
    constructor
    · rintro ⟨_, ⟨y, hyM, rfl⟩, rfl⟩
      rcases Submodule.mem_sup.mp hyM with ⟨y₁, ⟨x, rfl⟩, y₂, hy₂, rfl⟩
      refine ⟨x, ?_⟩
      change S (T x) = S (T x + y₂)
      have hSy₂ : S y₂ = 0 := hy₂
      rw [map_add, hSy₂, add_zero]
    · rintro ⟨x, rfl⟩
      exact ⟨S_tilde (T x), ⟨T x, Submodule.mem_sup_left ⟨x, rfl⟩, rfl⟩, rfl⟩
  rwa [himg_eq] at hSM_closed_in_Z

end ClosedRange

section LinearAlgebraIndex

variable {𝕜 X Y Z : Type} [RCLike 𝕜]
  [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]
  [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
  [AddCommGroup Z] [Module 𝕜 Z] [TopologicalSpace Z]

private lemma ker_and_index_comp (T : X →L[𝕜] Y) (S : Y →L[𝕜] Z)
    (hkerT : FiniteDimensional 𝕜 (LinearMap.ker (T : X →ₗ[𝕜] Y)))
    (hkerS : FiniteDimensional 𝕜 (LinearMap.ker (S : Y →ₗ[𝕜] Z))) :
    FiniteDimensional 𝕜 (LinearMap.ker ((S.comp T) : X →ₗ[𝕜] Z)) ∧
      upperSemiFredholmIndex (S.comp T) =
        upperSemiFredholmIndex S + upperSemiFredholmIndex T := by
  let t : X →ₗ[𝕜] Y := T
  let s : Y →ₗ[𝕜] Z := S
  let st : X →ₗ[𝕜] Z := S.comp T
  let R_T : Submodule 𝕜 Y := LinearMap.range t
  let K_S : Submodule 𝕜 Y := LinearMap.ker s
  let M : Submodule 𝕜 Y := R_T ⊔ K_S
  let R_S : Submodule 𝕜 Z := LinearMap.range s
  let R_ST : Submodule 𝕜 Z := LinearMap.range st
  have hRT_inf_KS_fin : FiniteDimensional 𝕜 (R_T ⊓ K_S : Submodule 𝕜 Y) :=
    Module.Finite.of_injective
      (Submodule.inclusion (inf_le_right : R_T ⊓ K_S ≤ K_S))
      (Submodule.inclusion_injective _)
  -- SES 1: 0 -> ker t -> ker st -> R_T ⊓ K_S -> 0
  let φ₁ : LinearMap.ker st →ₗ[𝕜] (R_T ⊓ K_S : Submodule 𝕜 Y) :=
    { toFun := fun x => ⟨t x.1, ⟨x.1, rfl⟩, x.2⟩
      map_add' := fun x y => by ext; exact map_add t x.1 y.1
      map_smul' := fun c x => by ext; exact map_smul t c x.1 }
  have hφ₁_surj : Function.Surjective φ₁ := by
    rintro ⟨y, ⟨x, rfl⟩, hsy⟩
    exact ⟨⟨x, hsy⟩, rfl⟩
  let eker₁ : LinearMap.ker φ₁ ≃ₗ[𝕜] LinearMap.ker t :=
    { toFun := fun x => ⟨x.1.1, by
        have hx := congrArg Subtype.val x.2
        exact hx⟩
      invFun := fun x => ⟨⟨x.1, by
        show s (t x.1) = 0
        rw [x.2, map_zero]⟩, by
        ext
        exact x.2⟩
      left_inv := fun x => by ext; rfl
      right_inv := fun x => by ext; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hkerφ₁_fin : FiniteDimensional 𝕜 (LinearMap.ker φ₁) :=
    Module.Finite.equiv eker₁.symm
  have hquotφ₁_fin : FiniteDimensional 𝕜 (LinearMap.ker st ⧸ LinearMap.ker φ₁) :=
    Module.Finite.equiv (LinearMap.quotKerEquivOfSurjective φ₁ hφ₁_surj).symm
  have hkerST_fin : FiniteDimensional 𝕜 (LinearMap.ker st) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker φ₁)
  have hrank₁ : Module.finrank 𝕜 (LinearMap.ker st) =
      Module.finrank 𝕜 (LinearMap.ker t) + Module.finrank 𝕜 (R_T ⊓ K_S : Submodule 𝕜 Y) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ₁
    have hrange : LinearMap.range φ₁ = ⊤ := LinearMap.range_eq_top.mpr hφ₁_surj
    have hfin_range : Module.finrank 𝕜 (LinearMap.range φ₁) =
        Module.finrank 𝕜 (R_T ⊓ K_S : Submodule 𝕜 Y) := by
      rw [hrange]
      exact finrank_top 𝕜 (R_T ⊓ K_S : Submodule 𝕜 Y)
    rw [hfin_range, eker₁.finrank_eq] at h1
    omega
  -- SES 2: 0 -> R_T ⊓ K_S -> K_S -> M / R_T -> 0 via φ₂ = R_T.mkQ.domRestrict K_S
  let φ₂ : K_S →ₗ[𝕜] (Y ⧸ R_T) := R_T.mkQ.domRestrict K_S
  have hrange₂ : LinearMap.range φ₂ = M.map R_T.mkQ := by
    ext q
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨y, Submodule.mem_sup_right hy, rfl⟩
    · rintro ⟨y, hyM, rfl⟩
      rcases Submodule.mem_sup.mp hyM with ⟨y₁, hy₁, y₂, hy₂, rfl⟩
      refine ⟨⟨y₂, hy₂⟩, ?_⟩
      change R_T.mkQ y₂ = R_T.mkQ (y₁ + y₂)
      simp [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero R_T).mpr hy₁]
  let eker₂ : LinearMap.ker φ₂ ≃ₗ[𝕜] (R_T ⊓ K_S : Submodule 𝕜 Y) :=
    { toFun := fun y => ⟨y.1.1, (Submodule.Quotient.mk_eq_zero R_T).mp y.2, y.1.2⟩
      invFun := fun y => ⟨⟨y.1, y.2.2⟩, (Submodule.Quotient.mk_eq_zero R_T).mpr y.2.1⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hM_over_RT_fin : FiniteDimensional 𝕜 (M.map R_T.mkQ) := by
    rw [← hrange₂]
    exact Module.Finite.range φ₂
  have hrank₂ : Module.finrank 𝕜 (M.map R_T.mkQ) +
      Module.finrank 𝕜 (R_T ⊓ K_S : Submodule 𝕜 Y) = Module.finrank 𝕜 K_S := by
    have h2 := LinearMap.finrank_range_add_finrank_ker φ₂
    rw [hrange₂, eker₂.finrank_eq] at h2
    exact h2
  -- SES 3: (Y / R_T) / (M / R_T) ≃ Y / M
  let e₃ : ((Y ⧸ R_T) ⧸ M.map R_T.mkQ) ≃ₗ[𝕜] (Y ⧸ M) :=
    Submodule.quotientQuotientEquivQuotient R_T M le_sup_left
  have hfin_cokerT_iff : FiniteDimensional 𝕜 (Y ⧸ R_T) ↔ FiniteDimensional 𝕜 (Y ⧸ M) := by
    constructor
    · intro h
      have : FiniteDimensional 𝕜 ((Y ⧸ R_T) ⧸ M.map R_T.mkQ) := inferInstance
      exact Module.Finite.equiv e₃
    · intro h
      have : FiniteDimensional 𝕜 ((Y ⧸ R_T) ⧸ M.map R_T.mkQ) := Module.Finite.equiv e₃.symm
      exact Module.Finite.of_submodule_quotient (M.map R_T.mkQ)
  -- SES 4: Y / M ≃ R_S / R_ST and (Z / R_ST) / (R_S / R_ST) ≃ Z / R_S
  let φ₃ : Y →ₗ[𝕜] (Z ⧸ R_ST) := R_ST.mkQ.comp s
  have hker₃ : LinearMap.ker φ₃ = M := by
    ext y
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, φ₃, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, R_ST]
    constructor
    · rintro ⟨x, hx⟩
      have hsub : y - t x ∈ K_S := by
        show s (y - t x) = 0
        rw [map_sub]
        have : s (t x) = s y := hx
        rw [this, sub_self]
      have hy : y = t x + (y - t x) := by abel
      rw [hy]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ hsub
    · intro hyM
      rcases Submodule.mem_sup.mp hyM with ⟨y₁, ⟨x, rfl⟩, y₂, hy₂, rfl⟩
      refine ⟨x, ?_⟩
      change s (t x) = s (t x + y₂)
      have hsy₂ : s y₂ = 0 := hy₂
      rw [map_add, hsy₂, add_zero]
  have hrange₃ : LinearMap.range φ₃ = R_S.map R_ST.mkQ := by
    ext q
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨s y, ⟨y, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y, rfl⟩
  let e₄ : (Y ⧸ M) ≃ₗ[𝕜] (R_S.map R_ST.mkQ) :=
    (Submodule.quotEquivOfEq M (LinearMap.ker φ₃) hker₃.symm).trans
      ((LinearMap.quotKerEquivRange φ₃).trans
        (LinearEquiv.ofEq (LinearMap.range φ₃) (R_S.map R_ST.mkQ) hrange₃))
  have hRST_le_RS : R_ST ≤ R_S := by
    rintro z ⟨x, rfl⟩
    exact ⟨t x, rfl⟩
  let e₅ : ((Z ⧸ R_ST) ⧸ R_S.map R_ST.mkQ) ≃ₗ[𝕜] (Z ⧸ R_S) :=
    Submodule.quotientQuotientEquivQuotient R_ST R_S hRST_le_RS
  have hfin_cokerST_iff :
      FiniteDimensional 𝕜 (Z ⧸ R_ST) ↔
        FiniteDimensional 𝕜 (Z ⧸ R_S) ∧ FiniteDimensional 𝕜 (Y ⧸ R_T) := by
    constructor
    · intro h
      have hsub : FiniteDimensional 𝕜 (R_S.map R_ST.mkQ) := inferInstance
      have hYM : FiniteDimensional 𝕜 (Y ⧸ M) := Module.Finite.equiv e₄.symm
      have hquot : FiniteDimensional 𝕜 ((Z ⧸ R_ST) ⧸ R_S.map R_ST.mkQ) := inferInstance
      exact ⟨Module.Finite.equiv e₅, hfin_cokerT_iff.mpr hYM⟩
    · rintro ⟨hZS, hYT⟩
      have hYM : FiniteDimensional 𝕜 (Y ⧸ M) := hfin_cokerT_iff.mp hYT
      have hsub : FiniteDimensional 𝕜 (R_S.map R_ST.mkQ) := Module.Finite.equiv e₄
      have hquot : FiniteDimensional 𝕜 ((Z ⧸ R_ST) ⧸ R_S.map R_ST.mkQ) :=
        Module.Finite.equiv e₅.symm
      exact Module.Finite.of_submodule_quotient (R_S.map R_ST.mkQ)
  refine ⟨hkerST_fin, ?_⟩
  classical
  by_cases hCS : FiniteDimensional 𝕜 (Z ⧸ R_S)
  · by_cases hCT : FiniteDimensional 𝕜 (Y ⧸ R_T)
    · have hCST : FiniteDimensional 𝕜 (Z ⧸ R_ST) := hfin_cokerST_iff.mpr ⟨hCS, hCT⟩
      have hrank₃ : Module.finrank 𝕜 (Y ⧸ M) + Module.finrank 𝕜 (M.map R_T.mkQ) =
          Module.finrank 𝕜 (Y ⧸ R_T) := by
        have h3 := Submodule.finrank_quotient_add_finrank (M.map R_T.mkQ)
        rw [e₃.finrank_eq] at h3
        exact h3
      have hrank₄ : Module.finrank 𝕜 (Z ⧸ R_S) + Module.finrank 𝕜 (Y ⧸ M) =
          Module.finrank 𝕜 (Z ⧸ R_ST) := by
        have h4 := Submodule.finrank_quotient_add_finrank (R_S.map R_ST.mkQ)
        rw [e₅.finrank_eq, ← e₄.finrank_eq] at h4
        exact h4
      change (if FiniteDimensional 𝕜 (Z ⧸ R_ST) then _ else _) =
        (if FiniteDimensional 𝕜 (Z ⧸ R_S) then _ else _) +
          (if FiniteDimensional 𝕜 (Y ⧸ R_T) then _ else _)
      rw [if_pos hCST, if_pos hCS, if_pos hCT, ← WithBot.coe_add]
      congr 1
      change (Module.finrank 𝕜 (LinearMap.ker st) : ℤ) - (Module.finrank 𝕜 (Z ⧸ R_ST) : ℤ) =
        ((Module.finrank 𝕜 K_S : ℤ) - (Module.finrank 𝕜 (Z ⧸ R_S) : ℤ)) +
          ((Module.finrank 𝕜 (LinearMap.ker t) : ℤ) - (Module.finrank 𝕜 (Y ⧸ R_T) : ℤ))
      omega
    · have hCST : ¬ FiniteDimensional 𝕜 (Z ⧸ R_ST) := fun h => hCT (hfin_cokerST_iff.mp h).2
      change (if FiniteDimensional 𝕜 (Z ⧸ R_ST) then _ else _) =
        (if FiniteDimensional 𝕜 (Z ⧸ R_S) then _ else _) +
          (if FiniteDimensional 𝕜 (Y ⧸ R_T) then _ else _)
      rw [if_neg hCST, if_pos hCS, if_neg hCT, WithBot.add_bot]
  · have hCST : ¬ FiniteDimensional 𝕜 (Z ⧸ R_ST) := fun h => hCS (hfin_cokerST_iff.mp h).1
    change (if FiniteDimensional 𝕜 (Z ⧸ R_ST) then _ else _) =
      (if FiniteDimensional 𝕜 (Z ⧸ R_S) then _ else _) +
        (if FiniteDimensional 𝕜 (Y ⧸ R_T) then _ else _)
    rw [if_neg hCST, if_neg hCS, WithBot.bot_add]

end LinearAlgebraIndex

end OMA.S_mo_113790_Proof

theorem OMA.solution : type_of% @OMA.S_mo_113790.main := by
  intro 𝕜 _ X _ _ _ _ _ _ _ _ _ _ _ Y _ _ _ _ _ _ _ _ _ _ _ Z _ _ _ _ _ _ _ _ _ _ _ T S hT hS
  obtain ⟨hker, hind⟩ := OMA.S_mo_113790_Proof.ker_and_index_comp T S hT.1 hS.1
  exact ⟨⟨hker, OMA.S_mo_113790_Proof.isClosed_range_comp T S hT hS⟩, hind⟩
