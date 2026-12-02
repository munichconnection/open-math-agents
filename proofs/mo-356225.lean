import OMAStatements.S_mo_356225

namespace OMA.M_mo_356225

private abbrev G : Type := FreeGroup (Fin 2)
private abbrev R : Type := MonoidAlgebra ℤ G

private noncomputable def s (g : G) : R := MonoidAlgebra.single g 1

private lemma s_one : s 1 = 1 := rfl

private lemma s_mul (g h : G) : s (g * h) = s g * s h := by
  simp [s, MonoidAlgebra.single_mul_single]

private structure FoxElem where
  val : R
  grp : G

private lemma FoxElem.ext {x y : FoxElem} (h1 : x.val = y.val) (h2 : x.grp = y.grp) : x = y := by
  cases x; cases y; simp only at h1 h2; subst h1 h2; rfl

private noncomputable def foxOne : FoxElem := ⟨0, 1⟩
private noncomputable def foxMul (x y : FoxElem) : FoxElem := ⟨y.val + x.val * s y.grp, x.grp * y.grp⟩
private noncomputable def foxInv (x : FoxElem) : FoxElem := ⟨-x.val * s x.grp⁻¹, x.grp⁻¹⟩

private noncomputable instance : Group FoxElem where
  one := foxOne
  mul := foxMul
  inv := foxInv
  mul_assoc x y z := by
    change foxMul (foxMul x y) z = foxMul x (foxMul y z)
    apply FoxElem.ext
    · simp only [foxMul, s_mul]
      noncomm_ring
    · exact mul_assoc _ _ _
  one_mul x := by
    change foxMul foxOne x = x
    apply FoxElem.ext
    · simp only [foxMul, foxOne, zero_mul, add_zero]
    · exact one_mul _
  mul_one x := by
    change foxMul x foxOne = x
    apply FoxElem.ext
    · simp only [foxMul, foxOne, s_one, mul_one, zero_add]
    · exact mul_one _
  inv_mul_cancel x := by
    change foxMul (foxInv x) x = foxOne
    apply FoxElem.ext
    · simp only [foxMul, foxInv, foxOne, neg_mul, mul_assoc, ← s_mul, inv_mul_cancel, s_one,
        mul_one, add_neg_cancel]
    · exact inv_mul_cancel _

private noncomputable def foxHom (i : Fin 2) : G →* FoxElem :=
  FreeGroup.lift fun j => ⟨if j = i then 1 else 0, FreeGroup.of j⟩

private noncomputable def foxSnd : FoxElem →* G where
  toFun := FoxElem.grp
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma foxHom_grp (i : Fin 2) (g : G) : (foxHom i g).grp = g := by
  have hcomp : foxSnd.comp (foxHom i) = MonoidHom.id G := by
    apply FreeGroup.lift.symm.injective
    ext j
    change foxSnd (foxHom i (FreeGroup.of j)) = FreeGroup.of j
    simp [foxSnd, foxHom]
    rfl
  exact DFunLike.congr_fun hcomp g

private noncomputable def d (i : Fin 2) (g : G) : R := (foxHom i g).val

private lemma d_one (i : Fin 2) : d i 1 = 0 := by
  rw [d, (foxHom i).map_one]
  rfl

private lemma d_of (i j : Fin 2) : d i (FreeGroup.of j) = if j = i then 1 else 0 := by
  simp [d, foxHom]

private lemma d_mul (i : Fin 2) (g h : G) : d i (g * h) = d i h + d i g * s h := by
  rw [d, d, d, (foxHom i).map_mul]
  change (foxMul (foxHom i g) (foxHom i h)).val = _
  simp [foxMul, foxHom_grp]

private lemma d_inv (i : Fin 2) (g : G) : d i g⁻¹ = -d i g * s g⁻¹ := by
  have hm := d_mul i g g⁻¹
  rw [mul_inv_cancel, d_one] at hm
  have h1 : d i g⁻¹ = -(d i g * s g⁻¹) := eq_neg_of_add_eq_zero_left hm.symm
  simpa [neg_mul] using h1

private noncomputable def D (i : Fin 2) : R →+ R :=
  (Finsupp.liftAddHom fun g : G => (smulAddHom ℤ R).flip (d i g)).comp
    MonoidAlgebra.coeffAddEquiv.toAddMonoidHom

private lemma D_single (i : Fin 2) (g : G) (c : ℤ) :
    D i (MonoidAlgebra.single g c) = c • d i g := by
  change Finsupp.liftAddHom (fun g : G => (smulAddHom ℤ R).flip (d i g))
      (Finsupp.single g c) = c • d i g
  rw [Finsupp.liftAddHom_apply_single]
  rfl

private lemma D_one (i : Fin 2) : D i 1 = 0 := by
  change D i (MonoidAlgebra.single 1 1) = 0
  rw [D_single, d_one, smul_zero]

private lemma augHom_single (g : G) (c : ℤ) :
    OMA.S_mo_356225.augHom G (MonoidAlgebra.single g c) = c := by
  change (MonoidAlgebra.lift ℤ ℤ G 1) (MonoidAlgebra.single g c) = c
  simp

private lemma D_mul (i : Fin 2) (x y : R) :
    D i (x * y) = OMA.S_mo_356225.augHom G x • D i y + D i x * y := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x₁ x₂ ih₁ ih₂ =>
    simp only [add_mul, map_add, ih₁, ih₂, add_smul]
    abel
  | single g c =>
    induction y using MonoidAlgebra.induction_linear with
    | zero => simp
    | add y₁ y₂ ih₁ ih₂ =>
      simp only [mul_add, map_add, ih₁, ih₂, smul_add]
      abel
    | single h c' =>
      rw [MonoidAlgebra.single_mul_single, D_single, D_single, D_single, augHom_single, d_mul,
        smul_add]
      congr 1
      · rw [smul_smul]
      · have hs : MonoidAlgebra.single h c' = c' • s h := by
          simp [s, MonoidAlgebra.smul_single]
        rw [hs, smul_mul_assoc, mul_smul_comm, smul_smul]

private lemma D_mul_of_mem (i : Fin 2) {x : R} (hx : x ∈ OMA.S_mo_356225.augIdeal G) (y : R) :
    D i (x * y) = D i x * y := by
  have hx0 : OMA.S_mo_356225.augHom G x = 0 := hx
  rw [D_mul, hx0, zero_smul, zero_add]

private noncomputable def genA : R := s (FreeGroup.of 0) - 1
private noncomputable def genB : R := s (FreeGroup.of 1) - 1

private lemma genA_mem : genA ∈ OMA.S_mo_356225.augIdeal G := by
  change OMA.S_mo_356225.augHom G (s (FreeGroup.of 0) - 1) = 0
  rw [map_sub, map_one, s, augHom_single, sub_self]

private lemma genB_mem : genB ∈ OMA.S_mo_356225.augIdeal G := by
  change OMA.S_mo_356225.augHom G (s (FreeGroup.of 1) - 1) = 0
  rw [map_sub, map_one, s, augHom_single, sub_self]

private lemma D_zero_genA : D 0 genA = 1 := by
  rw [genA, map_sub, D_one, s, D_single, d_of]
  simp

private lemma D_zero_genB : D 0 genB = 0 := by
  rw [genB, map_sub, D_one, s, D_single, d_of]
  simp

private lemma D_one_genA : D 1 genA = 0 := by
  rw [genA, map_sub, D_one, s, D_single, d_of]
  simp

private lemma D_one_genB : D 1 genB = 1 := by
  rw [genB, map_sub, D_one, s, D_single, d_of]
  simp

private lemma sub_one_eq (g : G) : s g - 1 = genA * d 0 g + genB * d 1 g := by
  let S : Subgroup G :=
    { carrier := {g : G | s g - 1 = genA * d 0 g + genB * d 1 g}
      one_mem' := by simp [s_one, d_one]
      mul_mem' := by
        intro g₁ g₂ hg₁ hg₂
        change s g₁ - 1 = genA * d 0 g₁ + genB * d 1 g₁ at hg₁
        change s g₂ - 1 = genA * d 0 g₂ + genB * d 1 g₂ at hg₂
        change s (g₁ * g₂) - 1 = genA * d 0 (g₁ * g₂) + genB * d 1 (g₁ * g₂)
        calc s (g₁ * g₂) - 1 = (s g₁ - 1) * s g₂ + (s g₂ - 1) := by
              rw [s_mul]; noncomm_ring
          _ = (genA * d 0 g₁ + genB * d 1 g₁) * s g₂ + (genA * d 0 g₂ + genB * d 1 g₂) := by
              rw [hg₁, hg₂]
          _ = genA * d 0 (g₁ * g₂) + genB * d 1 (g₁ * g₂) := by
              rw [d_mul, d_mul]; noncomm_ring
      inv_mem' := by
        intro g₁ hg₁
        change s g₁ - 1 = genA * d 0 g₁ + genB * d 1 g₁ at hg₁
        change s g₁⁻¹ - 1 = genA * d 0 g₁⁻¹ + genB * d 1 g₁⁻¹
        calc s g₁⁻¹ - 1 = -(s g₁ - 1) * s g₁⁻¹ := by
              rw [neg_mul, sub_mul, one_mul, ← s_mul, mul_inv_cancel, s_one]
              noncomm_ring
          _ = -(genA * d 0 g₁ + genB * d 1 g₁) * s g₁⁻¹ := by rw [hg₁]
          _ = genA * d 0 g₁⁻¹ + genB * d 1 g₁⁻¹ := by
              rw [d_inv, d_inv]; noncomm_ring }
  have hgen : Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → G)) ≤ S := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · change s (FreeGroup.of 0) - 1 = genA * d 0 (FreeGroup.of 0) + genB * d 1 (FreeGroup.of 0)
      simp [genA, d_of]
    · change s (FreeGroup.of 1) - 1 = genA * d 0 (FreeGroup.of 1) + genB * d 1 (FreeGroup.of 1)
      simp [genB, d_of]
  rw [FreeGroup.closure_range_of] at hgen
  exact hgen (Subgroup.mem_top g)

private lemma aug_reconstruct {x : R} (hx : x ∈ OMA.S_mo_356225.augIdeal G) :
    x = genA * D 0 x + genB * D 1 x := by
  have hall : ∀ r : R, r - OMA.S_mo_356225.augHom G r • (1 : R) = genA * D 0 r + genB * D 1 r := by
    intro r
    induction r using MonoidAlgebra.induction_linear with
    | zero => simp
    | add r₁ r₂ ih₁ ih₂ =>
      simp only [map_add, add_smul, mul_add]
      calc (r₁ + r₂) - ((OMA.S_mo_356225.augHom G r₁ • (1 : R)) +
              (OMA.S_mo_356225.augHom G r₂ • (1 : R)))
          = (r₁ - OMA.S_mo_356225.augHom G r₁ • (1 : R)) +
              (r₂ - OMA.S_mo_356225.augHom G r₂ • (1 : R)) := by abel
        _ = (genA * D 0 r₁ + genB * D 1 r₁) + (genA * D 0 r₂ + genB * D 1 r₂) := by
              rw [ih₁, ih₂]
        _ = (genA * D 0 r₁ + genA * D 0 r₂) + (genB * D 1 r₁ + genB * D 1 r₂) := by abel
    | single g c =>
      rw [augHom_single, D_single, D_single]
      have hs : MonoidAlgebra.single g c = c • s g := by simp [s, MonoidAlgebra.smul_single]
      rw [hs, ← smul_sub, sub_one_eq g, smul_add, mul_smul_comm, mul_smul_comm]
  have hx0 : OMA.S_mo_356225.augHom G x = 0 := hx
  simpa [hx0] using hall x

private noncomputable def eI :
    (Fin 2 → R) ≃ₗ[Rᵐᵒᵖ] ↥(OMA.S_mo_356225.augIdeal G) where
  toFun p := ⟨genA * p 0 + genB * p 1,
    (OMA.S_mo_356225.augIdeal G).add_mem
      ((OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op (p 0)) genA_mem)
      ((OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op (p 1)) genB_mem)⟩
  map_add' p q := by
    apply Subtype.ext
    simp only [Pi.add_apply, AddMemClass.mk_add_mk, mul_add]
    abel
  map_smul' r p := by
    apply Subtype.ext
    change genA * (p 0 * r.unop) + genB * (p 1 * r.unop) =
      (genA * p 0 + genB * p 1) * r.unop
    noncomm_ring
  invFun x := ![D 0 x.1, D 1 x.1]
  left_inv p := by
    funext i
    fin_cases i
    · change D 0 (genA * p 0 + genB * p 1) = p 0
      rw [map_add, D_mul_of_mem 0 genA_mem, D_mul_of_mem 0 genB_mem, D_zero_genA, D_zero_genB]
      simp
    · change D 1 (genA * p 0 + genB * p 1) = p 1
      rw [map_add, D_mul_of_mem 1 genA_mem, D_mul_of_mem 1 genB_mem, D_one_genA, D_one_genB]
      simp
  right_inv x := by
    apply Subtype.ext
    exact (aug_reconstruct x.2).symm

private lemma augIdeal_fg : (OMA.S_mo_356225.augIdeal G).FG := by
  refine ⟨{genA, genB}, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro x hx
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact genA_mem
    · exact genB_mem
  · intro x hx
    rw [aug_reconstruct hx]
    refine Submodule.add_mem _ ?_ ?_
    · change MulOpposite.op (D 0 x) • genA ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
    · change MulOpposite.op (D 1 x) • genB ∈ _
      exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))

private noncomputable def J : Submodule Rᵐᵒᵖ R :=
  Submodule.span Rᵐᵒᵖ ({genA * genA, genA * genB, genB} : Set R)

private lemma J_fg : J.FG := by
  refine ⟨{genA * genA, genA * genB, genB}, ?_⟩
  simp [J]

private lemma J_le_augIdeal : J ≤ OMA.S_mo_356225.augIdeal G := by
  rw [J, Submodule.span_le]
  intro x hx
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl | rfl
  · exact (OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op genA) genA_mem
  · exact (OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op genB) genA_mem
  · exact genB_mem

private lemma D_zero_mem_augIdeal {y : R} (hy : y ∈ J) :
    D 0 y ∈ OMA.S_mo_356225.augIdeal G := by
  let M : Submodule Rᵐᵒᵖ R :=
    { carrier := {z : R | z ∈ OMA.S_mo_356225.augIdeal G ∧ D 0 z ∈ OMA.S_mo_356225.augIdeal G}
      zero_mem' := ⟨(OMA.S_mo_356225.augIdeal G).zero_mem, by simp⟩
      add_mem' := fun {u v} hu hv =>
        ⟨(OMA.S_mo_356225.augIdeal G).add_mem hu.1 hv.1,
         by change D 0 (u + v) ∈ _; rw [map_add]; exact (OMA.S_mo_356225.augIdeal G).add_mem hu.2 hv.2⟩
      smul_mem' := fun r z hz =>
        ⟨(OMA.S_mo_356225.augIdeal G).smul_mem r hz.1,
         by change D 0 (z * r.unop) ∈ _
            rw [D_mul_of_mem 0 hz.1]
            exact (OMA.S_mo_356225.augIdeal G).smul_mem r hz.2⟩ }
  have hJM : J ≤ M := by
    rw [J, Submodule.span_le]
    intro z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · refine ⟨(OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op genA) genA_mem, ?_⟩
      rw [D_mul_of_mem 0 genA_mem, D_zero_genA, one_mul]
      exact genA_mem
    · refine ⟨(OMA.S_mo_356225.augIdeal G).smul_mem (MulOpposite.op genB) genA_mem, ?_⟩
      rw [D_mul_of_mem 0 genA_mem, D_zero_genA, one_mul]
      exact genB_mem
    · refine ⟨genB_mem, ?_⟩
      rw [D_zero_genB]
      exact (OMA.S_mo_356225.augIdeal G).zero_mem
  exact (hJM hy).2

private lemma genAA_mem_J : genA * genA ∈ J :=
  Submodule.subset_span (by simp)

private lemma genAB_mem_J : genA * genB ∈ J :=
  Submodule.subset_span (by simp)

private lemma genB_mem_J : genB ∈ J :=
  Submodule.subset_span (by simp)

private noncomputable def eJ : (Fin 3 → R) ≃ₗ[Rᵐᵒᵖ] ↥J where
  toFun q := ⟨genA * genA * q 0 + genA * genB * q 1 + genB * q 2,
    J.add_mem
      (J.add_mem (J.smul_mem (MulOpposite.op (q 0)) genAA_mem_J)
        (J.smul_mem (MulOpposite.op (q 1)) genAB_mem_J))
      (J.smul_mem (MulOpposite.op (q 2)) genB_mem_J)⟩
  map_add' q₁ q₂ := by
    apply Subtype.ext
    simp only [Pi.add_apply, AddMemClass.mk_add_mk, mul_add]
    abel
  map_smul' r q := by
    apply Subtype.ext
    change genA * genA * (q 0 * r.unop) + genA * genB * (q 1 * r.unop) + genB * (q 2 * r.unop) =
      (genA * genA * q 0 + genA * genB * q 1 + genB * q 2) * r.unop
    noncomm_ring
  invFun y := ![D 0 (D 0 y.1), D 1 (D 0 y.1), D 1 y.1]
  left_inv q := by
    have hD0 : D 0 (genA * genA * q 0 + genA * genB * q 1 + genB * q 2) =
        genA * q 0 + genB * q 1 := by
      rw [map_add, map_add, mul_assoc genA genA (q 0), mul_assoc genA genB (q 1),
        D_mul_of_mem 0 genA_mem, D_mul_of_mem 0 genA_mem, D_mul_of_mem 0 genB_mem,
        D_zero_genA, D_zero_genB]
      simp
    funext i
    fin_cases i
    · change D 0 (D 0 (genA * genA * q 0 + genA * genB * q 1 + genB * q 2)) = q 0
      rw [hD0, map_add, D_mul_of_mem 0 genA_mem, D_mul_of_mem 0 genB_mem,
        D_zero_genA, D_zero_genB]
      simp
    · change D 1 (D 0 (genA * genA * q 0 + genA * genB * q 1 + genB * q 2)) = q 1
      rw [hD0, map_add, D_mul_of_mem 1 genA_mem, D_mul_of_mem 1 genB_mem,
        D_one_genA, D_one_genB]
      simp
    · change D 1 (genA * genA * q 0 + genA * genB * q 1 + genB * q 2) = q 2
      rw [map_add, map_add, mul_assoc genA genA (q 0), mul_assoc genA genB (q 1),
        D_mul_of_mem 1 genA_mem, D_mul_of_mem 1 genA_mem, D_mul_of_mem 1 genB_mem,
        D_one_genA, D_one_genB]
      simp
  right_inv y := by
    apply Subtype.ext
    have hyI : y.1 ∈ OMA.S_mo_356225.augIdeal G := J_le_augIdeal y.2
    have hDyI : D 0 y.1 ∈ OMA.S_mo_356225.augIdeal G := D_zero_mem_augIdeal y.2
    have h1 := aug_reconstruct hyI
    have h2 := aug_reconstruct hDyI
    change genA * genA * D 0 (D 0 y.1) + genA * genB * D 1 (D 0 y.1) + genB * D 1 y.1 = y.1
    conv_rhs => rw [h1, h2]
    noncomm_ring

private lemma fin_fun_sum_single (d : ℕ) (v : Fin d → R) :
    v = ∑ j : Fin d, MulOpposite.op (v j) • (Pi.single j (1 : R) : Fin d → R) := by
  funext j'
  rw [Finset.sum_apply]
  have hterm : ∀ j : Fin d,
      (MulOpposite.op (v j) • (Pi.single j (1 : R) : Fin d → R)) j' =
        if j = j' then v j' else 0 := by
    intro j
    rw [Pi.smul_apply]
    by_cases h : j = j'
    · subst h
      rw [Pi.single_eq_same, if_pos rfl]
      change (1 : R) * v j = v j
      exact one_mul (v j)
    · rw [Pi.single_eq_of_ne (Ne.symm h), smul_zero, if_neg h]
  symm
  calc (∑ j : Fin d, (MulOpposite.op (v j) • (Pi.single j (1 : R) : Fin d → R)) j')
      = ∑ j : Fin d, (if j = j' then v j' else 0) :=
        Finset.sum_congr rfl fun j _ => hterm j
    _ = v j' := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j')]

private lemma isFlatRightModule_of_linearEquiv {d : ℕ} {M : Type}
    [AddCommGroup M] [Module Rᵐᵒᵖ M] (e : (Fin d → R) ≃ₗ[Rᵐᵒᵖ] M) :
    OMA.S_mo_356225.IsFlatRightModule R M := by
  intro k m r hsum
  let q : Fin k → Fin d → R := fun i => e.symm (m i)
  refine ⟨d, fun j => e (Pi.single j 1), fun j i => q i j, ?_, ?_⟩
  · intro i
    calc m i = e (q i) := (e.apply_symm_apply (m i)).symm
      _ = ∑ j : Fin d, MulOpposite.op (q i j) • e (Pi.single j 1) := by
          conv_lhs => rw [fin_fun_sum_single d (q i)]
          rw [map_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_smul]
  · intro j
    have hqsum : ∑ i : Fin k, MulOpposite.op (r i) • q i = 0 := by
      change ∑ i : Fin k, MulOpposite.op (r i) • e.symm (m i) = 0
      simp_rw [← map_smul, ← map_sum, hsum, map_zero]
    have hcoord := congrFun hqsum j
    change (∑ i : Fin k, MulOpposite.op (r i) • q i) j = 0 at hcoord
    rw [Finset.sum_apply] at hcoord
    exact hcoord

private noncomputable def augQHom : Rᵐᵒᵖ →+* ℚ where
  toFun r := (OMA.S_mo_356225.augHom G r.unop : ℚ)
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]
  map_zero' := by simp
  map_add' x y := by simp

private noncomputable instance : Module Rᵐᵒᵖ ℚ := Module.compHom ℚ augQHom

private instance : SMulCommClass ℚ Rᵐᵒᵖ ℚ where
  smul_comm c r x := by
    change c * (augQHom r * x) = augQHom r * (c * x)
    ring

private noncomputable def dualMap {A B : Type} [AddCommGroup A] [Module Rᵐᵒᵖ A]
    [AddCommGroup B] [Module Rᵐᵒᵖ B] (f : A →ₗ[Rᵐᵒᵖ] B) :
    (B →ₗ[Rᵐᵒᵖ] ℚ) →ₗ[ℚ] (A →ₗ[Rᵐᵒᵖ] ℚ) where
  toFun g := g.comp f
  map_add' g₁ g₂ := by apply LinearMap.ext; intro x; simp
  map_smul' c g := by apply LinearMap.ext; intro x; simp

private noncomputable def homFinEquiv (d : ℕ) :
    ((Fin d → R) →ₗ[Rᵐᵒᵖ] ℚ) ≃ₗ[ℚ] (Fin d → ℚ) where
  toFun f j := f (Pi.single j 1)
  map_add' f₁ f₂ := rfl
  map_smul' c f := rfl
  invFun v :=
    { toFun := fun p => ∑ j : Fin d, (OMA.S_mo_356225.augHom G (p j) : ℚ) * v j
      map_add' := fun p₁ p₂ => by
        simp only [Pi.add_apply, map_add, Int.cast_add, add_mul, Finset.sum_add_distrib]
      map_smul' := fun r p => by
        change ∑ j : Fin d, (OMA.S_mo_356225.augHom G (p j * r.unop) : ℚ) * v j =
          (OMA.S_mo_356225.augHom G r.unop : ℚ) *
            ∑ j : Fin d, (OMA.S_mo_356225.augHom G (p j) : ℚ) * v j
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [map_mul, Int.cast_mul]
        ring }
  left_inv f := by
    apply LinearMap.ext
    intro p
    change (∑ j : Fin d, (OMA.S_mo_356225.augHom G (p j) : ℚ) * f (Pi.single j 1)) = f p
    conv_rhs => rw [fin_fun_sum_single d p, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [f.map_smul]
    rfl
  right_inv v := by
    funext j
    change (∑ i : Fin d,
        (OMA.S_mo_356225.augHom G ((Pi.single j (1 : R) : Fin d → R) i) : ℚ) * v i) = v j
    have hterm : ∀ i : Fin d,
        (OMA.S_mo_356225.augHom G ((Pi.single j (1 : R) : Fin d → R) i) : ℚ) * v i =
          if i = j then v j else 0 := by
      intro i
      by_cases h : i = j
      · subst h
        rw [Pi.single_eq_same, map_one, Int.cast_one, one_mul, if_pos rfl]
      · rw [Pi.single_eq_of_ne h, map_zero, Int.cast_zero, zero_mul, if_neg h]
    calc (∑ i : Fin d,
            (OMA.S_mo_356225.augHom G ((Pi.single j (1 : R) : Fin d → R) i) : ℚ) * v i)
        = ∑ i : Fin d, (if i = j then v j else 0) :=
          Finset.sum_congr rfl fun i _ => hterm i
      _ = v j := by rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ j)]

end OMA.M_mo_356225

open OMA.M_mo_356225 in
theorem OMA.solution : type_of% @OMA.S_mo_356225.main := by
  intro hall
  obtain ⟨L, _, _, ⟨e⟩⟩ := hall G J
    (isFlatRightModule_of_linearEquiv eI) augIdeal_fg
    (isFlatRightModule_of_linearEquiv eJ) J_fg
  let ι : ↥J →ₗ[Rᵐᵒᵖ] ↥(OMA.S_mo_356225.augIdeal G) :=
    e.toLinearMap.comp (LinearMap.inl Rᵐᵒᵖ ↥J ↥L)
  let π : ↥(OMA.S_mo_356225.augIdeal G) →ₗ[Rᵐᵒᵖ] ↥J :=
    (LinearMap.fst Rᵐᵒᵖ ↥J ↥L).comp e.symm.toLinearMap
  have hcomp : π.comp ι = LinearMap.id := by
    apply LinearMap.ext
    intro y
    simp [ι, π]
  have hsurj_dual : Function.Surjective (dualMap ι) := by
    intro g
    refine ⟨dualMap π g, ?_⟩
    apply LinearMap.ext
    intro y
    change g (π (ι y)) = g y
    have hy : π (ι y) = y := DFunLike.congr_fun hcomp y
    rw [hy]
  let equivI : ((Fin 2 → R) →ₗ[Rᵐᵒᵖ] ℚ) ≃ₗ[ℚ] (↥(OMA.S_mo_356225.augIdeal G) →ₗ[Rᵐᵒᵖ] ℚ) :=
    { toFun := fun f => f.comp eI.symm.toLinearMap
      map_add' := fun f₁ f₂ => by apply LinearMap.ext; intro x; simp
      map_smul' := fun c f => by apply LinearMap.ext; intro x; simp
      invFun := fun g => g.comp eI.toLinearMap
      left_inv := fun f => by apply LinearMap.ext; intro p; simp
      right_inv := fun g => by apply LinearMap.ext; intro x; simp }
  let equiv2 : (Fin 2 → ℚ) ≃ₗ[ℚ] (↥(OMA.S_mo_356225.augIdeal G) →ₗ[Rᵐᵒᵖ] ℚ) :=
    (homFinEquiv 2).symm.trans equivI
  let equivJ : (↥J →ₗ[Rᵐᵒᵖ] ℚ) ≃ₗ[ℚ] ((Fin 3 → R) →ₗ[Rᵐᵒᵖ] ℚ) :=
    { toFun := fun g => g.comp eJ.toLinearMap
      map_add' := fun g₁ g₂ => by apply LinearMap.ext; intro q; simp
      map_smul' := fun c g => by apply LinearMap.ext; intro q; simp
      invFun := fun f => f.comp eJ.symm.toLinearMap
      left_inv := fun g => by apply LinearMap.ext; intro y; simp
      right_inv := fun f => by apply LinearMap.ext; intro q; simp }
  let equiv3 : (↥J →ₗ[Rᵐᵒᵖ] ℚ) ≃ₗ[ℚ] (Fin 3 → ℚ) :=
    equivJ.trans (homFinEquiv 3)
  let T : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 3 → ℚ) :=
    equiv3.toLinearMap.comp ((dualMap ι).comp equiv2.toLinearMap)
  have hT_surj : Function.Surjective T :=
    equiv3.surjective.comp (hsurj_dual.comp equiv2.surjective)
  have hle : Module.finrank ℚ (Fin 3 → ℚ) ≤ Module.finrank ℚ (Fin 2 → ℚ) :=
    LinearMap.finrank_le_finrank_of_surjective hT_surj
  simp at hle
