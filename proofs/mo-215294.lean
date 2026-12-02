import OMAStatements.S_mo_215294

open OMA.S_mo_215294
open MvPolynomial

namespace ProofMo215294

section Helpers

variable {k : Type} [Field k] {n : ℕ}

private lemma hc_eq_zero_of_isHomogeneous_ne {p : MvPolynomial (Fin n) k} {m d : ℕ}
    (hp : IsHomogeneous p m) (hmd : m ≠ d) :
    homogeneousComponent d p = 0 := by
  rw [homogeneousComponent_of_mem hp, if_neg hmd.symm]

private lemma isHomogeneous_of_mem {p : MvPolynomial (Fin n) k} {d : ℕ}
    (hp : p ∈ homogeneousSubmodule (Fin n) k d) :
    IsHomogeneous p d :=
  (mem_homogeneousSubmodule d p).mp hp

private lemma hc_self_of_mem {p : MvPolynomial (Fin n) k} {d : ℕ}
    (hp : p ∈ homogeneousSubmodule (Fin n) k d) :
    homogeneousComponent d p = p :=
  homogeneousComponent_eq_self (isHomogeneous_of_mem hp)

private lemma sum_hc_ge (p : MvPolynomial (Fin n) k) {N : ℕ} (hN : p.totalDegree ≤ N) :
    ∑ i ∈ Finset.range (N + 1), homogeneousComponent i p = p := by
  conv_rhs => rw [← sum_homogeneousComponent p]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN))
  intro i _ hi
  rw [Finset.mem_range, not_lt] at hi
  exact homogeneousComponent_eq_zero i p hi

private lemma hc_mul_eq (p r : MvPolynomial (Fin n) k) (d : ℕ) :
    homogeneousComponent d (p * r) =
      ∑ i ∈ Finset.range (d + 1), homogeneousComponent i p * homogeneousComponent (d - i) r := by
  set N := max p.totalDegree r.totalDegree + d
  have hp : ∑ i ∈ Finset.range (N + 1), homogeneousComponent i p = p :=
    sum_hc_ge p (le_trans (le_max_left _ _) (Nat.le_add_right _ _))
  have hr : ∑ j ∈ Finset.range (N + 1), homogeneousComponent j r = r :=
    sum_hc_ge r (le_trans (le_max_right _ _) (Nat.le_add_right _ _))
  have hprod : p * r =
      ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
        homogeneousComponent i p * homogeneousComponent j r := by
    calc
      p * r = (∑ i ∈ Finset.range (N + 1), homogeneousComponent i p) *
          (∑ j ∈ Finset.range (N + 1), homogeneousComponent j r) := by rw [hp, hr]
      _ = ∑ i ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
            homogeneousComponent i p * homogeneousComponent j r := by
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum]
  rw [hprod, map_sum]
  have hterm :
      ∀ i j : ℕ,
        homogeneousComponent d (homogeneousComponent i p * homogeneousComponent j r) =
          if i + j = d then homogeneousComponent i p * homogeneousComponent j r else 0 := by
    intro i j
    have hhom : IsHomogeneous (homogeneousComponent i p * homogeneousComponent j r) (i + j) :=
      (homogeneousComponent_isHomogeneous i p).mul (homogeneousComponent_isHomogeneous j r)
    split_ifs with h
    · subst h
      exact homogeneousComponent_eq_self hhom
    · exact hc_eq_zero_of_isHomogeneous_ne hhom h
  simp_rw [map_sum, hterm]
  have hinner : ∀ i ∈ Finset.range (N + 1),
      (∑ j ∈ Finset.range (N + 1),
        if i + j = d then homogeneousComponent i p * homogeneousComponent j r else 0) =
      if i ≤ d then homogeneousComponent i p * homogeneousComponent (d - i) r else 0 := by
    intro i _
    split_ifs with hid
    · rw [Finset.sum_eq_single (d - i)]
      · rw [if_pos (by omega)]
      · intro j _ hji
        rw [if_neg (by omega)]
      · intro hmem
        rw [Finset.mem_range] at hmem
        omega
    · apply Finset.sum_eq_zero
      intro j _
      rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

private lemma hc_zero_eq_smul_one (p : MvPolynomial (Fin n) k) :
    homogeneousComponent 0 p = (p.coeff 0) • (1 : MvPolynomial (Fin n) k) := by
  rw [homogeneousComponent_zero, Algebra.smul_def, mul_one, algebraMap_eq]

private lemma ideal_graded_and_zero
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0}) :
    (∀ r ∈ I, ∀ d : ℕ, homogeneousComponent d r ∈ I) ∧
      (∀ r ∈ I, homogeneousComponent 0 r = 0) := by
  subst hI
  set S : Set (MvPolynomial (Fin n) k) := {a | a ∈ A ∧ homogeneousComponent 0 a = 0}
  have hS_hc : ∀ a ∈ S, ∀ d : ℕ, homogeneousComponent d a ∈ Ideal.span S := by
    intro a ha d
    rcases ha with ⟨haA, ha0⟩
    by_cases hd : d = 0
    · subst hd
      rw [ha0]
      exact Ideal.zero_mem _
    · apply Ideal.subset_span
      refine ⟨hA_graded a haA d, ?_⟩
      exact hc_eq_zero_of_isHomogeneous_ne (homogeneousComponent_isHomogeneous d a) hd
  have hmain : ∀ r ∈ Ideal.span S,
      (∀ d : ℕ, homogeneousComponent d r ∈ Ideal.span S) ∧ homogeneousComponent 0 r = 0 := by
    intro r hr
    induction hr using Submodule.span_induction with
    | mem x hx =>
        exact ⟨hS_hc x hx, hx.2⟩
    | zero =>
        exact ⟨fun _ => by simp, by simp⟩
    | add x y _ _ ihx ihy =>
        refine ⟨fun d => ?_, ?_⟩
        · rw [map_add]
          exact Ideal.add_mem _ (ihx.1 d) (ihy.1 d)
        · rw [map_add, ihx.2, ihy.2, add_zero]
    | smul p x _ ihx =>
        change (∀ d : ℕ, homogeneousComponent d (p * x) ∈ Ideal.span S) ∧
          homogeneousComponent 0 (p * x) = 0
        refine ⟨fun d => ?_, ?_⟩
        · rw [hc_mul_eq]
          apply Ideal.sum_mem
          intro i _
          exact Ideal.mul_mem_left _ _ (ihx.1 (d - i))
        · rw [hc_mul_eq]
          simp [ihx.2]
  exact ⟨fun r hr d => (hmain r hr).1 d, fun r hr => (hmain r hr).2⟩

private lemma one_mem_H
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI0 : ∀ r ∈ I, homogeneousComponent 0 r = 0)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H) :
    (1 : MvPolynomial (Fin n) k) ∈ H := by
  have h1 : (1 : MvPolynomial (Fin n) k) ∈ I.restrictScalars k ⊔ H := by
    rw [hRH.sup_eq_top]
    exact Submodule.mem_top
  rcases Submodule.mem_sup.mp h1 with ⟨u, huI, h, hhH, huh⟩
  have hc1 : homogeneousComponent 0 (1 : MvPolynomial (Fin n) k) = 1 :=
    homogeneousComponent_eq_self (isHomogeneous_one (Fin n) k)
  have hcu : homogeneousComponent 0 u = 0 := hI0 u huI
  have hEq : (1 : MvPolynomial (Fin n) k) = homogeneousComponent 0 h := by
    calc
      (1 : MvPolynomial (Fin n) k) = homogeneousComponent 0 1 := hc1.symm
      _ = homogeneousComponent 0 (u + h) := by rw [huh]
      _ = homogeneousComponent 0 u + homogeneousComponent 0 h := map_add _ _ _
      _ = homogeneousComponent 0 h := by rw [hcu, zero_add]
  rw [hEq]
  exact hH_graded h hhH 0

private noncomputable def quotEquivHDeg
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI_graded : ∀ r ∈ I, ∀ d : ℕ, homogeneousComponent d r ∈ I)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H)
    (d : ℕ) :
    ((homogeneousSubmodule (Fin n) k d) ⧸
        ((I.restrictScalars k).comap (homogeneousSubmodule (Fin n) k d).subtype)) ≃ₗ[k]
      ↥(H ⊓ homogeneousSubmodule (Fin n) k d) := by
  let R_d := homogeneousSubmodule (Fin n) k d
  let I_d := (I.restrictScalars k).comap R_d.subtype
  let H_d := H.comap R_d.subtype
  let f : H_d →ₗ[k] (R_d ⧸ I_d) := I_d.mkQ.comp H_d.subtype
  have hfbij : Function.Bijective f := by
    constructor
    · intro ⟨⟨x, hxR⟩, hxH⟩ ⟨⟨y, hyR⟩, hyH⟩ hxy
      change Submodule.Quotient.mk (p := I_d) ⟨x, hxR⟩ = Submodule.Quotient.mk (p := I_d) ⟨y, hyR⟩ at hxy
      rw [Submodule.Quotient.eq] at hxy
      have hxmy_I : x - y ∈ I := hxy
      have hxmy_bot : x - y ∈ (I.restrictScalars k) ⊓ H :=
        ⟨hxmy_I, H.sub_mem hxH hyH⟩
      rw [hRH.inf_eq_bot, Submodule.mem_bot, sub_eq_zero] at hxmy_bot
      subst hxmy_bot
      rfl
    · intro q
      rcases I_d.mkQ_surjective q with ⟨r, rfl⟩
      have hsup : r.1 ∈ I.restrictScalars k ⊔ H := by
        rw [hRH.sup_eq_top]; exact Submodule.mem_top
      rcases Submodule.mem_sup.mp hsup with ⟨u, huI, h, hhH, huh⟩
      refine ⟨⟨⟨homogeneousComponent d h, homogeneousComponent_mem d h⟩,
        show ⟨homogeneousComponent d h, homogeneousComponent_mem d h⟩ ∈ H_d from hH_graded h hhH d⟩, ?_⟩
      change Submodule.Quotient.mk (p := I_d) ⟨homogeneousComponent d h, homogeneousComponent_mem d h⟩ =
        Submodule.Quotient.mk (p := I_d) r
      rw [Submodule.Quotient.eq]
      change homogeneousComponent d h - r.1 ∈ I
      have heq : homogeneousComponent d h - r.1 = -homogeneousComponent d u := by
        have hr_hc : r.1 = homogeneousComponent d u + homogeneousComponent d h := by
          rw [← map_add, huh, hc_self_of_mem r.2]
        rw [hr_hc]
        abel
      rw [heq]
      exact I.neg_mem (hI_graded u huI d)
  have e1 : (R_d ⧸ I_d) ≃ₗ[k] H_d := (LinearEquiv.ofBijective f hfbij).symm
  have e2 : H_d ≃ₗ[k] ↥(H ⊓ R_d) :=
    { toFun := fun ⟨⟨x, hxR⟩, hxH⟩ => ⟨x, hxH, hxR⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨x, hxH, hxR⟩ => ⟨⟨x, hxR⟩, hxH⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  exact e1.trans e2

private noncomputable def leftMulA
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (a : A) :
    TensorProduct k A H →ₗ[k] TensorProduct k A H :=
  TensorProduct.map
    { toFun := fun b => a * b
      map_add' := fun x y => mul_add a x y
      map_smul' := fun c x => by simp }
    LinearMap.id

private lemma leftMulA_tmul
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (a b : A) (h : H) :
    leftMulA A H a (b ⊗ₜ[k] h) = (a * b) ⊗ₜ[k] h :=
  rfl

private lemma leftMulA_add_left
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (a b : A) (x : TensorProduct k A H) :
    leftMulA A H (a + b) x = leftMulA A H a x + leftMulA A H b x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c h => simp [leftMulA_tmul, add_mul, TensorProduct.add_tmul]
  | add u v ihu ihv => simp only [map_add, ihu, ihv]; abel

private lemma leftMulA_sum_left
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    {ι : Type*} (s : Finset ι) (f : ι → A) (x : TensorProduct k A H) :
    leftMulA A H (∑ i ∈ s, f i) x = ∑ i ∈ s, leftMulA A H (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp only [Finset.sum_empty]
      induction x using TensorProduct.induction_on with
      | zero => simp
      | tmul c h => simp [leftMulA_tmul]
      | add u v ihu ihv => simp [map_add, ihu, ihv]
  | insert a s has ih =>
      rw [Finset.sum_insert has, Finset.sum_insert has, leftMulA_add_left, ih]

set_option synthInstance.maxHeartbeats 100000 in
private lemma smul_eq_leftMulA
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (a : A) (x : TensorProduct k A H) :
    (a • x : TensorProduct k A H) = leftMulA A H a x := by
  induction x using TensorProduct.induction_on with
  | zero => simp only [smul_zero, map_zero]
  | tmul b h =>
      change (a • b) ⊗ₜ[k] h = (a * b) ⊗ₜ[k] h
      rw [smul_eq_mul]
  | add u v ihu ihv => simp only [smul_add, map_add, ihu, ihv]

private lemma mulTensorMap_leftMulA
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (a : A) (x : TensorProduct k A H) :
    mulTensorMap A H (leftMulA A H a x) = (a : MvPolynomial (Fin n) k) * mulTensorMap A H x := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul b h =>
      rw [leftMulA_tmul]
      simp [mulTensorMap, mul_assoc]
  | add x y ihx ihy =>
      simp [map_add, ihx, ihy, mul_add]

private lemma mulTensorMap_surjective
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H) :
    Function.Surjective (mulTensorMap A H) := by
  have hIg := ideal_graded_and_zero A hA_graded I hI
  have h1H : (1 : MvPolynomial (Fin n) k) ∈ H := one_mem_H I hIg.2 H hH_graded hRH
  have hdeg : ∀ d : ℕ, ∀ r ∈ homogeneousSubmodule (Fin n) k d,
      r ∈ LinearMap.range (mulTensorMap A H) := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro r hrR
        have hsup : r ∈ I.restrictScalars k ⊔ H := by
          rw [hRH.sup_eq_top]; exact Submodule.mem_top
        rcases Submodule.mem_sup.mp hsup with ⟨u, huI, h, hhH, huh⟩
        have hr_eq : r = homogeneousComponent d u + homogeneousComponent d h := by
          rw [← map_add, huh, hc_self_of_mem hrR]
        rw [hr_eq]
        apply Submodule.add_mem
        · rw [hI] at huI
          rcases Submodule.mem_span_set.mp huI with ⟨c, hc_supp, rfl⟩
          rw [Finsupp.sum, map_sum]
          apply Submodule.sum_mem
          intro a ha
          have haS := hc_supp (Finset.mem_coe.mpr ha)
          rcases haS with ⟨haA, ha0⟩
          change homogeneousComponent d (c a * a) ∈ LinearMap.range (mulTensorMap A H)
          rw [hc_mul_eq]
          apply Submodule.sum_mem
          intro i hi
          rw [Finset.mem_range] at hi
          by_cases hid : i = d
          · subst hid
            simp [ha0]
          · have hi_lt : i < d := by omega
            have hp_in := ih i hi_lt (homogeneousComponent i (c a))
              (homogeneousComponent_mem i (c a))
            rcases hp_in with ⟨x, hx⟩
            refine ⟨leftMulA A H ⟨homogeneousComponent (d - i) a, hA_graded a haA (d - i)⟩ x, ?_⟩
            rw [mulTensorMap_leftMulA, hx, mul_comm]
        · refine ⟨1 ⊗ₜ[k] ⟨homogeneousComponent d h, hH_graded h hhH d⟩, ?_⟩
          simp [mulTensorMap]
  intro r
  have hr_sum : r = ∑ d ∈ Finset.range (r.totalDegree + 1), homogeneousComponent d r :=
    (sum_homogeneousComponent r).symm
  have hr_mem : r ∈ LinearMap.range (mulTensorMap A H) := by
    rw [hr_sum]
    apply Submodule.sum_mem
    intro d _
    exact hdeg d (homogeneousComponent d r) (homogeneousComponent_mem d r)
  exact hr_mem

private abbrev DegTensor
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) : Type :=
  ∀ i : Fin (d + 1),
    TensorProduct k
      ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1)
      ↥(H ⊓ homogeneousSubmodule (Fin n) k (d - i.1))

private noncomputable def degTermToTensor
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) (i : Fin (d + 1)) :
    TensorProduct k
        ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1)
        ↥(H ⊓ homogeneousSubmodule (Fin n) k (d - i.1)) →ₗ[k]
      TensorProduct k A H :=
  TensorProduct.map
    { toFun := fun a => ⟨a.1, a.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    { toFun := fun h => ⟨h.1, h.2.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private noncomputable def degIncl
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) :
    DegTensor A H d →ₗ[k] TensorProduct k A H :=
  ∑ i : Fin (d + 1), (degTermToTensor A H d i).comp (LinearMap.proj i)

private noncomputable def projA
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (i : ℕ) :
    A →ₗ[k] ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) :=
  { toFun := fun a => ⟨homogeneousComponent i (a : MvPolynomial (Fin n) k),
      hA_graded a.1 a.2 i, homogeneousComponent_mem i a.1⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun c _ => Subtype.ext (map_smul _ c _) }

private noncomputable def projH
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (j : ℕ) :
    H →ₗ[k] ↥(H ⊓ homogeneousSubmodule (Fin n) k j) :=
  { toFun := fun h => ⟨homogeneousComponent j (h : MvPolynomial (Fin n) k),
      hH_graded h.1 h.2 j, homogeneousComponent_mem j h.1⟩
    map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
    map_smul' := fun c _ => Subtype.ext (map_smul _ c _) }

private noncomputable def projDegTerm
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (i j : ℕ) :
    TensorProduct k A H →ₗ[k]
      TensorProduct k
        ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i)
        ↥(H ⊓ homogeneousSubmodule (Fin n) k j) :=
  TensorProduct.map (projA A hA_graded i) (projH H hH_graded j)

private noncomputable def degProj
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (d : ℕ) :
    TensorProduct k A H →ₗ[k] DegTensor A H d :=
  LinearMap.pi (fun i : Fin (d + 1) => projDegTerm A hA_graded H hH_graded i.1 (d - i.1))

private lemma degProj_degIncl
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (d : ℕ) (x : DegTensor A H d) :
    degProj A hA_graded H hH_graded d (degIncl A H d x) = x := by
  ext1 i
  simp only [degProj, LinearMap.pi_apply, degIncl, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.proj_apply, map_sum]
  rw [Finset.sum_eq_single i]
  · induction x i using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
        change projDegTerm A hA_graded H hH_graded i.1 (d - i.1)
          (degTermToTensor A H d i (a ⊗ₜ[k] h)) = a ⊗ₜ[k] h
        simp only [projDegTerm, degTermToTensor, TensorProduct.map_tmul, LinearMap.coe_mk,
          AddHom.coe_mk]
        congr 1
        · ext1; exact hc_self_of_mem a.2.2
        · ext1; exact hc_self_of_mem h.2.2
    | add u v ihu ihv =>
        simp [map_add, ihu, ihv]
  · intro j _ hji
    induction x j using TensorProduct.induction_on with
    | zero => simp
    | tmul a h =>
        change projDegTerm A hA_graded H hH_graded i.1 (d - i.1)
          (degTermToTensor A H d j (a ⊗ₜ[k] h)) = 0
        simp only [projDegTerm, degTermToTensor, TensorProduct.map_tmul, LinearMap.coe_mk,
          AddHom.coe_mk]
        have hne : j.1 ≠ i.1 := fun h => hji (Fin.ext h)
        have hzero : projA A hA_graded i.1 ⟨a.1, a.2.1⟩ = 0 := by
          ext1
          exact hc_eq_zero_of_isHomogeneous_ne (isHomogeneous_of_mem a.2.2) hne
        rw [hzero, TensorProduct.zero_tmul]
    | add u v ihu ihv =>
        simp [map_add, ihu, ihv]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma degMul_mem
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) (x : DegTensor A H d) :
    mulTensorMap A H (degIncl A H d x) ∈ homogeneousSubmodule (Fin n) k d := by
  simp only [degIncl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum]
  apply Submodule.sum_mem
  intro i _
  induction x i using TensorProduct.induction_on with
  | zero => simp
  | tmul a h =>
      simp only [degTermToTensor, TensorProduct.map_tmul, mulTensorMap, TensorProduct.lift.tmul,
        LinearMap.mk₂_apply]
      rw [mem_homogeneousSubmodule]
      have hid : i.1 + (d - i.1) = d := Nat.add_sub_of_le (Nat.lt_succ_iff.mp i.2)
      have hhom := (isHomogeneous_of_mem a.2.2).mul (isHomogeneous_of_mem h.2.2)
      rw [hid] at hhom
      exact hhom
  | add u v ihu ihv =>
      simp [map_add]
      exact Submodule.add_mem _ ihu ihv

private noncomputable def degMulMap
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) :
    DegTensor A H d →ₗ[k] homogeneousSubmodule (Fin n) k d :=
  { toFun := fun x => ⟨mulTensorMap A H (degIncl A H d x), degMul_mem A H d x⟩
    map_add' := fun x y => Subtype.ext (by simp [map_add])
    map_smul' := fun c x => Subtype.ext (by simp [map_smul]) }

private lemma tensor_deg_decomp_hom
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    {i j : ℕ} (a : A) (h : H)
    (ha : IsHomogeneous (a : MvPolynomial (Fin n) k) i)
    (hh : IsHomogeneous (h : MvPolynomial (Fin n) k) j) :
    (∀ d : ℕ, d ≠ i + j → degProj A hA_graded H hH_graded d (a ⊗ₜ[k] h) = 0) ∧
      degIncl A H (i + j) (degProj A hA_graded H hH_graded (i + j) (a ⊗ₜ[k] h)) = a ⊗ₜ[k] h := by
  constructor
  · intro d hd
    ext1 r
    simp only [degProj, LinearMap.pi_apply, Pi.zero_apply, projDegTerm, TensorProduct.map_tmul]
    by_cases hri : r.1 = i
    · have hne : j ≠ d - r.1 := by omega
      have hzero : projH H hH_graded (d - r.1) h = 0 := by
        ext1; exact hc_eq_zero_of_isHomogeneous_ne hh hne
      rw [hzero, TensorProduct.tmul_zero]
    · have hzero : projA A hA_graded r.1 a = 0 := by
        ext1; exact hc_eq_zero_of_isHomogeneous_ne ha (Ne.symm hri)
      rw [hzero, TensorProduct.zero_tmul]
  · simp only [degIncl, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply,
      degProj, LinearMap.pi_apply]
    let r₀ : Fin (i + j + 1) := ⟨i, by omega⟩
    rw [Finset.sum_eq_single r₀]
    · simp only [projDegTerm, degTermToTensor, TensorProduct.map_tmul]
      congr 1
      · ext1; exact homogeneousComponent_eq_self ha
      · ext1
        have hsub : i + j - i = j := by omega
        change homogeneousComponent (i + j - i) h.1 = h.1
        rw [hsub]
        exact homogeneousComponent_eq_self hh
    · intro r _ hr
      have hne : r.1 ≠ i := fun h => hr (Fin.ext h)
      have hzero : projA A hA_graded r.1 a = 0 := by
        ext1; exact hc_eq_zero_of_isHomogeneous_ne ha (Ne.symm hne)
      simp [projDegTerm, hzero]
    · intro hr
      exact absurd (Finset.mem_univ r₀) hr

private lemma tensor_sum_projDegTerm
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (x : TensorProduct k A H) :
    ∃ M : ℕ,
      (∀ d > M, degProj A hA_graded H hH_graded d x = 0) ∧
      x = ∑ d ∈ Finset.range (M + 1),
        degIncl A H d (degProj A hA_graded H hH_graded d x) := by
  induction x using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, fun _ _ => by simp, by simp⟩
  | tmul a h =>
      set da := (a : MvPolynomial (Fin n) k).totalDegree
      set dh := (h : MvPolynomial (Fin n) k).totalDegree
      refine ⟨da + dh, ?_⟩
      have ha_A : a = ∑ i ∈ Finset.range (da + 1),
          (⟨homogeneousComponent i a.1, hA_graded a.1 a.2 i⟩ : A) := by
        ext1
        simpa using (sum_homogeneousComponent a.1).symm
      have hh_H : h = ∑ j ∈ Finset.range (dh + 1),
          (⟨homogeneousComponent j h.1, hH_graded h.1 h.2 j⟩ : H) := by
        ext1
        simpa using (sum_homogeneousComponent h.1).symm
      have hterm : ∀ i ∈ Finset.range (da + 1), ∀ j ∈ Finset.range (dh + 1),
          let aᵢ : A := ⟨homogeneousComponent i a.1, hA_graded a.1 a.2 i⟩
          let hⱼ : H := ⟨homogeneousComponent j h.1, hH_graded h.1 h.2 j⟩
          (∀ d > da + dh, degProj A hA_graded H hH_graded d (aᵢ ⊗ₜ[k] hⱼ) = 0) ∧
          aᵢ ⊗ₜ[k] hⱼ = ∑ d ∈ Finset.range (da + dh + 1),
            degIncl A H d (degProj A hA_graded H hH_graded d (aᵢ ⊗ₜ[k] hⱼ)) := by
        intro i hi j hj aᵢ hⱼ
        rw [Finset.mem_range] at hi hj
        have hdecomp := tensor_deg_decomp_hom A hA_graded H hH_graded aᵢ hⱼ
          (homogeneousComponent_isHomogeneous i a.1)
          (homogeneousComponent_isHomogeneous j h.1)
        constructor
        · intro d hd
          exact hdecomp.1 d (by omega)
        · symm
          rw [Finset.sum_eq_single (i + j)]
          · exact hdecomp.2
          · intro d _ hd
            rw [hdecomp.1 d hd, map_zero]
          · intro hmem
            rw [Finset.mem_range] at hmem
            omega
      have hprod : a ⊗ₜ[k] h = ∑ i ∈ Finset.range (da + 1), ∑ j ∈ Finset.range (dh + 1),
          (⟨homogeneousComponent i a.1, hA_graded a.1 a.2 i⟩ : A) ⊗ₜ[k]
            (⟨homogeneousComponent j h.1, hH_graded h.1 h.2 j⟩ : H) := by
        conv_lhs => rw [ha_A, hh_H, TensorProduct.sum_tmul]
        simp_rw [TensorProduct.tmul_sum]
      constructor
      · intro d hd
        rw [hprod, map_sum]
        apply Finset.sum_eq_zero
        intro i hi
        rw [map_sum]
        apply Finset.sum_eq_zero
        intro j hj
        exact (hterm i hi j hj).1 d hd
      · conv_lhs => rw [hprod]
        calc
          ∑ i ∈ Finset.range (da + 1), ∑ j ∈ Finset.range (dh + 1),
              (⟨homogeneousComponent i a.1, hA_graded a.1 a.2 i⟩ : A) ⊗ₜ[k]
                (⟨homogeneousComponent j h.1, hH_graded h.1 h.2 j⟩ : H)
              = ∑ i ∈ Finset.range (da + 1), ∑ j ∈ Finset.range (dh + 1),
                  ∑ d ∈ Finset.range (da + dh + 1),
                    degIncl A H d (degProj A hA_graded H hH_graded d
                      ((⟨homogeneousComponent i a.1, hA_graded a.1 a.2 i⟩ : A) ⊗ₜ[k]
                        (⟨homogeneousComponent j h.1, hH_graded h.1 h.2 j⟩ : H))) := by
            apply Finset.sum_congr rfl
            intro i hi
            apply Finset.sum_congr rfl
            intro j hj
            exact (hterm i hi j hj).2
          _ = ∑ d ∈ Finset.range (da + dh + 1),
                degIncl A H d (degProj A hA_graded H hH_graded d (a ⊗ₜ[k] h)) := by
            simp_rw [Finset.sum_comm (s := Finset.range (dh + 1))]
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl
            intro d _
            simp_rw [← map_sum]
            rw [← hprod]
  | add x y ihx ihy =>
      rcases ihx with ⟨Mx, hx0, hxs⟩
      rcases ihy with ⟨My, hy0, hys⟩
      refine ⟨max Mx My, ?_, ?_⟩
      · intro d hd
        rw [map_add, hx0 d (lt_of_le_of_lt (le_max_left _ _) hd),
          hy0 d (lt_of_le_of_lt (le_max_right _ _) hd), add_zero]
      · have hxM : x = ∑ d ∈ Finset.range (max Mx My + 1),
            degIncl A H d (degProj A hA_graded H hH_graded d x) := by
          conv_lhs => rw [hxs]
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
          intro d _ hd
          rw [Finset.mem_range, not_lt] at hd
          rw [hx0 d hd, map_zero]
        have hyM : y = ∑ d ∈ Finset.range (max Mx My + 1),
            degIncl A H d (degProj A hA_graded H hH_graded d y) := by
          conv_lhs => rw [hys]
          apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_right _ _)))
          intro d _ hd
          rw [Finset.mem_range, not_lt] at hd
          rw [hy0 d hd, map_zero]
        conv_lhs => rw [hxM, hyM]
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro d _
        simp only [map_add]

private lemma degMulMap_surjective
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H)
    (d : ℕ) :
    Function.Surjective (degMulMap A H d) := by
  intro y
  rcases mulTensorMap_surjective A hA_graded I hI H hH_graded hRH y.1 with ⟨x, hx⟩
  rcases tensor_sum_projDegTerm A hA_graded H hH_graded x with ⟨M, hM0, hx_sum⟩
  set N := max M d
  have hxN : x = ∑ e ∈ Finset.range (N + 1),
      degIncl A H e (degProj A hA_graded H hH_graded e x) := by
    conv_lhs => rw [hx_sum]
    apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (le_max_left _ _)))
    intro e _ he
    rw [Finset.mem_range, not_lt] at he
    rw [hM0 e he, map_zero]
  refine ⟨degProj A hA_graded H hH_graded d x, ?_⟩
  ext1
  have hy_eq : y.1 = ∑ e ∈ Finset.range (N + 1),
      mulTensorMap A H (degIncl A H e (degProj A hA_graded H hH_graded e x)) := by
    rw [← hx]
    conv_lhs => rw [hxN, map_sum]
  have hy_hc : homogeneousComponent d y.1 =
      ∑ e ∈ Finset.range (N + 1),
        homogeneousComponent d (mulTensorMap A H (degIncl A H e (degProj A hA_graded H hH_graded e x))) := by
    rw [hy_eq, map_sum]
  rw [hc_self_of_mem y.2] at hy_hc
  rw [hy_hc]
  rw [Finset.sum_eq_single d]
  · exact (hc_self_of_mem (degMul_mem A H d (degProj A hA_graded H hH_graded d x))).symm
  · intro e _ hed
    exact hc_eq_zero_of_isHomogeneous_ne
      (isHomogeneous_of_mem (degMul_mem A H e (degProj A hA_graded H hH_graded e x)))
      hed
  · intro hdN
    rw [Finset.mem_range] at hdN
    omega

private lemma bijective_iff_degMulMap_bijective
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H) :
    Function.Bijective (mulTensorMap A H) ↔ ∀ d : ℕ, Function.Bijective (degMulMap A H d) := by
  constructor
  · intro hbij d
    refine ⟨?_, degMulMap_surjective A hA_graded I hI H hH_graded hRH d⟩
    intro x y hxy
    have hmul : mulTensorMap A H (degIncl A H d x) = mulTensorMap A H (degIncl A H d y) :=
      congrArg Subtype.val hxy
    have hincl : degIncl A H d x = degIncl A H d y := hbij.1 hmul
    have hproj := congrArg (degProj A hA_graded H hH_graded d) hincl
    rw [degProj_degIncl, degProj_degIncl] at hproj
    exact hproj
  · intro hdeg
    refine ⟨?_, mulTensorMap_surjective A hA_graded I hI H hH_graded hRH⟩
    intro x₁ x₂ hx₁₂
    suffices hsub : x₁ - x₂ = 0 from sub_eq_zero.mp hsub
    set x := x₁ - x₂
    have hx : mulTensorMap A H x = 0 := by
      dsimp [x]
      rw [map_sub, hx₁₂, sub_self]
    rcases tensor_sum_projDegTerm A hA_graded H hH_graded x with ⟨M, _, hx_sum⟩
    have hx0 : ∑ e ∈ Finset.range (M + 1),
        mulTensorMap A H (degIncl A H e (degProj A hA_graded H hH_graded e x)) = 0 := by
      rw [← map_sum, ← hx_sum]
      exact hx
    have hproj_zero : ∀ e ∈ Finset.range (M + 1), degProj A hA_graded H hH_graded e x = 0 := by
      intro e he
      apply (hdeg e).1
      rw [map_zero]
      ext1
      change mulTensorMap A H (degIncl A H e (degProj A hA_graded H hH_graded e x)) = 0
      have hsum_hc : homogeneousComponent e (∑ d ∈ Finset.range (M + 1),
          mulTensorMap A H (degIncl A H d (degProj A hA_graded H hH_graded d x))) = 0 := by
        rw [hx0, map_zero]
      rw [map_sum] at hsum_hc
      rw [Finset.sum_eq_single e] at hsum_hc
      · rw [hc_self_of_mem (degMul_mem A H e (degProj A hA_graded H hH_graded e x))] at hsum_hc
        exact hsum_hc
      · intro d _ hde
        exact hc_eq_zero_of_isHomogeneous_ne
          (isHomogeneous_of_mem (degMul_mem A H d (degProj A hA_graded H hH_graded d x)))
          hde
      · intro hmem
        exact absurd he hmem
    rw [hx_sum]
    apply Finset.sum_eq_zero
    intro e he
    rw [hproj_zero e he, map_zero]

private lemma finite_homogeneousSubmodule (d : ℕ) :
    Module.Finite k (homogeneousSubmodule (Fin n) k d) :=
  Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg (Fin n) k d)

private lemma finite_degA (A : Subalgebra k (MvPolynomial (Fin n) k)) (i : ℕ) :
    Module.Finite k ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) := by
  let U : Submodule k (homogeneousSubmodule (Fin n) k i) :=
    (Subalgebra.toSubmodule A).comap (homogeneousSubmodule (Fin n) k i).subtype
  have eU : U ≃ₗ[k] ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) :=
    { toFun := fun ⟨⟨x, hxR⟩, hxA⟩ => ⟨x, hxA, hxR⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨x, hxA, hxR⟩ => ⟨⟨x, hxR⟩, hxA⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have : Module.Finite k (homogeneousSubmodule (Fin n) k i) :=
    finite_homogeneousSubmodule (k := k) (n := n) i
  exact Module.Finite.equiv eU

private lemma finite_degH (H : Submodule k (MvPolynomial (Fin n) k)) (j : ℕ) :
    Module.Finite k ↥(H ⊓ homogeneousSubmodule (Fin n) k j) := by
  let V : Submodule k (homogeneousSubmodule (Fin n) k j) :=
    H.comap (homogeneousSubmodule (Fin n) k j).subtype
  have eV : V ≃ₗ[k] ↥(H ⊓ homogeneousSubmodule (Fin n) k j) :=
    { toFun := fun ⟨⟨x, hxR⟩, hxH⟩ => ⟨x, hxH, hxR⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun ⟨x, hxH, hxR⟩ => ⟨⟨x, hxR⟩, hxH⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
      right_inv := fun ⟨_, _, _⟩ => rfl }
  have : Module.Finite k (homogeneousSubmodule (Fin n) k j) :=
    finite_homogeneousSubmodule (k := k) (n := n) j
  exact Module.Finite.equiv eV

private lemma finite_degTensor
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (d : ℕ) :
    Module.Finite k (DegTensor A H d) := by
  dsimp [DegTensor]
  have : ∀ i : Fin (d + 1),
      Module.Finite k
        (TensorProduct k
          ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1)
          ↥(H ⊓ homogeneousSubmodule (Fin n) k (d - i.1))) := by
    intro i
    have := finite_degA A i.1
    have := finite_degH H (d - i.1)
    infer_instance
  infer_instance

private lemma finrank_degTensor
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H)
    (d : ℕ) :
    Module.finrank k (DegTensor A H d) =
      ∑ i ∈ Finset.range (d + 1),
        Module.finrank k
            ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) *
          Module.finrank k
            ((homogeneousSubmodule (Fin n) k (d - i)) ⧸
              ((I.restrictScalars k).comap
                (homogeneousSubmodule (Fin n) k (d - i)).subtype)) := by
  have hIg := ideal_graded_and_zero A hA_graded I hI
  dsimp [DegTensor]
  have : ∀ i : Fin (d + 1),
      Module.Finite k
        (TensorProduct k
          ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1)
          ↥(H ⊓ homogeneousSubmodule (Fin n) k (d - i.1))) := by
    intro i
    have := finite_degA A i.1
    have := finite_degH H (d - i.1)
    infer_instance
  rw [Module.finrank_pi_fintype]
  have hterm : ∀ i : Fin (d + 1),
      Module.finrank k
          (TensorProduct k
            ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1)
            ↥(H ⊓ homogeneousSubmodule (Fin n) k (d - i.1))) =
        Module.finrank k
            ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i.1) *
          Module.finrank k
            ((homogeneousSubmodule (Fin n) k (d - i.1)) ⧸
              ((I.restrictScalars k).comap
                (homogeneousSubmodule (Fin n) k (d - i.1)).subtype)) := by
    intro i
    rw [Module.finrank_tensorProduct]
    congr 1
    exact (quotEquivHDeg I hIg.1 H hH_graded hRH (d - i.1)).finrank_eq.symm
  simp_rw [hterm]
  exact Fin.sum_univ_eq_sum_range (fun i =>
    Module.finrank k ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) *
      Module.finrank k ((homogeneousSubmodule (Fin n) k (d - i)) ⧸
        ((I.restrictScalars k).comap (homogeneousSubmodule (Fin n) k (d - i)).subtype))) (d + 1)

private lemma degMulMap_bijective_iff_hilbert
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H) :
    (∀ d : ℕ, Function.Bijective (degMulMap A H d)) ↔
      ∀ d : ℕ,
        Module.finrank k (homogeneousSubmodule (Fin n) k d) =
          ∑ i ∈ Finset.range (d + 1),
            Module.finrank k
                ↥(Subalgebra.toSubmodule A ⊓ homogeneousSubmodule (Fin n) k i) *
              Module.finrank k
                ((homogeneousSubmodule (Fin n) k (d - i)) ⧸
                  ((I.restrictScalars k).comap
                    (homogeneousSubmodule (Fin n) k (d - i)).subtype)) := by
  constructor
  · intro hbij d
    rw [← finrank_degTensor A hA_graded I hI H hH_graded hRH d]
    exact (LinearEquiv.ofBijective (degMulMap A H d) (hbij d)).finrank_eq.symm
  · intro hrank d
    have hsurj := degMulMap_surjective A hA_graded I hI H hH_graded hRH d
    have heq : Module.finrank k (DegTensor A H d) =
        Module.finrank k (homogeneousSubmodule (Fin n) k d) := by
      rw [finrank_degTensor A hA_graded I hI H hH_graded hRH d, hrank d]
    have := finite_homogeneousSubmodule (k := k) (n := n) d
    have := finite_degTensor A H d
    have hinj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (K := k) (V := DegTensor A H d) (V₂ := homogeneousSubmodule (Fin n) k d) heq
      (f := degMulMap A H d)).mpr hsurj
    exact ⟨hinj, hsurj⟩

private lemma free_of_bijective
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hbij : Function.Bijective (mulTensorMap A H)) :
    Module.Free A (MvPolynomial (Fin n) k) := by
  let μA : TensorProduct k A H →ₗ[A] MvPolynomial (Fin n) k :=
    { toFun := mulTensorMap A H
      map_add' := (mulTensorMap A H).map_add'
      map_smul' := fun a x => by
        rw [RingHom.id_apply, smul_eq_leftMulA A H a x, mulTensorMap_leftMulA A H a x]
        exact (Algebra.smul_def a (mulTensorMap A H x)).symm }
  let eA : TensorProduct k A H ≃ₗ[A] MvPolynomial (Fin n) k :=
    LinearEquiv.ofBijective μA hbij
  let bH := Module.Free.chooseBasis k H
  have : Module.Free A (TensorProduct k A H) := Module.Free.of_basis (bH.baseChange A)
  exact Module.Free.of_equiv eA

private noncomputable def splitA
    (A : Subalgebra k (MvPolynomial (Fin n) k)) :
    A →ₗ[k] A :=
  { toFun := fun a => a - (a.1.coeff 0) • (1 : A)
    map_add' := fun a b => by
      ext1
      simp only [AddSubgroupClass.coe_sub, Subalgebra.coe_add,
        SetLike.val_smul, Subalgebra.coe_one, coeff_add, add_smul]
      abel
    map_smul' := fun c a => by
      ext1
      simp only [RingHom.id_apply, SetLike.val_smul, AddSubgroupClass.coe_sub,
        Subalgebra.coe_one, coeff_smul, smul_eq_mul, smul_sub, smul_smul] }

private lemma hc_zero_splitA
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (a : A) :
    homogeneousComponent 0 (splitA A a).1 = 0 := by
  change homogeneousComponent 0 (a.1 - (a.1.coeff 0) • (1 : MvPolynomial (Fin n) k)) = 0
  rw [map_sub, hc_zero_eq_smul_one, map_smul,
    homogeneousComponent_eq_self (isHomogeneous_one (Fin n) k), sub_self]

private lemma tensor_split_one_plus_pos
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (H : Submodule k (MvPolynomial (Fin n) k))
    (x : TensorProduct k A H) :
    ∃ (h₀ : H) (l : List (A × H)),
      (∀ p ∈ l, homogeneousComponent 0 p.1.1 = 0) ∧
      x = (1 : A) ⊗ₜ[k] h₀ + (l.map (fun p => leftMulA A H p.1 ((1 : A) ⊗ₜ[k] p.2))).sum := by
  induction x using TensorProduct.induction_on with
  | zero =>
      refine ⟨0, [], fun _ hp => by simp at hp, by simp⟩
  | tmul a h =>
      refine ⟨(a.1.coeff 0) • h, [(splitA A a, h)], ?_, ?_⟩
      · intro p hp
        simp only [List.mem_singleton] at hp
        subst hp
        exact hc_zero_splitA A a
      · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
        have h1 : (1 : A) ⊗ₜ[k] ((a.1.coeff 0) • h) = ((a.1.coeff 0) • (1 : A)) ⊗ₜ[k] h :=
          (TensorProduct.smul_tmul _ _ _).symm
        have h2 : leftMulA A H (splitA A a) ((1 : A) ⊗ₜ[k] h) = (splitA A a) ⊗ₜ[k] h := by
          rw [leftMulA_tmul, mul_one]
        rw [h1, h2, ← TensorProduct.add_tmul]
        congr 1
        simp [splitA]
  | add x y ihx ihy =>
      rcases ihx with ⟨hx₀, lx, hlx, hxeq⟩
      rcases ihy with ⟨hy₀, ly, hly, hyeq⟩
      refine ⟨hx₀ + hy₀, lx ++ ly, ?_, ?_⟩
      · intro p hp
        rcases List.mem_append.mp hp with hp | hp
        · exact hlx p hp
        · exact hly p hp
      · conv_lhs => rw [hxeq, hyeq]
        rw [TensorProduct.tmul_add, List.map_append, List.sum_append]
        abel

private lemma projDegTerm_leftMulA_hom
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    {r : ℕ} (a : A) (ha : IsHomogeneous (a : MvPolynomial (Fin n) k) r)
    (i j : ℕ) (y : TensorProduct k A H) :
    (i < r → projDegTerm A hA_graded H hH_graded i j (leftMulA A H a y) = 0) ∧
    (∀ hri : r ≤ i,
      projDegTerm A hA_graded H hH_graded i j (leftMulA A H a y) =
        TensorProduct.map
          { toFun := fun b => ⟨a.1 * b.1, A.mul_mem a.2 b.2.1, by
              rw [SetLike.mem_coe, mem_homogeneousSubmodule]
              have hhom := ha.mul (isHomogeneous_of_mem b.2.2)
              rw [Nat.add_sub_of_le hri] at hhom
              exact hhom⟩
            map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
            map_smul' := fun c _ => Subtype.ext (Algebra.mul_smul_comm _ _ _) }
          LinearMap.id
          (projDegTerm A hA_graded H hH_graded (i - r) j y)) := by
  constructor
  · intro hir
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b h =>
        rw [leftMulA_tmul]
        simp only [projDegTerm, TensorProduct.map_tmul]
        have hzero : projA A hA_graded i (a * b) = 0 := by
          apply Subtype.ext
          change homogeneousComponent i (a.1 * b.1) = 0
          rw [hc_mul_eq]
          apply Finset.sum_eq_zero
          intro u hu
          rw [Finset.mem_range] at hu
          have hne : r ≠ u := by omega
          rw [hc_eq_zero_of_isHomogeneous_ne ha hne, zero_mul]
        rw [hzero, TensorProduct.zero_tmul]
    | add u v ihu ihv =>
        simp only [map_add, ihu, ihv, add_zero]
  · intro hri
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul b h =>
        rw [leftMulA_tmul]
        simp only [projDegTerm, TensorProduct.map_tmul, LinearMap.coe_mk, AddHom.coe_mk,
          LinearMap.id_coe, id_eq]
        congr 1
        ext1
        change homogeneousComponent i (a.1 * b.1) = a.1 * homogeneousComponent (i - r) b.1
        rw [hc_mul_eq]
        conv_rhs => rw [← homogeneousComponent_eq_self ha]
        exact Finset.sum_eq_single (f := fun u : ℕ =>
            homogeneousComponent u a.1 * homogeneousComponent (i - u) b.1) r
          (fun u _ hur => by
            rw [hc_eq_zero_of_isHomogeneous_ne ha (Ne.symm hur), zero_mul])
          (fun hr_mem => by
            rw [Finset.mem_range] at hr_mem
            omega)
    | add u v ihu ihv =>
        simp only [map_add, ihu, ihv]

private lemma injective_of_free
    (A : Subalgebra k (MvPolynomial (Fin n) k))
    (hA_graded : ∀ a ∈ A, ∀ d : ℕ, homogeneousComponent d a ∈ A)
    (I : Ideal (MvPolynomial (Fin n) k))
    (hI : I = Ideal.span {a : MvPolynomial (Fin n) k | a ∈ A ∧ homogeneousComponent 0 a = 0})
    (H : Submodule k (MvPolynomial (Fin n) k))
    (hH_graded : ∀ h ∈ H, ∀ d : ℕ, homogeneousComponent d h ∈ H)
    (hRH : IsCompl (I.restrictScalars k) H)
    (hfree : Module.Free A (MvPolynomial (Fin n) k)) :
    Function.Injective (mulTensorMap A H) := by
  let μA : TensorProduct k A H →ₗ[A] MvPolynomial (Fin n) k :=
    { toFun := mulTensorMap A H
      map_add' := (mulTensorMap A H).map_add'
      map_smul' := fun a x => by
        rw [RingHom.id_apply, smul_eq_leftMulA A H a x, mulTensorMap_leftMulA A H a x]
        exact (Algebra.smul_def a (mulTensorMap A H x)).symm }
  have hsurj : Function.Surjective μA :=
    mulTensorMap_surjective A hA_graded I hI H hH_graded hRH
  let b := Module.Free.chooseBasis A (MvPolynomial (Fin n) k)
  let s : MvPolynomial (Fin n) k →ₗ[A] TensorProduct k A H :=
    b.constr (M' := TensorProduct k A H) A (fun idx => Classical.choose (hsurj (b idx)))
  have hsec : ∀ r : MvPolynomial (Fin n) k, μA (s r) = r := by
    have hcomp : μA.comp s = LinearMap.id := by
      apply b.ext
      intro idx
      change μA (s (b idx)) = b idx
      have hsb : s (b idx) = Classical.choose (hsurj (b idx)) := by
        dsimp [s]
        simp [Module.Basis.constr_apply, b.repr_self]
      rw [hsb]
      exact Classical.choose_spec (hsurj (b idx))
    intro r
    exact congrArg (fun f => f r) hcomp
  let p : TensorProduct k A H →ₗ[A] TensorProduct k A H :=
    { toFun := fun x => x - s (μA x)
      map_add' := fun x y => by simp only [map_add]; abel
      map_smul' := fun a x => by
        rw [RingHom.id_apply, smul_eq_leftMulA A H a (x - s (μA x)), map_sub,
          ← smul_eq_leftMulA A H a x, ← smul_eq_leftMulA A H a (s (μA x)),
          LinearMap.map_smul μA a x, LinearMap.map_smul s a (μA x)] }
  have hp_ker : ∀ x : TensorProduct k A H, μA x = 0 → p x = x := by
    intro x hx
    dsimp [p]
    rw [hx, map_zero]
    abel
  have hp_image_ker : ∀ y : TensorProduct k A H, μA (p y) = 0 := by
    intro y
    dsimp [p]
    rw [map_sub, hsec, sub_self]
  have hp_leftMulA : ∀ (a : A) (y : TensorProduct k A H),
      p (leftMulA A H a y) = leftMulA A H a (p y) := by
    intro a y
    rw [← smul_eq_leftMulA A H a y, ← smul_eq_leftMulA A H a (p y)]
    exact LinearMap.map_smul p a y
  have hvanish : ∀ d : ℕ, ∀ x : TensorProduct k A H, μA x = 0 →
      ∀ i j : ℕ, i + j ≤ d → projDegTerm A hA_graded H hH_graded i j x = 0 := by
    intro d
    induction d using Nat.strong_induction_on with
    | h d ih =>
        intro x hx i j hij
        rcases tensor_split_one_plus_pos A H x with ⟨h₀, l, hl0, hx_decomp⟩
        have hh₀_in_I : (h₀ : MvPolynomial (Fin n) k) ∈ I := by
          have h0 : μA x = 0 := hx
          rw [hx_decomp, map_add, map_list_sum] at h0
          have h1 : μA ((1 : A) ⊗ₜ[k] h₀) = (h₀ : MvPolynomial (Fin n) k) := by
            change mulTensorMap A H ((1 : A) ⊗ₜ[k] h₀) = _
            simp [mulTensorMap]
          have hlist_I : ∀ l' : List (MvPolynomial (Fin n) k),
              (∀ z ∈ l', z ∈ I) → l'.sum ∈ I := by
            intro l' hl'
            induction l' with
            | nil => simp
            | cons a t ih_l =>
                simpa using I.add_mem (hl' a (by simp)) (ih_l fun z hz => hl' z (by simp [hz]))
          have hsum_I :
              (List.map (fun q : A × H => μA (leftMulA A H q.1 ((1 : A) ⊗ₜ[k] q.2))) l).sum ∈ I := by
            apply hlist_I
            intro z hz
            rcases List.mem_map.mp hz with ⟨q, hql, rfl⟩
            change mulTensorMap A H (leftMulA A H q.1 ((1 : A) ⊗ₜ[k] q.2)) ∈ I
            rw [mulTensorMap_leftMulA]
            have hqI : (q.1 : MvPolynomial (Fin n) k) ∈ I := by
              rw [hI]
              exact Ideal.subset_span ⟨q.1.2, hl0 q hql⟩
            exact Ideal.mul_mem_right _ _ hqI
          rw [h1, List.map_map] at h0
          change (h₀ : MvPolynomial (Fin n) k) +
            (List.map (fun q : A × H => μA (leftMulA A H q.1 ((1 : A) ⊗ₜ[k] q.2))) l).sum = 0 at h0
          have hneg : (h₀ : MvPolynomial (Fin n) k) =
              -(List.map (fun q : A × H => μA (leftMulA A H q.1 ((1 : A) ⊗ₜ[k] q.2))) l).sum :=
            eq_neg_of_add_eq_zero_left h0
          rw [hneg]
          exact I.neg_mem hsum_I
        have hh₀_bot : (h₀ : MvPolynomial (Fin n) k) ∈ (I.restrictScalars k) ⊓ H :=
          ⟨hh₀_in_I, h₀.2⟩
        rw [hRH.inf_eq_bot] at hh₀_bot
        have hh₀_eq : h₀ = 0 := Subtype.ext hh₀_bot
        have hx_sum : x = (l.map (fun q => leftMulA A H q.1 ((1 : A) ⊗ₜ[k] q.2))).sum := by
          rw [hx_decomp, hh₀_eq, TensorProduct.tmul_zero, zero_add]
        have hx_p : x = (l.map (fun q => leftMulA A H q.1 (p ((1 : A) ⊗ₜ[k] q.2)))).sum := by
          rw [← hp_ker x hx]
          conv_lhs => rw [hx_sum, map_list_sum]
          congr 1
          rw [List.map_map]
          apply List.map_congr_left
          intro q _
          exact hp_leftMulA q.1 _
        rw [hx_p, map_list_sum]
        apply List.sum_eq_zero
        intro z hz
        rcases List.mem_map.mp hz with ⟨q, hql, rfl⟩
        rcases List.mem_map.mp hql with ⟨q₀, hq₀l, rfl⟩
        have hq₀_a : q₀.1 = ∑ r ∈ Finset.Ico 1 (q₀.1.1.totalDegree + 1),
            (⟨homogeneousComponent r q₀.1.1, hA_graded q₀.1.1 q₀.1.2 r⟩ : A) := by
          ext1
          have hfull := (sum_homogeneousComponent q₀.1.1).symm
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)] at hfull
          rw [hl0 q₀ hq₀l, zero_add] at hfull
          simpa using hfull
        rw [hq₀_a, leftMulA_sum_left, map_sum]
        apply Finset.sum_eq_zero
        intro r hr
        rw [Finset.mem_Ico] at hr
        set aᵣ : A := ⟨homogeneousComponent r q₀.1.1, hA_graded q₀.1.1 q₀.1.2 r⟩
        have hsplit := projDegTerm_leftMulA_hom A hA_graded H hH_graded aᵣ
          (homogeneousComponent_isHomogeneous r q₀.1.1) i j (p ((1 : A) ⊗ₜ[k] q₀.2))
        by_cases hri : r ≤ i
        · rw [hsplit.2 hri]
          have hlt : (i - r) + j < d := by omega
          have hzero := ih ((i - r) + j) hlt (p ((1 : A) ⊗ₜ[k] q₀.2)) (hp_image_ker _)
            (i - r) j le_rfl
          rw [hzero, map_zero]
        · exact hsplit.1 (lt_of_not_ge hri)
  intro x₁ x₂ hx₁₂
  suffices hsub : x₁ - x₂ = 0 from sub_eq_zero.mp hsub
  set x := x₁ - x₂
  have hμ : μA x = 0 := by
    change mulTensorMap A H (x₁ - x₂) = 0
    rw [map_sub, hx₁₂, sub_self]
  rcases tensor_sum_projDegTerm A hA_graded H hH_graded x with ⟨M, _, hx_sum⟩
  rw [hx_sum]
  apply Finset.sum_eq_zero
  intro d _
  have hproj0 : degProj A hA_graded H hH_graded d x = 0 := by
    ext1 i
    simp only [degProj, LinearMap.pi_apply, Pi.zero_apply]
    have hle : i.1 + (d - i.1) ≤ d := by omega
    exact hvanish d x hμ i.1 (d - i.1) hle
  rw [hproj0, map_zero]

end Helpers

end ProofMo215294

theorem OMA.solution : type_of% @OMA.S_mo_215294.main := by
  intro k _ n A hA_graded I hI H hH_graded hRH
  constructor
  · constructor
    · intro hfree
      exact ⟨ProofMo215294.injective_of_free A hA_graded I hI H hH_graded hRH hfree,
        ProofMo215294.mulTensorMap_surjective A hA_graded I hI H hH_graded hRH⟩
    · intro hbij
      exact ProofMo215294.free_of_bijective A H hbij
  · rw [ProofMo215294.bijective_iff_degMulMap_bijective A hA_graded I hI H hH_graded hRH]
    exact ProofMo215294.degMulMap_bijective_iff_hilbert A hA_graded I hI H hH_graded hRH
