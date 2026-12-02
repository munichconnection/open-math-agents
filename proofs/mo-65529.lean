import OMAStatements.S_mo_65529
import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Data.Fin.Tuple.Basic

open CategoryTheory TopologicalSpace Opposite OMA.S_mo_65529

namespace OMA.P_mo_65529

section ChainComplex

private def chainHom {α M : Type} [AddCommGroup M] (f : α → M) : (α →₀ ℤ) →+ M where
  toFun z := z.sum fun a c => c • f a
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ => zero_smul ℤ _) (fun _ _ _ => add_smul _ _ _)

private lemma chainHom_single {α M : Type} [AddCommGroup M] (f : α → M) (a : α) (c : ℤ) :
    chainHom f (Finsupp.single a c) = c • f a := by
  dsimp [chainHom]
  exact Finsupp.sum_single_index (zero_smul ℤ (f a))

private lemma chainAddHom_ext {α M : Type} [AddCommGroup M] {f g : (α →₀ ℤ) →+ M}
    (h : ∀ a : α, f (Finsupp.single a 1) = g (Finsupp.single a 1)) : f = g := by
  apply AddMonoidHom.ext
  intro z
  induction z using Finsupp.induction with
  | zero => simp
  | single_add a c z _ _ ih =>
    rw [map_add, map_add, ih]
    congr 1
    have h1 : Finsupp.single a c = c • Finsupp.single a (1 : ℤ) := by
      simp
    rw [h1, map_zsmul, map_zsmul, h a]

private lemma chainAddHom_eqOn_support {α M : Type} [AddCommGroup M]
    {f g : (α →₀ ℤ) →+ M} (z : α →₀ ℤ)
    (h : ∀ a ∈ z.support, f (Finsupp.single a 1) = g (Finsupp.single a 1)) :
    f z = g z := by
  conv_lhs => rw [← Finsupp.sum_single z]
  conv_rhs => rw [← Finsupp.sum_single z]
  dsimp [Finsupp.sum]
  rw [map_sum, map_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  have h1 : Finsupp.single a (z a) = z a • Finsupp.single a (1 : ℤ) := by
    simp
  rw [h1, map_zsmul, map_zsmul, h a ha]

private abbrev KFull (I : Type) (n : ℕ) : Type :=
  (Fin (n + 1) → I) →₀ ℤ

private abbrev KOrd (I : Type) [LinearOrder I] (n : ℕ) : Type :=
  (Fin (n + 1) ↪o I) →₀ ℤ

private def augFull (I : Type) : KFull I 0 →+ ℤ :=
  chainHom fun _ => (1 : ℤ)

private def augOrd (I : Type) [LinearOrder I] : KOrd I 0 →+ ℤ :=
  chainHom fun _ => (1 : ℤ)

private noncomputable def bdryFull (I : Type) (n : ℕ) : KFull I (n + 1) →+ KFull I n :=
  chainHom fun σ =>
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.single (σ ∘ k.succAbove) 1

private noncomputable def bdryOrd (I : Type) [LinearOrder I] (n : ℕ) : KOrd I (n + 1) →+ KOrd I n :=
  chainHom fun σ =>
    ∑ k : Fin (n + 2), ((-1 : ℤ) ^ (k : ℕ)) •
      Finsupp.single ((Fin.succAboveOrderEmb k).trans σ) 1

private noncomputable def inclOrd (I : Type) [LinearOrder I] (n : ℕ) : KOrd I n →+ KFull I n :=
  chainHom fun σ => Finsupp.single (σ : Fin (n + 1) → I) 1

private lemma succAbove_succAbove_castLT {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 3))
    (hij : (j : ℕ) ≤ (i : ℕ)) (k : Fin (n + 1)) :
    i.succ.succAbove ((j.castLT (lt_of_le_of_lt hij i.isLt)).succAbove k) =
      j.succAbove (i.succAbove k) := by
  ext
  simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ, Fin.val_castLT]
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> lia

private lemma alternating_sum_eq_zero {M : Type} [AddCommGroup M] {n : ℕ}
    (f : Fin (n + 3) → Fin (n + 2) → M)
    (hf : ∀ (i : Fin (n + 2)) (j : Fin (n + 3)) (hij : (j : ℕ) ≤ (i : ℕ)),
      f i.succ (j.castLT (lt_of_le_of_lt hij i.isLt)) = f j i) :
    ∑ j : Fin (n + 3), ((-1 : ℤ) ^ (j : ℕ)) •
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • f j i = 0 := by
  have hsmul_sum : ∀ {ι : Type} [DecidableEq ι] (c : ℤ) (s : Finset ι) (g : ι → M),
      c • ∑ k ∈ s, g k = ∑ k ∈ s, c • g k := by
    intro ι _ c s g
    induction s using Finset.induction with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, smul_add, ih]
  simp_rw [hsmul_sum, smul_smul]
  rw [← Finset.sum_product']
  let P := Fin (n + 3) × Fin (n + 2)
  let S : Finset P := {ji : P | (ji.1 : ℕ) ≤ (ji.2 : ℕ)}
  rw [Finset.univ_product_univ, ← Finset.sum_add_sum_compl S, ← eq_neg_iff_add_eq_zero,
    ← Finset.sum_neg_distrib]
  let φ : ∀ ji : P, ji ∈ S → P := fun ji hji =>
    (ji.2.succ, ji.1.castLT (lt_of_le_of_lt (Finset.mem_filter.mp hji).2 ji.2.isLt))
  apply Finset.sum_bij φ
  · intro ji hji
    simp only [S, φ, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.val_succ, Fin.val_castLT, not_le] at hji ⊢
    lia
  · rintro ⟨j, i⟩ hji ⟨j', i'⟩ hji' h
    rw [Prod.mk.injEq] at h
    ext
    · have := congrArg Fin.val h.2
      simp only [Fin.val_castLT] at this
      exact this
    · have := congrArg Fin.val h.1
      simp only [Fin.val_succ] at this
      lia
  · rintro ⟨j', i'⟩ hji'
    simp only [S, Finset.compl_filter, Finset.mem_filter, Finset.mem_univ, true_and,
      not_le] at hji'
    have hj'_pos : j' ≠ 0 := by
      rintro rfl
      simp at hji'
    refine ⟨(i'.castSucc, j'.pred hj'_pos), ?_, ?_⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_pred]
      lia
    · ext <;> simp [φ]
  · rintro ⟨j, i⟩ hji
    have hij' : (j : ℕ) ≤ (i : ℕ) := (Finset.mem_filter.mp hji).2
    simp only [φ, Fin.val_succ, Fin.val_castLT, pow_add, pow_one, mul_neg, mul_one,
      ← neg_smul, hf i j hij']
    congr 1
    rw [mul_comm, neg_mul, neg_neg]

private lemma augFull_comp_bdryFull (I : Type) :
    (augFull I).comp (bdryFull I 0) = 0 := by
  apply chainAddHom_ext
  intro σ
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, bdryFull, chainHom_single,
    one_smul, map_sum, map_zsmul, augFull]
  rw [Fin.sum_univ_two]
  simp

private lemma bdryFull_comp_bdryFull (I : Type) (n : ℕ) :
    (bdryFull I n).comp (bdryFull I (n + 1)) = 0 := by
  apply chainAddHom_ext
  intro σ
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, bdryFull, chainHom_single,
    one_smul, map_sum, map_zsmul]
  refine alternating_sum_eq_zero
    (fun j i => Finsupp.single (σ ∘ j.succAbove ∘ i.succAbove) (1 : ℤ)) ?_
  intro i j hij
  congr 1
  funext k
  exact congrArg σ (succAbove_succAbove_castLT i j hij k)

private lemma bdryOrd_comp_bdryOrd (I : Type) [LinearOrder I] (n : ℕ) :
    (bdryOrd I n).comp (bdryOrd I (n + 1)) = 0 := by
  apply chainAddHom_ext
  intro σ
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply, bdryOrd, chainHom_single,
    one_smul, map_sum, map_zsmul]
  refine alternating_sum_eq_zero
    (fun j i => Finsupp.single ((Fin.succAboveOrderEmb i).trans
      ((Fin.succAboveOrderEmb j).trans σ)) (1 : ℤ)) ?_
  intro i j hij
  congr 1
  ext k
  exact congrArg σ (succAbove_succAbove_castLT i j hij k)

private lemma augFull_comp_inclOrd (I : Type) [LinearOrder I] :
    (augFull I).comp (inclOrd I 0) = augOrd I := by
  apply chainAddHom_ext
  intro σ
  simp [augFull, augOrd, inclOrd, chainHom_single]

private lemma bdryFull_comp_inclOrd (I : Type) [LinearOrder I] (n : ℕ) :
    (bdryFull I n).comp (inclOrd I (n + 1)) = (inclOrd I n).comp (bdryOrd I n) := by
  apply chainAddHom_ext
  intro σ
  simp only [AddMonoidHom.comp_apply, inclOrd, bdryFull, bdryOrd, chainHom_single, one_smul,
    map_sum, map_zsmul]
  rfl

end ChainComplex

section Cones

private noncomputable def zsmulHom {A M : Type} [AddCommGroup A] [AddCommGroup M]
    (φ : A →+ ℤ) (v : M) : A →+ M where
  toFun a := φ a • v
  map_zero' := by simp
  map_add' x y := by simp [add_smul]

private noncomputable def coneFull {I : Type} (m : I) (n : ℕ) : KFull I n →+ KFull I (n + 1) :=
  chainHom fun σ => Finsupp.single (Fin.cons m σ) 1

private lemma bdryFull_comp_coneFull_zero {I : Type} (m : I) (z : KFull I 0) :
    bdryFull I 0 (coneFull m 0 z) =
      z - (augFull I z) • Finsupp.single (fun _ : Fin 1 => m) 1 := by
  have hhom : (bdryFull I 0).comp (coneFull m 0) =
      AddMonoidHom.id (KFull I 0) -
        zsmulHom (augFull I) (Finsupp.single (fun _ : Fin 1 => m) 1) := by
    apply chainAddHom_ext
    intro σ
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      zsmulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coneFull, bdryFull, augFull,
      chainHom_single, one_smul]
    rw [Fin.sum_univ_two]
    have h1 : (Fin.cons m σ) ∘ (1 : Fin 2).succAbove = fun _ : Fin 1 => m := by
      ext k
      fin_cases k
      rfl
    simp [h1, sub_eq_add_neg]
  have hz := congrArg (fun f : KFull I 0 →+ KFull I 0 => f z) hhom
  exact hz

private lemma bdryFull_comp_coneFull_succ {I : Type} (m : I) (n : ℕ) (z : KFull I (n + 1)) :
    bdryFull I (n + 1) (coneFull m (n + 1) z) + coneFull m n (bdryFull I n z) = z := by
  have hhom : (bdryFull I (n + 1)).comp (coneFull m (n + 1)) +
      (coneFull m n).comp (bdryFull I n) = AddMonoidHom.id (KFull I (n + 1)) := by
    apply chainAddHom_ext
    intro σ
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
      coneFull, bdryFull, chainHom_single, one_smul, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    have h0 : (Fin.cons m σ) ∘ (0 : Fin (n + 3)).succAbove = σ := by
      ext k
      simp [Fin.succAbove_zero]
    have hsuc : ∀ j : Fin (n + 2),
        (Fin.cons m σ) ∘ j.succ.succAbove = Fin.cons m (σ ∘ j.succAbove) := by
      intro j
      ext k
      cases k using Fin.cases with
      | zero => simp
      | succ r =>
        have hidx : j.succ.succAbove r.succ = (j.succAbove r).succ := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> ext <;> simp_all
        simp only [Function.comp_apply, hidx, Fin.cons_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, pow_add, pow_one,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    simp_rw [hsuc]
    rw [add_assoc, neg_add_cancel, add_zero]
  exact congrArg (fun f : KFull I (n + 1) →+ KFull I (n + 1) => f z) hhom

private def consOrd {I : Type} [LinearOrder I] {n : ℕ} (m : I) (σ : Fin (n + 1) ↪o I)
    (hm : m < σ 0) : Fin (n + 2) ↪o I :=
  OrderEmbedding.ofStrictMono (Fin.cons m σ) (by
    intro a b hab
    cases a using Fin.cases with
    | zero =>
      cases b using Fin.cases with
      | zero => exact False.elim (lt_irrefl 0 hab)
      | succ r =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact lt_of_lt_of_le hm (σ.monotone (Fin.zero_le r))
    | succ r₁ =>
      cases b using Fin.cases with
      | zero => exact False.elim (Nat.not_lt_zero _ hab)
      | succ r₂ =>
        simp only [Fin.cons_succ]
        exact σ.strictMono (Fin.succ_lt_succ_iff.mp hab))

private noncomputable def coneOrd {I : Type} [LinearOrder I] (m : I) (n : ℕ) :
    KOrd I n →+ KOrd I (n + 1) :=
  chainHom fun σ =>
    if h : m < σ 0 then Finsupp.single (consOrd m σ h) 1 else 0

private def ordConst {I : Type} [LinearOrder I] (m : I) : Fin 1 ↪o I :=
  OrderEmbedding.ofStrictMono (fun _ => m) (show StrictMono (fun _ : Fin 1 => m) from
    fun a b hab => absurd (Fin.ext (by have := a.isLt; have := b.isLt; lia)) (ne_of_lt hab))

private lemma bdryOrd_comp_coneOrd_zero {I : Type} [LinearOrder I] (m : I) (z : KOrd I 0)
    (hz : ∀ σ ∈ z.support, m ≤ σ 0) :
    bdryOrd I 0 (coneOrd m 0 z) = z - (augOrd I z) • Finsupp.single (ordConst m) 1 := by
  let g : KOrd I 0 →+ KOrd I 0 :=
    AddMonoidHom.id (KOrd I 0) - zsmulHom (augOrd I) (Finsupp.single (ordConst m) 1)
  change (bdryOrd I 0).comp (coneOrd m 0) z = g z
  apply chainAddHom_eqOn_support z
  intro σ hσ
  have hm : m ≤ σ 0 := hz σ hσ
  simp only [AddMonoidHom.comp_apply, g, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
    zsmulHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, coneOrd, augOrd, chainHom_single, one_smul]
  split_ifs with hlt
  · simp only [bdryOrd, chainHom_single, one_smul]
    rw [Fin.sum_univ_two]
    have h0 : (Fin.succAboveOrderEmb (0 : Fin 2)).trans (consOrd m σ hlt) = σ := by
      ext k
      fin_cases k
      rfl
    have h1 : (Fin.succAboveOrderEmb (1 : Fin 2)).trans (consOrd m σ hlt) = ordConst m := by
      ext k
      fin_cases k
      rfl
    simp [h0, h1, sub_eq_add_neg]
  · have heq : σ = ordConst m := by
      ext k
      fin_cases k
      exact le_antisymm (le_of_not_gt hlt) hm
    rw [map_zero, heq, sub_self]

private lemma bdryOrd_comp_coneOrd_succ {I : Type} [LinearOrder I] (m : I) (n : ℕ)
    (z : KOrd I (n + 1)) (hz : ∀ σ ∈ z.support, m ≤ σ 0) :
    bdryOrd I (n + 1) (coneOrd m (n + 1) z) + coneOrd m n (bdryOrd I n z) = z := by
  let f : KOrd I (n + 1) →+ KOrd I (n + 1) :=
    (bdryOrd I (n + 1)).comp (coneOrd m (n + 1)) + (coneOrd m n).comp (bdryOrd I n)
  change f z = AddMonoidHom.id (KOrd I (n + 1)) z
  apply chainAddHom_eqOn_support z
  intro σ hσ
  have hm : m ≤ σ 0 := hz σ hσ
  simp only [f, AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply,
    coneOrd, bdryOrd, chainHom_single, one_smul, map_sum, map_zsmul]
  by_cases hlt : m < σ 0
  · rw [dif_pos hlt]
    simp only [chainHom_single, one_smul]
    rw [Fin.sum_univ_succ]
    have h0 : (Fin.succAboveOrderEmb (0 : Fin (n + 3))).trans (consOrd m σ hlt) = σ := by
      ext k
      simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply,
        Fin.succAbove_zero]
      rfl
    have hface_lt : ∀ j : Fin (n + 2),
        m < ((Fin.succAboveOrderEmb j).trans σ) 0 := by
      intro j
      exact lt_of_lt_of_le hlt (σ.monotone (Fin.zero_le _))
    have hsuc : ∀ j : Fin (n + 2),
        (Fin.succAboveOrderEmb j.succ).trans (consOrd m σ hlt) =
          consOrd m ((Fin.succAboveOrderEmb j).trans σ) (hface_lt j) := by
      intro j
      ext k
      cases k using Fin.cases with
      | zero =>
        have h00 : j.succ.succAbove 0 = 0 :=
          Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
        simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply, h00]
        rfl
      | succ r =>
        have hidx : j.succ.succAbove r.succ = (j.succAbove r).succ := by
          simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, Fin.val_succ]
          split_ifs <;> ext <;> simp_all
        simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply, hidx]
        rfl
    simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, pow_add, pow_one,
      mul_neg, mul_one, neg_smul, Finset.sum_neg_distrib]
    have hsum : ∑ j : Fin (n + 2),
        ((-1 : ℤ) ^ (j : ℕ)) •
          (if h : m < ((Fin.succAboveOrderEmb j).trans σ) 0 then
            Finsupp.single (consOrd m ((Fin.succAboveOrderEmb j).trans σ) h) (1 : ℤ) else 0) =
        ∑ j : Fin (n + 2), ((-1 : ℤ) ^ (j : ℕ)) •
          Finsupp.single ((Fin.succAboveOrderEmb j.succ).trans (consOrd m σ hlt)) (1 : ℤ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [dif_pos (hface_lt j), hsuc j]
    rw [hsum, add_assoc, neg_add_cancel, add_zero]
  · have h0_eq : σ 0 = m := le_antisymm (le_of_not_gt hlt) hm
    rw [dif_neg hlt, map_zero, zero_add, Fin.sum_univ_succ]
    have hface0 : m < ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).trans σ) 0 := by
      rw [← h0_eq]
      exact σ.strictMono (Fin.lt_def.mpr (by simp [Fin.succAbove_zero]))
    have hcons0 : consOrd m ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).trans σ) hface0 = σ := by
      ext k
      cases k using Fin.cases with
      | zero => exact h0_eq.symm
      | succ r =>
        change ((Fin.succAboveOrderEmb (0 : Fin (n + 2))).trans σ) r = σ r.succ
        simp
    have hrest : ∀ j : Fin (n + 1),
        ¬ m < ((Fin.succAboveOrderEmb j.succ).trans σ) 0 := by
      intro j
      have hzero : j.succ.succAbove 0 = 0 :=
        Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
      simp only [RelEmbedding.coe_trans, Function.comp_apply, Fin.succAboveOrderEmb_apply, hzero,
        h0_eq, lt_self_iff_false, not_false_eq_true]
    have hsum_rest : ∑ j : Fin (n + 1),
        ((-1 : ℤ) ^ (j.succ : ℕ)) •
          (if h : m < ((Fin.succAboveOrderEmb j.succ).trans σ) 0 then
            Finsupp.single (consOrd m ((Fin.succAboveOrderEmb j.succ).trans σ) h) (1 : ℤ)
          else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [dif_neg (hrest j), smul_zero]
    rw [Fin.val_zero, pow_zero, one_smul, dif_pos hface0, hcons0, hsum_rest, add_zero]

end Cones

section SupportPreservation

private lemma bdryFull_range {I : Type} {n : ℕ} (σ : Fin (n + 2) → I) (τ : Fin (n + 1) → I)
    (hτ : τ ∈ (bdryFull I n (Finsupp.single σ 1)).support) :
    Set.range τ ⊆ Set.range σ := by
  classical
  simp only [bdryFull, chainHom_single, one_smul] at hτ
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  have hmem := Finsupp.support_single_subset (Finsupp.support_smul hk)
  rw [Finset.mem_singleton] at hmem
  subst hmem
  exact Set.range_comp_subset_range _ _

private lemma bdryOrd_range {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n + 2) ↪o I)
    (τ : Fin (n + 1) ↪o I)
    (hτ : τ ∈ (bdryOrd I n (Finsupp.single σ 1)).support) :
    Set.range (τ : Fin (n + 1) → I) ⊆ Set.range (σ : Fin (n + 2) → I) := by
  classical
  simp only [bdryOrd, chainHom_single, one_smul] at hτ
  obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hτ)
  have hmem := Finsupp.support_single_subset (Finsupp.support_smul hk)
  rw [Finset.mem_singleton] at hmem
  subst hmem
  rw [RelEmbedding.coe_trans]
  exact Set.range_comp_subset_range _ _

private lemma coneFull_range {I : Type} {m : I} {S : Set I} (hm : m ∈ S) {n : ℕ}
    (z : KFull I n) (hz : ∀ τ ∈ z.support, Set.range τ ⊆ S) :
    ∀ ρ ∈ (coneFull m n z).support, Set.range ρ ⊆ S := by
  classical
  intro ρ hρ
  conv_lhs at hρ => rw [← Finsupp.sum_single z]
  dsimp [Finsupp.sum] at hρ
  rw [map_sum] at hρ
  obtain ⟨τ, hτ, hρτ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρ)
  have h1 : Finsupp.single τ (z τ) = z τ • Finsupp.single τ (1 : ℤ) := by
    simp
  rw [h1, map_zsmul] at hρτ
  have hρ' := Finsupp.support_smul hρτ
  simp only [coneFull, chainHom_single, one_smul] at hρ'
  have hmem := Finsupp.support_single_subset hρ'
  rw [Finset.mem_singleton] at hmem
  subst hmem
  rw [Fin.range_cons]
  exact Set.insert_subset_iff.mpr ⟨hm, hz τ hτ⟩

private lemma coneOrd_range {I : Type} [LinearOrder I] {m : I} {S : Set I} (hm : m ∈ S) {n : ℕ}
    (z : KOrd I n) (hz : ∀ τ ∈ z.support, Set.range (τ : Fin (n + 1) → I) ⊆ S) :
    ∀ ρ ∈ (coneOrd m n z).support, Set.range (ρ : Fin (n + 2) → I) ⊆ S := by
  classical
  intro ρ hρ
  conv_lhs at hρ => rw [← Finsupp.sum_single z]
  dsimp [Finsupp.sum] at hρ
  rw [map_sum] at hρ
  obtain ⟨τ, hτ, hρτ⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hρ)
  have h1 : Finsupp.single τ (z τ) = z τ • Finsupp.single τ (1 : ℤ) := by
    simp
  rw [h1, map_zsmul] at hρτ
  have hρ' := Finsupp.support_smul hρτ
  dsimp [coneOrd] at hρ'
  rw [chainHom_single, one_smul] at hρ'
  split_ifs at hρ' with hlt
  · have hmem := Finsupp.support_single_subset hρ'
    rw [Finset.mem_singleton] at hmem
    subst hmem
    change Set.range (Fin.cons m (τ : Fin (n + 1) → I)) ⊆ S
    rw [Fin.range_cons]
    exact Set.insert_subset_iff.mpr ⟨hm, hz τ hτ⟩
  · simp at hρ'

private lemma map_support_range_subset {α β : Type} {toA : α → Set I} {toB : β → Set I}
    (L : (α →₀ ℤ) →+ (β →₀ ℤ)) (S : Set I)
    (hL : ∀ a b, b ∈ (L (Finsupp.single a 1)).support → toB b ⊆ toA a)
    (z : α →₀ ℤ) (hz : ∀ a ∈ z.support, toA a ⊆ S) :
    ∀ b ∈ (L z).support, toB b ⊆ S := by
  classical
  intro b hb
  conv_lhs at hb => rw [← Finsupp.sum_single z]
  dsimp [Finsupp.sum] at hb
  rw [map_sum] at hb
  obtain ⟨a, ha, hba⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
  have h1 : Finsupp.single a (z a) = z a • Finsupp.single a (1 : ℤ) := by
    simp
  rw [h1, map_zsmul] at hba
  exact (hL a b (Finsupp.support_smul hba)).trans (hz a ha)

end SupportPreservation

section AcyclicModels

private noncomputable def tupleMin {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n + 1) → I) : I :=
  (Finset.image σ Finset.univ).min' (Finset.image_nonempty.mpr Finset.univ_nonempty)

private lemma tupleMin_mem_range {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n + 1) → I) :
    tupleMin σ ∈ Set.range σ := by
  have hm := Finset.min'_mem (Finset.image σ Finset.univ)
    (Finset.image_nonempty.mpr Finset.univ_nonempty)
  rw [Finset.mem_image] at hm
  obtain ⟨k, _, hk⟩ := hm
  exact ⟨k, hk⟩

private lemma tupleMin_le_of_mem_range {I : Type} [LinearOrder I] {n : ℕ}
    (σ : Fin (n + 1) → I) {x : I} (hx : x ∈ Set.range σ) :
    tupleMin σ ≤ x := by
  obtain ⟨k, rfl⟩ := hx
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem σ (Finset.mem_univ k))

private noncomputable def ordRetract {I : Type} [LinearOrder I] :
    ∀ n : ℕ, KFull I n →+ KOrd I n
  | 0 => chainHom fun σ =>
      Finsupp.single
        (OrderEmbedding.ofStrictMono σ (show StrictMono σ from fun a b hab =>
          absurd (Fin.ext (by have := a.isLt; have := b.isLt; lia)) (ne_of_lt hab)))
        1
  | n + 1 => chainHom fun σ =>
      coneOrd (tupleMin σ) n (ordRetract n (bdryFull I n (Finsupp.single σ 1)))

private lemma ordRetract_range {I : Type} [LinearOrder I] :
    ∀ (n : ℕ) (σ : Fin (n + 1) → I) (τ : Fin (n + 1) ↪o I),
      τ ∈ (ordRetract n (Finsupp.single σ 1)).support →
        Set.range (τ : Fin (n + 1) → I) ⊆ Set.range σ
  | 0, σ, τ, hτ => by
    simp only [ordRetract, chainHom_single, one_smul] at hτ
    have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
    subst hmem
    exact subset_rfl
  | n + 1, σ, τ, hτ => by
    simp only [ordRetract, chainHom_single, one_smul] at hτ
    refine coneOrd_range (tupleMin_mem_range σ) _ ?_ τ hτ
    refine map_support_range_subset (ordRetract n) (Set.range σ)
      (ordRetract_range n) (bdryFull I n (Finsupp.single σ 1)) ?_
    exact fun ρ hρ => bdryFull_range σ ρ hρ

private lemma ordRetract_aug {I : Type} [LinearOrder I] :
    (augOrd I).comp (ordRetract 0) = augFull I := by
  apply chainAddHom_ext
  intro σ
  simp [ordRetract, augOrd, augFull, chainHom_single]

private lemma ordRetract_comm {I : Type} [LinearOrder I] :
    ∀ n : ℕ, (bdryOrd I n).comp (ordRetract (n + 1)) = (ordRetract n).comp (bdryFull I n)
  | 0 => by
    apply chainAddHom_ext
    intro σ
    simp only [AddMonoidHom.comp_apply]
    change bdryOrd I 0 (ordRetract 1 (Finsupp.single σ 1)) =
      ordRetract 0 (bdryFull I 0 (Finsupp.single σ 1))
    have hret1 : ordRetract 1 (Finsupp.single σ 1) =
        coneOrd (tupleMin σ) 0 (ordRetract 0 (bdryFull I 0 (Finsupp.single σ 1))) := by
      rw [show ordRetract 1 = chainHom fun σ =>
          coneOrd (tupleMin σ) 0 (ordRetract 0 (bdryFull I 0 (Finsupp.single σ 1))) from rfl,
        chainHom_single, one_smul]
    rw [hret1]
    set z := ordRetract 0 (bdryFull I 0 (Finsupp.single σ 1))
    have hz_le : ∀ τ ∈ z.support, tupleMin σ ≤ τ 0 := fun τ hτ =>
      tupleMin_le_of_mem_range σ (map_support_range_subset (ordRetract 0) (Set.range σ)
        (ordRetract_range 0) _ (fun ρ hρ => bdryFull_range σ ρ hρ) τ hτ
        (Set.mem_range_self 0))
    have haug : augOrd I z = 0 := by
      have h1 : augOrd I z = (augOrd I).comp (ordRetract 0) (bdryFull I 0 (Finsupp.single σ 1)) :=
        rfl
      rw [h1, ordRetract_aug]
      have h2 := congrArg (fun f : KFull I 1 →+ ℤ => f (Finsupp.single σ 1))
        (augFull_comp_bdryFull I)
      simpa [AddMonoidHom.comp_apply] using h2
    rw [bdryOrd_comp_coneOrd_zero (tupleMin σ) z hz_le, haug, zero_smul, sub_zero]
  | n + 1 => by
    apply chainAddHom_ext
    intro σ
    have hih := ordRetract_comm (I := I) n
    simp only [AddMonoidHom.comp_apply]
    change bdryOrd I (n + 1) (ordRetract (n + 2) (Finsupp.single σ 1)) =
      ordRetract (n + 1) (bdryFull I (n + 1) (Finsupp.single σ 1))
    dsimp [ordRetract]
    rw [chainHom_single, one_smul]
    set z := ordRetract (n + 1) (bdryFull I (n + 1) (Finsupp.single σ 1))
    have hz_le : ∀ τ ∈ z.support, tupleMin σ ≤ τ 0 := fun τ hτ =>
      tupleMin_le_of_mem_range σ (map_support_range_subset (ordRetract (n + 1)) (Set.range σ)
        (ordRetract_range (n + 1)) _ (fun ρ hρ => bdryFull_range σ ρ hρ) τ hτ
        (Set.mem_range_self 0))
    have hcyc : bdryOrd I n z = 0 := by
      have h1 : bdryOrd I n z =
          ((bdryOrd I n).comp (ordRetract (n + 1))) (bdryFull I (n + 1) (Finsupp.single σ 1)) := rfl
      rw [h1, hih, AddMonoidHom.comp_apply]
      have h2 := congrArg (fun f : KFull I (n + 2) →+ KFull I n => f (Finsupp.single σ 1))
        (bdryFull_comp_bdryFull I n)
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] at h2
      rw [h2, map_zero]
    have hcone := bdryOrd_comp_coneOrd_succ (tupleMin σ) n z hz_le
    rw [hcyc, map_zero, add_zero] at hcone
    exact hcone

private lemma ordRetract_comp_inclOrd {I : Type} [LinearOrder I] :
    ∀ n : ℕ, (ordRetract n).comp (inclOrd I n) = AddMonoidHom.id (KOrd I n)
  | 0 => by
    apply chainAddHom_ext
    intro τ
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    dsimp [inclOrd]
    rw [chainHom_single, one_smul]
    dsimp [ordRetract]
    rw [chainHom_single, one_smul]
    congr 1
  | n + 1 => by
    apply chainAddHom_ext
    intro τ
    have hih := ordRetract_comp_inclOrd (I := I) n
    simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
    dsimp [inclOrd]
    rw [chainHom_single, one_smul]
    dsimp [ordRetract]
    rw [chainHom_single, one_smul]
    have hbdry : bdryFull I n (Finsupp.single (τ : Fin (n + 2) → I) 1) =
        inclOrd I n (bdryOrd I n (Finsupp.single τ 1)) := by
      have h1 := congrArg (fun f : KOrd I (n + 1) →+ KFull I n => f (Finsupp.single τ 1))
        (bdryFull_comp_inclOrd I n)
      simpa [inclOrd, chainHom_single] using h1
    rw [hbdry]
    have hret : ordRetract n (inclOrd I n (bdryOrd I n (Finsupp.single τ 1))) =
        bdryOrd I n (Finsupp.single τ 1) :=
      congrArg (fun f : KOrd I n →+ KOrd I n => f (bdryOrd I n (Finsupp.single τ 1))) hih
    rw [hret]
    have hm : tupleMin (τ : Fin (n + 2) → I) = τ 0 := by
      refine le_antisymm (tupleMin_le_of_mem_range _ (Set.mem_range_self 0)) ?_
      have hmem := tupleMin_mem_range (τ : Fin (n + 2) → I)
      obtain ⟨k, hk⟩ := hmem
      rw [← hk]
      exact τ.monotone (Fin.zero_le k)
    rw [hm]
    cases n with
    | zero =>
      simp only [bdryOrd, chainHom_single, one_smul, map_sum, map_zsmul]
      rw [Fin.sum_univ_two]
      have hlt : τ 0 < ((Fin.succAboveOrderEmb (0 : Fin 2)).trans τ) 0 :=
        τ.strictMono (by decide)
      have hnlt : ¬ τ 0 < ((Fin.succAboveOrderEmb (1 : Fin 2)).trans τ) 0 := by
        have h00 : (1 : Fin 2).succAbove 0 = 0 := by decide
        simp [h00]
      have hcons : consOrd (τ 0) ((Fin.succAboveOrderEmb (0 : Fin 2)).trans τ) hlt = τ := by
        ext k
        fin_cases k <;> rfl
      simp only [coneOrd, Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one,
        chainHom_single, dif_pos hlt, dif_neg hnlt, hcons, smul_zero, add_zero]
    | succ k =>
      have hcone := bdryOrd_comp_coneOrd_succ (τ 0) (k + 1) (Finsupp.single τ 1) (by
        intro ρ hρ
        rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hρ)])
      have h0 : coneOrd (τ 0) (k + 2) (Finsupp.single τ 1) = 0 := by
        simp [coneOrd, chainHom_single]
      rw [h0, map_zero, zero_add] at hcone
      exact hcone

private noncomputable def chainHomotopy {I : Type} [LinearOrder I] :
    ∀ n : ℕ, KFull I n →+ KFull I (n + 1)
  | 0 => 0
  | n + 1 => chainHom fun σ =>
      coneFull (tupleMin σ) (n + 1)
        (Finsupp.single σ 1 - inclOrd I (n + 1) (ordRetract (n + 1) (Finsupp.single σ 1)) -
          chainHomotopy n (bdryFull I n (Finsupp.single σ 1)))

private lemma chainHomotopy_range {I : Type} [LinearOrder I] :
    ∀ (n : ℕ) (σ : Fin (n + 1) → I) (τ : Fin (n + 2) → I),
      τ ∈ (chainHomotopy n (Finsupp.single σ 1)).support →
        Set.range τ ⊆ Set.range σ
  | 0, σ, τ, hτ => by simp [chainHomotopy] at hτ
  | n + 1, σ, τ, hτ => by
    simp only [chainHomotopy, chainHom_single, one_smul] at hτ
    refine coneFull_range (tupleMin_mem_range σ) _ ?_ τ hτ
    intro ρ hρ
    rcases Finset.mem_union.mp (Finsupp.support_sub hρ) with hρ1 | hρ2
    · rcases Finset.mem_union.mp (Finsupp.support_sub hρ1) with hρ1a | hρ1b
      · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hρ1a)]
      · exact map_support_range_subset (inclOrd I (n + 1)) (Set.range σ)
          (fun a b hb => by
            simp only [inclOrd, chainHom_single, one_smul] at hb
            rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hb)])
          _ (ordRetract_range (n + 1) σ) ρ hρ1b
    · exact map_support_range_subset (chainHomotopy n) (Set.range σ)
        (chainHomotopy_range n) _ (fun a ha => bdryFull_range σ a ha) ρ hρ2

private lemma inclOrd_comp_ordRetract_zero {I : Type} [LinearOrder I] :
    (inclOrd I 0).comp (ordRetract 0) = AddMonoidHom.id (KFull I 0) := by
  apply chainAddHom_ext
  intro σ
  rw [AddMonoidHom.comp_apply, AddMonoidHom.id_apply]
  dsimp [ordRetract]
  rw [chainHom_single, one_smul]
  dsimp [inclOrd]
  rw [chainHom_single, one_smul]
  rfl

private lemma chainHomotopy_eq {I : Type} [LinearOrder I] :
    ∀ n : ℕ,
      (bdryFull I (n + 1)).comp (chainHomotopy (n + 1)) +
        (chainHomotopy n).comp (bdryFull I n) =
      AddMonoidHom.id (KFull I (n + 1)) - (inclOrd I (n + 1)).comp (ordRetract (n + 1))
  | 0 => by
    apply chainAddHom_ext
    intro σ
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply, chainHomotopy, AddMonoidHom.zero_apply, add_zero, chainHom_single,
      one_smul]
    set w : KFull I 1 :=
      Finsupp.single σ 1 - inclOrd I 1 (ordRetract 1 (Finsupp.single σ 1)) - 0
    have hw : bdryFull I 0 w = 0 := by
      simp only [w, sub_zero, map_sub]
      have hcomm1 := congrArg (fun f : KOrd I 1 →+ KFull I 0 =>
        f (ordRetract 1 (Finsupp.single σ 1))) (bdryFull_comp_inclOrd I 0)
      have hcomm2 := congrArg (fun f : KFull I 1 →+ KOrd I 0 => f (Finsupp.single σ 1))
        (ordRetract_comm 0)
      have hid := congrArg (fun f : KFull I 0 →+ KFull I 0 => f (bdryFull I 0 (Finsupp.single σ 1)))
        (inclOrd_comp_ordRetract_zero (I := I))
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply] at hcomm1 hcomm2 hid
      rw [hcomm1, hcomm2, hid, sub_self]
    have hcone := bdryFull_comp_coneFull_succ (tupleMin σ) 0 w
    rw [hw, map_zero, add_zero] at hcone
    simpa [w] using hcone
  | n + 1 => by
    apply chainAddHom_ext
    intro σ
    have hih := chainHomotopy_eq (I := I) n
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.id_apply]
    set w : KFull I (n + 2) :=
      Finsupp.single σ 1 - inclOrd I (n + 2) (ordRetract (n + 2) (Finsupp.single σ 1)) -
        chainHomotopy (n + 1) (bdryFull I (n + 1) (Finsupp.single σ 1))
    have hch : chainHomotopy (n + 2) (Finsupp.single σ 1) = coneFull (tupleMin σ) (n + 2) w := by
      rw [show chainHomotopy (n + 2) = chainHom fun σ =>
          coneFull (tupleMin σ) (n + 2)
            (Finsupp.single σ 1 - inclOrd I (n + 2) (ordRetract (n + 2) (Finsupp.single σ 1)) -
              chainHomotopy (n + 1) (bdryFull I (n + 1) (Finsupp.single σ 1))) from rfl,
        chainHom_single, one_smul]
    rw [hch]
    have hw : bdryFull I (n + 1) w = 0 := by
      simp only [w, map_sub]
      have hcomm1 := congrArg (fun f : KOrd I (n + 2) →+ KFull I (n + 1) =>
        f (ordRetract (n + 2) (Finsupp.single σ 1))) (bdryFull_comp_inclOrd I (n + 1))
      have hcomm2 := congrArg (fun f : KFull I (n + 2) →+ KOrd I (n + 1) =>
        f (Finsupp.single σ 1)) (ordRetract_comm (n + 1))
      have hih_val := congrArg (fun f : KFull I (n + 1) →+ KFull I (n + 1) =>
        f (bdryFull I (n + 1) (Finsupp.single σ 1))) hih
      have hdd := congrArg (fun f : KFull I (n + 2) →+ KFull I n => f (Finsupp.single σ 1))
        (bdryFull_comp_bdryFull I n)
      simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply,
        AddMonoidHom.id_apply, AddMonoidHom.zero_apply] at hcomm1 hcomm2 hih_val hdd
      rw [hdd, map_zero, add_zero] at hih_val
      rw [hcomm1, hcomm2, hih_val]
      exact sub_self _
    have hcone := bdryFull_comp_coneFull_succ (tupleMin σ) (n + 1) w
    rw [hw, map_zero, add_zero] at hcone
    rw [hcone]
    dsimp [w]
    exact sub_add_cancel _ _

end AcyclicModels

section Dualize

private lemma iInf_le_of_range_subset {X I : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) {m n : ℕ} (a : Fin (m + 1) → I) (b : Fin (n + 1) → I)
    (h : Set.range b ⊆ Set.range a) :
    (⨅ k, U (a k)) ≤ (⨅ k, U (b k)) :=
  le_iInf fun k => by
    obtain ⟨j, hj⟩ := h (Set.mem_range_self k)
    rw [← hj]
    exact iInf_le (fun r => U (a r)) j

private noncomputable def dualHom {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (L : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hL : ∀ a b, b ∈ (L (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a)) :
    (∀ b : B, ToType (F.obj (op (⨅ k, U (toB b k))))) →+
      (∀ a : A, ToType (F.obj (op (⨅ k, U (toA a k))))) where
  toFun α a :=
    ∑ b ∈ (L (Finsupp.single a 1)).support.attach,
      (L (Finsupp.single a 1) b.1) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hL a b.1 b.2))).op
          (α b.1)
  map_zero' := by
    funext a
    simp
  map_add' α β := by
    funext a
    simp [Finset.sum_add_distrib]

private lemma dualHom_eq_sum_superset {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (L : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hL : ∀ a b, b ∈ (L (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (α : ∀ b : B, ToType (F.obj (op (⨅ k, U (toB b k))))) (a : A)
    (s : Finset B) (hs_sub : (L (Finsupp.single a 1)).support ⊆ s)
    (hs_range : ∀ b ∈ s, Set.range (toB b) ⊆ Set.range (toA a)) :
    dualHom U F toA toB L hL α a =
      ∑ b ∈ s.attach,
        (L (Finsupp.single a 1) b.1) •
          F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hs_range b.1 b.2))).op
            (α b.1) := by
  classical
  dsimp [dualHom]
  let g : B → ToType (F.obj (op (⨅ k, U (toA a k)))) := fun b =>
    if hb : Set.range (toB b) ⊆ Set.range (toA a) then
      (L (Finsupp.single a 1) b) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b) hb)).op (α b)
    else 0
  have h1 : ∑ b ∈ (L (Finsupp.single a 1)).support.attach,
      (L (Finsupp.single a 1) b.1) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hL a b.1 b.2))).op
          (α b.1) =
      ∑ b ∈ (L (Finsupp.single a 1)).support, g b := by
    rw [← Finset.sum_attach (L (Finsupp.single a 1)).support g]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g, dif_pos (hL a b.1 b.2)]
  have h2 : ∑ b ∈ s.attach,
      (L (Finsupp.single a 1) b.1) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hs_range b.1 b.2))).op
          (α b.1) =
      ∑ b ∈ s, g b := by
    rw [← Finset.sum_attach s g]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [g, dif_pos (hs_range b.1 b.2)]
  rw [h1, h2]
  exact Finset.sum_subset hs_sub fun b _ hnot => by
    simp only [g, Finsupp.notMem_support_iff.mp hnot, zero_smul]
    split_ifs <;> rfl

private lemma dualHom_congr {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    {L₁ L₂ : (A →₀ ℤ) →+ (B →₀ ℤ)} (hEq : L₁ = L₂)
    (hL₁ : ∀ a b, b ∈ (L₁ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₂ : ∀ a b, b ∈ (L₂ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a)) :
    dualHom U F toA toB L₁ hL₁ = dualHom U F toA toB L₂ hL₂ := by
  subst hEq
  rfl

private lemma dualHom_id {X I A : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m : ℕ} (toA : A → Fin (m + 1) → I)
    (hId : ∀ a b, b ∈ (AddMonoidHom.id (A →₀ ℤ) (Finsupp.single a 1)).support →
      Set.range (toA b) ⊆ Set.range (toA a)) :
    dualHom U F toA toA (AddMonoidHom.id (A →₀ ℤ)) hId =
      AddMonoidHom.id (∀ a : A, ToType (F.obj (op (⨅ k, U (toA a k))))) := by
  ext α a
  rw [dualHom_eq_sum_superset U F toA toA (AddMonoidHom.id _) hId α a {a}
    (by simp) (by simp)]
  rw [Finset.sum_eq_single ⟨a, Finset.mem_singleton_self a⟩]
  · simp only [AddMonoidHom.id_apply, Finsupp.single_eq_same, one_zsmul]
    have hid : homOfLE (iInf_le_of_range_subset U (toA a) (toA a) (by simp)) = 𝟙 _ :=
      Subsingleton.elim _ _
    simp only [hid, op_id, CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  · intro b _ hb
    exfalso
    apply hb
    exact Subtype.ext (Finset.mem_singleton.mp b.2)
  · intro habs
    exact absurd (Finset.mem_attach _ _) habs

private lemma dualHom_zero {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (hZ : ∀ a b, b ∈ ((0 : (A →₀ ℤ) →+ (B →₀ ℤ)) (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a)) :
    dualHom U F toA toB 0 hZ = 0 := by
  ext α a
  simp [dualHom]

private lemma dualHom_add {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (L₁ L₂ : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hL₁ : ∀ a b, b ∈ (L₁ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₂ : ∀ a b, b ∈ (L₂ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₁₂ : ∀ a b, b ∈ ((L₁ + L₂) (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a)) :
    dualHom U F toA toB (L₁ + L₂) hL₁₂ =
      dualHom U F toA toB L₁ hL₁ + dualHom U F toA toB L₂ hL₂ := by
  classical
  ext α a
  let s := (L₁ (Finsupp.single a 1)).support ∪ (L₂ (Finsupp.single a 1)).support
  have hs_sub₁ : (L₁ (Finsupp.single a 1)).support ⊆ s := Finset.subset_union_left
  have hs_sub₂ : (L₂ (Finsupp.single a 1)).support ⊆ s := Finset.subset_union_right
  have hs_sub₁₂ : ((L₁ + L₂) (Finsupp.single a 1)).support ⊆ s := Finsupp.support_add
  have hs_range : ∀ b ∈ s, Set.range (toB b) ⊆ Set.range (toA a) := by
    intro b hb
    rcases Finset.mem_union.mp hb with hb1 | hb2
    · exact hL₁ a b hb1
    · exact hL₂ a b hb2
  rw [AddMonoidHom.add_apply, Pi.add_apply,
    dualHom_eq_sum_superset U F toA toB (L₁ + L₂) hL₁₂ α a s hs_sub₁₂ hs_range,
    dualHom_eq_sum_superset U F toA toB L₁ hL₁ α a s hs_sub₁ hs_range,
    dualHom_eq_sum_superset U F toA toB L₂ hL₂ α a s hs_sub₂ hs_range,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [add_smul]

private lemma dualHom_sub {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (L₁ L₂ : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hL₁ : ∀ a b, b ∈ (L₁ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₂ : ∀ a b, b ∈ (L₂ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₁₂ : ∀ a b, b ∈ ((L₁ - L₂) (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a)) :
    dualHom U F toA toB (L₁ - L₂) hL₁₂ =
      dualHom U F toA toB L₁ hL₁ - dualHom U F toA toB L₂ hL₂ := by
  have hplus := dualHom_add U F toA toB (L₁ - L₂) L₂ hL₁₂ hL₂ (by simpa using hL₁)
  have hcongr := dualHom_congr U F toA toB (sub_add_cancel L₁ L₂) (by simpa using hL₁) hL₁
  rw [hcongr] at hplus
  exact eq_sub_of_add_eq hplus.symm

private lemma dualHom_comp {X I A B C : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n p : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (toC : C → Fin (p + 1) → I)
    (L₁ : (A →₀ ℤ) →+ (B →₀ ℤ)) (L₂ : (B →₀ ℤ) →+ (C →₀ ℤ))
    (hL₁ : ∀ a b, b ∈ (L₁ (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (hL₂ : ∀ b c, c ∈ (L₂ (Finsupp.single b 1)).support →
      Set.range (toC c) ⊆ Set.range (toB b))
    (hL₁₂ : ∀ a c, c ∈ ((L₂.comp L₁) (Finsupp.single a 1)).support →
      Set.range (toC c) ⊆ Set.range (toA a)) :
    dualHom U F toA toC (L₂.comp L₁) hL₁₂ =
      (dualHom U F toA toB L₁ hL₁).comp (dualHom U F toB toC L₂ hL₂) := by
  classical
  ext α a
  let s : Finset C :=
    (L₁ (Finsupp.single a 1)).support.biUnion fun b => (L₂ (Finsupp.single b 1)).support
  have hs_sub : ((L₂.comp L₁) (Finsupp.single a 1)).support ⊆ s := by
    intro c hc
    rw [AddMonoidHom.comp_apply] at hc
    conv_lhs at hc => rw [← Finsupp.sum_single (L₁ (Finsupp.single a 1))]
    dsimp [Finsupp.sum] at hc
    rw [map_sum] at hc
    obtain ⟨b, hb, hbc⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hc)
    have h1 : Finsupp.single b (L₁ (Finsupp.single a 1) b) =
        L₁ (Finsupp.single a 1) b • Finsupp.single b (1 : ℤ) := by
      simp
    rw [h1, map_zsmul] at hbc
    exact Finset.mem_biUnion.mpr ⟨b, hb, Finsupp.mem_support_iff.mpr fun h0 =>
      Finsupp.mem_support_iff.mp hbc (by rw [Finsupp.smul_apply, h0, smul_zero])⟩
  have hs_range : ∀ c ∈ s, Set.range (toC c) ⊆ Set.range (toA a) := by
    intro c hc
    obtain ⟨b, hb, hbc⟩ := Finset.mem_biUnion.mp hc
    exact (hL₂ b c hbc).trans (hL₁ a b hb)
  rw [AddMonoidHom.comp_apply,
    dualHom_eq_sum_superset U F toA toC (L₂.comp L₁) hL₁₂ α a s hs_sub hs_range]
  dsimp [dualHom]
  have hrhs : ∑ b ∈ (L₁ (Finsupp.single a 1)).support.attach,
      (L₁ (Finsupp.single a 1) b.1) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hL₁ a b.1 b.2))).op
          (∑ c ∈ (L₂ (Finsupp.single b.1 1)).support.attach,
            (L₂ (Finsupp.single b.1 1) c.1) •
              F.map (homOfLE (iInf_le_of_range_subset U (toB b.1) (toC c.1) (hL₂ b.1 c.1 c.2))).op
                (α c.1)) =
      ∑ b ∈ (L₁ (Finsupp.single a 1)).support,
        ∑ c ∈ s.attach,
          ((L₁ (Finsupp.single a 1) b) * (L₂ (Finsupp.single b 1) c.1)) •
            F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c.1)
              (hs_range c.1 c.2))).op (α c.1) := by
    rw [← Finset.sum_attach (L₁ (Finsupp.single a 1)).support (fun b =>
      ∑ c ∈ s.attach, ((L₁ (Finsupp.single a 1) b) * (L₂ (Finsupp.single b 1) c.1)) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c.1)
          (hs_range c.1 c.2))).op (α c.1))]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hsmul_sum : ∀ {ι M : Type} [AddCommGroup M] (c : ℤ) (t : Finset ι) (f : ι → M),
        c • ∑ i ∈ t, f i = ∑ i ∈ t, c • f i := by
      intro ι M _ c t f
      induction t using Finset.induction with
      | empty => simp
      | insert x t hx ih => simp [Finset.sum_insert hx, smul_add, ih]
    rw [map_sum, hsmul_sum]
    have hterm : ∑ c ∈ (L₂ (Finsupp.single b.1 1)).support.attach,
        (L₁ (Finsupp.single a 1) b.1) •
          F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hL₁ a b.1 b.2))).op
            ((L₂ (Finsupp.single b.1 1) c.1) •
              F.map (homOfLE (iInf_le_of_range_subset U (toB b.1) (toC c.1)
                (hL₂ b.1 c.1 c.2))).op (α c.1)) =
        ∑ c ∈ (L₂ (Finsupp.single b.1 1)).support,
          if hc : Set.range (toC c) ⊆ Set.range (toA a) then
            ((L₁ (Finsupp.single a 1) b.1) * (L₂ (Finsupp.single b.1 1) c)) •
              F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c) hc)).op (α c)
          else 0 := by
      rw [← Finset.sum_attach (L₂ (Finsupp.single b.1 1)).support (fun c =>
        if hc : Set.range (toC c) ⊆ Set.range (toA a) then
          ((L₁ (Finsupp.single a 1) b.1) * (L₂ (Finsupp.single b.1 1) c)) •
            F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c) hc)).op (α c)
        else 0)]
      refine Finset.sum_congr rfl fun c _ => ?_
      have hc_sub : Set.range (toC c.1) ⊆ Set.range (toA a) :=
        (hL₂ b.1 c.1 c.2).trans (hL₁ a b.1 b.2)
      rw [dif_pos hc_sub, map_zsmul, smul_smul, ← ConcreteCategory.comp_apply,
        ← CategoryTheory.Functor.map_comp]
      rfl
    rw [hterm]
    have hsub_b : (L₂ (Finsupp.single b.1 1)).support ⊆ s :=
      Finset.subset_biUnion_of_mem (fun x => (L₂ (Finsupp.single x 1)).support) b.2
    have h1 : (∑ c ∈ (L₂ (Finsupp.single b.1 1)).support,
        if hc : Set.range (toC c) ⊆ Set.range (toA a) then
          ((L₁ (Finsupp.single a 1) b.1) * (L₂ (Finsupp.single b.1 1) c)) •
            F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c) hc)).op (α c)
        else 0) =
        ∑ c ∈ s,
          if hc : Set.range (toC c) ⊆ Set.range (toA a) then
            ((L₁ (Finsupp.single a 1) b.1) * (L₂ (Finsupp.single b.1 1) c)) •
              F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c) hc)).op (α c)
          else 0 := by
      refine Finset.sum_subset hsub_b fun c _ hnot => ?_
      simp [Finsupp.notMem_support_iff.mp hnot]
    rw [h1, ← Finset.sum_attach s (fun c =>
      if hc : Set.range (toC c) ⊆ Set.range (toA a) then
        ((L₁ (Finsupp.single a 1) b.1) * (L₂ (Finsupp.single b.1 1) c)) •
          F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toC c) hc)).op (α c)
      else 0)]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [dif_pos (hs_range c.1 c.2)]
  rw [hrhs, Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hsum_zsmul : ∀ {ι M : Type} [AddCommGroup M] (t : Finset ι) (f : ι → ℤ) (x : M),
      (∑ i ∈ t, f i) • x = ∑ i ∈ t, f i • x := by
    intro ι M _ t f x
    induction t using Finset.induction with
    | empty => simp
    | insert a t ha ih => simp [Finset.sum_insert ha, add_zsmul, ih]
  rw [← hsum_zsmul]
  congr 1
  conv_lhs => rw [← Finsupp.sum_single (L₁ (Finsupp.single a 1))]
  dsimp [Finsupp.sum]
  rw [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h1 : Finsupp.single b (L₁ (Finsupp.single a 1) b) =
      L₁ (Finsupp.single a 1) b • Finsupp.single b (1 : ℤ) := by
    simp
  rw [h1, map_zsmul, Finsupp.smul_apply, smul_eq_mul]

private lemma dualHom_alternating_eq {X I A B : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0})
    {m n d : ℕ} (toA : A → Fin (m + 1) → I) (toB : B → Fin (n + 1) → I)
    (face : A → Fin d → B)
    (L : (A →₀ ℤ) →+ (B →₀ ℤ))
    (hL_def : ∀ a : A, L (Finsupp.single a 1) =
      ∑ k : Fin d, ((-1 : ℤ) ^ (k : ℕ)) • Finsupp.single (face a k) 1)
    (hface_sub : ∀ a k, Set.range (toB (face a k)) ⊆ Set.range (toA a))
    (hL : ∀ a b, b ∈ (L (Finsupp.single a 1)).support →
      Set.range (toB b) ⊆ Set.range (toA a))
    (α : ∀ b : B, ToType (F.obj (op (⨅ k, U (toB b k))))) (a : A) :
    dualHom U F toA toB L hL α a =
      ∑ k : Fin d, ((-1 : ℤ) ^ (k : ℕ)) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB (face a k))
          (hface_sub a k))).op (α (face a k)) := by
  classical
  let s : Finset B := Finset.univ.image (face a)
  have hs_sub : (L (Finsupp.single a 1)).support ⊆ s := by
    intro b hb
    rw [hL_def a] at hb
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hb)
    have hmem := Finsupp.support_single_subset (Finsupp.mem_support_iff.mpr fun h0 =>
      Finsupp.mem_support_iff.mp hk (by rw [Finsupp.smul_apply, h0, smul_zero]))
    rw [Finset.mem_singleton] at hmem
    exact Finset.mem_image.mpr ⟨k, Finset.mem_univ k, hmem.symm⟩
  have hs_range : ∀ b ∈ s, Set.range (toB b) ⊆ Set.range (toA a) := by
    intro b hb
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hb
    exact hface_sub a k
  rw [dualHom_eq_sum_superset U F toA toB L hL α a s hs_sub hs_range]
  let term : B → ToType (F.obj (op (⨅ k, U (toA a k)))) := fun b =>
    if hb : Set.range (toB b) ⊆ Set.range (toA a) then
      (L (Finsupp.single a 1) b) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b) hb)).op (α b)
    else 0
  have hclean : ∑ b ∈ s.attach,
      (L (Finsupp.single a 1) b.1) •
        F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB b.1) (hs_range b.1 b.2))).op
          (α b.1) =
      ∑ b ∈ s, term b := by
    rw [← Finset.sum_attach s term]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [term, dif_pos (hs_range b.1 b.2)]
  rw [hclean]
  have hcoeff : ∀ b, L (Finsupp.single a 1) b =
      ∑ k ∈ Finset.univ.filter (fun k => face a k = b), ((-1 : ℤ) ^ (k : ℕ)) := by
    intro b
    rw [hL_def a, Finsupp.coe_finsetSum, Finset.sum_apply]
    simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.single_apply, mul_ite,
      mul_one, mul_zero]
    rw [← Finset.sum_filter]
  have hrewrite : ∀ b ∈ s,
      term b = ∑ k ∈ Finset.univ.filter (fun k => face a k = b),
        ((-1 : ℤ) ^ (k : ℕ)) •
          F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB (face a k))
            (hface_sub a k))).op (α (face a k)) := by
    intro b hb
    have hsum_zsmul : ∀ {ι M : Type} [AddCommGroup M] (t : Finset ι) (f : ι → ℤ) (x : M),
        (∑ i ∈ t, f i) • x = ∑ i ∈ t, f i • x := by
      intro ι M _ t f x
      induction t using Finset.induction with
      | empty => simp
      | insert a t ha ih => simp [Finset.sum_insert ha, add_zsmul, ih]
    simp only [term, dif_pos (hs_range b hb), hcoeff b]
    rw [hsum_zsmul]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_filter] at hk
    have hfk : face a k = b := hk.2
    subst hfk
    rfl
  rw [Finset.sum_congr rfl hrewrite]
  exact Finset.sum_fiberwise_of_maps_to
    (fun k _ => Finset.mem_image_of_mem (face a) (Finset.mem_univ k))
    (fun k => ((-1 : ℤ) ^ (k : ℕ)) •
      F.map (homOfLE (iInf_le_of_range_subset U (toA a) (toB (face a k))
        (hface_sub a k))).op (α (face a k)))

private lemma dualHom_bdryFull {X I : Type} [TopologicalSpace X]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0}) (n : ℕ) :
    dualHom U F (id : (Fin (n + 2) → I) → _) (id : (Fin (n + 1) → I) → _)
      (bdryFull I n) bdryFull_range = dFull X I U F n := by
  ext α σ
  rw [dualHom_alternating_eq U F id id (fun a k => a ∘ k.succAbove) (bdryFull I n)
    (fun a => by simp [bdryFull, chainHom_single])
    (fun a k => Set.range_comp_subset_range _ _) bdryFull_range α σ]
  rfl

private lemma dualHom_bdryOrd {X I : Type} [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0}) (n : ℕ) :
    dualHom U F (fun τ : Fin (n + 2) ↪o I => (τ : Fin (n + 2) → I))
      (fun τ : Fin (n + 1) ↪o I => (τ : Fin (n + 1) → I))
      (bdryOrd I n) bdryOrd_range = dOrd X I U F n := by
  ext α σ
  rw [dualHom_alternating_eq U F (fun τ : Fin (n + 2) ↪o I => (τ : Fin (n + 2) → I))
    (fun τ : Fin (n + 1) ↪o I => (τ : Fin (n + 1) → I))
    (fun a k => (Fin.succAboveOrderEmb k).trans a) (bdryOrd I n)
    (fun a => by simp [bdryOrd, chainHom_single])
    (fun a k => by rw [RelEmbedding.coe_trans]; exact Set.range_comp_subset_range _ _)
    bdryOrd_range α σ]
  rfl

private lemma inclOrd_range {I : Type} [LinearOrder I] {n : ℕ} (σ : Fin (n + 1) ↪o I)
    (τ : Fin (n + 1) → I) (hτ : τ ∈ (inclOrd I n (Finsupp.single σ 1)).support) :
    Set.range τ ⊆ Set.range (σ : Fin (n + 1) → I) := by
  dsimp [inclOrd] at hτ
  rw [chainHom_single, one_smul] at hτ
  have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hτ)
  rw [hmem]

private lemma dualHom_inclOrd {X I : Type} [TopologicalSpace X] [LinearOrder I]
    (U : I → Opens (TopCat.of X)) (F : (TopCat.of X).Presheaf AddCommGrpCat.{0}) (n : ℕ) :
    dualHom U F (fun τ : Fin (n + 1) ↪o I => (τ : Fin (n + 1) → I))
      (id : (Fin (n + 1) → I) → _) (inclOrd I n) inclOrd_range =
      cechRestrict X I U F n := by
  ext α σ
  rw [dualHom_eq_sum_superset U F _ id (inclOrd I n) _ α σ {(σ : Fin (n + 1) → I)}
    (by
      dsimp [inclOrd]
      rw [chainHom_single, one_smul]
      simp)
    (by simp)]
  rw [Finset.sum_eq_single ⟨(σ : Fin (n + 1) → I), Finset.mem_singleton_self _⟩]
  · dsimp [inclOrd, cechRestrict]
    rw [chainHom_single, one_smul]
    simp only [Finsupp.single_eq_same, one_zsmul]
    simp only [CategoryTheory.Functor.map_id, ConcreteCategory.id_apply]
  · intro b _ hb
    exfalso
    apply hb
    exact Subtype.ext (Finset.mem_singleton.mp b.2)
  · intro habs
    exact absurd (Finset.mem_attach _ _) habs

end Dualize

end OMA.P_mo_65529

theorem OMA.solution : type_of% @OMA.S_mo_65529.main := by
  intro X I _ _ U F n
  let toFull : (Fin (n + 1) → I) → Fin (n + 1) → I := id
  let toOrd : (Fin (n + 1) ↪o I) → Fin (n + 1) → I := fun τ => (τ : Fin (n + 1) → I)
  let ι : CechOrd X I U F n →+ CechFull X I U F n :=
    OMA.P_mo_65529.dualHom U F toFull toOrd (OMA.P_mo_65529.ordRetract n)
      (OMA.P_mo_65529.ordRetract_range n)
  have hpi_iota : (cechRestrict X I U F n).comp ι = AddMonoidHom.id (CechOrd X I U F n) := by
    have hcomp := OMA.P_mo_65529.dualHom_comp U F toOrd toFull toOrd
      (OMA.P_mo_65529.inclOrd I n) (OMA.P_mo_65529.ordRetract n)
      OMA.P_mo_65529.inclOrd_range
      (OMA.P_mo_65529.ordRetract_range n)
      (fun a b hb => by
        rw [OMA.P_mo_65529.ordRetract_comp_inclOrd n] at hb
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
    rw [OMA.P_mo_65529.dualHom_inclOrd] at hcomp
    rw [← hcomp]
    have hcongr := OMA.P_mo_65529.dualHom_congr U F toOrd toOrd
      (OMA.P_mo_65529.ordRetract_comp_inclOrd n)
      (fun a b hb => by
        rw [OMA.P_mo_65529.ordRetract_comp_inclOrd n] at hb
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
      (fun a b hb => by
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
    rw [hcongr, OMA.P_mo_65529.dualHom_id]
  have hsurj : Function.Surjective (cechRestrictCohom X I U F n) := by
    intro y
    obtain ⟨⟨β, hβ⟩, rfl⟩ := QuotientAddGroup.mk_surjective y
    have hιβ : ι β ∈ AddMonoidHom.ker (dFull X I U F n) := by
      rw [AddMonoidHom.mem_ker]
      let toFull1 : (Fin (n + 2) → I) → Fin (n + 2) → I := id
      let toOrd1 : (Fin (n + 2) ↪o I) → Fin (n + 2) → I := fun τ => (τ : Fin (n + 2) → I)
      have hcomm1 := OMA.P_mo_65529.dualHom_comp U F toFull1 toFull toOrd
        (OMA.P_mo_65529.bdryFull I n) (OMA.P_mo_65529.ordRetract n)
        (OMA.P_mo_65529.bdryFull_range) (OMA.P_mo_65529.ordRetract_range n)
        (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.ordRetract n)
          (Set.range a) (OMA.P_mo_65529.ordRetract_range n) _
          (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
      rw [OMA.P_mo_65529.dualHom_bdryFull] at hcomm1
      have hcomm2 := OMA.P_mo_65529.dualHom_comp U F toFull1 toOrd1 toOrd
        (OMA.P_mo_65529.ordRetract (n + 1)) (OMA.P_mo_65529.bdryOrd I n)
        (OMA.P_mo_65529.ordRetract_range (n + 1)) (OMA.P_mo_65529.bdryOrd_range)
        (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryOrd I n)
          (Set.range a) (OMA.P_mo_65529.bdryOrd_range) _
          (OMA.P_mo_65529.ordRetract_range (n + 1) a) b hb)
      have hcongr := OMA.P_mo_65529.dualHom_congr U F toFull1 toOrd
        (OMA.P_mo_65529.ordRetract_comm n)
        (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryOrd I n)
          (Set.range a) (OMA.P_mo_65529.bdryOrd_range) _
          (OMA.P_mo_65529.ordRetract_range (n + 1) a) b hb)
        (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.ordRetract n)
          (Set.range a) (OMA.P_mo_65529.ordRetract_range n) _
          (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
      have heq := hcomm1.symm.trans (hcongr.symm.trans hcomm2)
      have hval := congrArg (fun f : CechOrd X I U F n →+ CechFull X I U F (n + 1) => f β) heq
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply] at hval
      rw [hval]
      have hbdry_zero : OMA.P_mo_65529.dualHom U F toOrd1 toOrd (OMA.P_mo_65529.bdryOrd I n)
          OMA.P_mo_65529.bdryOrd_range β = 0 := by
        rw [OMA.P_mo_65529.dualHom_bdryOrd]
        exact AddMonoidHom.mem_ker.mp hβ
      rw [hbdry_zero, map_zero]
    refine ⟨QuotientAddGroup.mk ⟨ι β, hιβ⟩, ?_⟩
    apply congrArg QuotientAddGroup.mk
    apply Subtype.ext
    exact congrArg (fun f : CechOrd X I U F n →+ CechOrd X I U F n => f β) hpi_iota
  refine ⟨?_, hsurj⟩
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨α, hα⟩, rfl⟩ := QuotientAddGroup.mk_surjective x
  change (QuotientAddGroup.mk ⟨α, hα⟩ :
    AddMonoidHom.ker (dFull X I U F n) ⧸ cohomSub (dFull X I U F) n) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  change (QuotientAddGroup.mk (cechRestrictCocycle X I U F n ⟨α, hα⟩) :
    AddMonoidHom.ker (dOrd X I U F n) ⧸ cohomSub (dOrd X I U F) n) = 0 at hx
  rw [QuotientAddGroup.eq_zero_iff] at hx
  cases n with
  | zero =>
    change cechRestrictCocycle X I U F 0 ⟨α, hα⟩ = 0 at hx
    have hα0 : cechRestrict X I U F 0 α = 0 := congrArg Subtype.val hx
    have hid := OMA.P_mo_65529.dualHom_comp U F toFull toOrd toFull
      (OMA.P_mo_65529.ordRetract 0) (OMA.P_mo_65529.inclOrd I 0)
      (OMA.P_mo_65529.ordRetract_range 0)
      OMA.P_mo_65529.inclOrd_range
      (fun a b hb => by
        rw [OMA.P_mo_65529.inclOrd_comp_ordRetract_zero] at hb
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
    rw [OMA.P_mo_65529.dualHom_inclOrd] at hid
    have hcongr := OMA.P_mo_65529.dualHom_congr U F toFull toFull
      (OMA.P_mo_65529.inclOrd_comp_ordRetract_zero (I := I))
      (fun a b hb => by
        rw [OMA.P_mo_65529.inclOrd_comp_ordRetract_zero] at hb
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
      (fun a b hb => by
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
    rw [hcongr, OMA.P_mo_65529.dualHom_id] at hid
    have hα_zero : α = 0 := by
      have hval := congrArg (fun f : CechFull X I U F 0 →+ CechFull X I U F 0 => f α) hid
      simp only [AddMonoidHom.comp_apply] at hval
      change α = ι (cechRestrict X I U F 0 α) at hval
      rw [hval, hα0, map_zero]
    simp [cohomSub, hα_zero]
  | succ m =>
    obtain ⟨γ, hγ⟩ := hx
    have hγ' : dOrd X I U F m γ = cechRestrict X I U F (m + 1) α := hγ
    let toFull0 : (Fin (m + 1) → I) → Fin (m + 1) → I := id
    let toFull2 : (Fin (m + 3) → I) → Fin (m + 3) → I := id
    let toOrd0 : (Fin (m + 1) ↪o I) → Fin (m + 1) → I := fun τ => (τ : Fin (m + 1) → I)
    let ι0 : CechOrd X I U F m →+ CechFull X I U F m :=
      OMA.P_mo_65529.dualHom U F toFull0 toOrd0 (OMA.P_mo_65529.ordRetract m)
        (OMA.P_mo_65529.ordRetract_range m)
    have hcomm1 := OMA.P_mo_65529.dualHom_comp U F toFull toFull0 toOrd0
      (OMA.P_mo_65529.bdryFull I m) (OMA.P_mo_65529.ordRetract m)
      (OMA.P_mo_65529.bdryFull_range) (OMA.P_mo_65529.ordRetract_range m)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.ordRetract m)
        (Set.range a) (OMA.P_mo_65529.ordRetract_range m) _
        (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
    rw [OMA.P_mo_65529.dualHom_bdryFull] at hcomm1
    have hcomm2 := OMA.P_mo_65529.dualHom_comp U F toFull toOrd toOrd0
      (OMA.P_mo_65529.ordRetract (m + 1)) (OMA.P_mo_65529.bdryOrd I m)
      (OMA.P_mo_65529.ordRetract_range (m + 1)) (OMA.P_mo_65529.bdryOrd_range)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryOrd I m)
        (Set.range a) (OMA.P_mo_65529.bdryOrd_range) _
        (OMA.P_mo_65529.ordRetract_range (m + 1) a) b hb)
    rw [OMA.P_mo_65529.dualHom_bdryOrd] at hcomm2
    have hcongr := OMA.P_mo_65529.dualHom_congr U F toFull toOrd0
      (OMA.P_mo_65529.ordRetract_comm m)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryOrd I m)
        (Set.range a) (OMA.P_mo_65529.bdryOrd_range) _
        (OMA.P_mo_65529.ordRetract_range (m + 1) a) b hb)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.ordRetract m)
        (Set.range a) (OMA.P_mo_65529.ordRetract_range m) _
        (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
    have hd_iota := hcomm1.symm.trans (hcongr.symm.trans hcomm2)
    have hι_res : ι (cechRestrict X I U F (m + 1) α) = dFull X I U F m (ι0 γ) := by
      rw [← hγ']
      exact (congrArg (fun f : CechOrd X I U F m →+ CechFull X I U F (m + 1) => f γ)
        hd_iota).symm
    let H0 : CechFull X I U F (m + 1) →+ CechFull X I U F m :=
      OMA.P_mo_65529.dualHom U F toFull0 toFull (OMA.P_mo_65529.chainHomotopy m)
        (OMA.P_mo_65529.chainHomotopy_range m)
    have hA1 := OMA.P_mo_65529.dualHom_comp U F toFull toFull2 toFull
      (OMA.P_mo_65529.chainHomotopy (m + 1)) (OMA.P_mo_65529.bdryFull I (m + 1))
      (OMA.P_mo_65529.chainHomotopy_range (m + 1)) (OMA.P_mo_65529.bdryFull_range)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryFull I (m + 1))
        (Set.range a) (OMA.P_mo_65529.bdryFull_range) _
        (OMA.P_mo_65529.chainHomotopy_range (m + 1) a) b hb)
    rw [OMA.P_mo_65529.dualHom_bdryFull] at hA1
    have hA2 := OMA.P_mo_65529.dualHom_comp U F toFull toFull0 toFull
      (OMA.P_mo_65529.bdryFull I m) (OMA.P_mo_65529.chainHomotopy m)
      (OMA.P_mo_65529.bdryFull_range) (OMA.P_mo_65529.chainHomotopy_range m)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.chainHomotopy m)
        (Set.range a) (OMA.P_mo_65529.chainHomotopy_range m) _
        (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
    rw [OMA.P_mo_65529.dualHom_bdryFull] at hA2
    have hB := OMA.P_mo_65529.dualHom_comp U F toFull toOrd toFull
      (OMA.P_mo_65529.ordRetract (m + 1)) (OMA.P_mo_65529.inclOrd I (m + 1))
      (OMA.P_mo_65529.ordRetract_range (m + 1))
      OMA.P_mo_65529.inclOrd_range
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.inclOrd I (m + 1))
        (Set.range a) OMA.P_mo_65529.inclOrd_range
        _ (OMA.P_mo_65529.ordRetract_range (m + 1) a) b hb)
    rw [OMA.P_mo_65529.dualHom_inclOrd] at hB
    have hL_range : ∀ a b, b ∈ (((OMA.P_mo_65529.bdryFull I (m + 1)).comp
        (OMA.P_mo_65529.chainHomotopy (m + 1)) +
        (OMA.P_mo_65529.chainHomotopy m).comp (OMA.P_mo_65529.bdryFull I m))
        (Finsupp.single a 1)).support → Set.range (toFull b) ⊆ Set.range (toFull a) := by
      intro a b hb
      rcases Finset.mem_union.mp (Finsupp.support_add hb) with hb1 | hb2
      · exact OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryFull I (m + 1))
          (Set.range a) (OMA.P_mo_65529.bdryFull_range) _
          (OMA.P_mo_65529.chainHomotopy_range (m + 1) a) b hb1
      · exact OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.chainHomotopy m)
          (Set.range a) (OMA.P_mo_65529.chainHomotopy_range m) _
          (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb2
    have hR_range : ∀ a b, b ∈ ((AddMonoidHom.id (OMA.P_mo_65529.KFull I (m + 1)) -
        (OMA.P_mo_65529.inclOrd I (m + 1)).comp (OMA.P_mo_65529.ordRetract (m + 1)))
        (Finsupp.single a 1)).support → Set.range (toFull b) ⊆ Set.range (toFull a) := by
      intro a b hb
      rcases Finset.mem_union.mp (Finsupp.support_sub hb) with hb1 | hb2
      · have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb1)
        rw [hmem]
      · exact OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.inclOrd I (m + 1))
          (Set.range a) OMA.P_mo_65529.inclOrd_range
          _ (OMA.P_mo_65529.ordRetract_range (m + 1) a) b hb2
    have hadd := OMA.P_mo_65529.dualHom_add U F toFull toFull
      ((OMA.P_mo_65529.bdryFull I (m + 1)).comp (OMA.P_mo_65529.chainHomotopy (m + 1)))
      ((OMA.P_mo_65529.chainHomotopy m).comp (OMA.P_mo_65529.bdryFull I m))
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.bdryFull I (m + 1))
        (Set.range a) (OMA.P_mo_65529.bdryFull_range) _
        (OMA.P_mo_65529.chainHomotopy_range (m + 1) a) b hb)
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.chainHomotopy m)
        (Set.range a) (OMA.P_mo_65529.chainHomotopy_range m) _
        (fun ρ hρ => OMA.P_mo_65529.bdryFull_range a ρ hρ) b hb)
      hL_range
    have hsub := OMA.P_mo_65529.dualHom_sub U F toFull toFull
      (AddMonoidHom.id _)
      ((OMA.P_mo_65529.inclOrd I (m + 1)).comp (OMA.P_mo_65529.ordRetract (m + 1)))
      (fun a b hb => by
        have hmem := Finset.mem_singleton.mp (Finsupp.support_single_subset hb)
        rw [hmem])
      (fun a b hb => OMA.P_mo_65529.map_support_range_subset (OMA.P_mo_65529.inclOrd I (m + 1))
        (Set.range a) OMA.P_mo_65529.inclOrd_range
        _ (OMA.P_mo_65529.ordRetract_range (m + 1) a) b hb)
      hR_range
    have hcongr_htpy := OMA.P_mo_65529.dualHom_congr U F toFull toFull
      (OMA.P_mo_65529.chainHomotopy_eq m) hL_range hR_range
    rw [hadd, hA1, hA2, hsub, OMA.P_mo_65529.dualHom_id, hB] at hcongr_htpy
    have hval := congrArg (fun f : CechFull X I U F (m + 1) →+ CechFull X I U F (m + 1) => f α)
      hcongr_htpy
    simp only [AddMonoidHom.add_apply, AddMonoidHom.sub_apply,
      AddMonoidHom.comp_apply] at hval
    have hα_coc : dFull X I U F (m + 1) α = 0 := AddMonoidHom.mem_ker.mp hα
    rw [hα_coc, map_zero, zero_add] at hval
    change dFull X I U F m (H0 α) = α - ι (cechRestrict X I U F (m + 1) α) at hval
    refine ⟨H0 α + ι0 γ, ?_⟩
    change dFull X I U F m (H0 α + ι0 γ) = α
    rw [map_add, ← hι_res, hval, sub_add_cancel]
