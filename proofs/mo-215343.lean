import OMAStatements.S_mo_215343
import Mathlib

instance OMA.matchDecidable215343 (n : ℕ) (s t : Fin (2 * n - 1) → Bool) :
    Decidable (OMA.S_mo_215343.Match n s t) := by
  unfold OMA.S_mo_215343.Match
  infer_instance

instance OMA.independentDecidable215343 (n : ℕ) (S : Finset (Fin (2 * n - 1) → Bool)) :
    Decidable (OMA.S_mo_215343.Independent n S) := by
  unfold OMA.S_mo_215343.Independent
  infer_instance

/-- If any two elements with the same group index are related by `M`, a set with no two distinct elements
related by `M` has at most as many elements as there are groups. -/
theorem OMA.bound215343 {α : Type} [DecidableEq α] {m : ℕ} (M : α → α → Prop) (cls : α → Fin m)
    (hcls : ∀ s t, cls s = cls t → M s t) (S : Finset α) (hS : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ M s t) :
    S.card ≤ m := by
  have hinj : Set.InjOn cls S := by
    intro s hs t ht hst
    by_contra hne
    exact hS s hs t ht hne (hcls s t hst)
  calc S.card = (S.image cls).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
    _ = m := Finset.card_fin m

/-- Groups of pairwise matching strings for `n = 1`: the group index of `s`. -/
def OMA.cls1_215343 (s : Fin (2 * 1 - 1) → Bool) : Fin 2 := if s ∈ ({![false]} : Finset (Fin (2 * 1 - 1) → Bool)) then 0 else 1

set_option maxRecDepth 100000 in
theorem OMA.sameGroup1_215343 :
    ∀ s t : Fin (2 * 1 - 1) → Bool, OMA.cls1_215343 s = OMA.cls1_215343 t → OMA.S_mo_215343.Match 1 s t := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.witness1_215343 :
    OMA.S_mo_215343.Independent 1 ({![false], ![true]} : Finset (Fin (2 * 1 - 1) → Bool)) ∧
      ({![false], ![true]} : Finset (Fin (2 * 1 - 1) → Bool)).card = 2 := by
  decide +kernel

theorem OMA.greatest1_215343 :
    IsGreatest {k | ∃ S, OMA.S_mo_215343.Independent 1 S ∧ S.card = k} 2 := by
  refine ⟨⟨_, OMA.witness1_215343⟩, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact OMA.bound215343 _ _ OMA.sameGroup1_215343 S hS

/-- Groups of pairwise matching strings for `n = 2`: the group index of `s`. -/
def OMA.cls2_215343 (s : Fin (2 * 2 - 1) → Bool) : Fin 4 := if s ∈ ({![false, false, false]} : Finset (Fin (2 * 2 - 1) → Bool)) then 0 else if s ∈ ({![false, false, true]} : Finset (Fin (2 * 2 - 1) → Bool)) then 1 else if s ∈ ({![false, true, false], ![false, true, true], ![true, false, true], ![true, true, false], ![true, true, true]} : Finset (Fin (2 * 2 - 1) → Bool)) then 2 else 3

set_option maxRecDepth 100000 in
theorem OMA.sameGroup2_215343 :
    ∀ s t : Fin (2 * 2 - 1) → Bool, OMA.cls2_215343 s = OMA.cls2_215343 t → OMA.S_mo_215343.Match 2 s t := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.witness2_215343 :
    OMA.S_mo_215343.Independent 2 ({![false, false, false], ![false, false, true], ![false, true, false], ![true, false, false]} : Finset (Fin (2 * 2 - 1) → Bool)) ∧
      ({![false, false, false], ![false, false, true], ![false, true, false], ![true, false, false]} : Finset (Fin (2 * 2 - 1) → Bool)).card = 4 := by
  decide +kernel

theorem OMA.greatest2_215343 :
    IsGreatest {k | ∃ S, OMA.S_mo_215343.Independent 2 S ∧ S.card = k} 4 := by
  refine ⟨⟨_, OMA.witness2_215343⟩, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact OMA.bound215343 _ _ OMA.sameGroup2_215343 S hS

/-- Groups of pairwise matching strings for `n = 3`: the group index of `s`. -/
def OMA.cls3_215343 (s : Fin (2 * 3 - 1) → Bool) : Fin 10 := if s ∈ ({![false, false, false, false, false]} : Finset (Fin (2 * 3 - 1) → Bool)) then 0 else if s ∈ ({![false, false, false, false, true]} : Finset (Fin (2 * 3 - 1) → Bool)) then 1 else if s ∈ ({![false, false, false, true, false], ![false, false, false, true, true]} : Finset (Fin (2 * 3 - 1) → Bool)) then 2 else if s ∈ ({![false, false, true, false, false], ![false, false, true, false, true], ![false, false, true, true, false], ![false, true, false, false, true], ![false, true, false, true, false], ![false, true, false, true, true], ![false, true, true, false, false], ![false, true, true, false, true], ![true, false, false, true, false], ![true, false, false, true, true], ![true, false, true, false, false], ![true, false, true, false, true], ![true, false, true, true, false], ![true, true, false, false, true], ![true, true, false, true, false], ![true, true, false, true, true]} : Finset (Fin (2 * 3 - 1) → Bool)) then 3 else if s ∈ ({![false, false, true, true, true], ![false, true, true, true, false], ![false, true, true, true, true], ![true, false, true, true, true]} : Finset (Fin (2 * 3 - 1) → Bool)) then 4 else if s ∈ ({![false, true, false, false, false], ![true, true, false, false, false]} : Finset (Fin (2 * 3 - 1) → Bool)) then 5 else if s ∈ ({![true, false, false, false, false]} : Finset (Fin (2 * 3 - 1) → Bool)) then 6 else if s ∈ ({![true, false, false, false, true]} : Finset (Fin (2 * 3 - 1) → Bool)) then 7 else if s ∈ ({![true, true, true, false, false], ![true, true, true, false, true], ![true, true, true, true, false]} : Finset (Fin (2 * 3 - 1) → Bool)) then 8 else 9

set_option maxRecDepth 100000 in
theorem OMA.sameGroup3_215343 :
    ∀ s t : Fin (2 * 3 - 1) → Bool, OMA.cls3_215343 s = OMA.cls3_215343 t → OMA.S_mo_215343.Match 3 s t := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem OMA.witness3_215343 :
    OMA.S_mo_215343.Independent 3 ({![false, false, false, false, false], ![false, false, false, false, true], ![false, false, false, true, false], ![false, false, true, false, false], ![false, false, true, true, true], ![false, true, false, false, false], ![true, false, false, false, false], ![true, false, false, false, true], ![true, true, true, false, false], ![true, true, true, true, true]} : Finset (Fin (2 * 3 - 1) → Bool)) ∧
      ({![false, false, false, false, false], ![false, false, false, false, true], ![false, false, false, true, false], ![false, false, true, false, false], ![false, false, true, true, true], ![false, true, false, false, false], ![true, false, false, false, false], ![true, false, false, false, true], ![true, true, true, false, false], ![true, true, true, true, true]} : Finset (Fin (2 * 3 - 1) → Bool)).card = 10 := by
  decide +kernel

theorem OMA.greatest3_215343 :
    IsGreatest {k | ∃ S, OMA.S_mo_215343.Independent 3 S ∧ S.card = k} 10 := by
  refine ⟨⟨_, OMA.witness3_215343⟩, ?_⟩
  rintro k ⟨S, hS, rfl⟩
  exact OMA.bound215343 _ _ OMA.sameGroup3_215343 S hS

theorem OMA.solution : type_of% @OMA.S_mo_215343.main :=
  ⟨OMA.greatest1_215343, OMA.greatest2_215343, OMA.greatest3_215343⟩
