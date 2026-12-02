import OMAStatements.S_mo_487326
import Mathlib

open Set Filter

private def t : TopologicalSpace (Option ℚ) where
  IsOpen s := IsOpen (Option.some ⁻¹' s) ∧ (none ∈ s → s = univ)
  isOpen_univ := ⟨isOpen_univ, fun _ => rfl⟩
  isOpen_inter := by
    intro s u hs hu
    exact ⟨hs.1.inter hu.1, fun h => by rw [hs.2 h.1, hu.2 h.2, inter_self]⟩
  isOpen_sUnion := by
    intro S hS
    refine ⟨?_, ?_⟩
    · rw [preimage_sUnion]
      exact isOpen_iUnion fun s => isOpen_iUnion fun hs => (hS s hs).1
    · intro h
      obtain ⟨s, hs, hn⟩ := mem_sUnion.mp h
      exact eq_univ_of_univ_subset <| (hS s hs).2 hn ▸ subset_sUnion_of_mem hs

local instance : TopologicalSpace (Option ℚ) := t

private theorem contr : ContractibleSpace (Option ℚ) := by
  classical
  let f : C(Option ℚ, Unit) := ContinuousMap.const _ ()
  let g : C(Unit, Option ℚ) := ContinuousMap.const _ none
  let H : (ContinuousMap.id (Option ℚ)).Homotopy (g.comp f) := {
    toFun := fun z => if z.1 = 1 then none else z.2
    continuous_toFun := by
      rw [continuous_def]
      intro s hs
      have hop := hs
      change IsOpen (Option.some ⁻¹' s) ∧ (none ∈ s → s = univ) at hs
      by_cases h : none ∈ s
      · simp [hs.2 h]
      · have he : (fun z : ↑unitInterval × Option ℚ => if z.1 = 1 then none else z.2) ⁻¹' s =
            ({1}ᶜ : Set ↑unitInterval) ×ˢ s := by
          ext z
          by_cases hz : z.1 = 1 <;> simp [hz, h]
        rw [he]
        exact isClosed_singleton.isOpen_compl.prod hop
    map_zero_left := by intro x; simp
    map_one_left := by intro x; simp [f, g] }
  exact ⟨⟨{
    toFun := f
    invFun := g
    left_inv := ⟨H.symm⟩
    right_inv := ⟨ContinuousMap.Homotopy.refl _⟩ }⟩⟩

private theorem failure : ¬ OMA.S_mo_487326.conditions (Option ℚ) (some 0) 1 := by
  intro h
  change ∀ N ∈ nhds (some (0 : ℚ)), ∃ U ∈ nhds (some (0 : ℚ)), U ⊆ N ∧ SimplyConnectedSpace U at h
  let N : Set (Option ℚ) := range some
  have hN : IsOpen N := by
    change IsOpen (Option.some ⁻¹' N) ∧ (none ∈ N → N = univ)
    simp [N]
  obtain ⟨U, hU, hUN, hsc⟩ := h N (hN.mem_nhds ⟨0, rfl⟩)
  letI := hsc
  let V : Set ℚ := Option.some ⁻¹' U
  have hi : Continuous (Option.some : ℚ → Option ℚ) := continuous_def.mpr fun s hs => hs.1
  have hV : V ∈ nhds (0 : ℚ) := hi.continuousAt.preimage_mem_nhds hU
  let f : U → ℚ := fun u => u.1.get (by
    obtain ⟨q, hq⟩ := hUN u.2
    rw [← hq]
    rfl)
  have hget (u : U) : some (f u) = u.1 := Option.some_get _
  have hf : Continuous f := by
    rw [continuous_def]
    intro s hs
    have hs' : IsOpen (Option.some '' s : Set (Option ℚ)) := by
      change IsOpen (Option.some ⁻¹' (Option.some '' s)) ∧ _
      simp [Set.preimage_image_eq _ (Option.some_injective _), hs]
    convert hs'.preimage continuous_subtype_val using 1
    ext u
    change (f u ∈ s) ↔ u.1 ∈ some '' s
    rw [← hget u]
    simp
  have he : range f = V := by
    ext q
    constructor
    · rintro ⟨u, rfl⟩
      change some (f u) ∈ U
      rw [hget]
      exact u.2
    · intro hq
      exact ⟨⟨some q, hq⟩, rfl⟩
  have hpre : IsPreconnected V := he ▸ isPreconnected_range hf
  have hsingle : V ⊆ ({0} : Set ℚ) := fun q hq => hpre.subsingleton hq (mem_of_mem_nhds hV)
  exact not_isOpen_singleton (0 : ℚ) (isOpen_iff_mem_nhds.mpr fun q hq => by
    have : q = 0 := hq
    subst q
    exact mem_of_superset hV hsingle)

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_487326.main) := by
  intro h
  have h3 : OMA.S_mo_487326.conditions (Option ℚ) (some 0) 2 := by
    change ∃ U : Set (Option ℚ), IsOpen U ∧ some 0 ∈ U ∧ SimplyConnectedSpace U
    letI := contr
    letI := (Homeomorph.Set.univ (Option ℚ)).contractibleSpace
    exact ⟨univ, isOpen_univ, mem_univ _, inferInstance⟩
  exact failure ((h (Option ℚ) (some 0) 2 1).mp h3)
