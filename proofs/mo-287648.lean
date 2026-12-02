import OMAStatements.S_mo_287648

namespace OMA
open S_mo_287648 MeasureTheory
open scoped CompactlySupported

private lemma cc_eq_zero_on_pi_real (f : C_c(ℕ → ℝ, ℝ)) (x : ℕ → ℝ) : f x = 0 := by
  by_contra hx
  have hopen : IsOpen (f ⁻¹' {0}ᶜ) := isOpen_compl_singleton.preimage f.continuous
  obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.mp hopen x hx
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset I
  have hmem : ∀ r : ℝ, Function.update x j r ∈ tsupport f := fun r => by
    apply subset_tsupport f
    refine hsub fun i hi => ?_
    have hij : i ≠ j := fun h => hj (h ▸ hi)
    rw [Function.update_of_ne hij]
    exact (hu i (Finset.mem_coe.mp hi)).2
  have himg : (Set.univ : Set ℝ) ⊆ (fun y : ℕ → ℝ => y j) '' tsupport f := fun r _ =>
    ⟨Function.update x j r, hmem r, Function.update_self j r x⟩
  have hcomp_img : IsCompact ((fun y : ℕ → ℝ => y j) '' tsupport f) :=
    f.hasCompactSupport.isCompact.image (continuous_apply j)
  have hcomp_univ : IsCompact (Set.univ : Set ℝ) :=
    hcomp_img.of_isClosed_subset isClosed_univ himg
  have hcs : CompactSpace ℝ := isCompact_univ_iff.mp hcomp_univ
  exact (not_compactSpace_iff.mpr inferInstance) hcs

private lemma vagueTopology_pi_real_eq_top :
    vagueTopology (ℕ → ℝ) = ⊤ := by
  refine le_antisymm le_top (le_iInf fun f => ?_)
  have hconst : (fun μ : LocallyFiniteMeasure (ℕ → ℝ) => ∫ x, f x ∂μ.1) = fun _ => 0 := by
    ext μ
    simp [cc_eq_zero_on_pi_real f]
  rw [hconst]
  refine fun U hU => ?_
  rcases hU with ⟨V, _, rfl⟩
  by_cases h0 : (0 : ℝ) ∈ V
  · rw [Set.preimage_const_of_mem h0, TopologicalSpace.isOpen_top_iff]
    exact Or.inr rfl
  · rw [Set.preimage_const_of_notMem h0, TopologicalSpace.isOpen_top_iff]
    exact Or.inl rfl

end OMA

open MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_287648.main) := by
  intro hmain
  have hpol : @PolishSpace (OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ))
      (OMA.S_mo_287648.vagueTopology (ℕ → ℝ)) :=
    hmain (ℕ → ℝ)
  let : TopologicalSpace (OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ)) :=
    OMA.S_mo_287648.vagueTopology (ℕ → ℝ)
  have ht2 : T2Space (OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ)) := inferInstance
  let μ0 : OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ) := ⟨0, inferInstance⟩
  let μ1 : OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ) := ⟨Measure.dirac 0, inferInstance⟩
  have hne : μ0 ≠ μ1 := by
    intro h
    have hval := congrArg (fun μ : OMA.S_mo_287648.LocallyFiniteMeasure (ℕ → ℝ) =>
      μ.1 Set.univ) h
    simp [μ0, μ1] at hval
  obtain ⟨U, V, hU, hV, h0U, h1V, hdisj⟩ := t2_separation hne
  change @IsOpen _ (OMA.S_mo_287648.vagueTopology (ℕ → ℝ)) U at hU
  change @IsOpen _ (OMA.S_mo_287648.vagueTopology (ℕ → ℝ)) V at hV
  rw [OMA.vagueTopology_pi_real_eq_top, TopologicalSpace.isOpen_top_iff] at hU hV
  rcases hU with rfl | rfl
  · exact h0U
  · rcases hV with rfl | rfl
    · exact h1V
    · exact Set.disjoint_left.mp hdisj h0U trivial
