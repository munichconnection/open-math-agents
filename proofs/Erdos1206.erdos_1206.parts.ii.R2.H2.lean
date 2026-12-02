import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R2

-- Credit: @palvimaki
/-! Compactness (`Erdos1206.erdos_1206.parts.ii.R2.H2`): a sequence of finite cube-Sidon sets, each `K`-dense on
every initial segment up to its level, gives one infinite cube-Sidon set with the same counting bound. The set is
the limit along a non-principal ultrafilter. -/

open Filter
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R2.H2 := by
  intro K N0 hK g S hS
  obtain ⟨U, hU0⟩ := Ultrafilter.exists_le (Filter.cofinite : Filter ℕ)
  rcases Ultrafilter.le_cofinite_or_eq_pure U with hU | hU
  · have hUmem : ∀ s : Set ℕ, s.Finite → sᶜ ∈ (U : Filter ℕ) := fun s hs =>
      Filter.eventually_iff.1 (Filter.Eventually.filter_mono hU
        (Filter.eventually_cofinite.2 (Set.Finite.subset hs (fun x hx => by simpa using hx))))
    refine ⟨{a | ∀ᶠ n in U, a ∈ S n}, ?_, ?_⟩
    · intro a ha b hb c hc d hd heq
      have ha' : ∀ᶠ n in U, a ∈ S n := ha
      have hb' : ∀ᶠ n in U, b ∈ S n := hb
      have hc' : ∀ᶠ n in U, c ∈ S n := hc
      have hd' : ∀ᶠ n in U, d ∈ S n := hd
      have h4 : ∀ᶠ n in U, a ∈ S n ∧ b ∈ S n ∧ c ∈ S n ∧ d ∈ S n := by
        filter_upwards [ha', hb', hc', hd'] with n hn1 hn2 hn3 hn4 using ⟨hn1, hn2, hn3, hn4⟩
      obtain ⟨n, hn⟩ := h4.exists
      exact (hS n).2.1 a hn.1 b hn.2.1 c hn.2.2.1 d hn.2.2.2 heq
    · intro N hN0
      have hE : ∀ a ∈ (Finset.range N).filter (fun a => a ∉ {a | ∀ᶠ n in U, a ∈ S n}),
          ∀ᶠ n in U, a ∉ S n := by
        intro a ha
        have h1 : {n | a ∈ S n} ∉ (U : Filter ℕ) := fun h =>
          (Finset.mem_filter.mp ha).2 (Filter.eventually_iff.2 h)
        exact Filter.eventually_iff.2 (Ultrafilter.compl_mem_iff_notMem.2 h1)
      have hUfin : ∀ᶠ n in U, ∀ a ∈ (Finset.range N).filter (fun a => a ∉ {a | ∀ᶠ n in U, a ∈ S n}),
          a ∉ S n := (Filter.eventually_all_finset _).2 hE
      have hUge : ∀ᶠ n in U, N ≤ n :=
        Filter.eventually_iff.2 (Filter.mem_of_superset (hUmem (Set.Iio N) (Set.finite_Iio N))
          (fun x hx => by simpa using hx))
      obtain ⟨n, hnN, hnE⟩ := (hUge.and hUfin).exists
      have hsub : (Finset.range N).filter (· ∈ S n) ⊆
          (Finset.range N).filter (· ∈ {a | ∀ᶠ n in U, a ∈ S n}) := by
        intro x hx
        rw [Finset.mem_filter] at hx ⊢
        refine ⟨hx.1, ?_⟩
        by_contra hxA
        exact hnE x (Finset.mem_filter.mpr ⟨hx.1, hxA⟩) hx.2
      have hc2 : N ≤ K * ((Finset.range N).filter (· ∈ S n)).card :=
        (hS n).2.2 N hN0 (le_trans hnN (hS n).1)
      exact le_trans hc2 (Nat.mul_le_mul_left K (Finset.card_le_card hsub))
  · obtain ⟨p, hp⟩ := hU
    subst hp
    have h1 := Filter.le_cofinite_iff_compl_singleton_mem.1 hU0 p
    simp at h1
