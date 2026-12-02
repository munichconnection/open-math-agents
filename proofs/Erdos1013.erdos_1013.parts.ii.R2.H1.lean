import OMAReductions.R_Erdos1013_erdos_1013_parts_ii_R2
import Mathlib

-- Step Erdos1013.erdos_1013.parts.ii.R2.H1: hypothesis H1 of reduction Erdos1013.erdos_1013.parts.ii.R2
-- Credit: @MBimrose
-- H1 := (forall m >= 1, exists K, forall k >= K, m * h3 (k+1) <= (m+1) * h3 k) ->
--        Tendsto (fun k => (h3 (k+1) : R) / h3 k) atTop (nhds 1)
-- Proof: from the pure-N hypothesis we get the upper half of a squeeze for the ratio for every
-- integer m (so ratio <= 1 + 1/m), while h3 monotonicity (h3 k <= h3 (k+1), proved below by the
-- vertex-deletion walk: deleting a vertex lowers the chromatic number by at most one) gives the
-- lower half ratio >= 1.  Taking m ~ 2/eps finishes.

open Filter SimpleGraph


/-!
# Erdős 1013: the `h₃` specification and its monotonicity

Auxiliary lemmas for the reduction `Erdos1013.erdos_1013.parts.ii.R2.H1`:

* `h3Set_nonempty`, `h3_pos` : the `sInf` defining `h₃ k` is attained, and `h₃ k ≥ 1` for `k ≥ 1`;
* `chromaticNumber_induce_erase_le` : deleting one vertex lowers the chromatic number by at most 1;
* `exists_induce_chromaticNumber_eq` : a graph of chromatic number `k + 1` has an induced subgraph
  of chromatic number `k`;
* `h3_mono_succ` : `h₃ k ≤ h₃ (k + 1)`.
-/

namespace Erdos1013

open SimpleGraph

/-! ### The defining set of `h₃` is nonempty and `h₃ k ≥ 1` -/

/-- The set whose `sInf` defines `h₃ k` is nonempty for `k ≥ 1`. -/
theorem h3Set_nonempty (k : ℕ) (hk : 1 ≤ k) :
    ∃ G : SimpleGraph (Fin (h3 k)), G.CliqueFree 3 ∧ G.chromaticNumber = (k : ℕ∞) := by
  classical
  have hne : {n : ℕ | ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      G.chromaticNumber = (k : ℕ∞)}.Nonempty := by
    rcases Nat.eq_or_lt_of_le hk with hk1 | hk2
    · refine ⟨1, ⊥, cliqueFree_bot (by norm_num), ?_⟩
      rw [← hk1]
      exact chromaticNumber_bot (V := Fin 1)
    · obtain ⟨n, G, hω, hχ⟩ := exists_cliqueNum_eq_two_chromaticNumber_eq k (by omega)
      exact ⟨n, G, fun t ht => by
        have h1 : t.card ≤ G.cliqueNum := ht.isClique.card_le_cliqueNum
        have h2 : t.card = 3 := ht.card_eq
        omega, hχ⟩
  simpa [h3] using Nat.sInf_mem hne

/-- `h₃ k ≥ 1` for `k ≥ 1`. -/
theorem h3_pos (k : ℕ) (hk : 1 ≤ k) : 1 ≤ h3 k := by
  obtain ⟨G, -, hχ⟩ := h3Set_nonempty k hk
  by_contra h
  have h0 : h3 k = 0 := by omega
  haveI : IsEmpty (Fin (h3 k)) := by rw [h0]; infer_instance
  have hzero : G.chromaticNumber = (0 : ℕ∞) := chromaticNumber_eq_zero_of_isEmpty
  rw [hχ] at hzero
  have : k = 0 := ENat.natCast_inj.mp hzero
  omega

/-! ### Deleting a vertex -/

variable {V : Type*}

/-- Deleting one vertex lowers the chromatic number by at most one: colour the deleted vertex
with a fresh colour. -/
theorem chromaticNumber_induce_erase_le [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (v : V) :
    (G.induce (S : Set V)).chromaticNumber ≤
      (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber + 1 := by
  classical
  haveI : Fintype ↥((S.erase v : Finset V) : Set V) := by infer_instance
  have hne : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt chromaticNumber_le_card (ENat.natCast_lt_top _))
  obtain ⟨C⟩ := colorable_chromaticNumber_of_fintype
    (G.induce ((S.erase v : Finset V) : Set V))
  rw [← ENat.natCast_toNat hne, ← Nat.cast_one, ← Nat.cast_add,
    chromaticNumber_le_iff_colorable]
  refine ⟨Coloring.mk (fun x : ↥((S : Set V)) =>
    if h : (x : V) ∈ S.erase v then Fin.succ (C ⟨x.1, h⟩) else 0) ?_⟩
  intro x y hxy
  have hadj : G.Adj (x : V) (y : V) := hxy
  by_cases hx : (x : V) = v
  · have hx' : (x : V) ∉ S.erase v := by simp [Finset.mem_erase, hx]
    have hyv : (y : V) ≠ v := fun h => hadj.ne (hx.trans h.symm)
    have hy' : (y : V) ∈ S.erase v := Finset.mem_erase.mpr ⟨hyv, y.2⟩
    simp only [hx', dif_neg, not_false_eq_true, hy', dif_pos]
    exact (Fin.succ_ne_zero _).symm
  · have hx' : (x : V) ∈ S.erase v := Finset.mem_erase.mpr ⟨hx, x.2⟩
    by_cases hy : (y : V) = v
    · have hy' : (y : V) ∉ S.erase v := by simp [Finset.mem_erase, hy]
      simp only [hx', dif_pos, hy', dif_neg, not_false_eq_true]
      exact Fin.succ_ne_zero _
    · have hy' : (y : V) ∈ S.erase v := Finset.mem_erase.mpr ⟨hy, y.2⟩
      simp only [hx', dif_pos, hy', dif_neg, not_false_eq_true]
      intro heq
      have hadj' : (G.induce ((S.erase v : Finset V) : Set V)).Adj
          ⟨x.1, hx'⟩ ⟨y.1, hy'⟩ := hadj
      exact C.valid hadj' (by simpa using heq)

/-- The chromatic number is monotone under passing to a larger induced subgraph. -/
theorem chromaticNumber_induce_mono (G : SimpleGraph V) {s t : Set V} (h : s ⊆ t) :
    (G.induce s).chromaticNumber ≤ (G.induce t).chromaticNumber :=
  chromaticNumber_mono_of_hom (G.induceHomOfLE h)

/-- A graph of chromatic number `k + 1` has an induced subgraph of chromatic number `k`:
walk down from the whole vertex set, deleting vertices one at a time. -/
theorem exists_induce_chromaticNumber_eq (G : SimpleGraph V) [Fintype V] {k : ℕ}
    (h : G.chromaticNumber = ((k + 1 : ℕ) : ℕ∞)) :
    ∃ S : Finset V, (G.induce (S : Set V)).chromaticNumber = (k : ℕ∞) := by
  classical
  set A : Set ℕ := {m | ∃ S : Finset V, S.card = m ∧
    (G.induce (S : Set V)).chromaticNumber = ((k + 1 : ℕ) : ℕ∞)} with hA
  have hne : A.Nonempty := by
    refine ⟨Fintype.card V, Finset.univ, by simp, ?_⟩
    rw [Finset.coe_univ, chromaticNumber_congr (induceUnivIso G)]
    exact h
  obtain ⟨S, hScard, hSchi⟩ := Nat.sInf_mem hne
  have hSne : S.Nonempty := by
    by_contra hS
    rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst hS
    have hzero : (G.induce ((∅ : Finset V) : Set V)).chromaticNumber = (0 : ℕ∞) := by
      haveI : IsEmpty ↥((∅ : Finset V) : Set V) := by
        rw [Finset.coe_empty]
        infer_instance
      exact chromaticNumber_eq_zero_of_isEmpty
    rw [hzero] at hSchi
    exact absurd hSchi.symm (by simp)
  obtain ⟨v, hv⟩ := hSne
  have hv1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨v, hv⟩
  have hS'card : (S.erase v).card = S.card - 1 := Finset.card_erase_of_mem hv
  have hmono : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber ≤
      (G.induce (S : Set V)).chromaticNumber :=
    chromaticNumber_induce_mono G (Finset.coe_subset.mpr (Finset.erase_subset v S))
  have hdel := chromaticNumber_induce_erase_le G S v
  rw [hSchi] at hmono hdel
  have hne' : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt chromaticNumber_le_card (ENat.natCast_lt_top _))
  have hchi' : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber =
      (((G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat : ℕ) : ℕ∞) :=
    (ENat.natCast_toNat hne').symm
  -- read everything in `ℕ`
  have hmono' : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat ≤ k + 1 := by
    have h' := hmono
    rw [hchi'] at h'
    exact ENat.natCast_le_natCast.mp h'
  have hdel' : k ≤ (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat := by
    have h' := hdel
    rw [hchi', Nat.cast_add, Nat.cast_one] at h'
    have h2 : (k : ℕ∞) <
        (((G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat : ℕ) : ℕ∞) + 1 :=
      (ENat.add_one_le_iff (ENat.natCast_ne_top k)).mp h'
    have h3 : (k : ℕ∞) ≤
        (((G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat : ℕ) : ℕ∞) :=
      (ENat.lt_add_one_iff' (ENat.natCast_ne_top k)).mp h2
    exact ENat.natCast_le_natCast.mp h3
  have hc : (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat = k ∨
      (G.induce ((S.erase v : Finset V) : Set V)).chromaticNumber.toNat = k + 1 := by omega
  rcases hc with hc | hc
  · refine ⟨S.erase v, ?_⟩
    rw [hchi', hc]
  · exfalso
    have hmem : S.card - 1 ∈ A := by
      refine ⟨S.erase v, hS'card, ?_⟩
      rw [hchi', hc]
    have := Nat.sInf_le hmem
    rw [← hScard] at this
    omega

/-! ### Small graphs as witnesses for `h₃` -/

/-- A triangle-free graph on `Fintype.card W` vertices of chromatic number `k` bounds `h₃ k`. -/
theorem h3_le_card {k : ℕ} {W : Type*} [Fintype W] (H : SimpleGraph W) (hH : H.CliqueFree 3)
    (hχ : H.chromaticNumber = (k : ℕ∞)) : h3 k ≤ Fintype.card W := by
  classical
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  have hcf : (H.map e.toEmbedding).CliqueFree 3 := by
    intro t ht
    obtain ⟨s, hs, -⟩ :=
      (isNClique_map_iff (G := H) (f := e.toEmbedding) (n := 3) (by norm_num)).mp ht
    exact hH s hs
  have hχ' : (H.map e.toEmbedding).chromaticNumber = (k : ℕ∞) :=
    (chromaticNumber_map_equiv H e).trans hχ
  exact h3_le _ hcf hχ'

/-! ### Monotonicity -/

theorem h3_zero : h3 0 = 0 := by
  refine le_antisymm (Nat.sInf_le ?_) (Nat.zero_le _)
  exact ⟨⊥, cliqueFree_bot (by norm_num), chromaticNumber_eq_zero_of_isEmpty⟩

theorem h3_mono_succ (k : ℕ) : h3 k ≤ h3 (k + 1) := by
  rcases Nat.eq_zero_or_pos k with hk | hk
  · rw [hk, h3_zero]
    exact Nat.zero_le _
  · obtain ⟨G, hGcf, hGchi⟩ := h3Set_nonempty (k + 1) (by omega)
    obtain ⟨S, hSchi⟩ := exists_induce_chromaticNumber_eq G (k := k) hGchi
    have hcf : (G.induce (S : Set (Fin (h3 (k + 1))))).CliqueFree 3 :=
      (cliqueFree_induce_iff G (S : Set (Fin (h3 (k + 1)))) 3).mpr hGcf.cliqueFreeOn
    have h1 : h3 k ≤ Fintype.card ↥((S : Set (Fin (h3 (k + 1))))) := h3_le_card _ hcf hSchi
    have h1' : h3 k ≤ S.card := by simpa using h1
    have h2 : S.card ≤ h3 (k + 1) := by simpa using Finset.card_le_univ S
    omega

lemma ratio_tendsto_one (hpos : ∀ k : ℕ, 1 ≤ k → 1 ≤ Erdos1013.h3 k)
    (hmono : ∀ k : ℕ, Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1))
    (h : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k) :
    Tendsto (fun k : ℕ => (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) atTop (nhds 1) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- pick m ≥ 1 with (m : ℝ) ≥ 2/ε, so that 1/m ≤ ε/2
  have hex : ∃ m : ℕ, 1 ≤ m ∧ (2 / ε : ℝ) ≤ (m : ℝ) := by
    obtain ⟨m₀, hm₀⟩ := exists_nat_ge (2 / ε : ℝ)
    refine ⟨max m₀ 1, le_max_right _ _, ?_⟩
    have hle : ((m₀ : ℕ) : ℝ) ≤ ((max m₀ 1 : ℕ) : ℝ) := by
      exact_mod_cast le_max_left m₀ 1
    linarith
  obtain ⟨m, hm1, hm2⟩ := hex
  obtain ⟨K, hK⟩ := h m hm1
  refine ⟨max K 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := le_trans (le_max_right K 1) hk
  have hkK : K ≤ k := le_trans (le_max_left K 1) hk
  -- positivity of the denominator and monotonicity of the numerator
  have hB : (0 : ℝ) < (Erdos1013.h3 k : ℝ) := by
    have h1 := hpos k hk1
    exact_mod_cast lt_of_lt_of_le Nat.zero_lt_one h1
  have hAB : (Erdos1013.h3 k : ℝ) ≤ (Erdos1013.h3 (k + 1) : ℝ) := by
    exact_mod_cast hmono k
  have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  -- the multiplicative hypothesis, cast to ℝ
  have hcast : (m : ℝ) * (Erdos1013.h3 (k + 1) : ℝ) ≤
      ((m : ℝ) + 1) * (Erdos1013.h3 k : ℝ) := by
    have hnat : ((m * Erdos1013.h3 (k + 1) : ℕ) : ℝ) ≤
        (((m + 1) * Erdos1013.h3 k : ℕ) : ℝ) := by
      exact_mod_cast hK k hkK
    push_cast at hnat
    exact hnat
  -- lower bound: the ratio is at least 1
  have hlow : 1 ≤ (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) := by
    rw [le_div_iff₀ hB]
    linarith
  -- upper bound: the ratio is at most 1 + 1/m ≤ 1 + ε/2
  have hm_bound : (1 : ℝ) / (m : ℝ) ≤ ε / 2 := by
    have h2 : (2 : ℝ) ≤ (m : ℝ) * ε := (div_le_iff₀ hε).mp hm2
    rw [div_le_iff₀ hmpos]
    linarith
  have hup : (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) ≤ 1 + ε / 2 := by
    have step : (Erdos1013.h3 (k + 1) : ℝ) / (Erdos1013.h3 k : ℝ) ≤
        ((m : ℝ) + 1) / (m : ℝ) := by
      rw [div_le_iff₀ hB, div_mul_eq_mul_div, le_div_iff₀ hmpos]
      linarith
    have hrewrite : ((m : ℝ) + 1) / (m : ℝ) = 1 + 1 / (m : ℝ) := by
      rw [add_div, div_self (ne_of_gt hmpos)]
    rw [hrewrite] at step
    linarith
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- The `hpos` hypothesis can be weakened to positivity at `k = 1` alone:
monotonicity then propagates it to all `k ≥ 1`. -/
lemma ratio_tendsto_one' (h1 : 1 ≤ Erdos1013.h3 1)
    (hmono : ∀ k : ℕ, Erdos1013.h3 k ≤ Erdos1013.h3 (k + 1))
    (h : ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
      m * Erdos1013.h3 (k + 1) ≤ (m + 1) * Erdos1013.h3 k) :
    Tendsto (fun k : ℕ => (Erdos1013.h3 (k + 1) : ℝ) / Erdos1013.h3 k) atTop (nhds 1) := by
  have key : ∀ n : ℕ, Erdos1013.h3 1 ≤ Erdos1013.h3 (1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hs := hmono (1 + n)
      have hstep : 1 + (n + 1) = (1 + n) + 1 := by omega
      rw [hstep]
      exact le_trans ih hs
  refine ratio_tendsto_one (fun k hk => ?_) hmono h
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hk
  exact le_trans h1 (key c)


end Erdos1013

theorem OMA.solution : OMA.R_Erdos1013_erdos_1013_parts_ii_R2.H1 := by
  intro h
  exact Erdos1013.ratio_tendsto_one Erdos1013.h3_pos Erdos1013.h3_mono_succ h
