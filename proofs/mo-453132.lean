import OMAStatements.S_mo_453132

namespace MO453132

open MeasureTheory Set Filter OMA.S_mo_453132
open scoped ENNReal NNReal Topology

section Combinatorics

private def M (k : ℕ) : ℕ := (2 * k).choose (k - 1)

private lemma M_pos {k : ℕ} (hk : 2 ≤ k) : 0 < M k :=
  Nat.choose_pos (by omega)

private lemma M_lt_half_pow {k : ℕ} (hk : 2 ≤ k) : 2 * M k < 2 ^ (2 * k) := by
  have hsym : (2 * k).choose (k + 1) = M k := by
    dsimp [M]
    have h := Nat.choose_symm (by omega : k - 1 ≤ 2 * k)
    rw [show 2 * k - (k - 1) = k + 1 by omega] at h
    exact h
  have hkpos : 0 < (2 * k).choose k := Nat.choose_pos (by omega)
  have hsub : ({k - 1, k, k + 1} : Finset ℕ) ⊆ Finset.range (2 * k + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
  have hsum := Finset.sum_le_sum_of_subset (f := fun j => (2 * k).choose j) hsub
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton]; omega),
    Finset.sum_singleton, hsym, Nat.sum_range_choose (2 * k)] at hsum
  change M k + ((2 * k).choose k + M k) ≤ 2 ^ (2 * k) at hsum
  omega

private lemma pow_le_mul_M {k : ℕ} (hk : 2 ≤ k) :
    2 ^ (2 * k) ≤ (2 * k + 1) * (2 * M k) := by
  have h1 : 2 ^ (2 * k) ≤ (2 * k + 1) * (2 * k).choose k := by
    calc 2 ^ (2 * k) = ∑ j ∈ Finset.range (2 * k + 1), (2 * k).choose j :=
          (Nat.sum_range_choose (2 * k)).symm
      _ ≤ ∑ _ ∈ Finset.range (2 * k + 1), (2 * k).choose ((2 * k) / 2) :=
          Finset.sum_le_sum fun j _ => Nat.choose_le_middle j (2 * k)
      _ = (2 * k + 1) * (2 * k).choose k := by
          simp [show 2 * k / 2 = k by omega]
  have h2 : (2 * k).choose k ≤ 2 * M k := by
    have heq := Nat.choose_succ_right_eq (2 * k) (k - 1)
    rw [show k - 1 + 1 = k by omega, show 2 * k - (k - 1) = k + 1 by omega] at heq
    dsimp [M]
    nlinarith
  exact le_trans h1 (Nat.mul_le_mul_left _ h2)

private lemma two_le_M {k : ℕ} (hk : 2 ≤ k) : 2 ≤ M k := by
  have hpow : 2 * (2 * k + 1) < 2 ^ (2 * k) := by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      rw [show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
      omega
  have hmul := pow_le_mul_M hk
  have hlt : 2 * (2 * k + 1) < (2 * k + 1) * (2 * M k) := lt_of_lt_of_le hpow hmul
  have h2 : 2 < 2 * M k := by nlinarith
  omega

private noncomputable def alpha (k : ℕ) : ℝ :=
  Real.log (M k) / (2 * (k : ℝ) * Real.log 2)

private lemma alpha_pos {k : ℕ} (hk : 2 ≤ k) : 0 < alpha k := by
  have hM2 : (2 : ℝ) ≤ (M k : ℝ) := by exact_mod_cast two_le_M hk
  have hlogM : 0 < Real.log (M k) := Real.log_pos (by linarith)
  have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact div_pos hlogM hden

private lemma alpha_lt_one {k : ℕ} (hk : 2 ≤ k) : alpha k < 1 := by
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
  have hlt : (M k : ℝ) < (2 : ℝ) ^ (2 * k) := by
    have := M_lt_half_pow hk
    have h2 : (M k : ℝ) < 2 * (M k : ℝ) := by linarith
    have hpow : (2 * (M k : ℝ)) < (2 : ℝ) ^ (2 * k) := by exact_mod_cast this
    linarith
  have hlog : Real.log (M k) < (2 * (k : ℝ)) * Real.log 2 := by
    calc Real.log (M k) < Real.log ((2 : ℝ) ^ (2 * k)) := Real.log_lt_log hMpos hlt
      _ = ((2 * k : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (2 * k)
      _ = 2 * (k : ℝ) * Real.log 2 := by push_cast; ring
  have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
    have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  exact (div_lt_one hden).mpr hlog

private lemma tendsto_alpha : Tendsto alpha atTop (𝓝 1) := by
  have hlow : ∀ k : ℕ, 2 ≤ k →
      1 - Real.log ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2) ≤ alpha k := by
    intro k hk
    have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
    have hpow := pow_le_mul_M hk
    have hpowR : (2 : ℝ) ^ (2 * k) ≤ (2 * (k : ℝ) + 1) * (2 * (M k : ℝ)) := by
      exact_mod_cast hpow
    have hlog_le : Real.log ((2 : ℝ) ^ (2 * k)) ≤
        Real.log (((2 * (k : ℝ) + 1) * 2) * (M k : ℝ)) :=
      Real.log_le_log (by positivity) (by linarith)
    rw [Real.log_pow, Real.log_mul (by positivity) hMpos.ne'] at hlog_le
    have hden : 0 < 2 * (k : ℝ) * Real.log 2 := by
      have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      positivity
    rw [one_sub_div hden.ne']
    have hcast : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) := by push_cast; ring
    rw [hcast] at hlog_le
    dsimp [alpha]
    rw [div_le_div_iff_of_pos_right hden]
    linarith
  have hlim : Tendsto (fun k : ℕ =>
      1 - Real.log ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) atTop (𝓝 (1 - 0)) := by
    refine tendsto_const_nhds.sub ?_
    have hlog_div : Tendsto (fun x : ℝ => Real.log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have hscale : Tendsto (fun k : ℕ => (2 * (k : ℝ) + 1) * 2) atTop atTop := by
      refine tendsto_atTop_mono (fun k : ℕ => by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k])
        ?_
      exact tendsto_natCast_atTop_atTop
    have h1 := hlog_div.comp hscale
    have hratio : Tendsto (fun k : ℕ =>
        ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) atTop (𝓝 (2 / Real.log 2)) := by
      have heq : (fun k : ℕ => ((2 * (k : ℝ) + 1) * 2) / (2 * (k : ℝ) * Real.log 2)) =ᶠ[atTop]
          fun k : ℕ => (2 + 1 / (k : ℝ)) / Real.log 2 := by
        refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        field_simp
      refine Tendsto.congr' heq.symm ?_
      refine Tendsto.div_const ?_ (Real.log 2)
      have htop_div : Tendsto (fun k : ℕ => 1 / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using tendsto_const_nhds.add htop_div
    have hprod := h1.mul hratio
    simp only [zero_mul] at hprod
    refine hprod.congr' ?_
    refine eventually_atTop.2 ⟨1, fun k hk => ?_⟩
    have hpos1 : (2 * (k : ℝ) + 1) * 2 ≠ 0 := by positivity
    dsimp [Function.comp_def]
    rw [div_mul_div_cancel₀ hpos1]
  rw [sub_zero] at hlim
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · refine eventually_atTop.2 ⟨2, fun k hk => hlow k hk⟩
  · refine eventually_atTop.2 ⟨2, fun k hk => (alpha_lt_one hk).le⟩

end Combinatorics

section BlockCoding

private def evenSubsets (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  (Finset.univ : Finset (Fin (2 * k))).powersetCard (k - 1)

private def oddSubsets (k : ℕ) : Finset (Finset (Fin (2 * k))) :=
  (Finset.univ : Finset (Fin (2 * k))).powersetCard (k + 1)

private lemma evenSubsets_card (k : ℕ) : (evenSubsets k).card = M k := by
  dsimp [evenSubsets, M]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

private lemma oddSubsets_card {k : ℕ} (hk : 2 ≤ k) : (oddSubsets k).card = M k := by
  dsimp [oddSubsets, M]
  rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  have h := Nat.choose_symm (by omega : k - 1 ≤ 2 * k)
  rw [show 2 * k - (k - 1) = k + 1 by omega] at h
  exact h

private noncomputable def blockEquivEven (k : ℕ) : Fin (M k) ≃ evenSubsets k :=
  (Fintype.equivFinOfCardEq (by simp [evenSubsets_card k])).symm

private noncomputable def blockEquivOdd {k : ℕ} (hk : 2 ≤ k) : Fin (M k) ≃ oddSubsets k :=
  (Fintype.equivFinOfCardEq (by simp [oddSubsets_card hk])).symm

private def cumulBlocks (j : ℕ) : ℕ :=
  ∑ r ∈ Finset.range (j + 1), 10 ^ r

private lemma cumulBlocks_zero : cumulBlocks 0 = 1 := by simp [cumulBlocks]

private lemma cumulBlocks_succ (j : ℕ) :
    cumulBlocks (j + 1) = cumulBlocks j + 10 ^ (j + 1) := by
  simp [cumulBlocks, Finset.sum_range_succ]

private lemma cumulBlocks_strictMono : StrictMono cumulBlocks := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  rw [cumulBlocks_succ]
  have : 0 < 10 ^ (j + 1) := by positivity
  omega

private lemma le_cumulBlocks (j : ℕ) : j + 1 ≤ cumulBlocks j := by
  induction j with
  | zero => simp [cumulBlocks]
  | succ j ih =>
    rw [cumulBlocks_succ]
    have : 1 ≤ 10 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
    omega

private lemma nine_mul_cumulBlocks_lt (j : ℕ) : 9 * cumulBlocks j < 10 ^ (j + 1) := by
  induction j with
  | zero => norm_num [cumulBlocks]
  | succ j ih =>
    rw [cumulBlocks_succ]
    have hpow : 10 ^ (j + 2) = 10 * 10 ^ (j + 1) := by ring
    omega

private def blockGroupIdx (n : ℕ) : ℕ :=
  ((Finset.range (n + 1)).filter (fun j => cumulBlocks j ≤ n)).card

private lemma blockGroupIdx_eq_of_mem {n j : ℕ} (hj0 : j = 0 ∧ n < cumulBlocks 0 ∨
    ∃ j', j = j' + 1 ∧ cumulBlocks j' ≤ n ∧ n < cumulBlocks (j' + 1)) :
    blockGroupIdx n = j := by
  have hfilt : (Finset.range (n + 1)).filter (fun r => cumulBlocks r ≤ n) = Finset.range j := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range]
    rcases hj0 with ⟨rfl, hn0⟩ | ⟨j', rfl, hlo, hhi⟩
    · constructor
      · rintro ⟨_, hle⟩
        have hle0 := cumulBlocks_strictMono.monotone (Nat.zero_le r) |>.trans hle
        omega
      · intro hr; simp at hr
    · constructor
      · rintro ⟨_, hle⟩
        by_contra hnot
        have hge : j' + 1 ≤ r := by omega
        have h1 := cumulBlocks_strictMono.monotone hge
        omega
      · intro hr
        have hle_j : r ≤ j' := by omega
        have h1 := (cumulBlocks_strictMono.monotone hle_j).trans hlo
        have h2 := le_cumulBlocks r
        omega
  dsimp [blockGroupIdx]
  rw [hfilt, Finset.card_range]

private lemma blockGroupIdx_of_range {j n : ℕ}
    (hlo : cumulBlocks j ≤ n) (hhi : n < cumulBlocks (j + 1)) :
    blockGroupIdx n = j + 1 :=
  blockGroupIdx_eq_of_mem (Or.inr ⟨j, rfl, hlo, hhi⟩)

private noncomputable def decodeWord (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    Fin (2 * k) → Bool :=
  if blockGroupIdx n % 2 = 0 then
    fun d => decide (d ∈ (blockEquivEven k c).1)
  else
    fun d => decide (d ∈ (blockEquivOdd hk c).1)

private lemma decodeWord_injective {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    Function.Injective (decodeWord k hk n) := by
  intro c₁ c₂ h
  dsimp [decodeWord] at h
  split_ifs at h with hpar
  · apply (blockEquivEven k).injective
    apply Subtype.ext
    ext d
    have := congrFun h d
    simpa [decide_eq_decide] using this
  · apply (blockEquivOdd hk).injective
    apply Subtype.ext
    ext d
    have := congrFun h d
    simpa [decide_eq_decide] using this

private lemma decodeWord_card {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    (Finset.univ.filter (fun d => decodeWord k hk n c d = true)).card =
      if blockGroupIdx n % 2 = 0 then k - 1 else k + 1 := by
  dsimp [decodeWord]
  split_ifs with hpar
  · have hmem := (blockEquivEven k c).2
    dsimp [evenSubsets] at hmem
    have hcard := (Finset.mem_powersetCard.mp hmem).2
    have heq : Finset.univ.filter (fun d => decide (d ∈ (blockEquivEven k c).1) = true) =
        (blockEquivEven k c).1 := by
      ext d
      simp
    rw [heq]
    exact hcard
  · have hmem := (blockEquivOdd hk c).2
    dsimp [oddSubsets] at hmem
    have hcard := (Finset.mem_powersetCard.mp hmem).2
    have heq : Finset.univ.filter (fun d => decide (d ∈ (blockEquivOdd hk c).1) = true) =
        (blockEquivOdd hk c).1 := by
      ext d
      simp
    rw [heq]
    exact hcard

private lemma decodeWord_exists_true {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    ∃ d : Fin (2 * k), decodeWord k hk n c d = true := by
  have hc := decodeWord_card hk n c
  have hpos : 0 < (Finset.univ.filter (fun d => decodeWord k hk n c d = true)).card := by
    rw [hc]
    split_ifs <;> omega
  rcases Finset.card_pos.mp hpos with ⟨d, hd⟩
  exact ⟨d, (Finset.mem_filter.mp hd).2⟩

private lemma decodeWord_exists_false {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (c : Fin (M k)) :
    ∃ d : Fin (2 * k), decodeWord k hk n c d = false := by
  have hc := decodeWord_card hk n c
  have hlt : (Finset.univ.filter (fun d => decodeWord k hk n c d = true)).card <
      (Finset.univ : Finset (Fin (2 * k))).card := by
    rw [hc, Finset.card_univ, Fintype.card_fin]
    split_ifs <;> omega
  by_contra hno
  push Not at hno
  have hsub : (Finset.univ : Finset (Fin (2 * k))) ⊆
      Finset.univ.filter (fun d => decodeWord k hk n c d = true) := by
    intro d _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    cases h : decodeWord k hk n c d
    · exact absurd h (hno d)
    · rfl
  have hle := Finset.card_le_card hsub
  omega

private noncomputable def digitsOf (k : ℕ) (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (m : ℕ) : Bool :=
  decodeWord k hk (m / (2 * k)) (ω (m / (2 * k))) ⟨m % (2 * k), Nat.mod_lt m (by omega)⟩

private lemma digitsOf_sum_block {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    (∑ d ∈ Finset.range (2 * k), if digitsOf k hk ω (2 * k * n + d) then (1 : ℝ) else 0) =
      if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
  have hsum : (∑ d ∈ Finset.range (2 * k), if digitsOf k hk ω (2 * k * n + d) then (1 : ℝ) else 0) =
      ((Finset.univ.filter (fun d : Fin (2 * k) => decodeWord k hk n (ω n) d = true)).card : ℝ) := by
    rw [← Fin.sum_univ_eq_sum_range (fun d =>
      if digitsOf k hk ω (2 * k * n + d) then (1 : ℝ) else 0)]
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    have hdiv : (2 * k * n + d.1) / (2 * k) = n := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
    have hmod : (2 * k * n + d.1) % (2 * k) = d.1 := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
    have hbit : digitsOf k hk ω (2 * k * n + d.1) = decodeWord k hk n (ω n) d := by
      dsimp [digitsOf]
      have hf : (⟨(2 * k * n + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
        Fin.ext hmod
      simp only [hdiv, hf]
    rw [hbit]
    cases decodeWord k hk n (ω n) d <;> simp
  rw [hsum, decodeWord_card hk n (ω n)]
  split_ifs <;> rfl

private lemma digitsOf_sum_prefix {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (N : ℕ) :
    (∑ i ∈ Finset.range (2 * k * N), if digitsOf k hk ω i then (1 : ℝ) else 0) =
      ∑ n ∈ Finset.range N, if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, Finset.sum_range_succ, ih, digitsOf_sum_block hk ω N]

private lemma block_weight_bounds {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((k - 1 : ℕ) : ℝ) ≤ (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ∧
      (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) := by
  split_ifs
  · exact ⟨le_rfl, by exact_mod_cast (by omega : k - 1 ≤ k + 1)⟩
  · exact ⟨by exact_mod_cast (by omega : k - 1 ≤ k + 1), le_rfl⟩

private lemma digitsOf_mem_X {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) :
    binaryValue (digitsOf k hk ω) ∈ nonConvergentDigitSet := by
  refine ⟨digitsOf k hk ω, rfl, ?_⟩
  let a := digitsOf k hk ω
  have hfreq_bd : ∀ n : ℕ, 0 ≤ digitFreq a n ∧ digitFreq a n ≤ 1 := by
    intro n
    dsimp [digitFreq]
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · constructor
      · positivity
      · have hle : (∑ i ∈ Finset.range n, if a i then (1 : ℝ) else 0) ≤ n := by
          calc ∑ i ∈ Finset.range n, (if a i then (1 : ℝ) else 0)
              ≤ ∑ _ ∈ Finset.range n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split_ifs <;> norm_num
            _ = n := by simp
        exact (div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hn)).mpr hle
  have hbd_inf : IsBoundedUnder (· ≥ ·) atTop (digitFreq a) :=
    ⟨(0 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n => (hfreq_bd n).1)⟩
  have hbd_sup : IsBoundedUnder (· ≤ ·) atTop (digitFreq a) :=
    ⟨(1 : ℝ), Filter.eventually_map.mpr (Eventually.of_forall fun n => (hfreq_bd n).2)⟩
  have heven : ∃ᶠ n in atTop, digitFreq a n ≤ (5 * (k : ℝ) - 4) / (10 * (k : ℝ)) := by
    rw [frequently_atTop]
    intro N
    let m := N + 1
    let j := 2 * m - 1
    let T := cumulBlocks j
    let L := 10 ^ (j + 1)
    let Ntot := T + L
    have hNtot : Ntot = cumulBlocks (2 * m) := by
      dsimp [Ntot, T, L]
      rw [show 2 * m = j + 1 by omega, cumulBlocks_succ]
    refine ⟨2 * k * Ntot, ?_, ?_⟩
    · have hj : j + 1 ≤ T := le_cumulBlocks j
      have hm_le : N ≤ T := by dsimp [j, m] at hj; omega
      have hle_tot : N ≤ Ntot := hm_le.trans (Nat.le_add_right T L)
      have hk1 : 1 ≤ 2 * k := by omega
      calc N ≤ Ntot := hle_tot
        _ = 1 * Ntot := (one_mul _).symm
        _ ≤ (2 * k) * Ntot := Nat.mul_le_mul_right _ hk1
    dsimp [digitFreq]
    rw [digitsOf_sum_prefix hk ω Ntot]
    have hsplit : ∑ n ∈ Finset.range Ntot,
        (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.range T, if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico T (T + L),
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      rw [show Ntot = T + L from rfl, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right T L)]
    rw [hsplit]
    have hhead : (∑ n ∈ Finset.range T,
        if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      calc _ ≤ ∑ _ ∈ Finset.range T, ((k + 1 : ℕ) : ℝ) :=
            Finset.sum_le_sum fun n _ => (block_weight_bounds hk n).2
        _ = (T : ℝ) * ((k + 1 : ℕ) : ℝ) := by simp; ring
    have htail : (∑ n ∈ Finset.Ico T (T + L),
        if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (L : ℝ) * ((k - 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico T (T + L),
          (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
            ((k - 1 : ℕ) : ℝ) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hhi : n < cumulBlocks (j + 1) := by
          rw [cumulBlocks_succ]; exact hn.2
        have hm := blockGroupIdx_of_range hn.1 hhi
        rw [hm, show j + 1 = 2 * m by omega]
        simp
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
    have hnum_le : (∑ n ∈ Finset.range T,
        if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        (∑ n ∈ Finset.Ico T (T + L),
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) ≤
        (T : ℝ) * ((k + 1 : ℕ) : ℝ) + (L : ℝ) * ((k - 1 : ℕ) : ℝ) := add_le_add hhead htail.le
    have h9 : (9 : ℝ) * (T : ℝ) ≤ (L : ℝ) := by
      have := (nine_mul_cumulBlocks_lt j).le
      exact_mod_cast this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact_mod_cast (rfl : k - 1 = k - 1)
    have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hden_pos : (0 : ℝ) < (2 * k * Ntot : ℕ) := by
      have hLpos : 0 < L := by dsimp [L]; positivity
      have hNpos : 0 < Ntot := Nat.add_pos_right T hLpos
      have hkpos : 0 < k := by omega
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hNpos
    rw [div_le_div_iff₀ hden_pos (by positivity)]
    have hcastN : ((2 * k * Ntot : ℕ) : ℝ) = 2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)) := by
      push_cast [Ntot]; ring
    rw [hcastN]
    calc ((∑ n ∈ Finset.range T, if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L), if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) *
          (10 * (k : ℝ))
        ≤ ((T : ℝ) * ((k + 1 : ℕ) : ℝ) + (L : ℝ) * ((k - 1 : ℕ) : ℝ)) * (10 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_right hnum_le (by positivity)
      _ = ((T : ℝ) * ((k : ℝ) + 1) + (L : ℝ) * ((k : ℝ) - 1)) * (10 * (k : ℝ)) := by
          rw [hkm1, hkp1]
      _ ≤ (5 * (k : ℝ) - 4) * (2 * (k : ℝ) * ((T : ℝ) + (L : ℝ))) := by nlinarith
  have hodd : ∃ᶠ n in atTop, (5 * (k : ℝ) + 4) / (10 * (k : ℝ)) ≤ digitFreq a n := by
    rw [frequently_atTop]
    intro N
    let j := 2 * N
    let T := cumulBlocks j
    let L := 10 ^ (j + 1)
    let Ntot := T + L
    refine ⟨2 * k * Ntot, ?_, ?_⟩
    · have hj : j + 1 ≤ T := le_cumulBlocks j
      have hn_le : N ≤ T := by dsimp [j] at hj; omega
      have hle_tot : N ≤ Ntot := hn_le.trans (Nat.le_add_right T L)
      have hk1 : 1 ≤ 2 * k := by omega
      calc N ≤ Ntot := hle_tot
        _ = 1 * Ntot := (one_mul _).symm
        _ ≤ (2 * k) * Ntot := Nat.mul_le_mul_right _ hk1
    dsimp [digitFreq]
    rw [digitsOf_sum_prefix hk ω Ntot]
    have hsplit : ∑ n ∈ Finset.range Ntot,
        (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Finset.range T, if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        ∑ n ∈ Finset.Ico T (T + L),
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      rw [show Ntot = T + L from rfl, ← Finset.sum_range_add_sum_Ico _ (Nat.le_add_right T L)]
    rw [hsplit]
    have hhead : (T : ℝ) * ((k - 1 : ℕ) : ℝ) ≤
        ∑ n ∈ Finset.range T,
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ) := by
      calc (T : ℝ) * ((k - 1 : ℕ) : ℝ) = ∑ _ ∈ Finset.range T, ((k - 1 : ℕ) : ℝ) := by simp
        _ ≤ _ := Finset.sum_le_sum fun n _ => (block_weight_bounds hk n).1
    have htail : (∑ n ∈ Finset.Ico T (T + L),
        if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
        (L : ℝ) * ((k + 1 : ℕ) : ℝ) := by
      have hterm : ∀ n ∈ Finset.Ico T (T + L),
          (if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) =
            ((k + 1 : ℕ) : ℝ) := by
        intro n hn
        rw [Finset.mem_Ico] at hn
        have hhi : n < cumulBlocks (j + 1) := by
          rw [cumulBlocks_succ]; exact hn.2
        have hm := blockGroupIdx_of_range hn.1 hhi
        rw [hm]
        have hmod : (j + 1) % 2 ≠ 0 := by omega
        rw [if_neg hmod]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Ico,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
    have hnum_ge : (T : ℝ) * ((k - 1 : ℕ) : ℝ) + (L : ℝ) * ((k + 1 : ℕ) : ℝ) ≤
        (∑ n ∈ Finset.range T,
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
        (∑ n ∈ Finset.Ico T (T + L),
          if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) := add_le_add hhead htail.ge
    have h9 : (9 : ℝ) * (T : ℝ) ≤ (L : ℝ) := by
      have := (nine_mul_cumulBlocks_lt j).le
      exact_mod_cast this
    have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have hkm1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      have : 1 ≤ k := by omega
      exact_mod_cast (rfl : k - 1 = k - 1)
    have hkp1 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hden_pos : (0 : ℝ) < (2 * k * Ntot : ℕ) := by
      have hLpos : 0 < L := by dsimp [L]; positivity
      have hNpos : 0 < Ntot := Nat.add_pos_right T hLpos
      have hkpos : 0 < k := by omega
      exact_mod_cast Nat.mul_pos (Nat.mul_pos (by decide) hkpos) hNpos
    rw [div_le_div_iff₀ (by positivity) hden_pos]
    have hcastN : ((2 * k * Ntot : ℕ) : ℝ) = 2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)) := by
      push_cast [Ntot]; ring
    rw [hcastN]
    calc (5 * (k : ℝ) + 4) * (2 * (k : ℝ) * ((T : ℝ) + (L : ℝ)))
        ≤ (10 * (k : ℝ)) * ((T : ℝ) * ((k : ℝ) - 1) + (L : ℝ) * ((k : ℝ) + 1)) := by nlinarith
      _ = (10 * (k : ℝ)) * ((T : ℝ) * ((k - 1 : ℕ) : ℝ) + (L : ℝ) * ((k + 1 : ℕ) : ℝ)) := by
          rw [hkm1, hkp1]
      _ ≤ (10 * (k : ℝ)) * ((∑ n ∈ Finset.range T,
            if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L),
            if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hnum_ge (by positivity)
      _ = ((∑ n ∈ Finset.range T,
            if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) +
          ∑ n ∈ Finset.Ico T (T + L),
            if blockGroupIdx n % 2 = 0 then ((k - 1 : ℕ) : ℝ) else ((k + 1 : ℕ) : ℝ)) * (10 * (k : ℝ)) :=
          mul_comm _ _
  have hliminf := Filter.liminf_le_of_frequently_le heven hbd_inf
  have hlimsup := Filter.le_limsup_of_frequently_le hodd hbd_sup
  have hkpos : (0 : ℝ) < 10 * (k : ℝ) := by
    have : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    positivity
  have hstrict : (5 * (k : ℝ) - 4) / (10 * (k : ℝ)) < (5 * (k : ℝ) + 4) / (10 * (k : ℝ)) := by
    rw [div_lt_div_iff_of_pos_right hkpos]
    linarith
  exact lt_of_le_of_lt hliminf (lt_of_lt_of_le hstrict hlimsup)

end BlockCoding

section BinaryAnalysis

private noncomputable def evalK (k : ℕ) (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) : ℝ :=
  binaryValue (digitsOf k hk ω)

private lemma summable_half_pow : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ (m + 1)) := by
  have hgeom : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ m) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  exact hgeom.comp_injective (fun a b h => by omega)

private lemma tsum_half_pow : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1)) = 1 := by
  have hgeom : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ m) = 2 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hshift : (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1)) = (2 : ℝ)⁻¹ * ∑' m : ℕ, (2 : ℝ)⁻¹ ^ m := by
    simp_rw [pow_succ']
    exact tsum_mul_left
  rw [hshift, hgeom]
  norm_num

private lemma tsum_half_pow_shift (N : ℕ) :
    (∑' m : ℕ, (2 : ℝ)⁻¹ ^ (N + m + 1)) = (2 : ℝ)⁻¹ ^ N := by
  have h : (fun m : ℕ => (2 : ℝ)⁻¹ ^ (N + m + 1)) =
      fun m => (2 : ℝ)⁻¹ ^ N * (2 : ℝ)⁻¹ ^ (m + 1) := by
    ext m; ring
  rw [h, tsum_mul_left, tsum_half_pow, mul_one]

private lemma summable_binaryTerm (a : ℕ → Bool) :
    Summable (fun m : ℕ => if a m then (2 : ℝ)⁻¹ ^ (m + 1) else 0) :=
  Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity)
    (fun m => by split_ifs <;> [exact le_rfl; positivity]) summable_half_pow

private lemma continuous_evalK {k : ℕ} (hk : 2 ≤ k) : Continuous (evalK k hk) := by
  refine continuous_tsum ?_ summable_half_pow ?_
  · intro m
    let f : Fin (M k) → ℝ := fun c =>
      if decodeWord k hk (m / (2 * k)) c ⟨m % (2 * k), Nat.mod_lt m (by omega)⟩
      then (2 : ℝ)⁻¹ ^ (m + 1) else 0
    have hf : Continuous f := continuous_of_discreteTopology
    exact hf.comp (continuous_apply (m / (2 * k)))
  · intro m ω
    rw [Real.norm_of_nonneg (by split_ifs <;> positivity)]
    split_ifs <;> [exact le_rfl; positivity]

private lemma evalK_mem_Icc {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) :
    evalK k hk ω ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨tsum_nonneg fun m => by split_ifs <;> positivity, ?_⟩
  calc evalK k hk ω ≤ ∑' m : ℕ, (2 : ℝ)⁻¹ ^ (m + 1) :=
        Summable.tsum_le_tsum (fun m => by split_ifs <;> [exact le_rfl; positivity])
          (summable_binaryTerm _) summable_half_pow
    _ = 1 := tsum_half_pow

private noncomputable def prefixNat {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) : ℕ :=
  ∑ i ∈ Finset.range (2 * k * n), if digitsOf k hk ω i then 2 ^ (2 * k * n - 1 - i) else 0

private noncomputable def tailK {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) : ℝ :=
  ∑' m : ℕ, if digitsOf k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0

private lemma evalK_eq_prefix_add_tail {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    evalK k hk ω = (prefixNat hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + tailK hk ω n := by
  dsimp [evalK, binaryValue, tailK]
  rw [← Summable.sum_add_tsum_nat_add (2 * k * n) (summable_binaryTerm (digitsOf k hk ω))]
  congr 1
  · dsimp [prefixNat]
    rw [Nat.cast_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    split_ifs
    · have hexp : 2 * k * n = (2 * k * n - 1 - i) + (i + 1) := by omega
      push_cast
      symm
      calc (2 : ℝ) ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (2 * k * n)
          = (2 : ℝ) ^ (2 * k * n - 1 - i) *
              ((2 : ℝ)⁻¹ ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (i + 1)) := by
            rw [← pow_add, ← hexp]
        _ = ((2 : ℝ) ^ (2 * k * n - 1 - i) * (2 : ℝ)⁻¹ ^ (2 * k * n - 1 - i)) *
              (2 : ℝ)⁻¹ ^ (i + 1) := by ring
        _ = 1 * (2 : ℝ)⁻¹ ^ (i + 1) := by rw [← mul_pow]; norm_num
        _ = (2 : ℝ)⁻¹ ^ (i + 1) := one_mul _
    · simp
  · refine tsum_congr fun m => ?_
    simp [Nat.add_comm m (2 * k * n)]

private lemma tailK_pos_and_lt {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k)) (n : ℕ) :
    0 < tailK hk ω n ∧ tailK hk ω n < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
  have hs_tail : Summable (fun m : ℕ =>
      if digitsOf k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0) :=
    (summable_binaryTerm (digitsOf k hk ω)).comp_injective (fun a b h => by omega)
  have hs_pow : Summable (fun m : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1)) :=
    summable_half_pow.comp_injective (fun a b h => by omega)
  have hbit (d : Fin (2 * k)) :
      digitsOf k hk ω (2 * k * n + d.1) = decodeWord k hk n (ω n) d := by
    have hdiv : (2 * k * n + d.1) / (2 * k) = n := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
    have hmod : (2 * k * n + d.1) % (2 * k) = d.1 := by
      rw [Nat.add_comm (2 * k * n) d.1, Nat.mul_comm (2 * k) n,
        Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
    dsimp [digitsOf]
    have hf : (⟨(2 * k * n + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  constructor
  · obtain ⟨d₁, hd₁⟩ := decodeWord_exists_true hk n (ω n)
    have hdig1 : digitsOf k hk ω (2 * k * n + d₁.1) = true := (hbit d₁).trans hd₁
    have hle : (2 : ℝ)⁻¹ ^ (2 * k * n + d₁.1 + 1) ≤ tailK hk ω n := by
      have hterm := Summable.le_tsum hs_tail d₁.1 (fun m _ => by split_ifs <;> positivity)
      dsimp [tailK]
      simpa [hdig1] using hterm
    exact lt_of_lt_of_le (by positivity) hle
  · obtain ⟨d₀, hd₀⟩ := decodeWord_exists_false hk n (ω n)
    have hdig0 : digitsOf k hk ω (2 * k * n + d₀.1) = false := (hbit d₀).trans hd₀
    let rem : ℕ → ℝ := fun m =>
      if digitsOf k hk ω (2 * k * n + m) then 0 else (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1)
    have hs_rem : Summable rem :=
      Summable.of_nonneg_of_le (fun m => by dsimp [rem]; split_ifs <;> positivity)
        (fun m => by dsimp [rem]; split_ifs <;> [positivity; exact le_rfl]) hs_pow
    have hadd : (fun m : ℕ =>
        (if digitsOf k hk ω (2 * k * n + m) then (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) else 0) + rem m) =
        fun m => (2 : ℝ)⁻¹ ^ (2 * k * n + m + 1) := by
      ext m; dsimp [rem]; split_ifs <;> ring
    have hsum_eq : tailK hk ω n + ∑' m : ℕ, rem m = (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      dsimp [tailK]
      rw [← hs_tail.tsum_add hs_rem, hadd, tsum_half_pow_shift]
    have hrem_pos : 0 < ∑' m : ℕ, rem m := by
      have hterm := Summable.le_tsum hs_rem d₀.1 (fun m _ => by dsimp [rem]; split_ifs <;> positivity)
      have h0 : rem d₀.1 = (2 : ℝ)⁻¹ ^ (2 * k * n + d₀.1 + 1) := by simp [rem, hdig0]
      rw [h0] at hterm
      exact lt_of_lt_of_le (by positivity) hterm
    linarith

private lemma dist_evalK_lt_of_prefix_eq {k : ℕ} (hk : 2 ≤ k) {ω ω' : ℕ → Fin (M k)} {n : ℕ}
    (hpref : ∀ i < n, ω' i = ω i) :
    dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
  have hp_eq : prefixNat hk ω' n = prefixNat hk ω n := by
    dsimp [prefixNat]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    have hdiv : i / (2 * k) < n := Nat.div_lt_of_lt_mul (by linarith)
    simp only [digitsOf, hpref (i / (2 * k)) hdiv]
    rfl
  rw [Real.dist_eq, evalK_eq_prefix_add_tail hk ω' n, evalK_eq_prefix_add_tail hk ω n, hp_eq]
  have ⟨h1, h2⟩ := tailK_pos_and_lt hk ω' n
  have ⟨h3, h4⟩ := tailK_pos_and_lt hk ω n
  rw [abs_sub_lt_iff]
  constructor <;> linarith

private lemma binary_nat_injective {N : ℕ} (b₁ b₂ : ℕ → Bool)
    (h : (∑ i ∈ Finset.range N, if b₁ i then 2 ^ (N - 1 - i) else 0) =
      ∑ i ∈ Finset.range N, if b₂ i then 2 ^ (N - 1 - i) else 0) :
    ∀ i < N, b₁ i = b₂ i := by
  by_contra hne
  push Not at hne
  let S := (Finset.range N).filter (fun i => b₁ i ≠ b₂ i)
  have hSne : S.Nonempty := by
    rcases hne with ⟨i, hi, hneq⟩
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, hneq⟩⟩
  let i₀ := S.min' hSne
  have hi₀_mem := S.min'_mem hSne
  rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
  have hagree : ∀ i < i₀, b₁ i = b₂ i := by
    intro i hi
    by_contra hdiff
    have himem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hdiff⟩
    have := S.min'_le i himem
    omega
  have hsplit (b : ℕ → Bool) :
      (∑ i ∈ Finset.range N, if b i then 2 ^ (N - 1 - i) else 0) =
      (∑ i ∈ Finset.range i₀, if b i then 2 ^ (N - 1 - i) else 0) +
      (if b i₀ then 2 ^ (N - 1 - i₀) else 0) +
      ∑ i ∈ Finset.Ico (i₀ + 1) N, if b i then 2 ^ (N - 1 - i) else 0 := by
    rw [← Finset.sum_range_add_sum_Ico _ (by omega : i₀ + 1 ≤ N), Finset.sum_range_succ]
  rw [hsplit b₁, hsplit b₂] at h
  have hpre : (∑ i ∈ Finset.range i₀, if b₁ i then 2 ^ (N - 1 - i) else 0) =
      ∑ i ∈ Finset.range i₀, if b₂ i then 2 ^ (N - 1 - i) else 0 :=
    Finset.sum_congr rfl fun i hi => by simp [hagree i (Finset.mem_range.mp hi)]
  rw [hpre, add_assoc, add_assoc] at h
  replace h := add_left_cancel h
  have htail_lt (b : ℕ → Bool) :
      (∑ i ∈ Finset.Ico (i₀ + 1) N, if b i then 2 ^ (N - 1 - i) else 0) < 2 ^ (N - 1 - i₀) := by
    calc _ ≤ ∑ i ∈ Finset.Ico (i₀ + 1) N, 2 ^ (N - 1 - i) :=
          Finset.sum_le_sum fun i _ => by split_ifs <;> simp
      _ = ∑ j ∈ Finset.range (N - 1 - i₀), 2 ^ j := by
          refine Finset.sum_bij (fun i _ => N - 1 - i) ?_ ?_ ?_ ?_
          · intro i hi; rw [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
          · intro a ha b hb hab
            rw [Finset.mem_Ico] at ha hb
            omega
          · intro j hj
            rw [Finset.mem_range] at hj
            refine ⟨N - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
      _ = 2 ^ (N - 1 - i₀) - 1 := by
          have hgeom (m : ℕ) : ∑ j ∈ Finset.range m, 2 ^ j = 2 ^ m - 1 := by
            induction m with
            | zero => simp
            | succ m ih =>
              rw [Finset.sum_range_succ, ih, pow_succ]
              have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
              omega
          exact hgeom (N - 1 - i₀)
      _ < 2 ^ (N - 1 - i₀) := Nat.sub_lt (by positivity) Nat.one_pos
  cases hb1 : b₁ i₀ <;> cases hb2 : b₂ i₀
  · exact absurd (hb1.trans hb2.symm) hi₀_mem.2
  · have hlt := htail_lt b₁
    rw [hb1, hb2] at h
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    omega
  · have hlt := htail_lt b₂
    rw [hb1, hb2] at h
    simp only [Bool.false_eq_true, ↓reduceIte, zero_add] at h
    omega
  · exact absurd (hb1.trans hb2.symm) hi₀_mem.2

private lemma prefixNat_injective {k : ℕ} (hk : 2 ≤ k) {n : ℕ} {ω₁ ω₂ : ℕ → Fin (M k)}
    (h : prefixNat hk ω₁ n = prefixNat hk ω₂ n) : ∀ i < n, ω₁ i = ω₂ i := by
  have hdig := binary_nat_injective (digitsOf k hk ω₁) (digitsOf k hk ω₂) h
  intro i hi
  apply decodeWord_injective hk i
  ext d
  have hd : 2 * k * i + d.1 < 2 * k * n := by
    have : d.1 < 2 * k := d.2
    nlinarith
  have h1 := hdig (2 * k * i + d.1) hd
  have hdiv : (2 * k * i + d.1) / (2 * k) = i := by
    rw [Nat.add_comm (2 * k * i) d.1, Nat.mul_comm (2 * k) i,
      Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt d.2, Nat.zero_add]
  have hmod : (2 * k * i + d.1) % (2 * k) = d.1 := by
    rw [Nat.add_comm (2 * k * i) d.1, Nat.mul_comm (2 * k) i,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt d.2]
  have hbit : digitsOf k hk ω₁ (2 * k * i + d.1) = decodeWord k hk i (ω₁ i) d := by
    dsimp [digitsOf]
    have hf : (⟨(2 * k * i + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  have hbit2 : digitsOf k hk ω₂ (2 * k * i + d.1) = decodeWord k hk i (ω₂ i) d := by
    dsimp [digitsOf]
    have hf : (⟨(2 * k * i + d.1) % (2 * k), Nat.mod_lt _ (by omega)⟩ : Fin (2 * k)) = d :=
      Fin.ext hmod
    simp only [hdiv, hf]
  rw [← hbit, ← hbit2]
  exact h1

private lemma prefixNat_sub_abs_le_one_of_dist_le {k : ℕ} (hk : 2 ≤ k) {ω ω' : ℕ → Fin (M k)}
    {n : ℕ} (hd : dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n)) :
    |(prefixNat hk ω' n : ℤ) - (prefixNat hk ω n : ℤ)| ≤ 1 := by
  rw [Real.dist_eq, evalK_eq_prefix_add_tail hk ω' n, evalK_eq_prefix_add_tail hk ω n] at hd
  have ⟨h1, h2⟩ := tailK_pos_and_lt hk ω' n
  have ⟨h3, h4⟩ := tailK_pos_and_lt hk ω n
  have hpow_pos : (0 : ℝ) < (2 : ℝ)⁻¹ ^ (2 * k * n) := by positivity
  have hlt2 : |(prefixNat hk ω' n : ℝ) - (prefixNat hk ω n : ℝ)| < 2 := by
    have hmul : |(prefixNat hk ω' n : ℝ) - (prefixNat hk ω n : ℝ)| * (2 : ℝ)⁻¹ ^ (2 * k * n) <
        2 * (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      conv_lhs => rw [← abs_of_pos hpow_pos, ← abs_mul]
      have heq : ((prefixNat hk ω' n : ℝ) - (prefixNat hk ω n : ℝ)) * (2 : ℝ)⁻¹ ^ (2 * k * n) =
          ((prefixNat hk ω' n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + tailK hk ω' n -
            ((prefixNat hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + tailK hk ω n)) +
            (tailK hk ω n - tailK hk ω' n) := by ring
      rw [heq]
      have htail_abs : |tailK hk ω n - tailK hk ω' n| < (2 : ℝ)⁻¹ ^ (2 * k * n) := by
        rw [abs_sub_lt_iff]
        constructor <;> linarith
      calc _ ≤ |((prefixNat hk ω' n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + tailK hk ω' n -
              ((prefixNat hk ω n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * k * n) + tailK hk ω n))| +
            |tailK hk ω n - tailK hk ω' n| := abs_add_le _ _
        _ < (2 : ℝ)⁻¹ ^ (2 * k * n) + (2 : ℝ)⁻¹ ^ (2 * k * n) := add_lt_add hd htail_abs
        _ = 2 * (2 : ℝ)⁻¹ ^ (2 * k * n) := by ring
    exact lt_of_mul_lt_mul_right hmul hpow_pos.le
  have hlt2Z : |(prefixNat hk ω' n : ℤ) - (prefixNat hk ω n : ℤ)| < 2 := by
    exact_mod_cast hlt2
  omega

end BinaryAnalysis

section MeasureAndRegularity

private noncomputable def coordMeas (k : ℕ) : Measure (Fin (M k)) :=
  ((M k : ℝ≥0∞)⁻¹) • Measure.count

private lemma isProbabilityMeasure_coordMeas {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (coordMeas k) := by
  refine ⟨?_⟩
  dsimp [coordMeas]
  rw [Measure.count_univ, ENat.card_eq_coe_natCard, Nat.card_fin]
  have hne0 : (M k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (M_pos hk).ne'
  have hnetop : (M k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  exact ENNReal.inv_mul_cancel hne0 hnetop

private noncomputable def nu (k : ℕ) (hk : 2 ≤ k) : Measure (ℕ → Fin (M k)) :=
  let _ : IsProbabilityMeasure (coordMeas k) := isProbabilityMeasure_coordMeas hk
  Measure.infinitePi (fun _ => coordMeas k)

private lemma isProbabilityMeasure_nu {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (nu k hk) := by
  let _ : IsProbabilityMeasure (coordMeas k) := isProbabilityMeasure_coordMeas hk
  dsimp [nu]
  infer_instance

private noncomputable def mu (k : ℕ) (hk : 2 ≤ k) : Measure ℝ :=
  (nu k hk).map (evalK k hk)

private lemma isProbabilityMeasure_mu {k : ℕ} (hk : 2 ≤ k) :
    IsProbabilityMeasure (mu k hk) := by
  let _ : IsProbabilityMeasure (nu k hk) := isProbabilityMeasure_nu hk
  exact Measure.isProbabilityMeasure_map (continuous_evalK hk).measurable.aemeasurable

private def cyl (k : ℕ) (n : ℕ) (p : Fin n → Fin (M k)) : Set (ℕ → Fin (M k)) :=
  (Finset.range n : Set ℕ).pi fun i =>
    if hi : i < n then {p ⟨i, hi⟩} else Set.univ

private lemma nu_cyl {k : ℕ} (hk : 2 ≤ k) (n : ℕ) (p : Fin n → Fin (M k)) :
    nu k hk (cyl k n p) = (M k : ℝ≥0∞)⁻¹ ^ n := by
  let _ : IsProbabilityMeasure (coordMeas k) := isProbabilityMeasure_coordMeas hk
  dsimp [nu, cyl]
  rw [Measure.infinitePi_pi _ (fun i _ => by
    split_ifs
    · exact measurableSet_singleton _
    · exact MeasurableSet.univ)]
  have hterm : ∀ i ∈ Finset.range n,
      coordMeas k (if hi : i < n then {p ⟨i, hi⟩} else Set.univ) = (M k : ℝ≥0∞)⁻¹ := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [dif_pos hi]
    dsimp [coordMeas]
    rw [Measure.count_singleton, mul_one]
  rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_range]

private lemma rpow_alpha_half_pow {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ((2 : ℝ)⁻¹ ^ (2 * k * n)) ^ alpha k = (M k : ℝ)⁻¹ ^ n := by
  have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpow_pos : 0 < (2 : ℝ)⁻¹ ^ (2 * k * n) := by positivity
  rw [Real.rpow_def_of_pos hpow_pos, Real.log_pow, Real.log_inv]
  have hexp : (((2 * k * n : ℕ) : ℝ) * -Real.log 2) * alpha k =
      ((n : ℝ) * (-Real.log (M k))) := by
    dsimp [alpha]
    push_cast
    field_simp
  rw [hexp, show (n : ℝ) * (-Real.log (M k)) = Real.log (M k : ℝ)⁻¹ * (n : ℝ) by
      rw [Real.log_inv]; ring, ← Real.rpow_def_of_pos (inv_pos.mpr hMpos), Real.rpow_natCast]

private lemma rpow_alpha_two_pow {k : ℕ} (hk : 2 ≤ k) :
    ((2 : ℝ) ^ (2 * k)) ^ alpha k = (M k : ℝ) := by
  have h := rpow_alpha_half_pow hk 1
  rw [pow_one, mul_one, inv_pow, Real.inv_rpow (by positivity), inv_inj] at h
  exact h

private lemma mu_ball_lower {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    ENNReal.ofReal ((M k : ℝ)⁻¹ * r ^ alpha k) ≤ mu k hk (Metric.ball (evalK k hk ω) r) := by
  have hpow_tend : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n)) atTop (𝓝 0) := by
    have h2 : (2 : ℝ)⁻¹ ^ (2 * k) < 1 := by
      rw [inv_pow]
      exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
    have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
    simpa [pow_mul] using h
  have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (2 * k * n) < r :=
    (hpow_tend.eventually (gt_mem_nhds hr.1)).exists
  classical
  let n := Nat.find hex
  have hn_lt : (2 : ℝ)⁻¹ ^ (2 * k * n) < r := Nat.find_spec hex
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, mul_zero, pow_zero] at hn_lt
    linarith [hr.2]
  have hn1_ge : r ≤ (2 : ℝ)⁻¹ ^ (2 * k * (n - 1)) := by
    have := Nat.find_min hex (by omega : n - 1 < n)
    linarith
  let p : Fin n → Fin (M k) := fun i => ω i.1
  have hsub : cyl k n p ⊆ evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r := by
    intro ω' hω'
    rw [Set.mem_preimage, Metric.mem_ball]
    have hpref : ∀ i < n, ω' i = ω i := by
      intro i hi
      have hmem := hω' i (Finset.mem_range.mpr hi)
      dsimp only at hmem
      rw [dif_pos hi, Set.mem_singleton_iff] at hmem
      exact hmem
    exact (dist_evalK_lt_of_prefix_eq hk hpref).trans hn_lt
  have hmeas_ball : MeasurableSet (Metric.ball (evalK k hk ω) r) :=
    Metric.isOpen_ball.measurableSet
  calc ENNReal.ofReal ((M k : ℝ)⁻¹ * r ^ alpha k)
      ≤ ENNReal.ofReal ((M k : ℝ)⁻¹ ^ n) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hstep : (2 : ℝ)⁻¹ ^ (2 * k) * r ≤ (2 : ℝ)⁻¹ ^ (2 * k * n) := by
          calc (2 : ℝ)⁻¹ ^ (2 * k) * r
              ≤ (2 : ℝ)⁻¹ ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k * (n - 1)) :=
                mul_le_mul_of_nonneg_left hn1_ge (by positivity)
            _ = (2 : ℝ)⁻¹ ^ (2 * k * n) := by
                rw [← pow_add]
                congr 1
                calc 2 * k + 2 * k * (n - 1) = 2 * k * (1 + (n - 1)) := by ring
                  _ = 2 * k * n := by rw [Nat.add_sub_cancel' hn_pos]
        have hal := Real.rpow_le_rpow (mul_nonneg (by positivity) hr.1.le) hstep (alpha_pos hk).le
        rw [Real.mul_rpow (by positivity) hr.1.le, rpow_alpha_half_pow hk n] at hal
        have hal1 : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k = (M k : ℝ)⁻¹ := by
          simpa using rpow_alpha_half_pow hk 1
        rwa [hal1] at hal
    _ = (M k : ℝ≥0∞)⁻¹ ^ n := by
        rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_inv_of_pos (by exact_mod_cast M_pos hk),
          ENNReal.ofReal_natCast]
    _ = nu k hk (cyl k n p) := (nu_cyl hk n p).symm
    _ ≤ nu k hk (evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r) := measure_mono hsub
    _ = mu k hk (Metric.ball (evalK k hk ω) r) := by
        dsimp [mu]
        rw [Measure.map_apply (continuous_evalK hk).measurable hmeas_ball]

private lemma mu_ball_upper {k : ℕ} (hk : 2 ≤ k) (ω : ℕ → Fin (M k))
    {r : ℝ} (hr : r ∈ Set.Ioc (0 : ℝ) 1) :
    mu k hk (Metric.ball (evalK k hk ω) r) ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) := by
  have : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
  by_cases hr_big : (2 : ℝ)⁻¹ ^ (2 * k) < r
  · have h1 : (1 : ℝ) ≤ (M k : ℝ) * r ^ alpha k := by
      have hal : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k ≤ r ^ alpha k :=
        Real.rpow_le_rpow (by positivity) hr_big.le (alpha_pos hk).le
      have hal1 : ((2 : ℝ)⁻¹ ^ (2 * k)) ^ alpha k = (M k : ℝ)⁻¹ := by
        simpa using rpow_alpha_half_pow hk 1
      rw [hal1] at hal
      have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
      calc (1 : ℝ) = (M k : ℝ) * (M k : ℝ)⁻¹ := (mul_inv_cancel₀ hMpos.ne').symm
        _ ≤ (M k : ℝ) * r ^ alpha k := mul_le_mul_of_nonneg_left hal hMpos.le
    calc mu k hk (Metric.ball (evalK k hk ω) r) ≤ 1 := prob_le_one
      _ = ENNReal.ofReal 1 := ENNReal.ofReal_one.symm
      _ ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) :=
          ENNReal.ofReal_le_ofReal (by nlinarith)
  · push Not at hr_big
    have hpow_tend : Tendsto (fun n : ℕ => (2 : ℝ)⁻¹ ^ (2 * k * n)) atTop (𝓝 0) := by
      have h2 : (2 : ℝ)⁻¹ ^ (2 * k) < 1 := by
        rw [inv_pow]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) h2
      simpa [pow_mul] using h
    have hex : ∃ n : ℕ, (2 : ℝ)⁻¹ ^ (2 * k * n) < r :=
      (hpow_tend.eventually (gt_mem_nhds hr.1)).exists
    classical
    let m := Nat.find hex
    have hm_lt : (2 : ℝ)⁻¹ ^ (2 * k * m) < r := Nat.find_spec hex
    have hm_ge2 : 2 ≤ m := by
      by_contra hlt2
      have hm_le1 : m ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hm_le1 with hm0 | hm1
      · rw [hm0, mul_zero, pow_zero] at hm_lt; linarith [hr.2]
      · rw [hm1, mul_one] at hm_lt; linarith
    let n := m - 1
    have hn_pos : 1 ≤ n := by omega
    have hr_le : r ≤ (2 : ℝ)⁻¹ ^ (2 * k * n) := by
      have := Nat.find_min hex (by omega : n < m)
      linarith
    have hsucc_lt : (2 : ℝ)⁻¹ ^ (2 * k * (n + 1)) < r := by
      rw [show n + 1 = m by omega]; exact hm_lt
    let P := prefixNat hk ω n
    let idxSet : Finset ℕ := (Finset.Icc (P - 1) (P + 1))
    have hcard_idx : idxSet.card ≤ 3 := by
      calc idxSet.card = (P + 1) + 1 - (P - 1) := Nat.card_Icc (P - 1) (P + 1)
        _ ≤ 3 := by omega
    let f : (Fin n → Fin (M k)) → ℕ := fun p =>
      prefixNat hk (fun i => if hi : i < n then p ⟨i, hi⟩ else ⟨0, M_pos hk⟩) n
    have hf_inj : Function.Injective f := by
      intro p₁ p₂ heq
      have hagree := prefixNat_injective hk heq
      ext i
      have hi := hagree i.1 i.2
      rw [dif_pos i.2, dif_pos i.2] at hi
      exact congrArg Fin.val hi
    let S : Finset (Fin n → Fin (M k)) := Finset.univ.filter (fun p => f p ∈ idxSet)
    have hcard_S : S.card ≤ 3 := by
      have himg : (S.image f).card ≤ idxSet.card :=
        Finset.card_le_card (fun y hy => by
          rcases Finset.mem_image.mp hy with ⟨p, hp, rfl⟩
          exact (Finset.mem_filter.mp hp).2)
      rw [Finset.card_image_of_injective S hf_inj] at himg
      exact himg.trans hcard_idx
    have hcover : evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r ⊆ ⋃ p ∈ S, cyl k n p := by
      intro ω' hω'
      rw [Set.mem_preimage, Metric.mem_ball] at hω'
      have hdist_lt : dist (evalK k hk ω') (evalK k hk ω) < (2 : ℝ)⁻¹ ^ (2 * k * n) :=
        lt_of_lt_of_le hω' hr_le
      have habs := abs_le.mp (prefixNat_sub_abs_le_one_of_dist_le hk hdist_lt)
      let p' : Fin n → Fin (M k) := fun i => ω' i.1
      have hp'_eq : f p' = prefixNat hk ω' n := by
        dsimp [f, prefixNat]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        have hdiv : i / (2 * k) < n := Nat.div_lt_of_lt_mul (by linarith)
        simp only [digitsOf, p', dif_pos hdiv]
        rfl
      have hp'_mem : p' ∈ S := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [hp'_eq, Finset.mem_Icc]
        dsimp [P]
        omega
      refine Set.mem_biUnion hp'_mem fun i hi => ?_
      rw [Finset.mem_coe, Finset.mem_range] at hi
      dsimp only
      rw [dif_pos hi, Set.mem_singleton_iff]
    have hmeas_ball : MeasurableSet (Metric.ball (evalK k hk ω) r) :=
      Metric.isOpen_ball.measurableSet
    calc mu k hk (Metric.ball (evalK k hk ω) r)
        = nu k hk (evalK k hk ⁻¹' Metric.ball (evalK k hk ω) r) := by
          dsimp [mu]; rw [Measure.map_apply (continuous_evalK hk).measurable hmeas_ball]
      _ ≤ nu k hk (⋃ p ∈ S, cyl k n p) := measure_mono hcover
      _ ≤ ∑ p ∈ S, nu k hk (cyl k n p) := measure_biUnion_finset_le S (cyl k n)
      _ = (S.card : ℝ≥0∞) * (M k : ℝ≥0∞)⁻¹ ^ n := by
          simp_rw [nu_cyl hk n, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 3 * (M k : ℝ≥0∞)⁻¹ ^ n := by
          gcongr
          exact_mod_cast hcard_S
      _ = ENNReal.ofReal (3 * (M k : ℝ)⁻¹ ^ n) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_pow (by positivity),
            ENNReal.ofReal_inv_of_pos (by exact_mod_cast M_pos hk), ENNReal.ofReal_natCast]
          simp
      _ ≤ ENNReal.ofReal (3 * (M k : ℝ) * r ^ alpha k) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hstep : (2 : ℝ)⁻¹ ^ (2 * k * n) < (2 : ℝ) ^ (2 * k) * r := by
            calc (2 : ℝ)⁻¹ ^ (2 * k * n)
                = (2 : ℝ) ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k * (n + 1)) := by
                  rw [mul_add, mul_one, pow_add, mul_comm ((2 : ℝ)⁻¹ ^ (2 * k * n)), ← mul_assoc]
                  have hne : (2 : ℝ) ^ (2 * k) * (2 : ℝ)⁻¹ ^ (2 * k) = 1 := by
                    rw [← mul_pow]; norm_num
                  rw [hne, one_mul]
              _ < (2 : ℝ) ^ (2 * k) * r := mul_lt_mul_of_pos_left hsucc_lt (by positivity)
          have hal := Real.rpow_le_rpow (by positivity) hstep.le (alpha_pos hk).le
          rw [rpow_alpha_half_pow hk n, Real.mul_rpow (by positivity) hr.1.le,
            rpow_alpha_two_pow hk] at hal
          linarith

private lemma mu_range_eq_one {k : ℕ} (hk : 2 ≤ k) :
    mu k hk (Set.range (evalK k hk)) = 1 := by
  let _ : IsProbabilityMeasure (nu k hk) := isProbabilityMeasure_nu hk
  have hcomp : IsCompact (Set.range (evalK k hk)) :=
    isCompact_range (continuous_evalK hk)
  dsimp [mu]
  rw [Measure.map_apply (continuous_evalK hk).measurable hcomp.measurableSet,
    Set.preimage_range, measure_univ]

private lemma support_mu_eq_range {k : ℕ} (hk : 2 ≤ k) :
    (mu k hk).support = Set.range (evalK k hk) := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (Set.range (evalK k hk)) :=
      (isCompact_range (continuous_evalK hk)).isClosed
    refine Measure.support_subset_of_isClosed hclosed ?_
    rw [mem_ae_iff]
    let _ : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
    rw [measure_compl hclosed.measurableSet (measure_ne_top _ _), mu_range_eq_one hk,
      measure_univ, tsub_self]
  · rintro _ ⟨ω, rfl⟩
    rw [Metric.nhds_basis_ball.mem_measureSupport]
    intro r hr
    let r' := min r 1
    have hr' : r' ∈ Set.Ioc (0 : ℝ) 1 := ⟨lt_min hr zero_lt_one, min_le_right _ _⟩
    have hlow := mu_ball_lower hk ω hr'
    have hpos : 0 < ENNReal.ofReal ((M k : ℝ)⁻¹ * r' ^ alpha k) := by
      rw [ENNReal.ofReal_pos]
      have hMpos : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
      exact mul_pos (inv_pos.mpr hMpos) (Real.rpow_pos_of_pos hr'.1 _)
    exact lt_of_lt_of_le hpos (hlow.trans (measure_mono (Metric.ball_subset_ball (min_le_left _ _))))

private lemma mu_singleton_zero {k : ℕ} (hk : 2 ≤ k) (x : ℝ) : mu k hk {x} = 0 := by
  by_cases hx : x ∈ (mu k hk).support
  · rw [support_mu_eq_range hk] at hx
    rcases hx with ⟨ω, rfl⟩
    rw [← nonpos_iff_eq_zero]
    have htend : Tendsto (fun n : ℕ =>
        ENNReal.ofReal (3 * (M k : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha k))) atTop (𝓝 0) := by
      have hinv : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) := by
        have htop : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        exact htop.inv_tendsto_atTop.congr (fun n => (one_div ((n : ℝ) + 1)).symm)
      have hpow : Tendsto (fun n : ℕ => (1 / ((n : ℝ) + 1)) ^ alpha k) atTop (𝓝 0) := by
        have hc : ContinuousAt (fun x : ℝ => x ^ alpha k) 0 :=
          Real.continuousAt_rpow_const 0 (alpha k) (Or.inr (alpha_pos hk).le)
        simpa [Function.comp_def, Real.zero_rpow (alpha_pos hk).ne'] using hc.tendsto.comp hinv
      have hmul : Tendsto (fun n : ℕ =>
          3 * (M k : ℝ) * ((1 / ((n : ℝ) + 1)) ^ alpha k)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.mul hpow
      simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp hmul
    refine le_of_tendsto_of_tendsto' tendsto_const_nhds htend fun n => ?_
    have hr : (1 / ((n : ℝ) + 1)) ∈ Set.Ioc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]; linarith [show (0 : ℝ) ≤ n from Nat.cast_nonneg n]
    exact (measure_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self hr.1))).trans
      (mu_ball_upper hk ω hr)
  · rcases Measure.notMem_support_iff_exists.mp hx with ⟨U, hU, hU0⟩
    exact measure_mono_null (Set.singleton_subset_iff.mpr (mem_of_mem_nhds hU)) hU0

end MeasureAndRegularity

section MainProof

private lemma mu_le_hausdorff {k : ℕ} (hk : 2 ≤ k) :
    ((ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ • mu k hk) ≤ μH[alpha k] := by
  let C : ℝ := 3 * (M k : ℝ)
  have hCpos : 0 < C := by
    have : (0 : ℝ) < M k := by exact_mod_cast M_pos hk
    positivity
  refine Measure.le_hausdorffMeasure (alpha k) _ (1 / 2 : ℝ≥0∞) (by norm_num) fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul]
  suffices hmu_le : mu k hk s ≤ ENNReal.ofReal C * Metric.ediam s ^ alpha k by
    calc (ENNReal.ofReal C)⁻¹ * mu k hk s
        ≤ (ENNReal.ofReal C)⁻¹ * (ENNReal.ofReal C * Metric.ediam s ^ alpha k) :=
          mul_le_mul_of_nonneg_left hmu_le (by simp)
      _ = ((ENNReal.ofReal C)⁻¹ * ENNReal.ofReal C) * Metric.ediam s ^ alpha k :=
          (mul_assoc _ _ _).symm
      _ = 1 * Metric.ediam s ^ alpha k := by
          rw [ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hCpos).ne' ENNReal.ofReal_ne_top]
      _ = Metric.ediam s ^ alpha k := one_mul _
  by_cases hne : (s ∩ (mu k hk).support).Nonempty
  · rcases hne with ⟨x, hxs, hxsupp⟩
    rw [support_mu_eq_range hk] at hxsupp
    rcases hxsupp with ⟨ω, rfl⟩
    by_cases hdiam0 : Metric.ediam s = 0
    · have hsub : s ⊆ {evalK k hk ω} := by
        intro y hy
        rw [Set.mem_singleton_iff, ← edist_eq_zero, ← nonpos_iff_eq_zero, ← hdiam0]
        exact Metric.edist_le_ediam_of_mem hy hxs
      calc mu k hk s ≤ mu k hk {evalK k hk ω} := measure_mono hsub
        _ = 0 := mu_singleton_zero hk _
        _ ≤ _ := by simp
    · have hdiam_pos : 0 < Metric.ediam s := pos_iff_ne_zero.mpr hdiam0
      have hdiam_le_half : (Metric.ediam s).toReal ≤ 1 / 2 := by
        have := ENNReal.toReal_mono (by norm_num : (1 / 2 : ℝ≥0∞) ≠ ⊤) hs
        simpa using this
      have hdiam_real_pos : 0 < (Metric.ediam s).toReal :=
        ENNReal.toReal_pos hdiam0 (ne_top_of_le_ne_top (by norm_num) hs)
      have hbound : ∀ m : ℕ, mu k hk s ≤
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha k) := by
        intro m
        let r : ℝ := (Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)
        have hr : r ∈ Set.Ioc (0 : ℝ) 1 := by
          constructor
          · positivity
          · have : (1 / ((m : ℝ) + 3)) ≤ 1 / 3 := by
              gcongr; linarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
            linarith
        have hs_ball : s ⊆ Metric.ball (evalK k hk ω) r := by
          intro y hy
          rw [Metric.mem_ball, dist_edist]
          have hle : (edist y (evalK k hk ω)).toReal ≤ (Metric.ediam s).toReal :=
            ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) hs)
              (Metric.edist_le_ediam_of_mem hy hxs)
          have hposm : 0 < 1 / ((m : ℝ) + 3) := by positivity
          linarith
        exact (measure_mono hs_ball).trans (mu_ball_upper hk ω hr)
      have htend : Tendsto (fun m : ℕ =>
          ENNReal.ofReal (C * ((Metric.ediam s).toReal + 1 / ((m : ℝ) + 3)) ^ alpha k))
          atTop (𝓝 (ENNReal.ofReal (C * (Metric.ediam s).toReal ^ alpha k))) := by
        refine (ENNReal.continuous_ofReal.tendsto _).comp ?_
        refine tendsto_const_nhds.mul ?_
        refine (ContinuousAt.tendsto ((Real.continuousAt_rpow_const _ _
          (Or.inl hdiam_real_pos.ne')))).comp ?_
        have htop : Tendsto (fun m : ℕ => (m : ℝ) + 3) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa [Function.comp_def, one_div] using tendsto_const_nhds.add htop.inv_tendsto_atTop
      have hlim := le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound
      rwa [ENNReal.ofReal_mul hCpos.le,
        ← ENNReal.ofReal_rpow_of_pos hdiam_real_pos,
        ENNReal.ofReal_toReal (ne_top_of_le_ne_top (by norm_num) hs)] at hlim
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    have hsub : s ⊆ ((mu k hk).support)ᶜ := fun y hy hy2 =>
      Set.notMem_empty y (hne ▸ ⟨hy, hy2⟩)
    rw [support_mu_eq_range hk] at hsub
    let _ : IsProbabilityMeasure (mu k hk) := isProbabilityMeasure_mu hk
    have h0 : mu k hk (Set.range (evalK k hk))ᶜ = 0 := by
      rw [measure_compl (isCompact_range (continuous_evalK hk)).isClosed.measurableSet
        (measure_ne_top _ _), mu_range_eq_one hk, measure_univ, tsub_self]
    calc mu k hk s ≤ mu k hk (Set.range (evalK k hk))ᶜ := measure_mono hsub
      _ = 0 := h0
      _ ≤ _ := by simp

private lemma dimH_nonConvergentDigitSet_eq_one : dimH nonConvergentDigitSet = 1 := by
  refine le_antisymm ((dimH_mono (subset_univ _)).trans_eq Real.dimH_univ) ?_
  have hge_alpha : ∀ k : ℕ, 2 ≤ k → ENNReal.ofReal (alpha k) ≤ dimH nonConvergentDigitSet := by
    intro k hk
    have hle := mu_le_hausdorff hk
    have hsub : Set.range (evalK k hk) ⊆ nonConvergentDigitSet := by
      rintro _ ⟨ω, rfl⟩
      exact digitsOf_mem_X hk ω
    have hpos_lhs : 0 < ((ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ • mu k hk) nonConvergentDigitSet := by
      rw [Measure.smul_apply, smul_eq_mul]
      have hC_ne : (ENNReal.ofReal (3 * (M k : ℝ)))⁻¹ ≠ 0 :=
        ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
      have hmu_ge : 1 ≤ mu k hk nonConvergentDigitSet := by
        rw [← mu_range_eq_one hk]
        exact measure_mono hsub
      exact ENNReal.mul_pos hC_ne (lt_of_lt_of_le zero_lt_one hmu_ge).ne'
    have hH_ne0 : μH[((alpha k).toNNReal : ℝ)] nonConvergentDigitSet ≠ 0 := by
      rw [Real.coe_toNNReal _ (alpha_pos hk).le]
      exact (lt_of_lt_of_le hpos_lhs (hle nonConvergentDigitSet)).ne'
    have hdim := le_dimH_of_hausdorffMeasure_ne_zero hH_ne0
    change ENNReal.ofReal (alpha k) ≤ dimH nonConvergentDigitSet at hdim
    exact hdim
  have htend : Tendsto (fun k : ℕ => ENNReal.ofReal (alpha k)) atTop (𝓝 1) := by
    have h1 := (ENNReal.continuous_ofReal.tendsto 1).comp tendsto_alpha
    simpa only [Function.comp_def, ENNReal.ofReal_one] using h1
  exact le_of_tendsto htend (eventually_atTop.2 ⟨2, fun k hk => hge_alpha k hk⟩)

end MainProof

end MO453132

theorem OMA.solution : type_of% @OMA.S_mo_453132.main := by
  refine ⟨⟨MO453132.alpha 2, MO453132.alpha_pos (le_rfl : 2 ≤ 2), MO453132.alpha_lt_one (le_rfl : 2 ≤ 2),
      MO453132.mu 2 (le_rfl : 2 ≤ 2), MO453132.isProbabilityMeasure_mu (le_rfl : 2 ≤ 2), ?_, ?_, ?_⟩,
      MO453132.dimH_nonConvergentDigitSet_eq_one⟩
  · rw [MO453132.support_mu_eq_range (le_rfl : 2 ≤ 2)]
    rintro _ ⟨ω, rfl⟩
    exact MO453132.evalK_mem_Icc (le_rfl : 2 ≤ 2) ω
  · refine ⟨(MO453132.M 2 : ℝ)⁻¹, 3 * (MO453132.M 2 : ℝ),
      inv_pos.mpr (by exact_mod_cast MO453132.M_pos (le_rfl : 2 ≤ 2)),
      mul_pos (by norm_num) (by exact_mod_cast MO453132.M_pos (le_rfl : 2 ≤ 2)),
      fun x hx r hr => ?_⟩
    rw [MO453132.support_mu_eq_range (le_rfl : 2 ≤ 2)] at hx
    rcases hx with ⟨ω, rfl⟩
    exact ⟨MO453132.mu_ball_lower (le_rfl : 2 ≤ 2) ω hr,
      MO453132.mu_ball_upper (le_rfl : 2 ≤ 2) ω hr⟩
  · have hsub : Set.range (MO453132.evalK 2 (le_rfl : 2 ≤ 2)) ⊆
        OMA.S_mo_453132.nonConvergentDigitSet := by
      rintro _ ⟨ω, rfl⟩
      exact MO453132.digitsOf_mem_X (le_rfl : 2 ≤ 2) ω
    have h1 : 1 ≤ MO453132.mu 2 (le_rfl : 2 ≤ 2) OMA.S_mo_453132.nonConvergentDigitSet := by
      rw [← MO453132.mu_range_eq_one (le_rfl : 2 ≤ 2)]
      exact MeasureTheory.measure_mono hsub
    exact lt_of_lt_of_le zero_lt_one h1
