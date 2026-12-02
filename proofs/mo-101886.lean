import OMAStatements.S_mo_101886
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

open Finset Filter OMA.S_mo_101886
open scoped Topology

private abbrev act {n : ℕ} (p : Equiv.Perm (Fin n)) (F : Finset (Finset (Fin n))) :
    Finset (Finset (Fin n)) :=
  F.image (fun s => s.image p)

private lemma act_mem {n : ℕ} (F : Finset (Finset (Fin n))) (s : Finset (Fin n))
    (p q : Equiv.Perm (Fin n)) : s.image q ∈ act (q * p) F ↔ s ∈ act p F := by
  simp only [act, mem_image]
  constructor
  · rintro ⟨t, ht, h⟩
    refine ⟨t, ht, image_injective q.injective ?_⟩
    simpa [image_image, Equiv.Perm.coe_mul, Function.comp_def] using h
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t, ht, by simp [image_image, Equiv.Perm.coe_mul, Function.comp_def]⟩

private noncomputable def hits {n : ℕ} (F : Finset (Finset (Fin n))) (s : Finset (Fin n)) : ℕ :=
  ∑ p : Equiv.Perm (Fin n), if s ∈ act p F then 1 else 0

private lemma hits_same {n : ℕ} (F : Finset (Finset (Fin n))) {s t : Finset (Fin n)}
    (h : s.card = t.card) : hits F s = hits F t := by
  classical
  obtain ⟨q, hq⟩ := Equiv.Perm.exists_map_finset_eq s t h
  have hq' : s.image q = t := by simpa only [Finset.map_eq_image, Equiv.coe_toEmbedding] using hq
  rw [← hq', hits, hits]
  exact Fintype.sum_equiv (Equiv.mulLeft q) _ _ fun p => by
    change (if s ∈ act p F then 1 else 0) = (if s.image q ∈ act (q * p) F then 1 else 0)
    simp only [act_mem]

private lemma lower_bound (n : ℕ) :
    2 * (middleLayer n).card * ((middleLayer n).card / 2) ≤
      (middleLayer n).card * minMaxUnion n ((middleLayer n).card / 2) +
        ((middleLayer n).card / 2) ^ 2 := by
  classical
  have hne : {v | ∃ F ∈ (middleLayer n).powersetCard ((middleLayer n).card / 2), v = largestUnion F}.Nonempty := by
    obtain ⟨F, hF⟩ := powersetCard_nonempty.mpr (Nat.div_le_self _ 2)
    exact ⟨largestUnion F, F, hF, rfl⟩
  obtain ⟨F, hFmem, hmin⟩ := Nat.sInf_mem hne
  obtain ⟨hF, hcard⟩ := mem_powersetCard.mp hFmem
  rw [minMaxUnion, hmin, ← hcard]
  rcases F.eq_empty_or_nonempty with rfl | ⟨s₀, hs₀⟩
  · simp
  · have hconst : ∀ s ∈ middleLayer n, hits F s = hits F s₀ := fun s hs =>
      hits_same F ((mem_powersetCard.mp hs).2.trans (mem_powersetCard.mp (hF hs₀)).2.symm)
    have hact_sub (p : Equiv.Perm (Fin n)) : act p F ⊆ middleLayer n := fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_image_of_injective _ p.injective]; exact (mem_powersetCard.mp (hF hs)).2⟩
    have htotal : (middleLayer n).card * hits F s₀ = Fintype.card (Equiv.Perm (Fin n)) * F.card := by
      rw [← sum_const_nat hconst]; unfold hits; rw [sum_comm]
      have h1 (p : Equiv.Perm (Fin n)) : ∑ s ∈ middleLayer n, (if s ∈ act p F then 1 else 0) = F.card := by
        rw [← card_filter, filter_mem_eq_inter, inter_eq_right.mpr (hact_sub p),
          card_image_of_injective _ (image_injective p.injective)]
      simp_rw [h1]; simp
    have hinter : ∑ p : Equiv.Perm (Fin n), (F ∩ act p F).card = F.card * hits F s₀ := by
      rw [← sum_const_nat (fun s hs => hconst s (hF hs))]; unfold hits; rw [sum_comm]
      exact sum_congr rfl fun p _ => by rw [← card_filter, filter_mem_eq_inter]
    have hsum : Fintype.card (Equiv.Perm (Fin n)) * (2 * F.card) ≤
        Fintype.card (Equiv.Perm (Fin n)) * largestUnion F + F.card * hits F s₀ := by
      have h := sum_le_sum (s := (univ : Finset (Equiv.Perm (Fin n)))) fun p _ =>
        show 2 * F.card ≤ largestUnion F + (F ∩ act p F).card by
          have hc := card_union_add_card_inter F (act p F)
          rw [card_image_of_injective _ (image_injective p.injective)] at hc
          have hmax : (F ∪ act p F).card ≤ largestUnion F :=
            le_sup (f := fun q : Equiv.Perm (Fin n) => (F ∪ act q F).card) (mem_univ p)
          omega
      simpa only [sum_add_distrib, sum_const, card_univ, smul_eq_mul, hinter] using h
    refine Nat.le_of_mul_le_mul_left ?_ (Fintype.card_pos (α := Equiv.Perm (Fin n)))
    calc Fintype.card (Equiv.Perm (Fin n)) * (2 * (middleLayer n).card * F.card)
        = (middleLayer n).card * (Fintype.card (Equiv.Perm (Fin n)) * (2 * F.card)) := by ring
      _ ≤ (middleLayer n).card * (Fintype.card (Equiv.Perm (Fin n)) * largestUnion F + F.card * hits F s₀) :=
          Nat.mul_le_mul_left _ hsum
      _ = (middleLayer n).card * Fintype.card (Equiv.Perm (Fin n)) * largestUnion F +
          F.card * ((middleLayer n).card * hits F s₀) := by ring
      _ = Fintype.card (Equiv.Perm (Fin n)) * ((middleLayer n).card * largestUnion F + F.card ^ 2) := by
          rw [htotal]; ring

private def starF (n : ℕ) (a : Fin n) : Finset (Finset (Fin n)) :=
  (middleLayer n).filter (a ∈ ·)

private lemma card_starF {n : ℕ} (hn : 1 ≤ n) (a : Fin n) :
    (starF n a).card = (n - 1).choose ((n + 1) / 2 - 1) := by
  simpa only [card_singleton, card_univ, Fintype.card_fin, singleton_subset_iff, starF, middleLayer] using
    card_filter_powersetCard_subset ({a} : Finset (Fin n)) univ ((n + 1) / 2) (subset_univ _) (by simp; omega)

private lemma upper_bound {n : ℕ} (hn : 3 ≤ n) :
    minMaxUnion n ((middleLayer n).card / 2) + (n - 2).choose ((n + 1) / 2 - 2) ≤
      2 * (n - 1).choose ((n + 1) / 2 - 1) := by
  let a : Fin n := ⟨0, by omega⟩
  have hhalf : (middleLayer n).card / 2 ≤ (starF n a).card := by
    rw [card_starF (by omega), middleLayer, card_powersetCard, card_univ, Fintype.card_fin]
    have h := Nat.choose_succ_left (n - 1) ((n + 1) / 2) (by omega)
    rw [show n - 1 + 1 = n by omega] at h
    have hm := Nat.choose_le_middle ((n + 1) / 2) (n - 1)
    rw [show (n - 1) / 2 = (n + 1) / 2 - 1 by omega] at hm
    omega
  obtain ⟨F, hF, hcard⟩ := exists_subset_card_eq hhalf
  have hmin : minMaxUnion n ((middleLayer n).card / 2) ≤ largestUnion F :=
    Nat.sInf_le ⟨F, mem_powersetCard.mpr ⟨hF.trans (filter_subset _ _), hcard⟩, rfl⟩
  have hmax : largestUnion F + (n - 2).choose ((n + 1) / 2 - 2) ≤ 2 * (n - 1).choose ((n + 1) / 2 - 1) := by
    obtain ⟨p, _, hp⟩ := exists_mem_eq_sup (univ : Finset (Equiv.Perm (Fin n))) univ_nonempty
      (fun p => (F ∪ act p F).card)
    change univ.sup (fun p : Equiv.Perm (Fin n) => (F ∪ act p F).card) + _ ≤ _
    rw [hp]
    have hact : act p F ⊆ starF n (p a) := fun t ht => by
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      have hsa := mem_filter.mp (hF hs)
      exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by
        rw [card_image_of_injective _ p.injective]; exact (mem_powersetCard.mp hsa.1).2⟩,
        mem_image_of_mem p hsa.2⟩
    have hi : (n - 2).choose ((n + 1) / 2 - 2) ≤ (starF n a ∩ starF n (p a)).card := by
      by_cases hab : a = p a
      · rw [← hab, inter_self, card_starF (by omega)]
        have h := Nat.choose_succ_succ' (n - 2) ((n + 1) / 2 - 2)
        rw [show n - 2 + 1 = n - 1 by omega, show (n + 1) / 2 - 2 + 1 = (n + 1) / 2 - 1 by omega] at h
        omega
      · have heq : starF n a ∩ starF n (p a) =
            (middleLayer n).filter (fun s => ({a, p a} : Finset (Fin n)) ⊆ s) := by
          ext s; simp only [starF, mem_inter, mem_filter, insert_subset_iff, singleton_subset_iff]; tauto
        rw [heq]
        have h := card_filter_powersetCard_subset ({a, p a} : Finset (Fin n)) univ ((n + 1) / 2)
          (subset_univ _) (by simp [hab]; omega)
        simpa only [card_pair hab, card_univ, Fintype.card_fin, middleLayer] using h.ge
    have hc := card_le_card (union_subset_union hF hact)
    have hu := card_union_add_card_inter (starF n a) (starF n (p a))
    rw [card_starF (by omega), card_starF (by omega)] at hu
    omega
  omega

private lemma layer_ge (n : ℕ) : n ≤ (middleLayer n).card := by
  rw [middleLayer, card_powersetCard, card_univ, Fintype.card_fin]
  have h := Nat.choose_le_middle 1 n
  simpa only [Nat.choose_one_right, ← show n - (n + 1) / 2 = n / 2 by omega,
    Nat.choose_symm (show (n + 1) / 2 ≤ n by omega)] using h

theorem OMA.solution : type_of% @OMA.S_mo_101886.main := by
  let L := fun n => (middleLayer n).card
  let r := fun n => (n + 1) / 2
  let q := fun n : ℕ => ((L n / 2 : ℕ) : ℝ) / (L n : ℝ)
  let s := fun n : ℕ => ((n - 1).choose (r n - 1) : ℝ) / (L n : ℝ)
  let d := fun n : ℕ => ((n - 2).choose (r n - 2) : ℝ) / (L n : ℝ)
  have hL_eq (n : ℕ) : L n = n.choose (r n) := by simp [L, r, middleLayer]
  have hL_pos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < L n := by
    exact_mod_cast (show 0 < L n from lt_of_lt_of_le (by omega) (layer_ge n))
  have hq : Tendsto q atTop (𝓝 (1 / 2 : ℝ)) := by
    have hlowlim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) - 1 / n) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine hlowlim.squeeze' tendsto_const_nhds ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      have hLp := hL_pos n hn
      have hge : (n : ℝ) ≤ L n := by exact_mod_cast layer_ge n
      have hfl : (L n : ℝ) ≤ 2 * ((L n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show L n ≤ 2 * (L n / 2) + 1 by omega)
      have h1 : (1 / 2 : ℝ) - 1 / (L n : ℝ) ≤ q n := by
        dsimp [q]; rw [le_div_iff₀ hLp, sub_mul, div_mul_cancel₀ _ hLp.ne']; linarith
      linarith [one_div_le_one_div_of_le hnp hge]
    · filter_upwards [eventually_ge_atTop 1] with n hn
      dsimp [q]; rw [div_le_iff₀ (hL_pos n hn)]
      have hfl : 2 * ((L n / 2 : ℕ) : ℝ) ≤ L n := by exact_mod_cast (show 2 * (L n / 2) ≤ L n by omega)
      linarith
  have hr : Tendsto (fun n : ℕ => (r n : ℝ) / n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have huplim : Tendsto (fun n : ℕ => (1 / 2 : ℝ) + 1 / n) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    refine tendsto_const_nhds.squeeze' huplim ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with n hn
      rw [le_div_iff₀ (by exact_mod_cast (show 0 < n by omega) : (0 : ℝ) < n)]
      have : (n : ℝ) ≤ 2 * (r n : ℝ) := by exact_mod_cast (show n ≤ 2 * r n by dsimp [r]; omega)
      linarith
    · filter_upwards [eventually_ge_atTop 1] with n hn
      have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
      rw [div_le_iff₀ hnp, add_mul, div_mul_cancel₀ _ hnp.ne']
      have : 2 * (r n : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast (show 2 * r n ≤ n + 1 by dsimp [r]; omega)
      linarith
  have hs : Tendsto s atTop (𝓝 (1 / 2 : ℝ)) := by
    refine hr.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hLp := hL_pos n (by omega)
    dsimp [s]; rw [eq_comm, div_eq_div_iff hLp.ne' hnp.ne']
    have hid : L n * r n = n * (n - 1).choose (r n - 1) := by
      rw [hL_eq]; simpa [Nat.choose_one_right] using Nat.choose_mul (n := n) (k := r n) (s := 1) (by dsimp [r]; omega)
    have hidR : (L n : ℝ) * (r n : ℝ) = (n : ℝ) * ((n - 1).choose (r n - 1) : ℝ) := by exact_mod_cast hid
    linarith
  have hrp : Tendsto (fun n : ℕ => ((r n : ℝ) - 1) / ((n : ℝ) - 1)) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := (hr.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))).div
      ((tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))) (by norm_num)
    have h' : Tendsto (fun n : ℕ => ((r n : ℝ) / n - 1 / n) / (1 - 1 / (n : ℝ))) atTop (𝓝 (1 / 2 : ℝ)) := by
      simpa only [Pi.div_apply, sub_zero, div_one] using! h
    refine h'.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hnp : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn0 : (n : ℝ) ≠ 0 := by linarith
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    field_simp
  have hd : Tendsto d atTop (𝓝 (1 / 4 : ℝ)) := by
    have h : Tendsto (fun n => s n * (((r n : ℝ) - 1) / ((n : ℝ) - 1))) atTop (𝓝 (1 / 4 : ℝ)) := by
      convert hs.mul hrp using 1; norm_num
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with n hn
    have hnp : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
    have hLp := hL_pos n (by omega)
    have hid : (n - 1).choose (r n - 1) * (r n - 1) = (n - 1) * (n - 2).choose (r n - 2) := by
      simpa [Nat.choose_one_right, Nat.sub_sub] using
        Nat.choose_mul (n := n - 1) (k := r n - 1) (s := 1) (by dsimp [r]; omega)
    have hidR : ((n - 1).choose (r n - 1) : ℝ) * ((r n : ℝ) - 1) =
        ((n : ℝ) - 1) * ((n - 2).choose (r n - 2) : ℝ) := by
      have hc := congrArg (fun k : ℕ => (k : ℝ)) hid
      simpa only [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r n by dsimp [r]; omega),
        Nat.cast_sub (show 1 ≤ n by omega), Nat.cast_one] using hc
    dsimp [s, d]; field_simp; linarith
  have hlow : Tendsto (fun n => 2 * q n - q n ^ 2) atTop (𝓝 (3 / 4 : ℝ)) := by
    convert (hq.const_mul 2).sub (hq.pow 2) using 1; norm_num
  have hupp : Tendsto (fun n => 2 * s n - d n) atTop (𝓝 (3 / 4 : ℝ)) := by
    convert (hs.const_mul 2).sub hd using 1; norm_num
  refine hlow.squeeze' hupp ?_ ?_
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hLp := hL_pos n (by omega)
    have h : 2 * (L n : ℝ) * ((L n / 2 : ℕ) : ℝ) ≤
        (L n : ℝ) * (minMaxUnion n (L n / 2) : ℝ) + ((L n / 2 : ℕ) : ℝ) ^ 2 := by
      exact_mod_cast lower_bound n
    dsimp only [q, L] at hLp h ⊢
    apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hLp)).mp
    field_simp; nlinarith
  · filter_upwards [eventually_ge_atTop 3] with n hn
    have hLp := hL_pos n (by omega)
    have h : (minMaxUnion n (L n / 2) : ℝ) + ((n - 2).choose (r n - 2) : ℝ) ≤
        2 * ((n - 1).choose (r n - 1) : ℝ) := by exact_mod_cast upper_bound hn
    dsimp only [s, d, L] at hLp h ⊢
    apply (mul_le_mul_iff_right₀ hLp).mp
    field_simp; linarith
