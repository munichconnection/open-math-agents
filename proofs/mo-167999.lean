import OMAStatements.S_mo_167999
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

namespace OMA.P_mo_167999

open Finset

private lemma exists_dilate_collision {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (S A : Finset F) :
    let q := Fintype.card F
    ∃ g : F, g ≠ 0 ∧
      (q - 1) * (S.card * A.card) ^ 2 ≤
        ((S ×ˢ A).image (fun p => p.1 + g * p.2)).card *
          ((q - 1) * S.card * A.card + S.card * (S.card - 1) * A.card * (A.card - 1)) := by
  classical
  let q := Fintype.card F
  let U : Finset F := univ.erase 0
  have hUcard : U.card = q - 1 := by simp [U, q]
  have hUpos : 0 < U.card := by
    have : 1 < q := Fintype.one_lt_card
    omega
  let E : F → ℕ := fun g =>
    (((S ×ˢ A) ×ˢ (S ×ˢ A)).filter fun pq => pq.1.1 + g * pq.1.2 = pq.2.1 + g * pq.2.2).card
  have hsum : ∑ g ∈ U, E g = (q - 1) * S.card * A.card +
      S.card * (S.card - 1) * A.card * (A.card - 1) := by
    have hswap : ∑ g ∈ U, E g =
        ∑ pq ∈ (S ×ˢ A) ×ˢ (S ×ˢ A),
          (U.filter fun g => pq.1.1 + g * pq.1.2 = pq.2.1 + g * pq.2.2).card := by
      simp_rw [E, Finset.card_filter]
      exact Finset.sum_comm
    rw [hswap]
    have hterm : ∀ pq ∈ (S ×ˢ A) ×ˢ (S ×ˢ A),
        (U.filter fun g => pq.1.1 + g * pq.1.2 = pq.2.1 + g * pq.2.2).card =
          (if pq.1 = pq.2 then q - 1 else 0) +
          (if pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2 then 1 else 0) := by
      intro ⟨⟨s1, a1⟩, ⟨s2, a2⟩⟩ _
      by_cases ha : a1 = a2
      · subst ha
        by_cases hs : s1 = s2
        · subst hs
          have hf : U.filter (fun g => s1 + g * a1 = s1 + g * a1) = U := by simp
          rw [hf, hUcard]; simp
        · have hf : U.filter (fun g => s1 + g * a1 = s2 + g * a1) = ∅ := by
            ext g; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro _ h; exact hs (add_right_cancel h)
          rw [hf]; simp [hs]
      · by_cases hs : s1 = s2
        · subst hs
          have hf : U.filter (fun g => s1 + g * a1 = s1 + g * a2) = ∅ := by
            ext g; simp only [mem_filter, notMem_empty, iff_false, not_and]
            intro hg h
            have hne : g ≠ 0 := (mem_erase.mp hg).1
            exact ha (mul_left_cancel₀ hne (add_left_cancel h))
          rw [hf]; simp [ha]
        · have hsub_a : a1 - a2 ≠ 0 := sub_ne_zero.mpr ha
          have hsub_s : s2 - s1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
          let g0 : F := (s2 - s1) / (a1 - a2)
          have hg0 : g0 ∈ U := mem_erase.mpr ⟨div_ne_zero hsub_s hsub_a, mem_univ _⟩
          have hf : U.filter (fun g => s1 + g * a1 = s2 + g * a2) = {g0} := by
            ext g
            simp only [mem_filter, mem_singleton]
            constructor
            · rintro ⟨_, h⟩
              have h1 : g * (a1 - a2) = s2 - s1 := by linear_combination h
              exact eq_div_of_mul_eq hsub_a h1
            · rintro rfl
              refine ⟨hg0, ?_⟩
              have h1 : g0 * (a1 - a2) = s2 - s1 := div_mul_cancel₀ _ hsub_a
              linear_combination h1
          rw [hf]; simp [hs, ha]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    have h1 : ∑ pq ∈ (S ×ˢ A) ×ˢ (S ×ˢ A), (if pq.1 = pq.2 then q - 1 else 0) =
        (q - 1) * S.card * A.card := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      have hcardD : (((S ×ˢ A) ×ˢ (S ×ˢ A)).filter fun pq => pq.1 = pq.2).card = (S ×ˢ A).card := by
        refine Finset.card_bij (fun pq _ => pq.1) (fun pq hpq => (mem_product.mp (mem_filter.mp hpq).1).1)
          (fun p1 hp1 p2 hp2 h => Prod.ext h (by rw [← (mem_filter.mp hp1).2, ← (mem_filter.mp hp2).2, h]))
          (fun p hp => ⟨(p, p), mem_filter.mpr ⟨mem_product.mpr ⟨hp, hp⟩, rfl⟩, rfl⟩)
      rw [hcardD, card_product]; ring
    have h2 : ∑ pq ∈ (S ×ˢ A) ×ˢ (S ×ˢ A), (if pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2 then 1 else 0) =
        S.card * (S.card - 1) * A.card * (A.card - 1) := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      have hprod : ((S ×ˢ A) ×ˢ (S ×ˢ A)).filter (fun pq => pq.1.1 ≠ pq.2.1 ∧ pq.1.2 ≠ pq.2.2) =
          Finset.image (fun x : (F × F) × (F × F) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
            ((S.offDiag) ×ˢ (A.offDiag)) := by
        ext ⟨⟨s1, a1⟩, ⟨s2, a2⟩⟩
        simp only [mem_filter, mem_product, mem_image, mem_offDiag, Prod.exists, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨hs1, ha1⟩, ⟨hs2, ha2⟩⟩, hns, hna⟩
          exact ⟨s1, s2, a1, a2, ⟨⟨hs1, hs2, hns⟩, ⟨ha1, ha2, hna⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · rintro ⟨s1', s2', a1', a2', ⟨⟨hs1, hs2, hns⟩, ⟨ha1, ha2, hna⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          exact ⟨⟨⟨hs1, ha1⟩, ⟨hs2, ha2⟩⟩, hns, hna⟩
      rw [hprod, Finset.card_image_of_injective]
      · rw [card_product, offDiag_card, offDiag_card]
        have hS : S.card * S.card - S.card = S.card * (S.card - 1) := by
          cases h : S.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        have hA : A.card * A.card - A.card = A.card * (A.card - 1) := by
          cases h : A.card with
          | zero => simp
          | succ n => simp [Nat.mul_succ]
        rw [hS, hA]; ring
      · intro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ h
        simp only [Prod.mk.injEq] at h
        rcases h with ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩; rfl
    rw [h1, h2]
  have hex : ∃ g ∈ U, U.card * E g ≤ ∑ g' ∈ U, E g' := by
    by_contra! hall
    have h1 : ∑ g ∈ U, ∑ g' ∈ U, E g' < ∑ g ∈ U, U.card * E g :=
      Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp hUpos) hall
    rw [Finset.sum_const, smul_eq_mul, ← Finset.mul_sum] at h1
    exact lt_irrefl _ (Nat.lt_of_mul_lt_mul_left h1)
  obtain ⟨g, hgU, hg_le⟩ := hex
  rw [hUcard, hsum] at hg_le
  refine ⟨g, (mem_erase.mp hgU).1, ?_⟩
  let T := (S ×ˢ A).image (fun p => p.1 + g * p.2)
  have hcs : (S.card * A.card) ^ 2 ≤ T.card * E g := by
    let r : F → ℕ := fun z => ((S ×ˢ A).filter fun p => p.1 + g * p.2 = z).card
    have hr1 : ∑ z ∈ T, r z = S.card * A.card := by
      rw [← card_product, Finset.card_eq_sum_card_fiberwise (f := fun p : F × F => p.1 + g * p.2)
        (fun p hp => mem_image_of_mem _ hp)]
    have hr2 : ∑ z ∈ T, (r z) ^ 2 = E g := by
      have hsq : ∀ z ∈ T, (r z) ^ 2 =
          (((S ×ˢ A) ×ˢ (S ×ˢ A)).filter fun pq => pq.1.1 + g * pq.1.2 = z ∧ pq.2.1 + g * pq.2.2 = z).card := by
        intro z _
        rw [sq, ← card_product]
        congr 1; ext ⟨p1, p2⟩; simp only [mem_product, mem_filter]; tauto
      rw [Finset.sum_congr rfl hsq]
      symm
      dsimp only [E]
      rw [Finset.card_eq_sum_card_fiberwise (t := T) (f := fun pq : (F × F) × (F × F) => pq.1.1 + g * pq.1.2)]
      · refine Finset.sum_congr rfl fun z _ => ?_
        congr 1; ext ⟨p1, p2⟩; simp only [mem_filter]; constructor
        · rintro ⟨⟨hp, heq⟩, rfl⟩; exact ⟨hp, rfl, heq.symm⟩
        · rintro ⟨hp, h1, h2⟩; exact ⟨⟨hp, h1.trans h2.symm⟩, h1⟩
      · intro pq hpq
        exact mem_image_of_mem _ (mem_product.mp (mem_filter.mp hpq).1).1
    have h : (∑ z ∈ T, (r z : ℤ)) ^ 2 ≤ (T.card : ℤ) * ∑ z ∈ T, (r z : ℤ) ^ 2 := by
      have hnn : (0 : ℤ) ≤ ∑ x ∈ T, ∑ y ∈ T, ((r x : ℤ) - (r y : ℤ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ x ∈ T, ∑ y ∈ T, ((r x : ℤ) - (r y : ℤ)) ^ 2 =
          2 * ((T.card : ℤ) * ∑ z ∈ T, (r z : ℤ) ^ 2 - (∑ z ∈ T, (r z : ℤ)) ^ 2) := by
        simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul, mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul]
        ring
      linarith
    have hN : (∑ z ∈ T, r z) ^ 2 ≤ T.card * ∑ z ∈ T, (r z) ^ 2 := by exact_mod_cast h
    rwa [hr1, hr2] at hN
  calc (q - 1) * (S.card * A.card) ^ 2
      ≤ (q - 1) * (T.card * E g) := Nat.mul_le_mul_left _ hcs
    _ = T.card * ((q - 1) * E g) := by ring
    _ ≤ T.card * ((q - 1) * S.card * A.card + S.card * (S.card - 1) * A.card * (A.card - 1)) :=
          Nat.mul_le_mul_left _ hg_le

private def dilateSum {F : Type*} [CommRing F] [DecidableEq F] (A : Finset F) :
    List F → Finset F
  | [] => {0}
  | g :: gs => ((dilateSum A gs) ×ˢ A).image (fun p => p.1 + g * p.2)

private lemma mem_dilateSum {F : Type*} [CommRing F] [DecidableEq F] (A : Finset F)
    (gs : List F) (x : F) (hx : x ∈ dilateSum A gs) :
    ∃ a : Fin gs.length → F, (∀ i, a i ∈ A) ∧ (∑ i, a i * gs.get i) = x := by
  induction gs generalizing x with
  | nil =>
    simp only [dilateSum, mem_singleton] at hx
    exact ⟨Fin.elim0, fun i => i.elim0, by simp [hx]⟩
  | cons g gs ih =>
    simp only [dilateSum, mem_image, mem_product] at hx
    rcases hx with ⟨⟨s, b⟩, ⟨hs, hb⟩, rfl⟩
    obtain ⟨a, ha, hsum⟩ := ih s hs
    refine ⟨Fin.cons b a, fun i => Fin.cases hb ha i, ?_⟩
    change ∑ i : Fin (gs.length + 1), Fin.cons (α := fun _ => F) b a i * (g :: gs).get i = s + g * b
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero, Fin.val_succ,
      List.getElem_cons_zero, List.getElem_cons_succ]
    have hsum' : ∑ i : Fin gs.length, a i * gs[i.val] = s := by simpa [List.get_eq_getElem] using hsum
    rw [hsum']; ring

private lemma step_cube_bound {q s k t : ℕ} (hq : 2 ≤ q) (hs : 1 ≤ s) (hk : 2 ≤ k)
    (hsk : s * k ≤ q)
    (hineq : (q - 1) * (s * k) ^ 2 ≤ t * ((q - 1) * s * k + s * (s - 1) * k * (k - 1))) :
    k * s ^ 3 ≤ t ^ 3 := by
  rcases eq_or_lt_of_le hk with rfl | hk3
  · have h2s : 2 * (s - 1) ≤ q - 1 := by omega
    have hden : 2 * ((q - 1) * s * 2 + s * (s - 1) * 2 * (2 - 1)) ≤ 3 * (q - 1) * (2 * s) := by
      have : s * (2 * (s - 1)) ≤ s * (q - 1) := Nat.mul_le_mul_left s h2s
      nlinarith
    have hmul : 2 * ((q - 1) * (s * 2) ^ 2) ≤ t * (3 * (q - 1) * (2 * s)) := by
      calc 2 * ((q - 1) * (s * 2) ^ 2)
          ≤ 2 * (t * ((q - 1) * s * 2 + s * (s - 1) * 2 * (2 - 1))) := Nat.mul_le_mul_left 2 hineq
        _ = t * (2 * ((q - 1) * s * 2 + s * (s - 1) * 2 * (2 - 1))) := by ring
        _ ≤ t * (3 * (q - 1) * (2 * s)) := Nat.mul_le_mul_left t hden
    have hlin : 4 * s ≤ 3 * t := by
      have hq1 : 0 < q - 1 := by omega
      have hpos : 0 < (q - 1) * (2 * s) := by nlinarith
      have h1 : (4 * s) * ((q - 1) * (2 * s)) ≤ (3 * t) * ((q - 1) * (2 * s)) := by linarith
      exact Nat.le_of_mul_le_mul_right h1 hpos
    have hcube : (4 * s) ^ 3 ≤ (3 * t) ^ 3 := Nat.pow_le_pow_left hlin 3
    nlinarith
  · have hprod : (s - 1) * (k - 1) ≤ q - 1 := by
      have : (s - 1) * (k - 1) + 1 ≤ s * k := by
        cases s with
        | zero => omega
        | succ s' =>
          cases k with
          | zero => omega
          | succ k' => simp; nlinarith
      omega
    have hden : (q - 1) * s * k + s * (s - 1) * k * (k - 1) ≤ 2 * (q - 1) * (s * k) := by
      have : s * k * ((s - 1) * (k - 1)) ≤ s * k * (q - 1) := Nat.mul_le_mul_left (s * k) hprod
      nlinarith
    have hmul : (q - 1) * (s * k) ^ 2 ≤ t * (2 * (q - 1) * (s * k)) :=
      hineq.trans (Nat.mul_le_mul_left t hden)
    have hlin : s * k ≤ 2 * t := by
      have hq1 : 0 < q - 1 := by omega
      have hpos : 0 < (q - 1) * (s * k) := Nat.mul_pos hq1 (Nat.mul_pos hs (by omega))
      have h1 : (s * k) * ((q - 1) * (s * k)) ≤ (2 * t) * ((q - 1) * (s * k)) := by linarith
      exact Nat.le_of_mul_le_mul_right h1 hpos
    have hcube : (s * k) ^ 3 ≤ (2 * t) ^ 3 := Nat.pow_le_pow_left hlin 3
    have hk2 : 8 ≤ k ^ 2 := by nlinarith
    have h8 : 8 * (k * s ^ 3) ≤ (s * k) ^ 3 := by
      have : 8 * (k * s ^ 3) ≤ k ^ 2 * (k * s ^ 3) := Nat.mul_le_mul_right _ hk2
      linarith
    nlinarith

private lemma build_large {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (A : Finset F) (hA : 2 ≤ A.card) :
    ∃ gs : List F, A.card ^ (gs.length + 2) ≤ (Fintype.card F) ^ 3 ∧
      Fintype.card F < (dilateSum A gs).card * A.card := by
  let q := Fintype.card F
  let k := A.card
  have hkq : k ≤ q := Finset.card_le_univ A
  have hq2 : 2 ≤ q := le_trans hA hkq
  suffices h : ∀ fuel : ℕ, ∀ gs : List F,
      k ^ gs.length ≤ (dilateSum A gs).card ^ 3 →
      (dilateSum A gs).card * k ≤ q →
      1 ≤ (dilateSum A gs).card →
      q - (dilateSum A gs).card ≤ fuel →
      ∃ gs' : List F, k ^ (gs'.length + 2) ≤ q ^ 3 ∧ q < (dilateSum A gs').card * k by
    exact h q [] (by simp [dilateSum]) (by simpa [dilateSum] using hkq) (by simp [dilateSum]) (by omega)
  intro fuel
  induction fuel with
  | zero =>
    intro gs _ hsk _ hle
    have hfull : (dilateSum A gs).card = q := le_antisymm (Finset.card_le_univ _) (by omega)
    nlinarith
  | succ fuel ih =>
    intro gs hpow hsk hpos hle
    obtain ⟨g, _, hineq⟩ := exists_dilate_collision (dilateSum A gs) A
    let gs1 := g :: gs
    have hcube : k * (dilateSum A gs).card ^ 3 ≤ (dilateSum A gs1).card ^ 3 :=
      step_cube_bound hq2 hpos hA hsk hineq
    have hpow1 : k ^ gs1.length ≤ (dilateSum A gs1).card ^ 3 := by
      rw [List.length_cons, pow_succ']
      exact (Nat.mul_le_mul_left k hpow).trans hcube
    have hgt : (dilateSum A gs).card < (dilateSum A gs1).card := by
      by_contra! hge
      have : (dilateSum A gs1).card ^ 3 ≤ (dilateSum A gs).card ^ 3 := Nat.pow_le_pow_left hge 3
      have hpos3 : 0 < (dilateSum A gs).card ^ 3 := pow_pos hpos 3
      nlinarith
    by_cases hbig : q < (dilateSum A gs1).card * k
    · refine ⟨gs1, ?_, hbig⟩
      have h1 : k ^ (gs1.length + 2) = k ^ gs.length * k ^ 3 := by
        rw [List.length_cons, ← pow_add]
      rw [h1]
      calc k ^ gs.length * k ^ 3
          ≤ (dilateSum A gs).card ^ 3 * k ^ 3 := Nat.mul_le_mul_right _ hpow
        _ = ((dilateSum A gs).card * k) ^ 3 := by rw [mul_pow]
        _ ≤ q ^ 3 := Nat.pow_le_pow_left hsk 3
    · push Not at hbig
      exact ih gs1 hpow1 hbig (by omega) (by omega)

theorem main_proof :
    ∃ C : ℝ, 0 < C ∧
      ∀ (F : Type*) [Field F] [Fintype F] (A : Finset F),
        2 ≤ A.card → (∀ x ∈ A, -x ∈ A) →
          ∃ (n : ℕ) (g : Fin n → F),
            (n : ℝ) ≤ C * Real.log (Fintype.card F : ℝ) / Real.log (A.card : ℝ) ∧
              ∀ x : F, ∃ a : Fin n → F,
                (∀ i, a i ∈ A) ∧ (∑ i, a i * g i) = x := by
  refine ⟨6, by norm_num, ?_⟩
  intro F _ _ A hA _
  classical
  let q := Fintype.card F
  let k := A.card
  have hkq : k ≤ q := Finset.card_le_univ A
  have hq2 : 2 ≤ q := le_trans hA hkq
  obtain ⟨gs, hlen, hbig⟩ := build_large A hA
  obtain ⟨g0, _, hineq⟩ := exists_dilate_collision (dilateSum A gs) A
  let gs1 := g0 :: gs
  let S := dilateSum A gs
  let T := dilateSum A gs1
  have hk2 : 2 ≤ k := hA
  change (q - 1) * (S.card * k) ^ 2 ≤
    T.card * ((q - 1) * S.card * k + S.card * (S.card - 1) * k * (k - 1)) at hineq
  have hSpos : 1 ≤ S.card := by
    by_contra! h0
    have : S.card = 0 := by omega
    rw [this, zero_mul] at hbig; omega
  have hSq : S.card ≤ q := Finset.card_le_univ S
  have hT_half : q < 2 * T.card := by
    have h1 : q * ((S.card - 1) * (k - 1)) < (q - 1) * (S.card * k) := by
      have hsq : S.card * k ≤ S.card * q := Nat.mul_le_mul_left S.card hkq
      have hsk1 : (S.card - 1) * (k - 1) + S.card + k = S.card * k + 1 := by
        cases hS : S.card with
        | zero => omega
        | succ s' =>
          cases hk : k with
          | zero => omega
          | succ k' => simp; ring
      have hq1 : 1 ≤ q := by omega
      zify [hq1, hSpos, show 1 ≤ k by omega] at hsq hsk1 hq2 hk2 hSpos ⊢
      nlinarith
    have h2 : q * ((q - 1) * S.card * k + S.card * (S.card - 1) * k * (k - 1)) <
        2 * (q - 1) * (S.card * k) ^ 2 := by
      have hmul : q * (S.card * (S.card - 1) * k * (k - 1)) < (q - 1) * (S.card * k) ^ 2 := by
        have := Nat.mul_lt_mul_of_pos_left h1 (show 0 < S.card * k by nlinarith)
        linarith
      have hmul2 : q * ((q - 1) * S.card * k) < (q - 1) * (S.card * k) ^ 2 := by
        have hq1_pos : 0 < q - 1 := by omega
        have := Nat.mul_lt_mul_of_pos_left hbig (show 0 < (q - 1) * (S.card * k) by nlinarith)
        linarith
      linarith
    have h3 : q * ((q - 1) * (S.card * k) ^ 2) <
        (2 * T.card) * ((q - 1) * (S.card * k) ^ 2) := by
      have hTpos : 0 < T.card := by
        by_contra! h0
        have : T.card = 0 := by omega
        rw [this, zero_mul] at hineq
        have hq1_pos : 0 < q - 1 := by omega
        have : 0 < (q - 1) * (S.card * k) ^ 2 := by nlinarith
        omega
      calc q * ((q - 1) * (S.card * k) ^ 2)
          ≤ q * (T.card * ((q - 1) * S.card * k + S.card * (S.card - 1) * k * (k - 1))) :=
            Nat.mul_le_mul_left q hineq
        _ = T.card * (q * ((q - 1) * S.card * k + S.card * (S.card - 1) * k * (k - 1))) := by ring
        _ < T.card * (2 * (q - 1) * (S.card * k) ^ 2) := Nat.mul_lt_mul_of_pos_left h2 hTpos
        _ = (2 * T.card) * ((q - 1) * (S.card * k) ^ 2) := by ring
    exact Nat.lt_of_mul_lt_mul_right h3
  let m := gs1.length
  refine ⟨m + m, Fin.append gs1.get gs1.get, ?_, ?_⟩
  · have hlogk : 0 < Real.log (k : ℝ) := Real.log_pos (by exact_mod_cast hA)
    have hpowR : ((k : ℝ) ^ (gs.length + 2)) ≤ (q : ℝ) ^ 3 := by exact_mod_cast hlen
    have hlog : ((gs.length + 2 : ℕ) : ℝ) * Real.log (k : ℝ) ≤ 3 * Real.log (q : ℝ) := by
      have := Real.log_le_log (by positivity) hpowR
      simpa [Real.log_pow] using this
    have hm_le : ((m + m : ℕ) : ℝ) ≤ 2 * ((gs.length + 2 : ℕ) : ℝ) := by
      have : m = gs.length + 1 := by simp [m, gs1]
      exact_mod_cast (show m + m ≤ 2 * (gs.length + 2) by omega)
    rw [le_div_iff₀ hlogk]
    nlinarith
  · intro x
    let T' := T.image (fun y => x - y)
    have hT'card : T'.card = T.card := Finset.card_image_of_injective T (fun a b h => by
      linear_combination -h)
    have hinter : (T ∩ T').Nonempty := by
      by_contra hdisj
      rw [Finset.not_nonempty_iff_eq_empty] at hdisj
      have hcard_u : (T ∪ T').card = T.card + T'.card := by
        have := Finset.card_union_add_card_inter T T'
        rw [hdisj, card_empty, add_zero] at this
        exact this
      have hle : (T ∪ T').card ≤ q := Finset.card_le_univ _
      omega
    obtain ⟨s1, hs1⟩ := hinter
    rcases mem_inter.mp hs1 with ⟨hs1T, hs1T'⟩
    rcases mem_image.mp hs1T' with ⟨s2, hs2T, hs2eq⟩
    obtain ⟨a1, ha1, hsum1⟩ := mem_dilateSum A gs1 s1 hs1T
    obtain ⟨a2, ha2, hsum2⟩ := mem_dilateSum A gs1 s2 hs2T
    refine ⟨Fin.append a1 a2, Fin.addCases
      (fun i => by rw [Fin.append_left]; exact ha1 i)
      (fun i => by rw [Fin.append_right]; exact ha2 i), ?_⟩
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    rw [hsum1, hsum2]
    linear_combination -hs2eq

end OMA.P_mo_167999

theorem OMA.solution : type_of% @OMA.S_mo_167999.main := OMA.P_mo_167999.main_proof
