import OMAStatements.S_mo_160720

open OMA.S_mo_160720
open scoped BigOperators

namespace OMA_mo_160720_Proof

private def pathAdj (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j => if |(i.1 : ℤ) - (j.1 : ℤ)| = 1 then 1 else 0

private def internalWalks (n : ℕ) (hn : 2 ≤ n) (t : ℕ) (j : Fin (n - 1)) :
    Finset (Fin (t + 1) → Fin (n - 1)) :=
  Finset.univ.filter fun p =>
    p 0 = ⟨0, by omega⟩ ∧
    p ⟨t, Nat.lt_succ_self t⟩ = j ∧
    ∀ k : Fin t, |((p k.succ).1 : ℤ) - ((p k.castSucc).1 : ℤ)| = 1

private lemma internalWalks_card_eq_pow (n : ℕ) (hn : 2 ≤ n) :
    ∀ (t : ℕ) (j : Fin (n - 1)),
      ((internalWalks n hn t j).card : ℝ) = (pathAdj n ^ t) ⟨0, by omega⟩ j := by
  intro t
  induction t with
  | zero =>
    intro j
    rw [pow_zero, Matrix.one_apply]
    by_cases hj : (⟨0, by omega⟩ : Fin (n - 1)) = j
    · subst hj
      simp only [↓reduceIte]
      have hset : internalWalks n hn 0 ⟨0, by omega⟩ = {fun _ => ⟨0, by omega⟩} := by
        ext p
        simp only [internalWalks, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_singleton]
        constructor
        · rintro ⟨h0, -, -⟩
          ext x
          have hx : x = 0 := Fin.ext (by omega)
          rw [hx, h0]
        · intro hp
          subst hp
          refine ⟨rfl, rfl, fun k => Fin.elim0 k⟩
      rw [hset, Finset.card_singleton, Nat.cast_one]
    · simp only [hj, ↓reduceIte]
      have hset : internalWalks n hn 0 j = ∅ := by
        ext p
        simp only [internalWalks, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.notMem_empty, iff_false]
        rintro ⟨h0, h1, -⟩
        have h00 : (⟨0, Nat.lt_succ_self 0⟩ : Fin 1) = 0 := rfl
        rw [h00, h0] at h1
        exact hj h1
      rw [hset, Finset.card_empty, Nat.cast_zero]
  | succ t ih =>
    intro j
    let adj : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i => |(i.1 : ℤ) - (j.1 : ℤ)| = 1
    let emb : (Fin (t + 1) → Fin (n - 1)) ↪ (Fin (t + 2) → Fin (n - 1)) :=
      ⟨fun q => Fin.snoc q j, fun q₁ q₂ h => by
        funext k
        have hk := congrFun h (Fin.castSucc k)
        simpa [Fin.snoc_castSucc] using hk⟩
    have hEq : internalWalks n hn (t + 1) j =
        adj.biUnion (fun i => (internalWalks n hn t i).map emb) := by
      ext p
      simp only [internalWalks, adj, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ,
        true_and, Finset.mem_map]
      constructor
      · rintro ⟨h0, hlast, hstep⟩
        refine ⟨p ⟨t, by omega⟩, ?_, Fin.init p, ?_, ?_⟩
        · have hs := hstep ⟨t, Nat.lt_succ_self t⟩
          have h1 : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).succ =
              ⟨t + 1, Nat.lt_succ_self (t + 1)⟩ := rfl
          have h2 : (⟨t, Nat.lt_succ_self t⟩ : Fin (t + 1)).castSucc =
              ⟨t, by omega⟩ := rfl
          rw [h1, h2, hlast] at hs
          rw [abs_sub_comm] at hs
          exact hs
        · refine ⟨?_, rfl, ?_⟩
          · simpa [Fin.init] using h0
          · intro k
            simpa [Fin.init] using hstep k.castSucc
        · funext x
          change Fin.snoc (Fin.init p) j x = p x
          refine Fin.lastCases ?_ ?_ x
          · rw [Fin.snoc_last]
            exact hlast.symm
          · intro y
            simp [Fin.snoc_castSucc, Fin.init]
      · rintro ⟨i, hadj, q, ⟨hq0, hqlast, hqstep⟩, rfl⟩
        have hemb : emb q = Fin.snoc q j := rfl
        rw [hemb]
        refine ⟨?_, ?_, ?_⟩
        · have h0' : (0 : Fin (t + 2)) = Fin.castSucc (0 : Fin (t + 1)) := rfl
          rw [h0', Fin.snoc_castSucc]
          exact hq0
        · have hlast' : (⟨t + 1, Nat.lt_succ_self (t + 1)⟩ : Fin (t + 2)) = Fin.last (t + 1) := rfl
          rw [hlast', Fin.snoc_last]
        · intro k
          refine Fin.lastCases ?_ ?_ k
          · have h1 : (Fin.last t : Fin (t + 1)).succ = Fin.last (t + 1) := rfl
            have h2 : (Fin.last t : Fin (t + 1)).castSucc =
                Fin.castSucc (Fin.last t) := rfl
            rw [h1, h2, Fin.snoc_last, Fin.snoc_castSucc]
            have hql : q (Fin.last t) = i := hqlast
            rw [hql, abs_sub_comm]
            exact hadj
          · intro k'
            have h1 : k'.castSucc.succ = Fin.castSucc k'.succ := rfl
            have h2 : k'.castSucc.castSucc = Fin.castSucc k'.castSucc := rfl
            rw [h1, h2, Fin.snoc_castSucc, Fin.snoc_castSucc]
            exact hqstep k'
    have hdisj : Set.PairwiseDisjoint (adj : Set (Fin (n - 1)))
        (fun i => (internalWalks n hn t i).map emb) := by
      intro i₁ _ i₂ _ hne
      simp only [Function.onFun, Finset.disjoint_left]
      intro p hp₁ hp₂
      rcases Finset.mem_map.mp hp₁ with ⟨q₁, hq₁, rfl⟩
      rcases Finset.mem_map.mp hp₂ with ⟨q₂, hq₂, hEqp⟩
      have hq : q₁ = q₂ := emb.injective hEqp.symm
      subst hq
      have h1 : q₁ ⟨t, Nat.lt_succ_self t⟩ = i₁ := (Finset.mem_filter.mp hq₁).2.2.1
      have h2 : q₁ ⟨t, Nat.lt_succ_self t⟩ = i₂ := (Finset.mem_filter.mp hq₂).2.2.1
      exact hne (h1.symm.trans h2)
    rw [hEq, Finset.card_biUnion hdisj]
    simp only [Finset.card_map, Nat.cast_sum]
    rw [pow_succ, Matrix.mul_apply]
    simp only [adj, Finset.sum_filter, pathAdj, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ih i]
    split_ifs <;> rfl

private lemma hitBeforeReturnCount_eq_internalWalks_card (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnCount m n = (internalWalks n hn (m - 2) ⟨n - 2, by omega⟩).card := by
  let extWalk : (Fin (m - 2 + 1) → Fin (n - 1)) → (Fin (m + 1) → ℤ) :=
    fun p k =>
      if h0 : k.1 = 0 then 0
      else if hlast : k.1 = m then (n : ℤ)
      else ((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1
  have himg : hitBeforeReturnWalks m n =
      extWalk '' (internalWalks n hn (m - 2) ⟨n - 2, by omega⟩ : Set _) := by
    ext s
    simp only [Set.mem_image, Finset.mem_coe, internalWalks, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · intro hs
      rcases hs with ⟨hs0, hsm, hsstep, hsin⟩
      have hpos : ∀ r : Fin (m - 2 + 1),
          0 < s ⟨r.1 + 1, by omega⟩ ∧ s ⟨r.1 + 1, by omega⟩ < (n : ℤ) := fun r =>
        hsin ⟨r.1 + 1, by omega⟩ (by dsimp; omega) (by dsimp; omega)
      let p : Fin (m - 2 + 1) → Fin (n - 1) := fun r =>
        ⟨(s ⟨r.1 + 1, by omega⟩ - 1).toNat, by
          have hr := hpos r
          omega⟩
      have hp_val : ∀ r : Fin (m - 2 + 1), ((p r).1 : ℤ) + 1 = s ⟨r.1 + 1, by omega⟩ := by
        intro r
        have hr := hpos r
        change ((s ⟨r.1 + 1, by omega⟩ - 1).toNat : ℤ) + 1 = s ⟨r.1 + 1, by omega⟩
        omega
      refine ⟨p, ⟨?_, ?_, ?_⟩, ?_⟩
      · apply Fin.ext
        have hstep0 := hsstep ⟨0, by omega⟩
        have hcast0 : (⟨0, by omega⟩ : Fin m).castSucc = 0 := rfl
        have hsucc0 : (⟨0, by omega⟩ : Fin m).succ = ⟨1, by omega⟩ := rfl
        rw [hcast0, hsucc0, hs0, sub_zero] at hstep0
        have hr0 : 0 < s ⟨1, by omega⟩ ∧ s ⟨1, by omega⟩ < (n : ℤ) := hpos 0
        have hp0 : ((p 0).1 : ℤ) + 1 = s ⟨1, by omega⟩ := hp_val 0
        have h1 : s ⟨1, by omega⟩ = 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hstep0 with h | h <;> omega
        change (p 0).1 = 0
        omega
      · apply Fin.ext
        have hstepl := hsstep ⟨m - 1, by omega⟩
        have hcastl : (⟨m - 1, by omega⟩ : Fin m).castSucc = ⟨m - 1, by omega⟩ := rfl
        have hsuccl : (⟨m - 1, by omega⟩ : Fin m).succ = ⟨m, Nat.lt_succ_self m⟩ := by
          apply Fin.ext; dsimp; omega
        rw [hcastl, hsuccl, hsm] at hstepl
        have hrl := hpos ⟨m - 2, Nat.lt_succ_self (m - 2)⟩
        have hpl := hp_val ⟨m - 2, Nat.lt_succ_self (m - 2)⟩
        have heqIdx : (⟨m - 2 + 1, by omega⟩ : Fin (m + 1)) = ⟨m - 1, by omega⟩ := by
          apply Fin.ext; dsimp; omega
        rw [heqIdx] at hrl hpl
        have hl : s ⟨m - 1, by omega⟩ = (n : ℤ) - 1 := by
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hstepl with h | h <;> omega
        change (p ⟨m - 2, Nat.lt_succ_self (m - 2)⟩).1 = n - 2
        omega
      · intro k
        have hsk := hsstep ⟨k.1 + 1, by omega⟩
        have h1 := hp_val k.succ
        have h2 := hp_val k.castSucc
        have heq1 : (⟨k.succ.1 + 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + 1, by omega⟩ : Fin m).succ := rfl
        have heq2 : (⟨k.castSucc.1 + 1, by omega⟩ : Fin (m + 1)) =
            (⟨k.1 + 1, by omega⟩ : Fin m).castSucc := rfl
        rw [heq1] at h1
        rw [heq2] at h2
        have hdiff : ((p k.succ).1 : ℤ) - ((p k.castSucc).1 : ℤ) =
            s (⟨k.1 + 1, by omega⟩ : Fin m).succ - s (⟨k.1 + 1, by omega⟩ : Fin m).castSucc := by
          omega
        rw [hdiff]
        exact hsk
      · funext k
        simp only [extWalk]
        split_ifs with h0 hlast
        · have hk0 : k = 0 := Fin.ext h0
          rw [hk0, hs0]
        · have hkm : k = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hlast
          rw [hkm, hsm]
        · have h1 := hp_val ⟨k.1 - 1, by omega⟩
          have heqk : (⟨k.1 - 1 + 1, by omega⟩ : Fin (m + 1)) = k := by
            apply Fin.ext; dsimp; omega
          rw [heqk] at h1
          exact h1
    · rintro ⟨p, ⟨hp0, hplast, hpstep⟩, rfl⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [extWalk]
      · simp [extWalk, show m ≠ 0 by omega]
      · intro k
        by_cases hk0 : k.1 = 0
        · have h1 : extWalk p k.castSucc = 0 := by
            simp only [extWalk, Fin.val_castSucc, hk0, ↓reduceDIte]
          have h2 : extWalk p k.succ = 1 := by
            simp only [extWalk, Fin.val_succ, hk0, Nat.zero_add,
              show (1 : ℕ) ≠ 0 by omega, show (1 : ℕ) ≠ m by omega, ↓reduceDIte]
            have h0' : (⟨0, by omega⟩ : Fin (m - 2 + 1)) = 0 := rfl
            rw [h0', hp0]
            norm_num
          rw [h1, h2]
          norm_num
        · by_cases hkl : k.1 + 1 = m
          · have h1 : extWalk p k.succ = (n : ℤ) := by
              simp [extWalk, hkl]
            have h2 : extWalk p k.castSucc = (n : ℤ) - 1 := by
              simp only [extWalk, Fin.val_castSucc, hk0,
                show k.1 ≠ m by omega, ↓reduceDIte]
              have hl' : (⟨k.1 - 1, by omega⟩ : Fin (m - 2 + 1)) =
                  ⟨m - 2, Nat.lt_succ_self (m - 2)⟩ := by
                apply Fin.ext; dsimp; omega
              rw [hl', hplast]
              change ((n - 2 : ℕ) : ℤ) + 1 = (n : ℤ) - 1
              omega
            rw [h1, h2]
            have : (n : ℤ) - ((n : ℤ) - 1) = 1 := by ring
            rw [this]
            norm_num
          · have h1 : extWalk p k.castSucc = ((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1 := by
              simp only [extWalk, Fin.val_castSucc, hk0, show k.1 ≠ m by omega, ↓reduceDIte]
            have h2 : extWalk p k.succ = ((p ⟨k.1, by omega⟩).1 : ℤ) + 1 := by
              simp only [extWalk, Fin.val_succ, show k.1 + 1 ≠ 0 by omega, hkl, ↓reduceDIte]
              rfl
            rw [h1, h2]
            have hsub : (((p ⟨k.1, by omega⟩).1 : ℤ) + 1) -
                (((p ⟨k.1 - 1, by omega⟩).1 : ℤ) + 1) =
                ((p (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).succ).1 : ℤ) -
                ((p (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).castSucc).1 : ℤ) := by
              have ha : (⟨k.1, by omega⟩ : Fin (m - 2 + 1)) =
                  (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).succ := by
                apply Fin.ext; dsimp; omega
              have hb : (⟨k.1 - 1, by omega⟩ : Fin (m - 2 + 1)) =
                  (⟨k.1 - 1, by omega⟩ : Fin (m - 2)).castSucc := rfl
              rw [ha, hb]
              ring
            rw [hsub]
            exact hpstep ⟨k.1 - 1, by omega⟩
      · intro k hk0 hkm
        simp only [extWalk, show k.1 ≠ 0 by omega, show k.1 ≠ m by omega, ↓reduceDIte]
        have hlt := (p ⟨k.1 - 1, by omega⟩).2
        omega
  have hinj : Function.Injective extWalk := by
    intro p₁ p₂ h
    funext r
    have hr := congrFun h ⟨r.1 + 1, by omega⟩
    simp only [extWalk, show r.1 + 1 ≠ 0 by omega, show r.1 + 1 ≠ m by omega, ↓reduceDIte] at hr
    have hidx : (⟨r.1 + 1 - 1, by omega⟩ : Fin (m - 2 + 1)) = r := rfl
    rw [hidx] at hr
    apply Fin.ext
    omega
  rw [hitBeforeReturnCount, himg, Set.ncard_image_of_injective _ hinj, Set.ncard_coe_finset]

private noncomputable def eigMat (n : ℕ) : Matrix (Fin (n - 1)) (Fin (n - 1)) ℝ :=
  Matrix.of fun i j =>
    Real.sqrt (2 / (n : ℝ)) *
      Real.sin (((i.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))

private noncomputable def eigVal (n : ℕ) (k : Fin (n - 1)) : ℝ :=
  2 * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))

private lemma cos_sum_eq (n : ℕ) (hn : 2 ≤ n) (d : ℤ) (hd0 : 0 < |d|)
    (hdlt : |d| < 2 * (n : ℤ)) :
    ∑ j : Fin (n - 1), Real.cos ((d : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      if Even d then -1 else 0 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let θ : ℝ := (d : ℝ) * Real.pi / (2 * (n : ℝ))
  have hsin_ne : Real.sin θ ≠ 0 := by
    rcases lt_or_gt_of_ne (abs_pos.mp hd0) with hneg | hpos
    · have h1 : 0 < -θ := by
        have hd' : (d : ℝ) < 0 := by exact_mod_cast hneg
        dsimp [θ]
        rw [show -((d : ℝ) * Real.pi / (2 * (n : ℝ))) = (-(d : ℝ)) * Real.pi / (2 * (n : ℝ)) by ring]
        have : 0 < -(d : ℝ) := by linarith
        positivity
      have h2 : -θ < Real.pi := by
        have hd' : -(d : ℝ) < 2 * (n : ℝ) := by
          have : -d < 2 * (n : ℤ) := by
            rw [abs_of_neg hneg] at hdlt
            exact hdlt
          exact_mod_cast this
        dsimp [θ]
        rw [show -((d : ℝ) * Real.pi / (2 * (n : ℝ))) = (-(d : ℝ)) / (2 * (n : ℝ)) * Real.pi by ring]
        nlinarith [div_lt_one (by positivity : (0 : ℝ) < 2 * (n : ℝ)) |>.mpr hd', Real.pi_pos]
      have hsp := Real.sin_pos_of_pos_of_lt_pi h1 h2
      rw [Real.sin_neg] at hsp
      linarith
    · have h1 : 0 < θ := by
        have hd' : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hpos
        dsimp [θ]
        positivity
      have h2 : θ < Real.pi := by
        have hd' : (d : ℝ) < 2 * (n : ℝ) := by
          have : d < 2 * (n : ℤ) := by
            rw [abs_of_pos hpos] at hdlt
            exact hdlt
          exact_mod_cast this
        dsimp [θ]
        rw [show (d : ℝ) * Real.pi / (2 * (n : ℝ)) = (d : ℝ) / (2 * (n : ℝ)) * Real.pi by ring]
        nlinarith [div_lt_one (by positivity : (0 : ℝ) < 2 * (n : ℝ)) |>.mpr hd', Real.pi_pos]
      exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi h1 h2)
  have htel : 2 * Real.sin θ *
      ∑ j : Fin (n - 1), Real.cos ((d : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      Real.sin ((d : ℝ) * Real.pi - θ) - Real.sin θ := by
    rw [Finset.mul_sum, Fin.sum_univ_eq_sum_range
      (fun j : ℕ => 2 * Real.sin θ * Real.cos ((d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)))]
    have hterm : ∀ j : ℕ,
        2 * Real.sin θ * Real.cos ((d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
          Real.sin ((2 * ((j + 1 : ℕ) : ℝ) + 1) * θ) -
          Real.sin ((2 * (j : ℝ) + 1) * θ) := by
      intro j
      have harg : (d : ℝ) * ((j + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
          (2 * (j : ℝ) + 2) * θ := by
        dsimp [θ]
        push_cast
        field_simp
      rw [harg]
      have h1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ + θ := by
        push_cast; ring
      have h2 : (2 * (j : ℝ) + 1) * θ = (2 * (j : ℝ) + 2) * θ - θ := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]
      ring
    simp_rw [hterm]
    rw [Finset.sum_range_sub (fun j : ℕ => Real.sin ((2 * (j : ℝ) + 1) * θ))]
    have hhi : (2 * ((n - 1 : ℕ) : ℝ) + 1) * θ = (d : ℝ) * Real.pi - θ := by
      have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      rw [hn1]
      dsimp [θ]
      field_simp
      ring
    have hlo : (2 * ((0 : ℕ) : ℝ) + 1) * θ = θ := by simp
    rw [hhi, hlo]
  have hcos_d : Real.cos ((d : ℝ) * Real.pi) = if Even d then 1 else -1 := by
    split_ifs with hev
    · rcases hev with ⟨q, rfl⟩
      have harg : (((q + q : ℤ) : ℝ) * Real.pi) = 0 + (q : ℤ) * (2 * Real.pi) := by
        push_cast; ring
      rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_zero]
    · rcases Int.even_or_odd d with h | ⟨q, rfl⟩
      · exact (hev h).elim
      · have harg : (((2 * q + 1 : ℤ) : ℝ) * Real.pi) = Real.pi + (q : ℤ) * (2 * Real.pi) := by
          push_cast; ring
        rw [harg, Real.cos_add_int_mul_two_pi, Real.cos_pi]
  rw [Real.sin_sub, Real.sin_int_mul_pi, zero_mul, zero_sub, hcos_d] at htel
  have h2sin : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin_ne
  apply mul_left_cancel₀ h2sin
  rw [htel]
  split_ifs <;> ring

private lemma eigMat_mul_self (n : ℕ) (hn : 2 ≤ n) :
    eigMat n * eigMat n = 1 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
  ext k l
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsqrt : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hrew : ∀ j : Fin (n - 1),
      eigMat n k j * eigMat n j l =
        (1 / (n : ℝ)) *
          (Real.cos ((((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) -
           Real.cos ((((k.1 : ℤ) + (l.1 : ℤ) + 2 : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
    intro j
    simp only [eigMat, Matrix.of_apply]
    have hmul :
        (Real.sqrt (2 / (n : ℝ)) * Real.sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) *
        (Real.sqrt (2 / (n : ℝ)) * Real.sin (((j.1 + 1 : ℕ) * (l.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
        (2 / (n : ℝ)) *
          (Real.sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
           Real.sin (((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
      calc _ = (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) *
                (Real.sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
                 Real.sin (((j.1 + 1 : ℕ) * (l.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by ring
        _ = (2 / (n : ℝ)) *
              (Real.sin (((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
               Real.sin (((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) := by
            rw [hsqrt, mul_comm ((j.1 + 1 : ℕ) : ℝ) ((l.1 + 1 : ℕ) : ℝ)]
    rw [hmul]
    set A : ℝ := ((k.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    set B : ℝ := ((l.1 + 1 : ℕ) * (j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
    have hsub : (((k.1 : ℤ) - (l.1 : ℤ) : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        A - B := by
      dsimp [A, B]; push_cast; ring
    have hadd : (((k.1 : ℤ) + (l.1 : ℤ) + 2 : ℤ) : ℝ) * ((j.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        A + B := by
      dsimp [A, B]; push_cast; ring
    rw [hsub, hadd, Real.cos_sub, Real.cos_add]
    ring
  simp_rw [hrew]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib]
  have hd2_pos : 0 < |(k.1 : ℤ) + (l.1 : ℤ) + 2| := by
    rw [abs_of_pos (by omega)]; omega
  have hd2_lt : |(k.1 : ℤ) + (l.1 : ℤ) + 2| < 2 * (n : ℤ) := by
    have hk := k.2
    have hl := l.2
    rw [abs_of_pos (by omega)]
    omega
  rw [cos_sum_eq n hn ((k.1 : ℤ) + (l.1 : ℤ) + 2) hd2_pos hd2_lt]
  by_cases hkl : k = l
  · subst hkl
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, zero_div, Real.cos_zero,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    have hev : Even ((k.1 : ℤ) + (k.1 : ℤ) + 2) := ⟨(k.1 : ℤ) + 1, by ring⟩
    simp only [hev, ↓reduceIte]
    have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1]
    field_simp
    ring
  · simp only [hkl, ↓reduceIte]
    have hkne : k.1 ≠ l.1 := fun h => hkl (Fin.ext h)
    have hd1_pos : 0 < |(k.1 : ℤ) - (l.1 : ℤ)| := abs_pos.mpr (by omega)
    have hd1_lt : |(k.1 : ℤ) - (l.1 : ℤ)| < 2 * (n : ℤ) := by
      have hk := k.2
      have hl := l.2
      rw [abs_lt]
      constructor <;> omega
    rw [cos_sum_eq n hn ((k.1 : ℤ) - (l.1 : ℤ)) hd1_pos hd1_lt]
    have hpar : Even ((k.1 : ℤ) - (l.1 : ℤ)) ↔ Even ((k.1 : ℤ) + (l.1 : ℤ) + 2) := by
      constructor
      · rintro ⟨q, hq⟩
        exact ⟨q + (l.1 : ℤ) + 1, by omega⟩
      · rintro ⟨q, hq⟩
        exact ⟨q - (l.1 : ℤ) - 1, by omega⟩
    simp only [hpar, sub_self, mul_zero]

private lemma pathAdj_mul_eigMat (n : ℕ) (hn : 2 ≤ n) :
    pathAdj n * eigMat n = eigMat n * Matrix.diagonal (eigVal n) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  ext i k
  rw [Matrix.mul_apply, Matrix.mul_diagonal]
  simp only [pathAdj, eigMat, eigVal, Matrix.of_apply]
  set α : ℝ := ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)
  have hterm : ∀ j : Fin (n - 1),
      (if |(i.1 : ℤ) - (j.1 : ℤ)| = 1 then (1 : ℝ) else 0) *
        (Real.sqrt (2 / (n : ℝ)) * Real.sin (((j.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
      Real.sqrt (2 / (n : ℝ)) *
        ((if j.1 + 1 = i.1 then Real.sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) +
         (if i.1 + 1 = j.1 then Real.sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0)) := by
    intro j
    have harg : ((j.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((j.1 + 1 : ℕ) : ℝ) * α := by
      dsimp [α]; ring
    rw [harg]
    by_cases h1 : j.1 + 1 = i.1
    · have ha : |(i.1 : ℤ) - (j.1 : ℤ)| = 1 := by
        rw [show (i.1 : ℤ) - (j.1 : ℤ) = 1 by omega]; norm_num
      have h2 : ¬ (i.1 + 1 = j.1) := by omega
      simp [ha, h1, h2]
    · by_cases h2 : i.1 + 1 = j.1
      · have ha : |(i.1 : ℤ) - (j.1 : ℤ)| = 1 := by
          rw [show (i.1 : ℤ) - (j.1 : ℤ) = -1 by omega]; norm_num
        simp [ha, h1, h2]
      · have ha : ¬ (|(i.1 : ℤ) - (j.1 : ℤ)| = 1) := by
          intro h
          rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp h with h' | h' <;> omega
        simp [ha, h1, h2]
  simp_rw [hterm]
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  have hleft :
      ∑ j : Fin (n - 1), (if j.1 + 1 = i.1 then Real.sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) =
        Real.sin ((i.1 : ℝ) * α) := by
    by_cases hi0 : 0 < i.1
    · rw [Finset.sum_eq_single ⟨i.1 - 1, by omega⟩]
      · simp only [show i.1 - 1 + 1 = i.1 by omega, ↓reduceIte]
      · intro j _ hjne
        have : j.1 + 1 ≠ i.1 := by
          intro heq
          apply hjne
          apply Fin.ext
          dsimp
          omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hi : i.1 = 0 := by omega
      rw [hi, Nat.cast_zero, zero_mul, Real.sin_zero]
      refine Finset.sum_eq_zero fun j _ => ?_
      simp
  have hright :
      ∑ j : Fin (n - 1), (if i.1 + 1 = j.1 then Real.sin (((j.1 + 1 : ℕ) : ℝ) * α) else 0) =
        Real.sin (((i.1 + 2 : ℕ) : ℝ) * α) := by
    by_cases hil : i.1 + 1 < n - 1
    · rw [Finset.sum_eq_single ⟨i.1 + 1, hil⟩]
      · simp only [↓reduceIte]
      · intro j _ hjne
        have : i.1 + 1 ≠ j.1 := by
          intro heq
          apply hjne
          apply Fin.ext
          dsimp
          omega
        simp [this]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · have hil' : i.1 + 2 = n := by
        have := i.2
        omega
      rw [hil']
      have hzero : Real.sin ((n : ℝ) * α) = 0 := by
        have : (n : ℝ) * α = ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by
          dsimp [α]; field_simp
        rw [this, Real.sin_nat_mul_pi]
      rw [hzero]
      refine Finset.sum_eq_zero fun j _ => ?_
      have := j.2
      have : i.1 + 1 ≠ j.1 := by omega
      simp [this]
  rw [hleft, hright]
  have harg_ik : ((i.1 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
      ((i.1 + 1 : ℕ) : ℝ) * α := by
    dsimp [α]; ring
  rw [harg_ik]
  have htrig : Real.sin ((i.1 : ℝ) * α) + Real.sin (((i.1 + 2 : ℕ) : ℝ) * α) =
      Real.sin (((i.1 + 1 : ℕ) : ℝ) * α) * (2 * Real.cos α) := by
    have h1 : (i.1 : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α - α := by push_cast; ring
    have h2 : ((i.1 + 2 : ℕ) : ℝ) * α = ((i.1 + 1 : ℕ) : ℝ) * α + α := by push_cast; ring
    rw [h1, h2, Real.sin_sub, Real.sin_add]
    ring
  rw [htrig]
  ring

private lemma pathAdj_pow_eq (n : ℕ) (hn : 2 ≤ n) (t : ℕ) :
    pathAdj n ^ t =
      eigMat n * Matrix.diagonal (fun k => eigVal n k ^ t) * eigMat n := by
  have hV2 := eigMat_mul_self n hn
  have hA : pathAdj n = eigMat n * Matrix.diagonal (eigVal n) * eigMat n := by
    calc pathAdj n = pathAdj n * 1 := (Matrix.mul_one _).symm
      _ = pathAdj n * (eigMat n * eigMat n) := by rw [hV2]
      _ = (pathAdj n * eigMat n) * eigMat n := (Matrix.mul_assoc _ _ _).symm
      _ = (eigMat n * Matrix.diagonal (eigVal n)) * eigMat n := by
          rw [pathAdj_mul_eigMat n hn]
  induction t with
  | zero =>
    simp [hV2]
  | succ t ih =>
    rw [pow_succ, ih, hA]
    calc (eigMat n * Matrix.diagonal (fun k => eigVal n k ^ t) * eigMat n) *
          (eigMat n * Matrix.diagonal (eigVal n) * eigMat n)
        = eigMat n * Matrix.diagonal (fun k => eigVal n k ^ t) * (eigMat n * eigMat n) *
          Matrix.diagonal (eigVal n) * eigMat n := by
          simp only [Matrix.mul_assoc]
      _ = eigMat n * (Matrix.diagonal (fun k => eigVal n k ^ t) * Matrix.diagonal (eigVal n)) *
          eigMat n := by
          rw [hV2, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
      _ = eigMat n * Matrix.diagonal (fun k => eigVal n k ^ (t + 1)) * eigMat n := by
          rw [Matrix.diagonal_mul_diagonal]
          have hdiag : (fun k => eigVal n k ^ t * eigVal n k) = (fun k => eigVal n k ^ (t + 1)) := by
            funext k
            rw [pow_succ]
          rw [hdiag]

private lemma sin_nat_mul_pi_sub (k : ℕ) (θ : ℝ) :
    Real.sin (((k + 1 : ℕ) : ℝ) * Real.pi - θ) = (-1 : ℝ) ^ k * Real.sin θ := by
  rw [Real.sin_sub, Real.sin_nat_mul_pi, zero_mul, zero_sub, Real.cos_nat_mul_pi]
  rw [pow_succ]
  ring

private lemma hitBeforeReturnProb_eq (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnProb m n =
      (1 / (2 * (n : ℝ))) *
        ∑ k : Fin (n - 1),
          (-1 : ℝ) ^ k.1 *
            (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
            (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2) := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  rw [hitBeforeReturnProb, hitBeforeReturnCount_eq_internalWalks_card n m hn hm,
    internalWalks_card_eq_pow n hn (m - 2) ⟨n - 2, by omega⟩, pathAdj_pow_eq n hn (m - 2)]
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, eigMat, eigVal, Matrix.of_apply]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hsqrt : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have h0 : ((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
      ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    push_cast; ring
  have hlast : (((k.1 + 1 : ℕ) * (n - 2 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
      ((k.1 + 1 : ℕ) : ℝ) * Real.pi - ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have hn1 : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      have hsub : n - 2 + 1 = n - 1 := by omega
      rw [hsub, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [hn1]
    field_simp
  rw [h0, hlast, sin_nat_mul_pi_sub, mul_pow]
  have hpow : (2 : ℝ) ^ m = 4 * (2 : ℝ) ^ (m - 2) := by
    have hm' : m = (m - 2) + 2 := by omega
    conv_lhs => rw [hm']
    rw [pow_add]
    ring
  have h2ne : (2 : ℝ) ^ (m - 2) ≠ 0 := by positivity
  rw [hpow]
  calc (Real.sqrt (2 / (n : ℝ)) * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) *
        ((2 : ℝ) ^ (m - 2) * Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) *
        (Real.sqrt (2 / (n : ℝ)) * ((-1 : ℝ) ^ k.1 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))))) /
        (4 * (2 : ℝ) ^ (m - 2))
      = ((Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) * (2 : ℝ) ^ (m - 2) / (4 * (2 : ℝ) ^ (m - 2))) *
          ((-1 : ℝ) ^ k.1 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2 *
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) := by ring
    _ = 1 / (2 * (n : ℝ)) *
          ((-1 : ℝ) ^ k.1 * Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ 2 *
            Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) ^ (m - 2)) := by
        rw [hsqrt]
        field_simp
        ring

private lemma sum_sin_sq (n : ℕ) (hn : 2 ≤ n) :
    ∑ k : Fin (n - 1), (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 =
      (n : ℝ) / 2 := by
  have hn_ne : (n : ℝ) ≠ 0 := by positivity
  have h := congrFun (congrFun (eigMat_mul_self n hn) ⟨0, by omega⟩) ⟨0, by omega⟩
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  simp only [eigMat, Matrix.of_apply] at h
  have hsqrt : Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ)) = 2 / (n : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  have hrew : ∀ k : Fin (n - 1),
      (Real.sqrt (2 / (n : ℝ)) * Real.sin (((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) *
      (Real.sqrt (2 / (n : ℝ)) * Real.sin (((k.1 + 1 : ℕ) * (0 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) =
      (2 / (n : ℝ)) * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by
    intro k
    have h1 : ((0 + 1 : ℕ) * (k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    have h2 : ((k.1 + 1 : ℕ) * (0 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) =
        ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by push_cast; ring
    rw [h1, h2]
    calc _ = (Real.sqrt (2 / (n : ℝ)) * Real.sqrt (2 / (n : ℝ))) *
              (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by ring
      _ = (2 / (n : ℝ)) * (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 := by
          rw [hsqrt]
  simp_rw [hrew] at h
  rw [← Finset.mul_sum] at h
  have hmul := congrArg (fun x : ℝ => ((n : ℝ) / 2) * x) h
  rw [← mul_assoc] at hmul
  have hcancel : ((n : ℝ) / 2) * (2 / (n : ℝ)) = 1 := by field_simp
  rw [hcancel, one_mul, mul_one] at hmul
  exact hmul

private lemma abs_cos_le_cos_pi_div (n : ℕ) (hn : 2 ≤ n) (k : Fin (n - 1)) :
    |Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ≤ Real.cos (Real.pi / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi := Real.pi_pos
  have hk1 : (1 : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k.1
  have hkn : ((k.1 + 1 : ℕ) : ℝ) ≤ (n : ℝ) - 1 := by
    have hk := k.2
    have : k.1 + 1 ≤ n - 1 := by omega
    have h' : ((k.1 + 1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
    rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
  have hlo : Real.pi / (n : ℝ) ≤ ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
    have : Real.pi ≤ ((k.1 + 1 : ℕ) : ℝ) * Real.pi := by nlinarith
    exact div_le_div_of_nonneg_right this hn_pos.le
  have hhi : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ≤ Real.pi - Real.pi / (n : ℝ) := by
    rw [show Real.pi - Real.pi / (n : ℝ) = ((n : ℝ) - 1) * Real.pi / (n : ℝ) by field_simp]
    exact div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hmem1 : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    refine ⟨by positivity, ?_⟩
    exact div_le_self hpi.le (by exact_mod_cast (by omega : 1 ≤ n))
  have hmem3 : Real.pi - Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := by
    constructor
    · linarith [hmem1.2]
    · linarith [hmem1.1]
  have hmem2 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨le_trans hmem1.1 hlo, le_trans hhi hmem3.2⟩
  rw [abs_le]
  constructor
  · rw [← Real.cos_pi_sub]
    exact Real.strictAntiOn_cos.antitoneOn hmem2 hmem3 hhi
  · exact Real.strictAntiOn_cos.antitoneOn hmem1 hmem2 hlo

private lemma hitBeforeReturnProb_le (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    hitBeforeReturnProb m n ≤ (1 / 4 : ℝ) * (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  rw [hitBeforeReturnProb_eq n m hn hm]
  have hsum :
      ∑ k : Fin (n - 1),
        (-1 : ℝ) ^ k.1 *
          (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2) ≤
      ∑ k : Fin (n - 1),
        (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
    refine Finset.sum_le_sum fun k _ => ?_
    calc (-1 : ℝ) ^ k.1 *
          (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)
        ≤ |(-1 : ℝ) ^ k.1 *
          (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)| := le_abs_self _
      _ = (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          |Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))| ^ (m - 2) := by
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (sq_nonneg _), abs_pow]
      _ ≤ (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (abs_nonneg _) (abs_cos_le_cos_pi_div n hn k) _) (sq_nonneg _)
  rw [← Finset.sum_mul, sum_sin_sq n hn] at hsum
  calc (1 / (2 * (n : ℝ))) *
        ∑ k : Fin (n - 1),
          (-1 : ℝ) ^ k.1 *
            (Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ 2 *
            (Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ))) ^ (m - 2)
      ≤ (1 / (2 * (n : ℝ))) * ((n : ℝ) / 2 * (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2)) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = (1 / 4 : ℝ) * (Real.cos (Real.pi / (n : ℝ))) ^ (m - 2) := by
        field_simp
        ring

private lemma hitBeforeReturnProb_tendsto (n : ℕ) (hn : 3 ≤ n) :
    Filter.Tendsto
      (fun j : ℕ =>
        hitBeforeReturnProb (n + 2 * j) n /
          ((1 / (n : ℝ)) * (Real.sin (Real.pi / (n : ℝ))) ^ 2 *
            (Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2)))
      Filter.atTop (nhds 1) := by
  have hn2 : 2 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hpi := Real.pi_pos
  have hsin_pos : 0 < Real.sin (Real.pi / (n : ℝ)) := by
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    exact div_lt_self hpi (by exact_mod_cast (by omega : 1 < n))
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · linarith [show (0 : ℝ) < Real.pi / (n : ℝ) by positivity]
    · have : (2 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 2 < n)
      exact div_lt_div_of_pos_left hpi two_pos this
  let L : Fin (n - 1) → ℝ := fun k => if k.1 = 0 ∨ k.1 = n - 2 then (1 / 2 : ℝ) else 0
  have hsumL : ∑ k : Fin (n - 1), L k = 1 := by
    have hne : (⟨0, by omega⟩ : Fin (n - 1)) ≠ ⟨n - 2, by omega⟩ := by
      intro h
      have := congrArg Fin.val h
      dsimp at this
      omega
    have hEq : ∑ k : Fin (n - 1), L k =
        ∑ k ∈ ({⟨0, by omega⟩, ⟨n - 2, by omega⟩} : Finset (Fin (n - 1))), L k := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      dsimp [L]
      have h1 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
      have h2 : k.1 ≠ n - 2 := fun h => hk.2 (Fin.ext h)
      simp [h1, h2]
    rw [hEq, Finset.sum_pair hne]
    dsimp [L]
    norm_num
  have hfun : (fun j : ℕ =>
      hitBeforeReturnProb (n + 2 * j) n /
        ((1 / (n : ℝ)) * (Real.sin (Real.pi / (n : ℝ))) ^ 2 *
          (Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) =
      fun j : ℕ =>
        ∑ k : Fin (n - 1),
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              Real.sin (Real.pi / (n : ℝ))) ^ 2) *
            ((Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2)) := by
    funext j
    rw [hitBeforeReturnProb_eq n (n + 2 * j) hn2 (by omega), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsn : Real.sin (Real.pi / (n : ℝ)) ≠ 0 := ne_of_gt hsin_pos
    have hcn : Real.cos (Real.pi / (n : ℝ)) ≠ 0 := ne_of_gt hcos_pos
    have hcp : (Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2) ≠ 0 := pow_ne_zero _ hcn
    have hnn : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    rw [div_pow, div_pow]
    field_simp
  rw [hfun, show nhds (1 : ℝ) = nhds (∑ k : Fin (n - 1), L k) from congrArg nhds hsumL.symm]
  refine tendsto_finsetSum Finset.univ fun k _ => ?_
  by_cases hk0 : k.1 = 0
  · have hconst : (fun j : ℕ =>
        (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
          ((Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
            Real.sin (Real.pi / (n : ℝ))) ^ 2) *
          ((Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
            Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) = fun _ : ℕ => L k := by
      funext j
      dsimp [L]
      rw [hk0]
      simp [ne_of_gt hsin_pos, ne_of_gt hcos_pos]
    rw [hconst]
    exact tendsto_const_nhds
  · by_cases hkl : k.1 = n - 2
    · have hconst : (fun j : ℕ =>
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              Real.sin (Real.pi / (n : ℝ))) ^ 2) *
            ((Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              Real.cos (Real.pi / (n : ℝ))) ^ (n + 2 * j - 2))) = fun _ : ℕ => L k := by
        funext j
        dsimp [L]
        rw [hkl]
        have harg : (((n - 2 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) =
            Real.pi - Real.pi / (n : ℝ) := by
          have : ((n - 2 + 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
            have hs : n - 2 + 1 = n - 1 := by omega
            rw [hs, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
          rw [this]
          field_simp
        rw [harg, Real.sin_pi_sub, Real.cos_pi_sub, div_self (ne_of_gt hsin_pos),
          neg_div, div_self (ne_of_gt hcos_pos)]
        have hexp : n + 2 * j - 2 = (n - 2) + 2 * j := by omega
        rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
        have hsq : (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
        simp only [or_true, ↓reduceIte, one_pow, mul_one]
        calc (1 / 2 : ℝ) * (-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2)
            = (1 / 2 : ℝ) * ((-1 : ℝ) ^ (n - 2) * (-1 : ℝ) ^ (n - 2)) := by ring
          _ = 1 / 2 := by rw [hsq, mul_one]
      rw [hconst]
      exact tendsto_const_nhds
    · have hL0 : L k = 0 := by simp [L, hk0, hkl]
      rw [hL0]
      set r : ℝ := Real.cos (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
        Real.cos (Real.pi / (n : ℝ))
      have hr_lt : |r| < 1 := by
        dsimp [r]
        rw [abs_div, abs_of_pos hcos_pos, div_lt_one hcos_pos, abs_lt]
        have hlo : Real.pi / (n : ℝ) < ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) := by
          have hk1 : (1 : ℝ) < ((k.1 + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < k.1 + 1)
          exact div_lt_div_of_pos_right (by nlinarith) hn_pos
        have hhi : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) < Real.pi - Real.pi / (n : ℝ) := by
          have hkn : ((k.1 + 1 : ℕ) : ℝ) < (n : ℝ) - 1 := by
            have hk := k.2
            have : k.1 + 1 < n - 1 := by omega
            have h' : ((k.1 + 1 : ℕ) : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast this
            rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h'
          rw [show Real.pi - Real.pi / (n : ℝ) = ((n : ℝ) - 1) * Real.pi / (n : ℝ) by field_simp]
          exact div_lt_div_of_pos_right (by nlinarith) hn_pos
        have hmem1 : Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by positivity, div_le_self hpi.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
        have hmem3 : Real.pi - Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨by linarith [hmem1.2], by linarith [hmem1.1]⟩
        have hmem2 : ((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi :=
          ⟨le_trans hmem1.1 hlo.le, le_trans hhi.le hmem3.2⟩
        constructor
        · rw [← Real.cos_pi_sub]
          exact Real.strictAntiOn_cos hmem2 hmem3 hhi
        · exact Real.strictAntiOn_cos hmem1 hmem2 hlo
      have hr2_lt : r ^ 2 < 1 := by
        have h := abs_lt.mp hr_lt
        nlinarith
      have htend : Filter.Tendsto (fun j : ℕ => (r ^ 2) ^ j) Filter.atTop (nhds 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg r) hr2_lt
      set C : ℝ := (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
        ((Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
          Real.sin (Real.pi / (n : ℝ))) ^ 2) * r ^ (n - 2)
      have hterm_eq : (fun j : ℕ =>
          (1 / 2 : ℝ) * (-1 : ℝ) ^ k.1 *
            ((Real.sin (((k.1 + 1 : ℕ) : ℝ) * Real.pi / (n : ℝ)) /
              Real.sin (Real.pi / (n : ℝ))) ^ 2) *
            r ^ (n + 2 * j - 2)) =
          fun j : ℕ => C * (r ^ 2) ^ j := by
        funext j
        have hexp : n + 2 * j - 2 = (n - 2) + 2 * j := by omega
        rw [hexp, pow_add, pow_mul]
        dsimp [C]
        ring
      rw [hterm_eq]
      simpa [mul_zero] using htend.const_mul C

end OMA_mo_160720_Proof

theorem OMA.solution : type_of% @OMA.S_mo_160720.main :=
  ⟨OMA_mo_160720_Proof.hitBeforeReturnProb_eq,
   OMA_mo_160720_Proof.hitBeforeReturnProb_le,
   OMA_mo_160720_Proof.hitBeforeReturnProb_tendsto⟩
