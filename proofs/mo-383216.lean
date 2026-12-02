import OMAStatements.S_mo_383216

open Complex Filter Topology

namespace OMA.P_mo_383216

open OMA.S_mo_383216

private lemma norm_exp_phase (θ : ℝ) (p q : ℤ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * θ * (p : ℂ) * (q : ℂ))‖ = 1 := by
  have heq : 2 * Real.pi * Complex.I * θ * (p : ℂ) * (q : ℂ) =
      (((2 * Real.pi * θ * (p : ℝ) * (q : ℝ) : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [heq]
  exact Complex.norm_exp_ofReal_mul_I _

private lemma summable_prod_mul_nonneg {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ y, 0 ≤ g y) (hf : Summable f) (hg : Summable g) :
    Summable fun z : α × β => f z.1 * g z.2 := by
  rw [summable_prod_of_nonneg (fun z => mul_nonneg (hf0 z.1) (hg0 z.2))]
  refine ⟨fun x => hg.mul_left (f x), ?_⟩
  simp_rw [tsum_mul_left]
  exact hf.mul_right _

private lemma summable_one_div_one_add_sq_int :
    Summable (fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
  rw [summable_int_iff_summable_nat_and_neg]
  have hnat : Summable (fun n : ℕ => (1 : ℝ) / (1 + (n : ℝ) ^ 2)) := by
    refine (summable_nat_add_iff 1).mp ?_
    refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_)
      ((summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two))
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  refine ⟨hnat, ?_⟩
  refine hnat.congr fun n => ?_
  simp

private lemma summable_inv_weight_sq :
    Summable (fun z : ℤ × ℤ => (1 : ℝ) / (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2) := by
  have hprod : Summable fun z : ℤ × ℤ =>
      ((1 : ℝ) / (1 + (z.1 : ℝ) ^ 2)) * ((1 : ℝ) / (1 + (z.2 : ℝ) ^ 2)) :=
    summable_prod_mul_nonneg (f := fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2))
      (g := fun n : ℤ => (1 : ℝ) / (1 + (n : ℝ) ^ 2))
      (fun _ => by positivity) (fun _ => by positivity)
      summable_one_div_one_add_sq_int summable_one_div_one_add_sq_int
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun z => ?_) hprod
  rw [one_div_mul_one_div]
  refine one_div_le_one_div_of_le (by positivity) ?_
  have hdiff : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 -
      (1 + (z.1 : ℝ) ^ 2) * (1 + (z.2 : ℝ) ^ 2) =
      (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 + (z.1 : ℝ) ^ 4 + (z.2 : ℝ) ^ 4 +
      (z.1 : ℝ) ^ 2 * (z.2 : ℝ) ^ 2 := by ring
  have hnn : 0 ≤ (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 + (z.1 : ℝ) ^ 4 + (z.2 : ℝ) ^ 4 +
      (z.1 : ℝ) ^ 2 * (z.2 : ℝ) ^ 2 := by positivity
  linarith

private lemma summable_exp_neg_l1 (c : ℝ) (hc : 0 < c) :
    Summable (fun z : ℤ × ℤ => Real.exp (-c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))) := by
  have h1d : Summable fun n : ℤ => Real.exp (-c * (n.natAbs : ℝ)) := by
    rw [summable_int_iff_summable_nat_and_neg]
    have hnat : Summable fun n : ℕ => Real.exp (-c * (n : ℝ)) := by
      have hgeom : Summable fun n : ℕ => (Real.exp (-c)) ^ n :=
        summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
      refine hgeom.congr fun n => ?_
      rw [← Real.exp_nat_mul]
      ring_nf
    refine ⟨by simpa using hnat, ?_⟩
    simpa using hnat
  have hprod := summable_prod_mul_nonneg (fun _ => (Real.exp_pos _).le)
    (fun _ => (Real.exp_pos _).le) h1d h1d
  refine hprod.congr fun z => ?_
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

private lemma isL1_of_A_smooth {a : ℤ × ℤ → ℂ} (ha : a ∈ A_smooth) : IsL1 a := by
  obtain ⟨C, hC⟩ := ha 2
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_)
    (summable_inv_weight_sq.mul_left (max C 0))
  have hw : 0 < (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 := by positivity
  have hz : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ 2 * ‖a z‖ ≤ max C 0 :=
    (hC z).trans (le_max_left C 0)
  rw [mul_one_div, le_div_iff₀ hw, mul_comm]
  exact hz

private lemma A_alg_subset_A_hol : A_alg ⊆ A_hol := by
  intro a ha
  let F : Finset (ℤ × ℤ) := ha.toFinset
  refine ⟨1, zero_lt_one, ∑ z ∈ F, Real.exp ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) * ‖a z‖, ?_⟩
  intro z
  rw [one_mul]
  by_cases hz : z ∈ F
  · exact Finset.single_le_sum
      (f := fun w : ℤ × ℤ => Real.exp ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ) * ‖a w‖)
      (fun w _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg (a w))) hz
  · have ha0 : a z = 0 := by
      by_contra hne
      exact hz (ha.mem_toFinset.mpr hne)
    rw [ha0, norm_zero, mul_zero]
    exact Finset.sum_nonneg fun w _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg (a w))

private lemma A_hol_subset_A_smooth : A_hol ⊆ A_smooth := by
  intro a ha k
  rcases ha with ⟨c, hc, C, hC⟩
  let M : ℝ := ((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * max C 0
  refine ⟨M, fun z => ?_⟩
  let u : ℝ := ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)
  have hu : 0 ≤ u := by positivity
  have h1 : 1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ (1 + u) ^ 2 := by
    have hz1 : (z.1 : ℝ) ^ 2 = (z.1.natAbs : ℝ) ^ 2 := by simp
    have hz2 : (z.2 : ℝ) ^ 2 = (z.2.natAbs : ℝ) ^ 2 := by simp
    dsimp [u]
    push_cast
    rw [hz1, hz2]
    nlinarith [Nat.cast_nonneg (α := ℝ) z.1.natAbs, Nat.cast_nonneg (α := ℝ) z.2.natAbs]
  have hpow : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k ≤ (1 + u) ^ (2 * k) := by
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k
        ≤ ((1 + u) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h1 k
      _ = (1 + u) ^ (2 * k) := by rw [← pow_mul]
  have htaylor : (c * (1 + u)) ^ (2 * k) / ((2 * k).factorial : ℝ) ≤ Real.exp (c * (1 + u)) :=
    Real.pow_div_factorial_le_exp (c * (1 + u)) (by positivity) (2 * k)
  have hfac_pos : (0 : ℝ) < ((2 * k).factorial : ℝ) := by positivity
  have hc_pos : 0 < c ^ (2 * k) := pow_pos hc (2 * k)
  have hu_le : (1 + u) ^ (2 * k) ≤
      ((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * Real.exp (c * u) := by
    have h1' : c ^ (2 * k) * (1 + u) ^ (2 * k) ≤
        ((2 * k).factorial : ℝ) * Real.exp (c * (1 + u)) := by
      rw [← mul_pow]
      linarith [(div_le_iff₀ hfac_pos).mp htaylor]
    have hexp : Real.exp (c * (1 + u)) = Real.exp c * Real.exp (c * u) := by
      rw [mul_add, mul_one, Real.exp_add]
    rw [hexp] at h1'
    have h2' := (le_div_iff₀' hc_pos).mpr h1'
    calc (1 + u) ^ (2 * k)
        ≤ ((2 * k).factorial : ℝ) * (Real.exp c * Real.exp (c * u)) / c ^ (2 * k) := h2'
      _ = ((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * Real.exp (c * u) := by ring
  have hCz : Real.exp (c * u) * ‖a z‖ ≤ max C 0 := (hC z).trans (le_max_left C 0)
  calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖a z‖
      ≤ (1 + u) ^ (2 * k) * ‖a z‖ := mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    _ ≤ (((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * Real.exp (c * u)) * ‖a z‖ :=
        mul_le_mul_of_nonneg_right hu_le (norm_nonneg _)
    _ = ((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * (Real.exp (c * u) * ‖a z‖) := by ring
    _ ≤ ((2 * k).factorial : ℝ) / c ^ (2 * k) * Real.exp c * max C 0 :=
        mul_le_mul_of_nonneg_left hCz (by positivity)

private lemma isL1Dense_A_alg : IsL1Dense A_alg := by
  intro a ha ε hε
  have hhas : HasSum (fun z : ℤ × ℤ => ‖a z‖) (∑' z : ℤ × ℤ, ‖a z‖) := ha.hasSum
  have htend : Tendsto (fun F : Finset (ℤ × ℤ) => ∑ z ∈ F, ‖a z‖) atTop
      (𝓝 (∑' z : ℤ × ℤ, ‖a z‖)) := hhas
  have hmem : Set.Ioo ((∑' z : ℤ × ℤ, ‖a z‖) - ε) ((∑' z : ℤ × ℤ, ‖a z‖) + ε) ∈
      𝓝 (∑' z : ℤ × ℤ, ‖a z‖) := Ioo_mem_nhds (by linarith) (by linarith)
  obtain ⟨F, hF⟩ := (htend.eventually hmem).exists
  let s : ℤ × ℤ → ℂ := fun z => if z ∈ F then a z else 0
  have hs_alg : s ∈ A_alg := by
    refine F.finite_toSet.subset ?_
    intro z hz
    simp only [Function.mem_support, s, ne_eq, ite_eq_right_iff, not_forall] at hz
    exact hz.1
  have hs_l1 : IsL1 s := by
    refine summable_of_ne_finset_zero (s := F) ?_
    intro z hz
    simp [s, hz]
  have hdiff_l1 : IsL1 (a - s) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) ha
    by_cases hz : z ∈ F <;> simp [s, hz]
  have hsplit : (∑' z : ℤ × ℤ, ‖s z‖) + l1Norm (a - s) = ∑' z : ℤ × ℤ, ‖a z‖ := by
    unfold l1Norm
    rw [← hs_l1.tsum_add hdiff_l1]
    congr 1
    ext z
    by_cases hz : z ∈ F <;> simp [s, hz]
  have hs_sum : (∑' z : ℤ × ℤ, ‖s z‖) = ∑ z ∈ F, ‖a z‖ := by
    rw [tsum_eq_sum (s := F)]
    · refine Finset.sum_congr rfl fun z hz => ?_
      simp [s, hz]
    · intro z hz
      simp [s, hz]
  refine ⟨s, hs_alg, hs_l1, ?_⟩
  linarith [hF.1]

private lemma isL1Dense_mono {S T : Set (ℤ × ℤ → ℂ)} (hST : S ⊆ T) (hS : IsL1Dense S) :
    IsL1Dense T := by
  intro a ha ε hε
  obtain ⟨s, hs, hsl1, hlt⟩ := hS a ha ε hε
  exact ⟨s, hST hs, hsl1, hlt⟩

private lemma A_alg_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_alg := by
  refine ⟨fun a ha => isL1_of_A_smooth (A_hol_subset_A_smooth (A_alg_subset_A_hol ha)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, isL1Dense_A_alg⟩
  · simp [A_alg]
  · refine (Set.finite_singleton ((0 : ℤ), (0 : ℤ))).subset ?_
    intro z hz
    simp only [Function.mem_support, unitElem] at hz
    by_contra hne
    simp [Set.mem_singleton_iff] at hne
    simp [hne] at hz
  · intro a ha b hb
    exact (ha.union hb).subset (Function.support_add a b)
  · intro c a ha
    refine ha.subset ?_
    intro z hz
    simp only [Function.mem_support, Pi.smul_apply, smul_eq_mul] at hz ⊢
    exact right_ne_zero_of_mul hz
  · intro a ha b hb
    refine (ha.image2 (fun u v : ℤ × ℤ => (u.1 + v.1, u.2 + v.2)) hb).subset ?_
    intro z hz
    simp only [Function.mem_support, twistedMul] at hz
    by_contra hnot
    apply hz
    have hzero : ∀ w : ℤ × ℤ,
        a w * b (z.1 - w.1, z.2 - w.2) *
          Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ)) = 0 := by
      intro w
      by_cases hw : a w = 0
      · simp [hw]
      · have hb0 : b (z.1 - w.1, z.2 - w.2) = 0 := by
          by_contra hbn
          apply hnot
          refine ⟨w, hw, (z.1 - w.1, z.2 - w.2), hbn, ?_⟩
          ext <;> simp
        simp [hb0]
    simp_rw [hzero]
    exact tsum_zero
  · intro a ha
    refine (ha.image (fun z : ℤ × ℤ => (-z.1, -z.2))).subset ?_
    intro z hz
    simp only [Function.mem_support, twistedStar] at hz
    refine ⟨(-z.1, -z.2), ?_, by ext <;> simp⟩
    intro h0
    apply hz
    simp [h0]
  · intro a ha
    refine ha.subset ?_
    intro z hz
    simp only [Function.mem_support, delta1] at hz ⊢
    exact right_ne_zero_of_mul hz
  · intro a ha
    refine ha.subset ?_
    intro z hz
    simp only [Function.mem_support, delta2] at hz ⊢
    exact right_ne_zero_of_mul hz

private lemma A_hol_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_hol := by
  refine ⟨fun a ha => isL1_of_A_smooth (A_hol_subset_A_smooth ha),
    A_alg_subset_A_hol (A_alg_closed θ).2.1,
    A_alg_subset_A_hol (A_alg_closed θ).2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_, isL1Dense_mono A_alg_subset_A_hol isL1Dense_A_alg⟩
  · rintro a ⟨ca, hca, Ca, hCa⟩ b ⟨cb, hcb, Cb, hCb⟩
    refine ⟨min ca cb, lt_min hca hcb, max Ca 0 + max Cb 0, fun z => ?_⟩
    have htri : ‖(a + b) z‖ ≤ ‖a z‖ + ‖b z‖ := norm_add_le (a z) (b z)
    have hma : Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) ≤
        Real.exp (ca * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))
    have hmb : Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) ≤
        Real.exp (cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity))
    calc Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖(a + b) z‖
        ≤ Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * (‖a z‖ + ‖b z‖) :=
          mul_le_mul_of_nonneg_left htri (Real.exp_pos _).le
      _ = Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖ +
          Real.exp (min ca cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖b z‖ := mul_add _ _ _
      _ ≤ Real.exp (ca * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖ +
          Real.exp (cb * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖b z‖ :=
          add_le_add (mul_le_mul_of_nonneg_right hma (norm_nonneg _))
            (mul_le_mul_of_nonneg_right hmb (norm_nonneg _))
      _ ≤ max Ca 0 + max Cb 0 := add_le_add ((hCa z).trans (le_max_left _ _))
          ((hCb z).trans (le_max_left _ _))
  · rintro k a ⟨c, hc, C, hC⟩
    refine ⟨c, hc, ‖k‖ * max C 0, fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * (‖k‖ * ‖a z‖)
        = ‖k‖ * (Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖) := by ring
      _ ≤ ‖k‖ * max C 0 := mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (norm_nonneg _)
  · rintro a ⟨ca, hca, Ca, hCa⟩ b ⟨cb, hcb, Cb, hCb⟩
    let c' : ℝ := min ca cb / 2
    have hc' : 0 < c' := by dsimp [c']; positivity
    have h2ca : 2 * c' ≤ ca := by
      have := min_le_left ca cb; dsimp [c']; linarith
    have h2cb : c' ≤ cb := by
      have := min_le_right ca cb; dsimp [c']; linarith
    let S : ℝ := ∑' w : ℤ × ℤ, Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ))
    refine ⟨c', hc', max Ca 0 * max Cb 0 * S, fun z => ?_⟩
    have htri_int : ∀ w : ℤ × ℤ,
        ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) ≤
          ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ) +
          (((z.1 - w.1).natAbs + (z.2 - w.2).natAbs : ℕ) : ℝ) := by
      intro w
      have h1 : z.1.natAbs ≤ w.1.natAbs + (z.1 - w.1).natAbs := by
        have := Int.natAbs_add_le w.1 (z.1 - w.1)
        simpa using this
      have h2 : z.2.natAbs ≤ w.2.natAbs + (z.2 - w.2).natAbs := by
        have := Int.natAbs_add_le w.2 (z.2 - w.2)
        simpa using this
      have h3 : z.1.natAbs + z.2.natAbs ≤
          (w.1.natAbs + w.2.natAbs) + ((z.1 - w.1).natAbs + (z.2 - w.2).natAbs) := by omega
      exact_mod_cast h3
    have hterm_le : ∀ w : ℤ × ℤ,
        Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
          ‖a w * b (z.1 - w.1, z.2 - w.2) *
            Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ ≤
        max Ca 0 * max Cb 0 * Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) := by
      intro w
      rw [norm_mul, norm_mul, norm_exp_phase, mul_one]
      have hexp_tri : Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) ≤
          Real.exp (c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) *
          Real.exp (c' * (((z.1 - w.1).natAbs + (z.2 - w.2).natAbs : ℕ) : ℝ)) := by
        rw [← Real.exp_add, ← mul_add]
        exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (htri_int w) hc'.le)
      have hbw : Real.exp (c' * (((z.1 - w.1).natAbs + (z.2 - w.2).natAbs : ℕ) : ℝ)) *
          ‖b (z.1 - w.1, z.2 - w.2)‖ ≤ max Cb 0 := by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2cb
          (Nat.cast_nonneg ((z.1 - w.1).natAbs + (z.2 - w.2).natAbs)))
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans
          ((hCb (z.1 - w.1, z.2 - w.2)).trans (le_max_left _ _))
      have haw : Real.exp (c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) * ‖a w‖ ≤
          max Ca 0 * Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) := by
        have hle := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h2ca
          (Nat.cast_nonneg (w.1.natAbs + w.2.natAbs)))
        have h2 : Real.exp (2 * c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) * ‖a w‖ ≤ max Ca 0 :=
          (mul_le_mul_of_nonneg_right hle (norm_nonneg _)).trans ((hCa w).trans (le_max_left _ _))
        have hsplit : Real.exp (c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) =
            Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) *
            Real.exp (2 * c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) := by
          rw [← Real.exp_add]
          congr 1; ring
        rw [hsplit, mul_assoc, mul_comm (Real.exp (-c' * _))]
        exact mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
      calc Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * (‖a w‖ * ‖b (z.1 - w.1, z.2 - w.2)‖)
          ≤ (Real.exp (c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) *
              Real.exp (c' * (((z.1 - w.1).natAbs + (z.2 - w.2).natAbs : ℕ) : ℝ))) *
              (‖a w‖ * ‖b (z.1 - w.1, z.2 - w.2)‖) :=
            mul_le_mul_of_nonneg_right hexp_tri (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = (Real.exp (c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) * ‖a w‖) *
              (Real.exp (c' * (((z.1 - w.1).natAbs + (z.2 - w.2).natAbs : ℕ) : ℝ)) *
                ‖b (z.1 - w.1, z.2 - w.2)‖) := by ring
        _ ≤ (max Ca 0 * Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ))) * max Cb 0 :=
            mul_le_mul haw hbw (mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
              (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le)
        _ = max Ca 0 * max Cb 0 * Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) := by ring
    have hsum_maj : Summable fun w : ℤ × ℤ =>
        max Ca 0 * max Cb 0 * Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) :=
      (summable_exp_neg_l1 c' hc').mul_left _
    have hsum_norm : Summable fun w : ℤ × ℤ =>
        ‖a w * b (z.1 - w.1, z.2 - w.2) *
          Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ := by
      have hscaled : Summable fun w : ℤ × ℤ =>
          Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            ‖a w * b (z.1 - w.1, z.2 - w.2) *
              Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ :=
        Summable.of_nonneg_of_le (fun _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg _))
          hterm_le hsum_maj
      exact (summable_mul_left_iff (Real.exp_pos _).ne').mp hscaled
    calc Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖twistedMul θ a b z‖
        ≤ Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            ∑' w : ℤ × ℤ, ‖a w * b (z.1 - w.1, z.2 - w.2) *
              Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) (Real.exp_pos _).le
      _ = ∑' w : ℤ × ℤ, Real.exp (c' * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            ‖a w * b (z.1 - w.1, z.2 - w.2) *
              Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ := by
          rw [← tsum_mul_left]
      _ ≤ ∑' w : ℤ × ℤ, max Ca 0 * max Cb 0 *
            Real.exp (-c' * ((w.1.natAbs + w.2.natAbs : ℕ) : ℝ)) :=
          (hsum_norm.mul_left _).tsum_le_tsum hterm_le hsum_maj
      _ = max Ca 0 * max Cb 0 * S := by rw [tsum_mul_left]
  · rintro a ⟨c, hc, C, hC⟩
    refine ⟨c, hc, C, fun z => ?_⟩
    dsimp [twistedStar]
    rw [norm_mul, norm_exp_phase, mul_one, Complex.norm_conj]
    simpa [Int.natAbs_neg] using hC (-z.1, -z.2)
  · rintro a ⟨c, hc, C, hC⟩
    refine ⟨c / 2, by linarith, 2 * Real.pi * (2 / c) * max C 0, fun z => ?_⟩
    dsimp [delta1]
    rw [norm_mul]
    have hnorm_fac : ‖2 * Real.pi * Complex.I * (z.1 : ℂ)‖ = 2 * Real.pi * (z.1.natAbs : ℝ) := by
      have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * (z.1 : ℂ)‖ =
          ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ * ‖(z.1 : ℂ)‖ := by
        simp only [norm_mul]
      rw [h1, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm_fac]
    have hexp_bound : (z.1.natAbs : ℝ) * Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) ≤
        2 / c := by
      have hle : c / 2 * (z.1.natAbs : ℝ) ≤
          Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := by
        have h1 : c / 2 * (z.1.natAbs : ℝ) ≤ c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
          gcongr; exact_mod_cast Nat.le_add_right z.1.natAbs z.2.natAbs
        linarith [Real.add_one_le_exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))]
      have hpos : 0 < Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := Real.exp_pos _
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      have hc0 : 0 < c / 2 := by linarith
      calc (z.1.natAbs : ℝ)
          = (2 / c) * (c / 2 * (z.1.natAbs : ℝ)) := by field_simp
        _ ≤ (2 / c) * Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    have hsplit : Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) =
        Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
        Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            (2 * Real.pi * (z.1.natAbs : ℝ) * ‖a z‖)
        = 2 * Real.pi *
            ((z.1.natAbs : ℝ) * Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))) *
            (Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖) := by ring
      _ ≤ 2 * Real.pi * (2 / c) * max C 0 := by
          gcongr
          exact (hC z).trans (le_max_left _ _)
  · rintro a ⟨c, hc, C, hC⟩
    refine ⟨c / 2, by linarith, 2 * Real.pi * (2 / c) * max C 0, fun z => ?_⟩
    dsimp [delta2]
    rw [norm_mul]
    have hnorm_fac : ‖2 * Real.pi * Complex.I * (z.2 : ℂ)‖ = 2 * Real.pi * (z.2.natAbs : ℝ) := by
      have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * (z.2 : ℂ)‖ =
          ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ * ‖(z.2 : ℂ)‖ := by
        simp only [norm_mul]
      rw [h1, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast, ← Int.cast_abs,
        Int.abs_eq_natAbs, Int.cast_natCast]
    rw [hnorm_fac]
    have hexp_bound : (z.2.natAbs : ℝ) * Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) ≤
        2 / c := by
      have hle : c / 2 * (z.2.natAbs : ℝ) ≤
          Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := by
        have h1 : c / 2 * (z.2.natAbs : ℝ) ≤ c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ) := by
          gcongr; exact_mod_cast Nat.le_add_left z.2.natAbs z.1.natAbs
        linarith [Real.add_one_le_exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))]
      have hpos : 0 < Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := Real.exp_pos _
      rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ hpos]
      calc (z.2.natAbs : ℝ)
          = (2 / c) * (c / 2 * (z.2.natAbs : ℝ)) := by field_simp
        _ ≤ (2 / c) * Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
    have hsplit : Real.exp (c / 2 * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) =
        Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
        Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hsplit]
    calc Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) *
            (2 * Real.pi * (z.2.natAbs : ℝ) * ‖a z‖)
        = 2 * Real.pi *
            ((z.2.natAbs : ℝ) * Real.exp (-(c / 2) * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ))) *
            (Real.exp (c * ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) * ‖a z‖) := by ring
      _ ≤ 2 * Real.pi * (2 / c) * max C 0 := by
          gcongr
          exact (hC z).trans (le_max_left _ _)

private lemma A_smooth_closed (θ : ℝ) : IsClosedDenseStarSubalg θ A_smooth := by
  refine ⟨fun _ ha => isL1_of_A_smooth ha,
    A_hol_subset_A_smooth (A_hol_closed θ).2.1,
    A_hol_subset_A_smooth (A_hol_closed θ).2.2.1,
    ?_, ?_, ?_, ?_, ?_, ?_,
    isL1Dense_mono (A_alg_subset_A_hol.trans A_hol_subset_A_smooth) isL1Dense_A_alg⟩
  · intro a ha b hb k
    obtain ⟨Ca, hCa⟩ := ha k
    obtain ⟨Cb, hCb⟩ := hb k
    refine ⟨max Ca 0 + max Cb 0, fun z => ?_⟩
    have htri := norm_add_le (a z) (b z)
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖(a + b) z‖
        ≤ (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * (‖a z‖ + ‖b z‖) :=
          mul_le_mul_of_nonneg_left htri (by positivity)
      _ = (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖a z‖ +
          (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖b z‖ := mul_add _ _ _
      _ ≤ max Ca 0 + max Cb 0 :=
          add_le_add ((hCa z).trans (le_max_left _ _)) ((hCb z).trans (le_max_left _ _))
  · intro c a ha k
    obtain ⟨Ca, hCa⟩ := ha k
    refine ⟨‖c‖ * max Ca 0, fun z => ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * (‖c‖ * ‖a z‖)
        = ‖c‖ * ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖a z‖) := by ring
      _ ≤ ‖c‖ * max Ca 0 :=
          mul_le_mul_of_nonneg_left ((hCa z).trans (le_max_left _ _)) (norm_nonneg _)
  · intro a ha b hb k
    obtain ⟨Ca, hCa⟩ := ha (k + 2)
    obtain ⟨Cb, hCb⟩ := hb k
    let S : ℝ := ∑' w : ℤ × ℤ, (1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2
    refine ⟨2 ^ k * max Ca 0 * max Cb 0 * S, fun z => ?_⟩
    have hpeetre : ∀ w : ℤ × ℤ,
        1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤
          2 * (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) *
            (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) := by
      intro w
      push_cast
      nlinarith [sq_nonneg ((w.1 : ℝ) - ((z.1 : ℝ) - (w.1 : ℝ))),
        sq_nonneg ((w.2 : ℝ) - ((z.2 : ℝ) - (w.2 : ℝ))),
        mul_nonneg (add_nonneg (sq_nonneg (w.1 : ℝ)) (sq_nonneg (w.2 : ℝ)))
          (add_nonneg (sq_nonneg ((z.1 : ℝ) - (w.1 : ℝ))) (sq_nonneg ((z.2 : ℝ) - (w.2 : ℝ))))]
    have hterm_le : ∀ w : ℤ × ℤ,
        (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k *
          ‖a w * b (z.1 - w.1, z.2 - w.2) *
            Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ ≤
        2 ^ k * max Ca 0 * max Cb 0 * ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2) := by
      intro w
      rw [norm_mul, norm_mul, norm_exp_phase, mul_one]
      have hpow : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k ≤
          2 ^ k * (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ k *
            (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) ^ k := by
        calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k
            ≤ (2 * (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) *
                (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2)) ^ k :=
              pow_le_pow_left₀ (by positivity) (hpeetre w) k
          _ = 2 ^ k * (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ k *
                (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) ^ k := by
              rw [mul_pow, mul_pow]
      have haw : (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ k * ‖a w‖ ≤
          max Ca 0 * ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2) := by
        have hw2 : 0 < (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2 := by positivity
        rw [mul_one_div, le_div_iff₀ hw2]
        have h1 := (hCa w).trans (le_max_left Ca 0)
        rw [pow_add] at h1
        linarith
      have hbw : (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) ^ k *
          ‖b (z.1 - w.1, z.2 - w.2)‖ ≤ max Cb 0 :=
        (hCb (z.1 - w.1, z.2 - w.2)).trans (le_max_left _ _)
      calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * (‖a w‖ * ‖b (z.1 - w.1, z.2 - w.2)‖)
          ≤ (2 ^ k * (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ k *
              (1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) ^ k) *
              (‖a w‖ * ‖b (z.1 - w.1, z.2 - w.2)‖) :=
            mul_le_mul_of_nonneg_right hpow (mul_nonneg (norm_nonneg _) (norm_nonneg _))
        _ = 2 ^ k * ((1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ k * ‖a w‖) *
              ((1 + ((z.1 - w.1 : ℤ) : ℝ) ^ 2 + ((z.2 - w.2 : ℤ) : ℝ) ^ 2) ^ k *
                ‖b (z.1 - w.1, z.2 - w.2)‖) := by ring
        _ ≤ 2 ^ k * (max Ca 0 * ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2)) *
              max Cb 0 := by
            gcongr
        _ = 2 ^ k * max Ca 0 * max Cb 0 *
              ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2) := by ring
    have hsum_maj : Summable fun w : ℤ × ℤ =>
        2 ^ k * max Ca 0 * max Cb 0 * ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2) :=
      summable_inv_weight_sq.mul_left _
    have hw_pos : 0 < (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k := by positivity
    have hsum_norm : Summable fun w : ℤ × ℤ =>
        ‖a w * b (z.1 - w.1, z.2 - w.2) *
          Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ := by
      have hscaled := Summable.of_nonneg_of_le
        (fun _ => mul_nonneg hw_pos.le (norm_nonneg _)) hterm_le hsum_maj
      exact (summable_mul_left_iff hw_pos.ne').mp hscaled
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * ‖twistedMul θ a b z‖
        ≤ (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k *
            ∑' w : ℤ × ℤ, ‖a w * b (z.1 - w.1, z.2 - w.2) *
              Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ :=
          mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_norm) hw_pos.le
      _ = ∑' w : ℤ × ℤ, (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k *
            ‖a w * b (z.1 - w.1, z.2 - w.2) *
              Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ))‖ := by
          rw [← tsum_mul_left]
      _ ≤ ∑' w : ℤ × ℤ, 2 ^ k * max Ca 0 * max Cb 0 *
            ((1 : ℝ) / (1 + (w.1 : ℝ) ^ 2 + (w.2 : ℝ) ^ 2) ^ 2) :=
          (hsum_norm.mul_left _).tsum_le_tsum hterm_le hsum_maj
      _ = 2 ^ k * max Ca 0 * max Cb 0 * S := by rw [tsum_mul_left]
  · intro a ha k
    obtain ⟨Ca, hCa⟩ := ha k
    refine ⟨Ca, fun z => ?_⟩
    dsimp [twistedStar]
    rw [norm_mul, norm_exp_phase, mul_one, Complex.norm_conj]
    simpa using hCa (-z.1, -z.2)
  · intro a ha k
    obtain ⟨C, hC⟩ := ha (k + 1)
    refine ⟨2 * Real.pi * max C 0, fun z => ?_⟩
    dsimp [delta1]
    rw [norm_mul]
    have hnorm_fac : ‖2 * Real.pi * Complex.I * (z.1 : ℂ)‖ = 2 * Real.pi * |(z.1 : ℝ)| := by
      have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * (z.1 : ℂ)‖ =
          ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ * ‖(z.1 : ℂ)‖ := by
        simp only [norm_mul]
      rw [h1, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    rw [hnorm_fac]
    have habs : |(z.1 : ℝ)| ≤ 1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(z.1 : ℝ)| - 1), sq_abs (z.1 : ℝ), sq_nonneg (z.2 : ℝ)]
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * (2 * Real.pi * |(z.1 : ℝ)| * ‖a z‖)
        = 2 * Real.pi * ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * |(z.1 : ℝ)| * ‖a z‖) := by ring
      _ ≤ 2 * Real.pi * ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (k + 1) * ‖a z‖) := by
          rw [pow_succ (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) k]
          gcongr
      _ ≤ 2 * Real.pi * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (by positivity)
  · intro a ha k
    obtain ⟨C, hC⟩ := ha (k + 1)
    refine ⟨2 * Real.pi * max C 0, fun z => ?_⟩
    dsimp [delta2]
    rw [norm_mul]
    have hnorm_fac : ‖2 * Real.pi * Complex.I * (z.2 : ℂ)‖ = 2 * Real.pi * |(z.2 : ℝ)| := by
      have h1 : ‖(2 : ℂ) * Real.pi * Complex.I * (z.2 : ℂ)‖ =
          ‖(2 : ℂ)‖ * ‖(Real.pi : ℂ)‖ * ‖Complex.I‖ * ‖(z.2 : ℂ)‖ := by
        simp only [norm_mul]
      rw [h1, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast]
    rw [hnorm_fac]
    have habs : |(z.2 : ℝ)| ≤ 1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (|(z.2 : ℝ)| - 1), sq_abs (z.2 : ℝ), sq_nonneg (z.1 : ℝ)]
    calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * (2 * Real.pi * |(z.2 : ℝ)| * ‖a z‖)
        = 2 * Real.pi * ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k * |(z.2 : ℝ)| * ‖a z‖) := by ring
      _ ≤ 2 * Real.pi * ((1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ (k + 1) * ‖a z‖) := by
          rw [pow_succ (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) k]
          gcongr
      _ ≤ 2 * Real.pi * max C 0 :=
          mul_le_mul_of_nonneg_left ((hC z).trans (le_max_left _ _)) (by positivity)

private lemma summable_twistedMul_term {θ : ℝ} {a b : ℤ × ℤ → ℂ}
    (ha : a ∈ A_smooth) (hb : b ∈ A_smooth) (z : ℤ × ℤ) :
    Summable fun w : ℤ × ℤ =>
      a w * b (z.1 - w.1, z.2 - w.2) *
        Complex.exp (2 * Real.pi * Complex.I * θ * (w.2 : ℂ) * ((z.1 - w.1 : ℤ) : ℂ)) := by
  obtain ⟨Cb, hCb⟩ := hb 0
  have hal1 : IsL1 a := isL1_of_A_smooth ha
  refine Summable.of_norm_bounded (hal1.mul_left (max Cb 0)) fun w => ?_
  rw [norm_mul, norm_mul, norm_exp_phase, mul_one]
  have hbw : ‖b (z.1 - w.1, z.2 - w.2)‖ ≤ max Cb 0 := by
    have := (hCb (z.1 - w.1, z.2 - w.2)).trans (le_max_left Cb 0)
    simpa using this
  calc ‖a w‖ * ‖b (z.1 - w.1, z.2 - w.2)‖
      ≤ ‖a w‖ * max Cb 0 := mul_le_mul_of_nonneg_left hbw (norm_nonneg _)
    _ = max Cb 0 * ‖a w‖ := mul_comm _ _

private lemma deltas_leibniz (θ : ℝ) (a : ℤ × ℤ → ℂ) (ha : a ∈ A_smooth)
    (b : ℤ × ℤ → ℂ) (hb : b ∈ A_smooth) :
    delta1 (twistedMul θ a b) = twistedMul θ (delta1 a) b + twistedMul θ a (delta1 b) ∧
    delta2 (twistedMul θ a b) = twistedMul θ (delta2 a) b + twistedMul θ a (delta2 b) := by
  have hcl := A_smooth_closed θ
  have hd1a : delta1 a ∈ A_smooth := hcl.2.2.2.2.2.2.2.1 a ha
  have hd1b : delta1 b ∈ A_smooth := hcl.2.2.2.2.2.2.2.1 b hb
  have hd2a : delta2 a ∈ A_smooth := hcl.2.2.2.2.2.2.2.2.1 a ha
  have hd2b : delta2 b ∈ A_smooth := hcl.2.2.2.2.2.2.2.2.1 b hb
  constructor
  · ext z
    simp only [Pi.add_apply, twistedMul]
    rw [← (summable_twistedMul_term hd1a hb z).tsum_add
      (summable_twistedMul_term ha hd1b z)]
    simp only [delta1, twistedMul]
    rw [← tsum_mul_left]
    congr 1
    ext w
    have hz1 : (z.1 : ℂ) = (w.1 : ℂ) + ((z.1 - w.1 : ℤ) : ℂ) := by
      push_cast; ring
    rw [hz1]
    ring
  · ext z
    simp only [Pi.add_apply, twistedMul]
    rw [← (summable_twistedMul_term hd2a hb z).tsum_add
      (summable_twistedMul_term ha hd2b z)]
    simp only [delta2, twistedMul]
    rw [← tsum_mul_left]
    congr 1
    ext w
    have hz2 : (z.2 : ℂ) = (w.2 : ℂ) + ((z.2 - w.2 : ℤ) : ℂ) := by
      push_cast; ring
    rw [hz2]
    ring

private lemma deltas_star (θ : ℝ) (a : ℤ × ℤ → ℂ) (_ha : a ∈ A_smooth) :
    delta1 (twistedStar θ a) = twistedStar θ (delta1 a) ∧
    delta2 (twistedStar θ a) = twistedStar θ (delta2 a) := by
  constructor
  · ext z
    simp only [delta1, twistedStar, star_mul', star_def, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, Int.cast_neg, map_neg, map_intCast]
    ring
  · ext z
    simp only [delta2, twistedStar, star_mul', star_def, Complex.conj_ofReal,
      Complex.conj_I, map_ofNat, Int.cast_neg, map_neg, map_intCast]
    ring

private lemma A_alg_ssubset_A_hol : A_alg ⊂ A_hol := by
  refine ⟨A_alg_subset_A_hol, fun hsub => ?_⟩
  let a : ℤ × ℤ → ℂ := fun z => (Real.exp (-((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) : ℂ)
  have ha_hol : a ∈ A_hol := by
    refine ⟨1, zero_lt_one, 1, fun z => ?_⟩
    dsimp [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, one_mul,
      ← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have ha_alg : Set.Finite (Function.support a) := hsub ha_hol
  have hsupp : Function.support a = Set.univ := by
    ext z
    simp only [Function.mem_support, Set.mem_univ, iff_true, a, ne_eq, Complex.ofReal_eq_zero]
    exact (Real.exp_pos _).ne'
  rw [hsupp] at ha_alg
  exact Set.infinite_univ ha_alg

private lemma A_hol_ssubset_A_smooth : A_hol ⊂ A_smooth := by
  refine ⟨A_hol_subset_A_smooth, fun hsub => ?_⟩
  let b : ℤ × ℤ → ℂ := fun z => (Real.exp (-Real.sqrt ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)) : ℂ)
  have hb_smooth : b ∈ A_smooth := by
    intro k
    refine ⟨((4 * k).factorial : ℝ) * Real.exp 1, fun z => ?_⟩
    dsimp [b]
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    let t : ℝ := ((z.1.natAbs + z.2.natAbs : ℕ) : ℝ)
    have ht : 0 ≤ t := by positivity
    let u : ℝ := 1 + Real.sqrt t
    have hu : 0 ≤ u := by positivity
    have h1 : 1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2 ≤ (1 + t) ^ 2 := by
      have hz1 : (z.1 : ℝ) ^ 2 = (z.1.natAbs : ℝ) ^ 2 := by simp
      have hz2 : (z.2 : ℝ) ^ 2 = (z.2.natAbs : ℝ) ^ 2 := by simp
      dsimp [t]; push_cast; rw [hz1, hz2]
      nlinarith [Nat.cast_nonneg (α := ℝ) z.1.natAbs, Nat.cast_nonneg (α := ℝ) z.2.natAbs]
    have h2 : 1 + t ≤ u ^ 2 := by
      dsimp [u]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht
      nlinarith [Real.sqrt_nonneg t]
    have hpow : (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k ≤ u ^ (4 * k) := by
      calc (1 + (z.1 : ℝ) ^ 2 + (z.2 : ℝ) ^ 2) ^ k
          ≤ ((1 + t) ^ 2) ^ k := pow_le_pow_left₀ (by positivity) h1 k
        _ ≤ ((u ^ 2) ^ 2) ^ k :=
            pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h2 2) k
        _ = u ^ (4 * k) := by rw [← pow_mul, ← pow_mul]; ring
    have htaylor : u ^ (4 * k) / ((4 * k).factorial : ℝ) ≤ Real.exp u :=
      Real.pow_div_factorial_le_exp u hu (4 * k)
    have hfac_pos : (0 : ℝ) < ((4 * k).factorial : ℝ) := by positivity
    have hu_le : u ^ (4 * k) * Real.exp (-Real.sqrt t) ≤
        ((4 * k).factorial : ℝ) * Real.exp 1 := by
      have h3 : u ^ (4 * k) ≤ ((4 * k).factorial : ℝ) * (Real.exp 1 * Real.exp (Real.sqrt t)) := by
        have h3' := (div_le_iff₀ hfac_pos).mp htaylor
        dsimp [u] at h3'
        rw [Real.exp_add] at h3'
        linarith
      calc u ^ (4 * k) * Real.exp (-Real.sqrt t)
          ≤ (((4 * k).factorial : ℝ) * (Real.exp 1 * Real.exp (Real.sqrt t))) *
              Real.exp (-Real.sqrt t) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = ((4 * k).factorial : ℝ) * Real.exp 1 *
              (Real.exp (Real.sqrt t) * Real.exp (-Real.sqrt t)) := by ring
        _ = ((4 * k).factorial : ℝ) * Real.exp 1 := by
            rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le).trans hu_le
  rcases hsub hb_smooth with ⟨c, hc, C, hC⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (max (2 / c) C)
  have hN1 : 2 / c < (N : ℝ) := (le_max_left _ _).trans_lt hN
  have hN2 : C < (N : ℝ) := (le_max_right _ _).trans_lt hN
  have hcN : 2 ≤ c * (N : ℝ) := by
    have := (div_lt_iff₀ hc).mp hN1
    linarith
  let z : ℤ × ℤ := ((N ^ 2 : ℕ), 0)
  have hz_bound := hC z
  dsimp [b, z] at hz_bound
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hz_bound
  simp only [← Nat.cast_pow, Int.natAbs_natCast] at hz_bound
  have hsqrt : Real.sqrt ((N ^ 2 : ℕ) : ℝ) = (N : ℝ) := by
    push_cast
    exact Real.sqrt_sq (Nat.cast_nonneg N)
  rw [hsqrt, ← Real.exp_add] at hz_bound
  have hexp_ge : (N : ℝ) ≤ c * ((N ^ 2 : ℕ) : ℝ) + -(N : ℝ) := by
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hlt : C < Real.exp (c * ((N ^ 2 : ℕ) : ℝ) + -(N : ℝ)) := by
    calc C < (N : ℝ) := hN2
      _ < (N : ℝ) + 1 := by linarith
      _ ≤ Real.exp (N : ℝ) := Real.add_one_le_exp (N : ℝ)
      _ ≤ Real.exp (c * ((N ^ 2 : ℕ) : ℝ) + -(N : ℝ)) := Real.exp_le_exp.mpr hexp_ge
  linarith

private lemma density_transfer
    (B : Type) [NormedAddCommGroup B] [NormedSpace ℂ B]
    (Φ : (ℤ × ℤ → ℂ) → B)
    (hΦ : ∀ a b : ℤ × ℤ → ℂ, IsL1 a → IsL1 b → ‖Φ a - Φ b‖ ≤ l1Norm (a - b))
    (S : Set (ℤ × ℤ → ℂ)) (hS : IsL1Dense S)
    (a : ℤ × ℤ → ℂ) (ha : IsL1 a) (ε : ℝ) (hε : 0 < ε) :
    ∃ s ∈ S, ‖Φ a - Φ s‖ < ε := by
  obtain ⟨s, hs, hsl1, hlt⟩ := hS a ha ε hε
  exact ⟨s, hs, (hΦ a s ha hsl1).trans_lt hlt⟩

end OMA.P_mo_383216

theorem OMA.solution : type_of% @OMA.S_mo_383216.main := fun θ =>
  ⟨OMA.P_mo_383216.A_smooth_closed θ,
   OMA.P_mo_383216.A_hol_closed θ,
   OMA.P_mo_383216.A_alg_closed θ,
   OMA.P_mo_383216.deltas_leibniz θ,
   OMA.P_mo_383216.deltas_star θ,
   OMA.P_mo_383216.A_alg_ssubset_A_hol,
   OMA.P_mo_383216.A_hol_ssubset_A_smooth,
   OMA.P_mo_383216.density_transfer⟩
