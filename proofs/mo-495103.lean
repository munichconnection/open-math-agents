import OMAStatements.S_mo_495103

namespace OMA.MO495103

open OMA.S_mo_495103
open scoped BigOperators ComplexConjugate ENNReal Pointwise

universe u

private theorem finset_isPLimited {𝕜 X : Type*} [RCLike 𝕜] [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] (p : ℝ≥0∞) (s : Finset X) :
    IsPLimited (𝕜 := 𝕜) p (s : Set X) := by
  intro f hf
  refine ⟨fun n ↦ ∑ x ∈ s, ‖f n x‖, Memℓp.finsetSum s (fun x _ ↦ (hf x).norm), ?_⟩
  intro x hx n
  exact Finset.single_le_sum (f := fun y ↦ ‖f n y‖) (fun y _ ↦ norm_nonneg _) hx

/-- The natural-number index set is lifted to allow any universe for the Banach space. -/
private abbrev L1 (𝕜 : Type) [RCLike 𝕜] := lp (fun _ : ULift.{u} ℕ ↦ 𝕜) 1

private noncomputable def coord (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :
    StrongDual 𝕜 (L1.{u} 𝕜) :=
  lp.evalCLM 𝕜 (fun _ : ULift.{u} ℕ ↦ 𝕜) 1 (ULift.up n)

private theorem coord_apply {𝕜 : Type} [RCLike 𝕜] (n : ℕ) (x : L1.{u} 𝕜) :
    coord.{u} 𝕜 n x = x (ULift.up n) :=
  rfl

private noncomputable def phase {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) : 𝕜 :=
  conj z / (‖z‖ : 𝕜)

private theorem norm_phase_le {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) : ‖phase z‖ ≤ 1 := by
  rw [phase, norm_div, RCLike.norm_conj, RCLike.norm_ofReal, abs_norm]
  exact div_le_one_of_le₀ le_rfl (norm_nonneg z)

private theorem phase_mul {𝕜 : Type} [RCLike 𝕜] (z : 𝕜) :
    phase z * z = (‖z‖ : 𝕜) := by
  by_cases hz : z = 0
  · simp [hz]
  · have hnorm : (‖z‖ : 𝕜) ≠ 0 := by
      exact_mod_cast norm_ne_zero_iff.mpr hz
    rw [phase, div_mul_eq_mul_div, RCLike.conj_mul, pow_two, mul_div_cancel_right₀ _ hnorm]

/-- The coordinate functionals satisfy even the bidual test for weak 1-summability. -/
private theorem coord_weak_summable {𝕜 : Type} [RCLike 𝕜]
    (Φ : StrongDual 𝕜 (StrongDual 𝕜 (L1.{u} 𝕜))) :
    Memℓp (fun n ↦ Φ (coord.{u} 𝕜 n)) 1 := by
  apply (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).2
  simp only [ENNReal.toReal_one, Real.rpow_one]
  refine summable_of_sum_le (fun n ↦ norm_nonneg _) (c := ‖Φ‖) ?_
  intro s
  let g : StrongDual 𝕜 (L1.{u} 𝕜) := ∑ n ∈ s, phase (Φ (coord.{u} 𝕜 n)) • coord.{u} 𝕜 n
  have hg : ‖g‖ ≤ 1 := by
    apply g.opNorm_le_bound zero_le_one
    intro x
    simp only [g, sum_apply, smul_apply, smul_eq_mul,
      coord_apply, one_mul]
    calc
      ‖∑ n ∈ s, phase (Φ (coord.{u} 𝕜 n)) * x (ULift.up n)‖
          ≤ ∑ n ∈ s, ‖phase (Φ (coord.{u} 𝕜 n)) * x (ULift.up n)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ s, ‖x (ULift.up n)‖ := by
        refine Finset.sum_le_sum fun n _ ↦ ?_
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (norm_phase_le _)
      _ ≤ ‖x‖ := by
        have hx := lp.hasSum_norm (p := 1) (by simp) x
        simp only [ENNReal.toReal_one, Real.rpow_one] at hx
        let lift : ℕ ↪ ULift.{u} ℕ := ⟨ULift.up, ULift.up_injective⟩
        change (∑ n ∈ s, ‖x (lift n)‖) ≤ ‖x‖
        rw [← Finset.sum_map s lift (fun i ↦ ‖x i‖)]
        exact sum_le_hasSum (s.map lift) (fun _ _ ↦ norm_nonneg _) hx
  have hvalue : Φ g = (↑(∑ n ∈ s, ‖Φ (coord.{u} 𝕜 n)‖) : 𝕜) := by
    simp only [g, map_sum, map_smul, smul_eq_mul, phase_mul]
  calc
    ∑ n ∈ s, ‖Φ (coord.{u} 𝕜 n)‖ = RCLike.re (Φ g) := by rw [hvalue, RCLike.ofReal_re]
    _ ≤ ‖Φ g‖ := RCLike.re_le_norm _
    _ ≤ ‖Φ‖ := (Φ.le_opNorm g).trans (mul_le_of_le_one_right (norm_nonneg _) hg)

private noncomputable def weight (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private noncomputable def point (𝕜 : Type) [RCLike 𝕜] (n : ℕ) : L1.{u} 𝕜 :=
  lp.single 1 (ULift.up n) (weight n : 𝕜)

private theorem point_norm (𝕜 : Type) [RCLike 𝕜] (n : ℕ) :
    ‖point.{u} 𝕜 n‖ = weight n := by
  rw [point, lp.norm_single (by simp), RCLike.norm_ofReal, abs_of_pos (weight_pos n)]

private theorem point_bounded (𝕜 : Type) [RCLike 𝕜] :
    Bornology.IsBounded (Set.range (point.{u} 𝕜)) := by
  apply (Metric.isBounded_iff_subset_closedBall (0 : L1.{u} 𝕜)).2
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right, point_norm, weight]
  exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by positivity)

private theorem point_approx (𝕜 : Type) [RCLike 𝕜] (ε : ℝ) (hε : 0 < ε) :
    ∃ Hε : Set (L1.{u} 𝕜), IsPLimited (𝕜 := 𝕜) 1 Hε ∧
      Set.range (point.{u} 𝕜) ⊆ Hε + Metric.closedBall 0 ε := by
  classical
  have ht : Filter.Tendsto weight Filter.atTop (nhds 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (ht.eventually (gt_mem_nhds hε))
  let s : Finset (L1.{u} 𝕜) := insert 0 ((Finset.range N).image (point.{u} 𝕜))
  refine ⟨(s : Set (L1.{u} 𝕜)), finset_isPLimited 1 s, ?_⟩
  rintro _ ⟨n, rfl⟩
  by_cases hn : n < N
  · refine ⟨point.{u} 𝕜 n, ?_, 0, ?_, add_zero _⟩
    · exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_range.2 hn))
    · exact Metric.mem_closedBall_self hε.le
  · refine ⟨0, Finset.mem_insert_self _ _, point.{u} 𝕜 n, ?_, zero_add _⟩
    rw [Metric.mem_closedBall, dist_zero_right, point_norm]
    exact (hN n (le_of_not_gt hn)).le

private theorem point_not_isPLimited (𝕜 : Type) [RCLike 𝕜] :
    ¬ IsPLimited (𝕜 := 𝕜) 1 (Set.range (point.{u} 𝕜)) := by
  intro h
  have hcoord : WeakStarPSummable 1 (coord.{u} 𝕜) := fun x ↦
    coord_weak_summable (NormedSpace.inclusionInDoubleDual 𝕜 (L1.{u} 𝕜) x)
  obtain ⟨α, hα, htest⟩ := h (coord.{u} 𝕜) hcoord
  have hlower (n : ℕ) : weight n ≤ α n := by
    simpa only [coord_apply, point, lp.single_apply_self, RCLike.norm_ofReal,
      abs_of_pos (weight_pos n)] using htest (point.{u} 𝕜 n) (Set.mem_range_self n) n
  have hs : Summable weight := by
    have hnorm := (memℓp_gen_iff (by simp : 0 < (1 : ℝ≥0∞).toReal)).1 hα
    simp only [ENNReal.toReal_one, Real.rpow_one] at hnorm
    exact hnorm.of_nonneg_of_le (fun n ↦ (weight_pos n).le)
      (fun n ↦ (hlower n).trans (le_abs_self (α n)))
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ)) 1).1
  change Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) at hs
  simpa only [Nat.cast_add, Nat.cast_one] using hs

end OMA.MO495103

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_495103.main) := by
  intro claim
  exact OMA.MO495103.point_not_isPLimited ℝ
    (claim ℝ (OMA.MO495103.L1 ℝ) 1 le_rfl (by simp) _
      (OMA.MO495103.point_bounded ℝ) (OMA.MO495103.point_approx ℝ))
