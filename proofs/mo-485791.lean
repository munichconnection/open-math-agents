import OMAStatements.S_mo_485791

/-! Two-sided bounds on the expected number of balls of radius 1/j needed to
cover the unit circle, for all starting indices m > 1. The elementary lower
bound uses circle volume. The upper bound uses adaptive dyadic cells and the
independence of blocks of centers. The finiteness-only statement previously
formalized by romechenko in #112416 motivated the definition; here both bounds
requested by the source are certified.
Source: https://mathoverflow.net/questions/485791
-/


open MeasureTheory
open scoped ENNReal BigOperators

namespace FelixCircle

local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩

noncomputable abbrev seqLaw : Measure (ℕ → UnitAddCircle) :=
  Measure.infinitePi (fun _ : ℕ => (volume : Measure UnitAddCircle))

def misses (y : UnitAddCircle) (j : ℕ) : Set UnitAddCircle :=
  (Metric.closedBall y (3/(4*(j:ℝ))))ᶜ

def bad (m k : ℕ) (y : UnitAddCircle) : Set (ℕ → UnitAddCircle) :=
  Set.pi (Finset.Ico m (m*2^(k+1)) : Finset ℕ) (misses y)

theorem measurable_bad (m k : ℕ) (y : UnitAddCircle) : MeasurableSet (bad m k y) := by
  exact MeasurableSet.pi (Finset.Ico m (m*2^(k+1))).countable_toSet
    (fun _ _ => measurableSet_closedBall.compl)

theorem good_iff {m k : ℕ} {y : UnitAddCircle} {x : ℕ → UnitAddCircle} :
    x ∉ bad m k y ↔ ∃ j, m ≤ j ∧ j < m*2^(k+1) ∧ dist (x j) y ≤ 3/(4*(j:ℝ)) := by
  classical
  simp [bad, Set.mem_pi, misses, Metric.mem_closedBall, not_forall]

private theorem miss_mass (y : UnitAddCircle) {j : ℕ} (hj : 2 ≤ j) :
    volume (misses y j) = ENNReal.ofReal (1 - 3 / (2*(j:ℝ))) := by
  have hj' : (2:ℝ) ≤ j := by exact_mod_cast hj
  have hs : 2 * (3 / (4*(j:ℝ))) ≤ 1 := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    linarith
  rw [misses, measure_compl measurableSet_closedBall (measure_ne_top _ _),
    AddCircle.volume_closedBall, min_eq_right hs]
  rw [show (2:ℝ) * (3 / (4*(j:ℝ))) = 3/(2*j) by ring, measure_univ]
  rw [ENNReal.ofReal_sub 1 (by positivity)]
  simp

noncomputable def decay : ℝ := Real.exp (-(3/4 : ℝ))

theorem decay_nonneg : 0 ≤ decay := (Real.exp_pos _).le

theorem decay_small : 2*decay < 1 := by
  have h := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  rw [decay, Real.exp_neg, mul_inv_lt_iff₀ (Real.exp_pos _)]
  linarith

private theorem block_mass (y : UnitAddCircle) {M : ℕ} (hM : 2 ≤ M) :
    (∏ j ∈ Finset.Ico M (2*M), volume (misses y j)) ≤ ENNReal.ofReal decay := by
  have hm : (2:ℝ) ≤ M := by exact_mod_cast hM
  have hm0 : 0 < (M:ℝ) := by linarith
  let c := Real.exp (-(3/(4*(M:ℝ))))
  have bound (j : ℕ) (hj : j ∈ Finset.Ico M (2*M)) : volume (misses y j) ≤ ENNReal.ofReal c := by
    obtain ⟨lo,hi⟩ := Finset.mem_Ico.mp hj
    rw [miss_mass y (hM.trans lo)]
    apply ENNReal.ofReal_le_ofReal
    have hjpos : (0:ℝ) < j := by exact_mod_cast (by omega : 0<j)
    have hju : (j:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast (Nat.le_of_lt hi)
    calc
      1-3/(2*(j:ℝ)) ≤ 1-3/(4*(M:ℝ)) := by
        apply sub_le_sub_left
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
      _ ≤ c := by simpa [c, sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(3/(4*(M:ℝ))))
  calc
    _ ≤ ∏ _j ∈ Finset.Ico M (2*M), ENNReal.ofReal c := Finset.prod_le_prod' bound
    _ = ENNReal.ofReal decay := by
      rw [Finset.prod_const, Nat.card_Ico, show 2*M-M=M by omega,
        ← ENNReal.ofReal_pow (by exact (Real.exp_pos _).le : 0 ≤ c), decay]
      congr 1
      dsimp [c]
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp

theorem bad_bound (m : ℕ) (hm : 2 ≤ m) (k : ℕ) (y : UnitAddCircle) :
    seqLaw (bad m k y) ≤ ENNReal.ofReal (decay^(k+1)) := by
  rw [bad, seqLaw, Measure.infinitePi_pi _ (t := misses y) (fun _ _ => measurableSet_closedBall.compl)]
  induction k with
  | zero =>
    simpa [Nat.mul_comm] using block_mass y hm
  | succ k ih =>
    let M := m*2^(k+1)
    have h0 : 1 ≤ (2:ℕ)^(k+1) := Nat.one_le_pow _ _ (by decide)
    have hmM : m ≤ M := by simpa [M] using Nat.mul_le_mul_left m h0
    have hstep : m*2^(k+1+1) = 2*M := by dsimp [M]; ring
    rw [hstep, ← Finset.prod_Ico_consecutive _ hmM (by omega)]
    calc
      _ ≤ ENNReal.ofReal (decay^(k+1)) * ENNReal.ofReal decay :=
        mul_le_mul' ih (block_mass y (hm.trans hmM))
      _ = _ := by rw [← ENNReal.ofReal_mul (pow_nonneg decay_nonneg _), pow_succ decay (k+1)]

end FelixCircle


open Finset Set
open scoped BigOperators

namespace FelixCircle

noncomputable def pivot (B k i : ℕ) : UnitAddCircle := ((i : ℝ) / (B * 2^k : ℕ) : ℝ)

def cell (B k i : ℕ) : Set UnitAddCircle :=
  ((↑) : ℝ → UnitAddCircle) '' Icc ((i : ℝ) / (B * 2^k : ℕ))
    (((i : ℝ)+1) / (B * 2^k : ℕ))

theorem cell_dist {B k i : ℕ} {t : UnitAddCircle} (ht : t ∈ cell B k i) :
    dist t (pivot B k i) ≤ 1 / (B * 2^k : ℕ) := by
  obtain ⟨u,hu,rfl⟩ := ht
  let a : ℝ := (i : ℝ) / (B * 2^k : ℕ)
  change dist (u : UnitAddCircle) (a : UnitAddCircle) ≤ _
  rw [dist_eq_norm, ← AddCircle.coe_sub]
  refine (QuotientAddGroup.norm_mk_le_norm (m := u-a)).trans ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hu.1)]
  linarith [show u ≤ ((i:ℝ) / (B*2^k:ℕ)) + 1 / (B*2^k:ℕ) by simpa [add_div] using hu.2]

noncomputable def badCells (B : ℕ) (good : ℕ → ℕ → Prop) (k : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (B*2^k)).filter (fun i => ¬good k i)

private theorem starting {B : ℕ} (hB : 0 < B) (t : UnitAddCircle) :
    ∃ i < B, t ∈ cell B 0 i := by
  have h := AddCircle.coe_image_Ico_eq (1 : ℝ) 0
  have ht : t ∈ ((↑) : ℝ → UnitAddCircle) '' Ico 0 (0+1) := h ▸ mem_univ t
  obtain ⟨u,hu,rfl⟩ := ht
  have hu' : u < 1 := by simpa using hu.2
  have hb : 0 < (B : ℝ) := by exact_mod_cast hB
  let i := ⌊u * B⌋₊
  have hum : 0 ≤ u*(B:ℝ) := mul_nonneg hu.1 hb.le
  have hi : i < B := (Nat.floor_lt hum).2 (by simpa using mul_lt_mul_of_pos_right hu' hb)
  refine ⟨i, hi, u, ?_, rfl⟩
  simp only [pow_zero,mul_one,Set.mem_Icc]
  exact ⟨(div_le_iff₀ hb).2 (Nat.floor_le hum),
    (le_div_iff₀ hb).2 (Nat.lt_floor_add_one _).le⟩

private theorem split_cell {B k i : ℕ} (hB : 0<B) {t : UnitAddCircle} (ht : t ∈ cell B k i) :
    t ∈ cell B (k+1) (2*i) ∨ t ∈ cell B (k+1) (2*i+1) := by
  obtain ⟨u,hu,rfl⟩ := ht
  let N := B*2^k
  have hp : (0:ℝ) < (N : ℝ) := by dsimp [N]; positivity
  have hp' : (0:ℝ)< (N : ℝ)*2 := by positivity
  have he : B*2^(k+1)=N*2 := by simp [N,pow_succ,Nat.mul_assoc]
  change (i:ℝ)/(N:ℝ) ≤ u ∧ u ≤ ((i:ℝ)+1)/(N:ℝ) at hu
  have hu0 := (div_le_iff₀ hp).mp hu.1
  have hu1 := (le_div_iff₀ hp).mp hu.2
  by_cases hm : u*((N:ℝ)*2) ≤ 2*(i:ℝ)+1
  · left
    refine ⟨u, ⟨?_,?_⟩,rfl⟩ <;> rw [he, Nat.cast_mul,Nat.cast_ofNat]
    · push_cast
      apply (div_le_iff₀ hp').2
      linarith
    · push_cast
      exact (le_div_iff₀ hp').2 hm
  · right
    refine ⟨u, ⟨?_,?_⟩,rfl⟩ <;> rw [he, Nat.cast_mul,Nat.cast_ofNat]
    · push_cast
      exact (div_le_iff₀ hp').2 (le_of_not_ge hm)
    · push_cast
      apply (le_div_iff₀ hp').2
      linarith

theorem finite_cover (m B K : ℕ) (x : ℕ → UnitAddCircle) (good : ℕ → ℕ → Prop)
    (hB : 0 < B)
    (cover : ∀ k i, i < B*2^k → good k i →
      ∃ j, m ≤ j ∧ cell B k i ⊆ Metric.ball (x j) (1 / (j : ℝ)))
    (last : ∀ i < B*2^K, good K i) :
    ∃ s : Finset ℕ, s.card ≤ B + 2 * ∑ k ∈ Finset.range K, (badCells B good k).card ∧
      (∀ j ∈ s, m ≤ j) ∧
      ∀ t : UnitAddCircle, ∃ j ∈ s, t ∈ Metric.ball (x j) (1 / (j : ℝ)) := by
  classical
  let Covered (s : Finset ℕ) (t : UnitAddCircle) :=
    ∃ j ∈ s, t ∈ Metric.ball (x j) (1 / (j : ℝ))
  have select (k : ℕ) (I : Finset ℕ) (hi : ∀ i ∈ I, i < B*2^k) :
      ∃ s : Finset ℕ, s.card ≤ I.card ∧ (∀ j ∈ s, m ≤ j) ∧
        ∀ i ∈ I, ∀ t ∈ cell B k i, Covered s t ∨ i ∈ badCells B good k := by
    let J := I.filter (good k)
    have hc : ∀ i ∈ J, ∃ j, m ≤ j ∧ cell B k i ⊆ Metric.ball (x j) (1 / (j : ℝ)) := by
      intro i h
      obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp h
      exact cover k i (hi i h₁) h₂
    choose! pick hp hsub using hc
    refine ⟨J.image pick, Finset.card_image_le.trans (Finset.card_filter_le ..), ?_, ?_⟩
    · intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact hp i hi
    · intro i hii t ht
      by_cases hg : good k i
      · have hJ : i ∈ J := Finset.mem_filter.mpr ⟨hii,hg⟩
        exact Or.inl ⟨pick i, Finset.mem_image_of_mem _ hJ, hsub i hJ ht⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi i hii),hg⟩)
  have stage (k : ℕ) : ∃ s : Finset ℕ,
      s.card ≤ B + 2 * ∑ q ∈ Finset.range k, (badCells B good q).card ∧
      (∀ j ∈ s, m ≤ j) ∧
      ∀ t : UnitAddCircle, Covered s t ∨ ∃ i ∈ badCells B good k, t ∈ cell B k i := by
    induction k with
    | zero =>
      obtain ⟨s,hsc,hs,h⟩ := select 0 (Finset.range B) (by simp)
      refine ⟨s,by simpa using hsc,hs,?_⟩
      intro t
      obtain ⟨i,hi,ht⟩ := starting hB t
      exact (h i (Finset.mem_range.mpr hi) t ht).imp_right fun hbad => ⟨i,hbad,ht⟩
    | succ k ih =>
      obtain ⟨s,hsc,hs,h⟩ := ih
      let D := badCells B good k
      let I := D.image (fun i => 2*i) ∪ D.image (fun i => 2*i+1)
      have bound (i : ℕ) (hi : i ∈ D) : i < B*2^k :=
        Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hb' : B*2^(k+1)=(B*2^k)*2 := by rw [pow_succ,Nat.mul_assoc]
      have hi : ∀ i ∈ I, i < B*2^(k+1) := by
        intro i hii
        rw [hb']
        rcases Finset.mem_union.mp hii with he|he
        all_goals obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
        all_goals have := bound a ha; omega
      obtain ⟨v,hvc,hv,hv'⟩ := select (k+1) I hi
      have hD : I.card ≤ 2*D.card := by
        calc
          I.card ≤ (D.image (fun i => 2*i)).card + (D.image (fun i => 2*i+1)).card :=
            Finset.card_union_le _ _
          _ ≤ D.card + D.card := Nat.add_le_add Finset.card_image_le Finset.card_image_le
          _ = 2*D.card := (two_mul _).symm
      refine ⟨s ∪ v, ?_,fun j hj => (Finset.mem_union.mp hj).elim (hs j) (hv j),?_⟩
      · rw [Finset.sum_range_succ, Nat.mul_add]
        have := @Finset.card_union_le ℕ _ s v
        change I.card ≤ 2 * (badCells B good k).card at hD
        omega
      · intro t
        rcases h t with ⟨j,hj,hcov⟩|⟨i,hid,hit⟩
        · exact Or.inl ⟨j,Finset.mem_union_left _ hj,hcov⟩
        · have child (j : ℕ) (hj : j ∈ I) (hjt : t ∈ cell B (k+1) j) :
              Covered (s ∪ v) t ∨ ∃ q ∈ badCells B good (k+1), t ∈ cell B (k+1) q := by
            rcases hv' j hj t hjt with ⟨a,ha,hat⟩|hb
            · exact Or.inl ⟨a,Finset.mem_union_right _ ha,hat⟩
            · exact Or.inr ⟨j,hb,hjt⟩
          rcases split_cell hB hit with h₁|h₂
          · exact child _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hid)) h₁
          · exact child _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hid)) h₂
  obtain ⟨s,hsc,hs,h⟩ := stage K
  refine ⟨s,hsc,hs,fun t => (h t).resolve_right ?_⟩
  rintro ⟨i,hi,_⟩
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hi
  exact h₂ (last i (Finset.mem_range.mp h₁))

theorem cell_subset_ball {m k i j : ℕ} {z : UnitAddCircle} (hj : 0 < j)
    (hupper : j < m * 2^(k+1)) (hz : dist z (pivot (16*m) k i) ≤ 3 / (4*(j:ℝ))) :
    cell (16*m) k i ⊆ Metric.ball z (1 / (j:ℝ)) := by
  have hu : j < (m*2^k)*2 := by simpa [pow_succ,Nat.mul_assoc] using hupper
  have hn : 4*j < 16*m*2^k := by rw [Nat.mul_assoc]; omega
  have hD : 0 < 16*m*2^k := by omega
  have hjr : (0:ℝ) < j := by exact_mod_cast hj
  have hDr : (0:ℝ) < (16*m*2^k:ℕ) := by exact_mod_cast hD
  have hnr : 4*(j:ℝ) < ((16*m*2^k:ℕ):ℝ) := by exact_mod_cast hn
  have hlen : 1 / ((16*m*2^k:ℕ):ℝ) < 1 / (4*(j:ℝ)) :=
    one_div_lt_one_div_of_lt (by positivity) hnr
  intro t ht
  rw [Metric.mem_ball]
  calc
    dist t z ≤ dist t (pivot (16*m) k i) + dist (pivot (16*m) k i) z := dist_triangle _ _ _
    _ ≤ 1 / ((16*m*2^k:ℕ):ℝ) + 3/(4*(j:ℝ)) := add_le_add (cell_dist ht) (dist_comm z _ ▸ hz)
    _ < 1/(4*(j:ℝ)) + 3/(4*(j:ℝ)) := by linarith
    _ = 1/(j:ℝ) := by field_simp; ring

end FelixCircle


open MeasureTheory
open scoped ENNReal BigOperators

namespace FelixCircle

noncomputable def countBad {Ω : Type*} (B : ℕ) (E : ℕ → ℕ → Set Ω) (k : ℕ)
    (x : Ω) : ℕ := by
  classical
  exact ((Finset.range (B*2^k)).filter (fun i => x ∈ E k i)).card

end FelixCircle


open MeasureTheory
open scoped ENNReal BigOperators

namespace FelixCircle

theorem quantitative_expectation {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (h : Ω → ℝ≥0∞) (B : ℕ) (E : ℕ → ℕ → Set Ω)
    (q : ℝ) (hq : 0 ≤ q) (hq' : 2*q < 1)
    (hm : ∀ k i, i < B*2^k → MeasurableSet (E k i))
    (hp : ∀ k i, i < B*2^k → μ (E k i) ≤ ENNReal.ofReal (q^(k+1)))
    (hd : ∀ x K, countBad B E K x = 0 →
      h x ≤ ((B + 2 * ∑ k ∈ Finset.range K, countBad B E k x : ℕ) : ℝ≥0∞)) :
    ∫⁻ x, h x ∂μ ≤ (B : ℝ≥0∞) + 2 * ENNReal.ofReal ((B:ℝ)*q/(1-2*q)) := by
  classical
  let val (k : ℕ) (x : Ω) : ℝ≥0∞ :=
    ∑ i ∈ Finset.range (B*2^k), (E k i).indicator 1 x
  have eqv (k : ℕ) (x : Ω) : val k x = countBad B E k x := by
    simp [val, countBad, Set.indicator_apply]
  have vm (k : ℕ) : Measurable (val k) := by
    exact Finset.measurable_fun_sum _ (fun i hi =>
      (measurable_const.indicator (hm k i (Finset.mem_range.mp hi))))
  have vl (k : ℕ) : ∫⁻ x, val k x ∂μ ≤
      ENNReal.ofReal (((B : ℝ)*q) * (2*q)^k) := by
    change (∫⁻ x, ∑ i ∈ Finset.range (B*2^k), (E k i).indicator 1 x ∂μ) ≤ _
    rw [lintegral_finsetSum (f := fun i => (E k i).indicator (1 : Ω → ℝ≥0∞)) _ (fun i hi =>
      measurable_const.indicator (hm k i (Finset.mem_range.mp hi)))]
    calc
      _ ≤ ∑ _i ∈ Finset.range (B*2^k), ENNReal.ofReal (q^(k+1)) := by
        exact Finset.sum_le_sum fun i hi =>
          (lintegral_indicator_one_le (E k i)).trans (hp k i (Finset.mem_range.mp hi))
      _ = _ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        rw [show ((B : ℝ)*q) * (2*q)^k = (B*2^k : ℕ) * q^(k+1) by
          push_cast; rw [mul_pow, pow_succ]; ring]
        rw [ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ (B*2^k : ℕ))]
        simp
  let total (x : Ω) := ∑' k, val k x
  have tm : Measurable total := Measurable.tsum vm
  have tsb : (∫⁻ x, total x ∂μ) ≤ ENNReal.ofReal ((B:ℝ)*q/(1-2*q)) := by
    change (∫⁻ x, ∑' k, val k x ∂μ) ≤ _
    rw [lintegral_tsum (fun k => (vm k).aemeasurable)]
    refine (ENNReal.tsum_le_tsum vl).trans_eq ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by positivity) hq').mul_left _)]
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hq', div_eq_mul_inv]
  have ts := tsb.trans_lt ENNReal.ofReal_lt_top
  have major : ∀ᵐ x ∂μ, h x ≤ (B : ℝ≥0∞) + 2 * total x := by
    filter_upwards [ae_lt_top tm ts.ne] with x hx
    have has_empty : ∃ K, countBad B E K x = 0 := by
      by_contra! hk
      have le_one (k : ℕ) : (1 : ℝ≥0∞) ≤ val k x := by
        rw [eqv]
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (hk k)
      have hw := ENNReal.tsum_le_tsum le_one
      rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero] at hw
      exact hx.not_ge hw
    obtain ⟨K, hK⟩ := has_empty
    refine (hd x K hK).trans ?_
    push_cast
    gcongr
    simpa only [total, eqv] using ENNReal.sum_le_tsum (f := fun k => val k x) (Finset.range K)
  refine (lintegral_mono_ae major).trans ?_
  rw [lintegral_add_left measurable_const, lintegral_const_mul _ tm]
  simp only [lintegral_const, measure_univ, mul_one]
  gcongr

end FelixCircle


open MeasureTheory Set
open scoped ENNReal BigOperators
namespace FelixCircle

noncomputable def coveringSize (m : ℕ) (x : ℕ → UnitAddCircle) : ℝ≥0∞ :=
  sInf {a : ℝ≥0∞ | ∃ s : Finset ℕ, a = s.card ∧ (∀ j ∈ s, m ≤ j) ∧
    ∀ t : UnitAddCircle, ∃ j ∈ s, t ∈ Metric.ball (x j) (1 / (j : ℝ))}

theorem size_lower (m : ℕ) (hm : 1 < m) (x : ℕ → UnitAddCircle) :
    ENNReal.ofReal ((m:ℝ)/2) ≤ coveringSize m x := by
  classical
  have hm0 : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  apply le_sInf
  rintro a ⟨s,rfl,hs,hcov⟩
  have hu : (Set.univ : Set UnitAddCircle) ⊆
      ⋃ j ∈ s, Metric.closedBall (x j) (1/(j:ℝ)) := by
    intro t _
    obtain ⟨j,hj,ht⟩ := hcov t
    exact Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, Metric.ball_subset_closedBall ht⟩⟩
  have bound (j : ℕ) (hj : j ∈ s) :
      volume (Metric.closedBall (x j) (1 / (j:ℝ))) ≤ ENNReal.ofReal (2/(m:ℝ)) := by
    rw [AddCircle.volume_closedBall]; apply ENNReal.ofReal_le_ofReal
    refine (min_le_right _ _).trans ?_
    rw [← mul_div_assoc]; simp only [mul_one]
    exact div_le_div_of_nonneg_left (by norm_num) hm0
      (by exact_mod_cast hs j hj)
  have h : (1 : ℝ≥0∞) ≤ (s.card:ℝ≥0∞) * ENNReal.ofReal (2/(m:ℝ)) := by
    calc
      _ = volume (Set.univ : Set UnitAddCircle) := by simp [AddCircle.measure_univ]
      _ ≤ _ := measure_mono hu
      _ ≤ _ := measure_biUnion_finset_le _ _
      _ ≤ ∑ _j ∈ s, ENNReal.ofReal (2/(m:ℝ)) := Finset.sum_le_sum bound
      _ = _ := by simp
  have hr := ENNReal.toReal_mono (b := (s.card:ℝ≥0∞) * ENNReal.ofReal (2/(m:ℝ)))
    (ENNReal.mul_ne_top (by simp) ENNReal.ofReal_ne_top) h
  simp only [ENNReal.toReal_one, ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2/(m:ℝ))] at hr
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  field_simp at hr
  linarith

end FelixCircle

open MeasureTheory
open scoped ENNReal BigOperators
open FelixCircle

theorem FelixCircle.full_bounds (m : ℕ) (hm : 1 < m) :
    ENNReal.ofReal ((m:ℝ)/2) ≤ (∫⁻ x, coveringSize m x ∂seqLaw) ∧
      (∫⁻ x, coveringSize m x ∂seqLaw) ≤ ENNReal.ofReal (400*(m:ℝ)) := by
  classical
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨by simp [AddCircle.measure_univ]⟩
  let B := 16*m
  let E (k i : ℕ) := bad m k (pivot B k i)
  constructor
  · calc
      _ = ∫⁻ (_x : ℕ → UnitAddCircle), ENNReal.ofReal ((m:ℝ)/2) ∂seqLaw := by simp
      _ ≤ _ := lintegral_mono (size_lower m hm)
  have hq : decay ≤ 12/25 := by
    have hh := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (3/4:ℝ)) 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at hh
    rw [decay, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    norm_num
    linarith
  apply le_trans (b := (B:ℝ≥0∞) + 2 * ENNReal.ofReal ((B:ℝ)*(12/25)/(1-2*(12/25))))
  swap
  · rw [show (B:ℝ)*(12/25)/(1-2*(12/25)) = 12*(B:ℝ) by ring]
    rw [← ENNReal.ofReal_natCast B, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp [B]
    push_cast
    linarith
  apply quantitative_expectation seqLaw _ B E (12/25) (by norm_num) (by norm_num)
  · exact fun k i _ => measurable_bad _ _ _
  · intro k i _
    exact (bad_bound _ hm _ _).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ decay_nonneg hq _))
  intro x K hK
  let good (k i : ℕ) := x ∉ E k i
  have hc (k : ℕ) : (badCells B good k).card = countBad B E k x := by
    simp [badCells, countBad, good]
  have last (i : ℕ) (hi : i < B*2^K) : good K i := by
    intro hn
    have he : badCells B good K = ∅ := Finset.card_eq_zero.mp ((hc K).trans hK)
    have hmem : i ∈ badCells B good K := by simp [badCells, good, hi, hn]
    simp [he] at hmem
  obtain ⟨s, hcard, hs, hcover⟩ := finite_cover m B K x good (by dsimp [B]; omega) (by
    intro k i _ hg
    obtain ⟨j, hj, hup, hdist⟩ := good_iff.mp hg
    exact ⟨j, hj, cell_subset_ball (by omega) hup hdist⟩) last
  apply le_trans (b := (s.card : ℝ≥0∞))
  · apply sInf_le
    exact ⟨s, rfl, hs, hcover⟩
  exact_mod_cast (by simpa only [hc] using hcard : s.card ≤ B + 2 * ∑ k ∈ Finset.range K, countBad B E k x)

theorem OMA.solution : type_of% @OMA.S_mo_485791.main  := by
  intro m hm
  exact lt_of_le_of_lt (FelixCircle.full_bounds m hm).2 ENNReal.ofReal_lt_top
