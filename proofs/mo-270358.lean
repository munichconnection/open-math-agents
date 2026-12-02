import OMAStatements.S_mo_270358

-- Problem: mo-270358 (statement written in this run, statements/mo-270358.lean)
-- Credit: @julianibarz

namespace OMA
namespace PulseOverlap

open Set MeasureTheory S_mo_270358
open scoped ENNReal

private def windowSet (u : Window) : Set ℝ :=
  Icc u.left u.right

private theorem fullPulse {p : ℝ} (hp : 0 < p) (z : ℝ) : pulse p p z := by
  have hleft := (le_div_iff₀ hp).mp (Int.floor_le (z / p))
  have hright := (div_lt_iff₀ hp).mp (Int.lt_floor_add_one (z / p))
  refine ⟨⌊z / p⌋, hleft, ?_⟩
  rw [add_mul, one_mul] at hright
  exact hright.le

private theorem window_bounds {w p R : ℝ} (hp : 0 < p)
    {u : Window} (hu : u ∈ windows w p R) : 0 ≤ u.left ∧ u.right ≤ R := by
  by_cases h : w = p
  · simp [windows, h] at hu
    subst u
    exact ⟨le_rfl, le_rfl⟩
  · rw [windows, if_neg h] at hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    exact ⟨mul_nonneg (Nat.cast_nonneg i) hp.le, min_le_left _ _⟩

private theorem window_on {w p R : ℝ} (hp : 0 < p)
    {u : Window} (hu : u ∈ windows w p R) {z : ℝ} (hz : z ∈ windowSet u) :
    pulse w p z := by
  by_cases h : w = p
  · subst w
    exact fullPulse hp z
  · rw [windows, if_neg h] at hu
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hu
    refine ⟨(i : ℤ), ?_, ?_⟩
    · simpa only [Int.cast_natCast] using hz.1
    · have hz' : z ≤ min R ((i : ℝ) * p + w) := hz.2
      simpa only [Int.cast_natCast] using le_trans hz' (min_le_right _ _)

private theorem on_segment_in_window {w p R x y : ℝ} (hp : 0 < p) (hw : w ≤ p)
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ R) (hon : ∀ z ∈ Icc x y, pulse w p z) :
    ∃ u ∈ windows w p R, u.left ≤ x ∧ y ≤ u.right := by
  by_cases h : w = p
  · exact ⟨⟨0, R⟩, by simp [windows, h], hx, hy⟩
  · have hwp : w < p := lt_of_le_of_ne hw h
    obtain ⟨j, hjx, hxj⟩ := hon x ⟨le_rfl, hxy⟩
    have hj : 0 ≤ j := by
      by_contra! hj
      have hj' : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
      have := mul_le_mul_of_nonneg_right hj' hp.le
      linarith
    -- A segment continuing beyond this pulse would meet the gap before the next one.
    have hyj : y ≤ (j : ℝ) * p + w := by
      by_contra! hyj
      let r := (j : ℝ) * p + w
      let s := ((j : ℝ) + 1) * p
      have hrs : r < s := by dsimp [r, s]; linarith
      obtain ⟨z, hrz, hzs⟩ := exists_between (lt_min hyj hrs)
      obtain ⟨i, hiz, hzi⟩ := hon z
        ⟨hxj.trans hrz.le, (lt_min_iff.mp hzs).1.le⟩
      by_cases hij : i ≤ j
      · have hij' : (i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hij
        have := mul_le_mul_of_nonneg_right hij' hp.le
        linarith
      · have hji : (j : ℝ) + 1 ≤ (i : ℝ) := by
          exact_mod_cast (show j + 1 ≤ i by omega)
        have := mul_le_mul_of_nonneg_right hji hp.le
        have hznext : z < ((j : ℝ) + 1) * p := (lt_min_iff.mp hzs).2
        linarith
    let n := j.toNat
    have hn : (n : ℝ) = (j : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hj
    refine ⟨⟨(n : ℝ) * p, min R ((n : ℝ) * p + w)⟩, ?_, ?_, ?_⟩
    · rw [windows, if_neg h]
      apply List.mem_map.mpr
      refine ⟨n, List.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor ?_)), rfl⟩
      rw [le_div_iff₀ hp, hn]
      exact hjx.trans (hxy.trans hy)
    · simpa only [hn] using hjx
    · exact le_min hy (by simpa only [hn] using hyj)

private def windowUnion (l : List Window) : Set ℝ :=
  {r | ∃ u ∈ l, r ∈ windowSet u}

private theorem mem_phases {K r : ℝ} {u v : Window} :
    r ∈ windowSet (phases K u v) ↔
      ∃ x : ℝ, v.left ≤ x ∧ x + K ≤ v.right ∧
        u.left ≤ x + r ∧ x + K + r ≤ u.right := by
  by_cases h : u.left + K ≤ u.right ∧ v.left + K ≤ v.right
  · rw [phases, if_pos h]
    change (u.left - v.right + K ≤ r ∧ r ≤ u.right - v.left - K) ↔ _
    constructor
    · rintro ⟨hrl, hrr⟩
      -- Start at the later of the two left endpoints in the original coordinates.
      let x := max v.left (u.left - r)
      have hvl : v.left ≤ x := le_max_left _ _
      have hul : u.left - r ≤ x := le_max_right _ _
      have hvr : x ≤ v.right - K := max_le (by linarith [h.2]) (by linarith)
      have hur : x ≤ u.right - K - r := max_le (by linarith) (by linarith [h.1])
      exact ⟨x, hvl, by linarith, by linarith, by linarith⟩
    · rintro ⟨x, hvl, hvr, hul, hur⟩
      exact ⟨by linarith, by linarith⟩
  · rw [phases, if_neg h]
    change (1 ≤ r ∧ r ≤ 0) ↔ _
    constructor
    · rintro ⟨hrl, hrr⟩
      linarith
    · rintro ⟨x, hvl, hvr, hul, hur⟩
      exact (h ⟨by linarith, by linarith⟩).elim

private noncomputable def phaseWindows (k a b T S : ℝ) : List Window :=
  (windows a T (2 * T)).flatMap fun u =>
    (windows b S T).map fun v => phases (max k 0) u v

private theorem mem_phaseWindows {k a b T S r : ℝ} :
    r ∈ windowUnion (phaseWindows k a b T S) ↔
      ∃ u ∈ windows a T (2 * T), ∃ v ∈ windows b S T,
        r ∈ windowSet (phases (max k 0) u v) := by
  constructor
  · rintro ⟨d, hd, hr⟩
    obtain ⟨u, hu, hd⟩ := List.mem_flatMap.mp hd
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hd
    exact ⟨u, hu, v, hv, hr⟩
  · rintro ⟨u, hu, v, hv, hr⟩
    exact ⟨_, List.mem_flatMap.mpr ⟨u, hu, List.mem_map.mpr ⟨v, hv, rfl⟩⟩, hr⟩

private theorem favourable_eq {k a b T S : ℝ} (hT : 0 < T) (hS : 0 < S)
    (ha : a ≤ T) (hb : b ≤ S) :
    favourable k a b T S = windowSet ⟨0, T⟩ ∩ windowUnion (phaseWindows k a b T S) := by
  ext r
  constructor
  · rintro ⟨hr, x, y, hx, hxy, hy, hlen, hon⟩
    refine ⟨hr, mem_phaseWindows.mpr ?_⟩
    have hshift : ∀ z ∈ Icc (x + r) (y + r), pulse a T z := by
      intro z hz
      have hzr : z - r ∈ Icc x y := ⟨by linarith [hz.1], by linarith [hz.2]⟩
      simpa only [sub_add_cancel] using (hon (z - r) hzr).1
    obtain ⟨u, hu, hul, hur⟩ := on_segment_in_window (R := 2 * T) hT ha
      (add_nonneg hx hr.1) (add_le_add_left hxy r) (by linarith [hr.2]) hshift
    obtain ⟨v, hv, hvl, hvr⟩ := on_segment_in_window hS hb hx hxy hy
      (fun z hz => (hon z hz).2)
    have hK : max k 0 ≤ y - x := max_le hlen (sub_nonneg.mpr hxy)
    exact ⟨u, hu, v, hv, mem_phases.mpr ⟨x, hvl, by linarith, hul, by linarith⟩⟩
  · rintro ⟨hr, hc⟩
    obtain ⟨u, hu, v, hv, hd⟩ := mem_phaseWindows.mp hc
    obtain ⟨x, hvl, hvr, hul, hur⟩ := mem_phases.mp hd
    obtain ⟨hv0, hvT⟩ := window_bounds hS hv
    refine ⟨hr, x, x + max k 0, hv0.trans hvl, ?_, hvr.trans hvT, ?_, ?_⟩
    · linarith [le_max_right k (0 : ℝ)]
    · linarith [le_max_left k (0 : ℝ)]
    · intro z hz
      exact ⟨window_on hT hu ⟨by linarith [hz.1], by linarith [hz.2]⟩,
        window_on hS hv ⟨hvl.trans hz.1, hz.2.trans hvr⟩⟩

private theorem windowUnion_cons (u : Window) (rest : List Window) :
    windowUnion (u :: rest) = windowSet u ∪ windowUnion rest := by
  ext r
  constructor
  · rintro ⟨v, hv, hr⟩
    rcases List.mem_cons.mp hv with heq | hrest
    · subst v
      exact Or.inl hr
    · exact Or.inr ⟨v, hrest, hr⟩
  · rintro (hr | ⟨v, hv, hr⟩)
    · exact ⟨u, List.mem_cons_self, hr⟩
    · exact ⟨v, List.mem_cons_of_mem u hv, hr⟩

private theorem measurable_windowUnion (l : List Window) :
    MeasurableSet (windowUnion l) := by
  induction l with
  | nil => simp [windowUnion]
  | cons u rest ih =>
      rw [windowUnion_cons]
      exact measurableSet_Icc.union ih

private theorem windowSet_meet (c u : Window) :
    windowSet (meet c u) = windowSet c ∩ windowSet u := by
  exact Icc_inter_Icc.symm

private theorem finite_window (c : Window) : volume (windowSet c) ≠ ∞ := by
  rw [windowSet, Real.volume_Icc]
  exact ENNReal.ofReal_ne_top

private theorem unionLength_eq_volume (l : List Window) (c : Window) :
    unionLength l c = volume.real (windowSet c ∩ windowUnion l) := by
  induction l generalizing c with
  | nil => simp [unionLength, windowUnion]
  | cons u rest ih =>
      have hsplit : windowSet c ∩ windowUnion (u :: rest) =
          windowSet (meet c u) ∪ (windowSet c ∩ windowUnion rest) := by
        rw [windowUnion_cons, windowSet_meet, inter_union_distrib_left]
      have hinter : windowSet (meet c u) ∩ (windowSet c ∩ windowUnion rest) =
          windowSet (meet c u) ∩ windowUnion rest := by
        rw [windowSet_meet]
        ext r
        simp only [mem_inter_iff]
        tauto
      have htail : MeasurableSet (windowSet c ∩ windowUnion rest) :=
        measurableSet_Icc.inter (measurable_windowUnion rest)
      have hadd := measureReal_union_add_inter htail (finite_window (meet c u))
        (measure_ne_top_of_subset inter_subset_left (finite_window c))
      rw [hinter] at hadd
      have hhead : max ((meet c u).right - (meet c u).left) 0 =
          volume.real (windowSet (meet c u)) := Real.volume_real_Icc.symm
      simp only [unionLength, ih, hhead, hsplit]
      linarith only [hadd]

private theorem literalPulse_iff {w p : ℝ} (hp : 0 < p) (hw0 : 0 ≤ w) (hwp : w ≤ p) :
    (∃ f : ℝ → Prop, literalPulse w p f) ↔ w = p := by
  constructor
  · rintro ⟨f, hper, hinterval⟩
    have h0 : f 0 := (hinterval 0 ⟨le_rfl, hp.le⟩).mpr ⟨le_rfl, hw0⟩
    have hp0 : f p := by
      have hper0 : f p = f 0 := by simpa only [zero_add] using hper 0
      exact hper0.symm ▸ h0
    exact hwp.antisymm ((hinterval p ⟨hp.le, le_rfl⟩).mp hp0).2
  · rintro rfl
    refine ⟨fun _ => True, fun _ => rfl, ?_⟩
    intro x hx
    exact ⟨fun _ => hx, fun _ => trivial⟩

end PulseOverlap
end OMA

open MeasureTheory OMA.S_mo_270358 OMA.PulseOverlap

theorem OMA.solution : type_of% @OMA.S_mo_270358.main := by
  intro k a b T S hT hS ha0 ha hb0 hb
  refine ⟨?_, literalPulse_iff hT ha0 ha, literalPulse_iff hS hb0 hb⟩
  change volume.real (favourable k a b T S) / T =
    unionLength (phaseWindows k a b T S) ⟨0, T⟩ / T
  rw [favourable_eq hT hS ha hb, unionLength_eq_volume]
