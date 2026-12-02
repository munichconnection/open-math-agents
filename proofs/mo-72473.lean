import OMAStatements.S_mo_72473
import Mathlib

open MeasureTheory Set OMA.S_mo_72473

private lemma int_pos {X : Type} [MeasurableSpace X] {μ : Measure X} (u : X → ℝ)
    (hm : Measurable u) (hu : Integrable u μ) : Integrable (fun x => max (u x) 0) μ := by
  refine Integrable.mono' hu.norm (hm.max measurable_const).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  simp only [Real.norm_eq_abs]
  rcases le_total (u x) 0 with h | h
  · simp [max_eq_right h]
  · simp [max_eq_left h]

private lemma int_g {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (hm : Measurable f) (hf : Integrable f μ) (c a : ℝ) :
    Integrable (fun x => max (f x - a) 0 - c * max (a - f x) 0) μ :=
  (int_pos (fun x => f x - a) (hm.sub_const a) (hf.sub (integrable_const a))).sub
    ((int_pos (fun x => a - f x) (measurable_const.sub hm)
      ((integrable_const a).sub hf)).const_mul c)

private lemma pt (c b a x : ℝ) (hba : b ≤ a) :
    -(max c 1) * (a - b) ≤ (max (x - a) 0 - c * max (a - x) 0) - (max (x - b) 0 - c * max (b - x) 0) ∧
    (max (x - a) 0 - c * max (a - x) 0) - (max (x - b) 0 - c * max (b - x) 0) ≤ -(min c 1) * (a - b) := by
  have h1 : c ≤ max c 1 := le_max_left _ _
  have h2 : (1:ℝ) ≤ max c 1 := le_max_right _ _
  have h3 : min c 1 ≤ c := min_le_left _ _
  have h4 : min c 1 ≤ 1 := min_le_right _ _
  have hab : 0 ≤ a - b := sub_nonneg.mpr hba
  rcases le_total x b with hx | hx
  · rw [max_eq_right (by linarith : x - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - x),
      max_eq_right (by linarith : x - b ≤ 0), max_eq_left (by linarith : 0 ≤ b - x)]
    have e1 := mul_le_mul_of_nonneg_right h1 hab
    have e2 := mul_le_mul_of_nonneg_right h3 hab
    constructor <;> nlinarith
  · rcases le_total x a with hxa | hxa
    · rw [max_eq_right (by linarith : x - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - x),
        max_eq_left (by linarith : 0 ≤ x - b), max_eq_right (by linarith : b - x ≤ 0)]
      have hu : 0 ≤ a - x := by linarith
      have hv : 0 ≤ x - b := by linarith
      have e1 := mul_le_mul_of_nonneg_right h1 hu
      have e2 := mul_le_mul_of_nonneg_right h2 hv
      have e3 := mul_le_mul_of_nonneg_right h3 hu
      have e4 := mul_le_mul_of_nonneg_right h4 hv
      constructor <;> nlinarith
    · rw [max_eq_left (by linarith : 0 ≤ x - a), max_eq_right (by linarith : a - x ≤ 0),
        max_eq_left (by linarith : 0 ≤ x - b), max_eq_right (by linarith : b - x ≤ 0)]
      have e1 := mul_le_mul_of_nonneg_right h2 hab
      have e2 := mul_le_mul_of_nonneg_right h4 hab
      constructor <;> nlinarith

private lemma F_diff {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (c : ℝ) (hm : Measurable f) (hf : Integrable f μ) {b a : ℝ} (hba : b ≤ a) :
    -(max c 1) * (a - b) ≤ balance μ f c a - balance μ f c b ∧
    balance μ f c a - balance μ f c b ≤ -(min c 1) * (a - b) := by
  have ha := int_g μ f hm hf c a
  have hb := int_g μ f hm hf c b
  have hd := ha.sub hb
  have hsub : balance μ f c a - balance μ f c b =
      ∫ x, ((max (f x - a) 0 - c * max (a - f x) 0) - (max (f x - b) 0 - c * max (b - f x) 0)) ∂μ := by
    unfold balance
    exact (integral_sub ha hb).symm
  have h1 : ∫ _x : X, (-(max c 1) * (a - b)) ∂μ ≤
      ∫ x, ((max (f x - a) 0 - c * max (a - f x) 0) - (max (f x - b) 0 - c * max (b - f x) 0)) ∂μ :=
    integral_mono (integrable_const _) hd (fun x => (pt c b a (f x) hba).1)
  have h2 : ∫ x, ((max (f x - a) 0 - c * max (a - f x) 0) - (max (f x - b) 0 - c * max (b - f x) 0)) ∂μ
      ≤ ∫ _x : X, (-(min c 1) * (a - b)) ∂μ :=
    integral_mono hd (integrable_const _) (fun x => (pt c b a (f x) hba).2)
  have h0 : ∫ _x : X, (-(max c 1) * (a - b)) ∂μ = -(max c 1) * (a - b) := by simp
  have h0' : ∫ _x : X, (-(min c 1) * (a - b)) ∂μ = -(min c 1) * (a - b) := by simp
  rw [h0] at h1
  rw [h0'] at h2
  exact ⟨by linarith, by linarith⟩

private lemma weight_mem {X : Type} (c : ℝ) (s : Set X) (x : X) (h : x ∈ s) :
    weight c s x = c := by simp [weight, h]

private lemma weight_nmem {X : Type} (c : ℝ) (s : Set X) (x : X) (h : x ∉ s) :
    weight c s x = 1 := by simp [weight, h]

private lemma weight_facts {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (c : ℝ) (hc : 0 < c) (hf : Integrable f μ) (s : Set X) (hs : MeasurableSet s) :
    Integrable (weight c s) μ ∧ Integrable (fun x => weight c s x * f x) μ ∧
      0 < ∫ x, weight c s x ∂μ := by
  classical
  have hpw : weight c s = s.piecewise (fun _ => c) (fun _ => 1) := by
    funext x
    by_cases hx : x ∈ s
    · simp [Set.piecewise, hx, weight_mem c s x hx]
    · simp [Set.piecewise, hx, weight_nmem c s x hx]
  have hw : Integrable (weight c s) μ := by
    rw [hpw]
    exact Integrable.piecewise hs (integrable_const c).integrableOn (integrable_const 1).integrableOn
  refine ⟨hw, ?_, ?_⟩
  · have he : (fun x => weight c s x * f x) = s.piecewise (fun x => c * f x) f := by
      funext x
      by_cases hx : x ∈ s
      · simp [Set.piecewise, hx, weight_mem c s x hx]
      · simp [Set.piecewise, hx, weight_nmem c s x hx]
    rw [he]
    exact Integrable.piecewise hs (hf.const_mul c).integrableOn hf.integrableOn
  · have hmpos : 0 < min c 1 := lt_min hc one_pos
    have h := integral_mono (integrable_const (min c 1)) hw
      (fun x => show min c 1 ≤ weight c s x from by
        by_cases hx : x ∈ s
        · rw [weight_mem c s x hx]; exact min_le_left _ _
        · rw [weight_nmem c s x hx]; exact min_le_right _ _)
    have h0 : ∫ _x : X, min c 1 ∂μ = min c 1 := by simp
    rw [h0] at h
    linarith

private lemma pw_ge (c y a w : ℝ) (hc : 1 ≤ c) (hw : w = c ∨ w = 1) :
    max (y - a) 0 - c * max (a - y) 0 ≤ w * (y - a) := by
  rcases le_total y a with h | h
  · rw [max_eq_right (by linarith : y - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - y)]
    rcases hw with rfl | rfl <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  · rw [max_eq_left (by linarith : 0 ≤ y - a), max_eq_right (by linarith : a - y ≤ 0)]
    rcases hw with rfl | rfl <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]

private lemma pw_le (c y a w : ℝ) (hc : c ≤ 1) (hw : w = c ∨ w = 1) :
    w * (y - a) ≤ max (y - a) 0 - c * max (a - y) 0 := by
  rcases le_total y a with h | h
  · rw [max_eq_right (by linarith : y - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - y)]
    rcases hw with rfl | rfl <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]
  · rw [max_eq_left (by linarith : 0 ≤ y - a), max_eq_right (by linarith : a - y ≤ 0)]
    rcases hw with rfl | rfl <;>
      nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h)]

private lemma weight_part {X : Type} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    (f : X → ℝ) (c : ℝ) (hc : 0 < c) (hm : Measurable f) (hf : Integrable f μ) (a : ℝ)
    (ha : balance μ f c a = 0) :
    (1 ≤ c → IsLeast (weightedMean μ f c '' {s | MeasurableSet s}) a) ∧
    (c ≤ 1 → IsGreatest (weightedMean μ f c '' {s | MeasurableSet s}) a) := by
  have hg := int_g μ f hm hf c a
  have hbal : ∫ x, (max (f x - a) 0 - c * max (a - f x) 0) ∂μ = 0 := ha
  have hs0 : MeasurableSet {x | f x < a} := measurableSet_lt hm measurable_const
  have hval : ∀ s : Set X, MeasurableSet s →
      ∫ x, (weight c s x * f x - a * weight c s x) ∂μ
        = (∫ x, weight c s x * f x ∂μ) - a * ∫ x, weight c s x ∂μ := by
    intro s hs
    obtain ⟨hw, hwf, -⟩ := weight_facts μ f c hc hf s hs
    rw [integral_sub hwf (hw.const_mul a), integral_const_mul]
  have hopt : weightedMean μ f c {x | f x < a} = a := by
    obtain ⟨hw, hwf, hk⟩ := weight_facts μ f c hc hf _ hs0
    have h1 : ∫ x, (max (f x - a) 0 - c * max (a - f x) 0) ∂μ
        = ∫ x, (weight c {x | f x < a} x * f x - a * weight c {x | f x < a} x) ∂μ := by
      apply integral_congr_ae
      refine ae_of_all _ (fun x => ?_)
      show max (f x - a) 0 - c * max (a - f x) 0
        = weight c {x | f x < a} x * f x - a * weight c {x | f x < a} x
      by_cases hx : f x < a
      · rw [weight_mem c {x | f x < a} x (show x ∈ {x | f x < a} from hx),
          max_eq_right (by linarith : f x - a ≤ 0), max_eq_left (by linarith : 0 ≤ a - f x)]
        ring
      · have hx' : a ≤ f x := not_lt.mp hx
        rw [weight_nmem c {x | f x < a} x (show x ∉ {x | f x < a} from hx),
          max_eq_left (by linarith : 0 ≤ f x - a), max_eq_right (by linarith : a - f x ≤ 0)]
        ring
    rw [hval _ hs0] at h1
    unfold weightedMean
    rw [div_eq_iff hk.ne']
    linarith
  have hge : 1 ≤ c → ∀ s, MeasurableSet s → a ≤ weightedMean μ f c s := by
    intro h1c s hs
    obtain ⟨hw, hwf, hk⟩ := weight_facts μ f c hc hf s hs
    have hle : ∫ x, (max (f x - a) 0 - c * max (a - f x) 0) ∂μ
        ≤ ∫ x, (weight c s x * f x - a * weight c s x) ∂μ := by
      refine integral_mono hg (hwf.sub (hw.const_mul a)) (fun x => ?_)
      have hwx : weight c s x = c ∨ weight c s x = 1 := by
        by_cases hx : x ∈ s
        · exact Or.inl (weight_mem c s x hx)
        · exact Or.inr (weight_nmem c s x hx)
      have := pw_ge c (f x) a (weight c s x) h1c hwx
      show max (f x - a) 0 - c * max (a - f x) 0 ≤ weight c s x * f x - a * weight c s x
      nlinarith [this]
    rw [hval s hs] at hle
    unfold weightedMean
    rw [le_div_iff₀ hk]
    linarith
  have hle1 : c ≤ 1 → ∀ s, MeasurableSet s → weightedMean μ f c s ≤ a := by
    intro h1c s hs
    obtain ⟨hw, hwf, hk⟩ := weight_facts μ f c hc hf s hs
    have hle : ∫ x, (weight c s x * f x - a * weight c s x) ∂μ
        ≤ ∫ x, (max (f x - a) 0 - c * max (a - f x) 0) ∂μ := by
      refine integral_mono (hwf.sub (hw.const_mul a)) hg (fun x => ?_)
      have hwx : weight c s x = c ∨ weight c s x = 1 := by
        by_cases hx : x ∈ s
        · exact Or.inl (weight_mem c s x hx)
        · exact Or.inr (weight_nmem c s x hx)
      have := pw_le c (f x) a (weight c s x) h1c hwx
      show weight c s x * f x - a * weight c s x ≤ max (f x - a) 0 - c * max (a - f x) 0
      nlinarith [this]
    rw [hval s hs] at hle
    unfold weightedMean
    rw [div_le_iff₀ hk]
    linarith
  refine ⟨fun h1c => ⟨⟨{x | f x < a}, hs0, hopt⟩, ?_⟩,
    fun h1c => ⟨⟨{x | f x < a}, hs0, hopt⟩, ?_⟩⟩
  · rintro _ ⟨s, hs, rfl⟩
    exact hge h1c s hs
  · rintro _ ⟨s, hs, rfl⟩
    exact hle1 h1c s hs

theorem OMA.solution : type_of% @OMA.S_mo_72473.main := by
  intro X inst μ hμ f c hm hf hc
  have hmpos : 0 < min c 1 := lt_min hc one_pos
  have hmne : min c 1 ≠ 0 := hmpos.ne'
  have hM0 : 0 ≤ max c 1 := le_trans zero_le_one (le_max_right _ _)
  have hm0 : 0 ≤ min c 1 := hmpos.le
  have hL : ∀ x y : ℝ, y ≤ x →
      |balance μ f c x - balance μ f c y| ≤ max c 1 * |x - y| := by
    intro x y h
    have hd := F_diff μ f c hm hf h
    have hxy : 0 ≤ x - y := sub_nonneg.mpr h
    rw [abs_of_nonneg hxy, abs_le]
    constructor
    · nlinarith [hd.1]
    · nlinarith [hd.2, mul_nonneg hm0 hxy, mul_nonneg hM0 hxy]
  have hlip : LipschitzWith ⟨max c 1, hM0⟩ (balance μ f c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    show |balance μ f c x - balance μ f c y| ≤ max c 1 * |x - y|
    rcases le_total y x with h | h
    · exact hL x y h
    · rw [abs_sub_comm (balance μ f c x), abs_sub_comm x]
      exact hL y x h
  have hcont : Continuous (balance μ f c) := hlip.continuous
  have hanti : ∀ b a : ℝ, b < a → balance μ f c a < balance μ f c b := by
    intro b a hba
    have := (F_diff μ f c hm hf hba.le).2
    nlinarith [mul_pos hmpos (sub_pos.mpr hba)]
  obtain ⟨t, ht0, hmt⟩ : ∃ t : ℝ, 0 ≤ t ∧ min c 1 * t = |balance μ f c 0| :=
    ⟨|balance μ f c 0| / min c 1, div_nonneg (abs_nonneg _) hmpos.le, by field_simp⟩
  have hmaxabs : balance μ f c 0 ≤ |balance μ f c 0| := le_abs_self _
  have hneg : -|balance μ f c 0| ≤ balance μ f c 0 := neg_abs_le _
  have hFt : balance μ f c t ≤ 0 := by
    have := (F_diff μ f c hm hf ht0).2
    nlinarith
  have hFnt : 0 ≤ balance μ f c (-t) := by
    have := (F_diff μ f c hm hf (by linarith : -t ≤ 0)).2
    nlinarith
  have h0 : (0:ℝ) ∈ Icc (balance μ f c t) (balance μ f c (-t)) := ⟨hFt, hFnt⟩
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (by linarith : -t ≤ t) hcont.continuousOn h0
  have huniq : ∀ y, balance μ f c y = 0 → y = r := by
    intro y hy
    rcases lt_trichotomy y r with h | h | h
    · have := hanti y r h
      linarith
    · exact h
    · have := hanti r y h
      linarith
  exact ⟨⟨r, hr, huniq⟩, fun a ha => weight_part μ f c hc hm hf a ha⟩
