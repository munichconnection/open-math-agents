import OMAStatements.S_arxiv_2605_04810
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open scoped ContDiff

namespace ARXIV260504810

open Filter MeasureTheory Set
open scoped Topology BigOperators ContDiff

/-! ## Part 1: Elementary exponential decay, AM-GM, and gluing smoothness at 0 -/

/-- Strict anti-monotonicity of `x ↦ x ^ z` for negative exponent `z < 0` on `(0, ∞)`. -/
lemma rpow_lt_rpow_of_neg {x y z : ℝ} (hx : 0 < x) (hxy : x < y) (hz : z < 0) :
    y ^ z < x ^ z := by
  have hy : 0 < y := lt_trans hx hxy
  rw [← neg_neg z, Real.rpow_neg hy.le, Real.rpow_neg hx.le]
  exact inv_strictAnti₀ (Real.rpow_pos_of_pos hx _) (Real.rpow_lt_rpow hx.le hxy (neg_pos.mpr hz))

/-- Polynomial-in-`t` absorbed by `exp (-c * t)` for `t ≥ 0`. -/
lemma pow_mul_exp_neg_le (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∃ C > 0, ∀ t : ℝ, 0 ≤ t → t ^ n * Real.exp (-c * t) ≤ C := by
  refine ⟨(n.factorial : ℝ) / c ^ n, by positivity, fun t ht => ?_⟩
  have h1 : (c * t) ^ n / (n.factorial : ℝ) ≤ Real.exp (c * t) :=
    Real.pow_div_factorial_le_exp (c * t) (mul_nonneg hc.le ht) n
  have hfac : (0 : ℝ) < (n.factorial : ℝ) := by positivity
  have hcn : (0 : ℝ) < c ^ n := by positivity
  have h2 : c ^ n * t ^ n ≤ (n.factorial : ℝ) * Real.exp (c * t) := by
    rw [← mul_pow, mul_comm (n.factorial : ℝ)]
    exact (div_le_iff₀ hfac).mp h1
  have h3 : t ^ n * Real.exp (-c * t) * (c ^ n * Real.exp (c * t)) = c ^ n * t ^ n := by
    have hexp : Real.exp (-c * t) * Real.exp (c * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc
      t ^ n * Real.exp (-c * t) * (c ^ n * Real.exp (c * t))
          = c ^ n * t ^ n * (Real.exp (-c * t) * Real.exp (c * t)) := by ring
      _ = c ^ n * t ^ n := by rw [hexp, mul_one]
  have h4 : t ^ n * Real.exp (-c * t) * (c ^ n * Real.exp (c * t)) ≤
      ((n.factorial : ℝ) / c ^ n) * (c ^ n * Real.exp (c * t)) := by
    rw [h3]
    have : ((n.factorial : ℝ) / c ^ n) * (c ^ n * Real.exp (c * t)) =
        (n.factorial : ℝ) * Real.exp (c * t) := by
      field_simp
    linarith
  exact le_of_mul_le_mul_right h4 (mul_pos hcn (Real.exp_pos _))

/-- Absorb `(1 + x⁻¹)^m` into half of `exp (-c * x^(-α))` for `α ≥ 1/5` and `x ∈ (0, 1]`. -/
lemma inv_pow_mul_exp_neg_rpow_le (c α : ℝ) (hc : 0 < c) (hα : (1 / 5 : ℝ) ≤ α) (m : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      (1 + x⁻¹) ^ m * Real.exp (-c * x ^ (-α)) ≤ C * Real.exp (-(c / 2) * x ^ (-α)) := by
  obtain ⟨C₀, hC₀, hbound⟩ := pow_mul_exp_neg_le (c / 2) (by linarith) (5 * m)
  refine ⟨2 ^ m * C₀, by positivity, fun x hx hx1 => ?_⟩
  have h1 : 1 + x⁻¹ ≤ 2 * x⁻¹ := by
    have : (1 : ℝ) ≤ x⁻¹ := (one_le_inv₀ hx).mpr hx1
    linarith
  have hpow : (1 + x⁻¹) ^ m ≤ 2 ^ m * (x⁻¹) ^ m := by
    calc (1 + x⁻¹) ^ m ≤ (2 * x⁻¹) ^ m := pow_le_pow_left₀ (by positivity) h1 m
      _ = 2 ^ m * (x⁻¹) ^ m := mul_pow 2 x⁻¹ m
  have hy_ge1 : (1 : ℝ) ≤ x ^ (-α) := by
    rw [Real.rpow_neg hx.le, one_le_inv₀ (Real.rpow_pos_of_pos hx α)]
    exact Real.rpow_le_one hx.le hx1 (by linarith)
  have hinv_le : (x⁻¹) ^ m ≤ (x ^ (-α)) ^ (5 * m) := by
    have hx15 : x⁻¹ ≤ (x ^ (-α)) ^ (5 : ℕ) := by
      rw [← Real.rpow_natCast (x ^ (-α)) 5, ← Real.rpow_mul hx.le]
      have h1' : x⁻¹ = x ^ (-(1 : ℝ)) := (Real.rpow_neg_one x).symm
      rw [h1']
      exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by push_cast; linarith)
    calc (x⁻¹) ^ m ≤ ((x ^ (-α)) ^ 5) ^ m := pow_le_pow_left₀ (by positivity) hx15 m
      _ = (x ^ (-α)) ^ (5 * m) := by rw [← pow_mul]
  have hmul : (x ^ (-α)) ^ (5 * m) * Real.exp (-(c / 2) * x ^ (-α)) ≤ C₀ :=
    hbound (x ^ (-α)) (by linarith)
  have hexp_split : Real.exp (-c * x ^ (-α)) =
      Real.exp (-(c / 2) * x ^ (-α)) * Real.exp (-(c / 2) * x ^ (-α)) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_split]
  calc
    (1 + x⁻¹) ^ m * (Real.exp (-(c / 2) * x ^ (-α)) * Real.exp (-(c / 2) * x ^ (-α)))
        ≤ (2 ^ m * (x ^ (-α)) ^ (5 * m)) *
            (Real.exp (-(c / 2) * x ^ (-α)) * Real.exp (-(c / 2) * x ^ (-α))) := by
          apply mul_le_mul_of_nonneg_right (le_trans hpow (mul_le_mul_of_nonneg_left hinv_le (by positivity)))
          positivity
    _ = 2 ^ m * ((x ^ (-α)) ^ (5 * m) * Real.exp (-(c / 2) * x ^ (-α))) *
          Real.exp (-(c / 2) * x ^ (-α)) := by ring
    _ ≤ 2 ^ m * C₀ * Real.exp (-(c / 2) * x ^ (-α)) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left hmul (by positivity)

/-- Weighted 5-term AM-GM: `a^5 + 4 b^5 ≥ 5 a b^4` for `a, b ≥ 0`. -/
lemma amgm_five {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    5 * a * b ^ 4 ≤ a ^ 5 + 4 * b ^ 5 := by
  have hident : a ^ 5 + 4 * b ^ 5 - 5 * a * b ^ 4 =
      (a - b) ^ 2 * (a ^ 3 + 2 * a ^ 2 * b + 3 * a * b ^ 2 + 4 * b ^ 3) := by ring
  have hnn : 0 ≤ (a - b) ^ 2 * (a ^ 3 + 2 * a ^ 2 * b + 3 * a * b ^ 2 + 4 * b ^ 3) := by
    positivity
  linarith

/-- Key saddle-point lower bound in Lemma 2.3:
`e^(4u) + 1 / (2 x e^u) ≥ (1/2) x^(-4/5)` for all `u ∈ ℝ` and `x > 0`. -/
lemma saddle_lower_bound (u x : ℝ) (hx : 0 < x) :
    (1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ)) ≤ Real.exp (4 * u) + 1 / (2 * x * Real.exp u) := by
  let a : ℝ := (Real.exp (4 * u)) ^ ((1 / 5 : ℝ))
  let b : ℝ := (1 / (8 * x * Real.exp u)) ^ ((1 / 5 : ℝ))
  have ha : 0 ≤ a := Real.rpow_nonneg (Real.exp_nonneg _) _
  have hb : 0 ≤ b := Real.rpow_nonneg (by positivity) _
  have ha5 : a ^ 5 = Real.exp (4 * u) := by
    dsimp only [a]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Real.exp_nonneg _)]
    norm_num
  have hb5 : b ^ 5 = 1 / (8 * x * Real.exp u) := by
    dsimp only [b]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h4b5 : 4 * b ^ 5 = 1 / (2 * x * Real.exp u) := by
    rw [hb5]; field_simp; ring
  have hprod : a * b ^ 4 = (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ)) * x ^ (-(4 / 5 : ℝ)) := by
    dsimp only [a, b]
    rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by positivity)]
    have h4u : Real.exp (4 * u) = (Real.exp u) ^ 4 := by
      rw [← Real.exp_nat_mul]; congr 1
    have hinside : Real.exp (4 * u) * (1 / (8 * x * Real.exp u)) ^ (4 : ℝ) =
        (1 / (8 : ℝ) ^ 4) * x ^ (-(4 : ℝ)) := by
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hr4 : ∀ y : ℝ, y ^ (4 : ℝ) = y ^ (4 : ℕ) := fun y => by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [hr4, h4u, Real.rpow_neg hx.le, hr4]
      field_simp
    rw [show (1 / 5 : ℝ) * (4 : ℕ) = (4 : ℝ) * (1 / 5 : ℝ) by push_cast; ring]
    rw [Real.rpow_mul (by positivity), ← Real.mul_rpow (Real.exp_nonneg _) (by positivity)]
    rw [hinside, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hx.le]
    congr 2; ring
  have hconst : (1 / 2 : ℝ) ≤ 5 * (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ)) := by
    have hpow5 : ((1 / 2 : ℝ)) ^ 5 ≤ (5 * (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ))) ^ 5 := by
      rw [mul_pow, ← Real.rpow_natCast ((1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ))) 5,
        ← Real.rpow_mul (by positivity)]
      norm_num
    have hnn1 : 0 ≤ (1 / 2 : ℝ) := by norm_num
    have hnn2 : 0 ≤ 5 * (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ)) := by positivity
    by_contra hlt
    push Not at hlt
    have : (5 * (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ))) ^ 5 < (1 / 2 : ℝ) ^ 5 :=
      pow_lt_pow_left₀ hlt hnn2 (by omega)
    linarith
  have ham := amgm_five ha hb
  rw [ha5, h4b5, mul_assoc, hprod] at ham
  calc
    (1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))
        ≤ (5 * (1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ))) * x ^ (-(4 / 5 : ℝ)) :=
          mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg hx.le _)
    _ = 5 * ((1 / (8 : ℝ) ^ 4) ^ ((1 / 5 : ℝ)) * x ^ (-(4 / 5 : ℝ))) := by ring
    _ ≤ Real.exp (4 * u) + 1 / (2 * x * Real.exp u) := ham

/-- Gluing lemma: a function `g : ℝ → ℝ` vanishing on `(-∞, 0]`, smooth on `(0, ∞)`,
whose `k`-th derivatives all tend to `0` as `x → 0⁺`, is globally `C^∞` on `ℝ`. -/
lemma contDiff_of_zero_le_tendsto_zero :
    ∀ n : ℕ, ∀ g : ℝ → ℝ,
      (∀ x ≤ 0, g x = 0) →
      ContDiffOn ℝ ∞ g (Set.Ioi 0) →
      (∀ k : ℕ, Tendsto (iteratedDeriv k g) (𝓝[>] 0) (𝓝 0)) →
      ContDiff ℝ (n : ℕ) g := by
  intro n
  induction n with
  | zero =>
    intro g hzero hsmooth htend
    simp only [Nat.cast_zero, contDiff_zero]
    rw [continuous_iff_continuousAt]
    intro x
    rcases lt_trichotomy x 0 with hlt | rfl | hgt
    · have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => hzero y (le_of_lt hy)
      exact continuousAt_const.congr hev.symm
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (htend 0) ε hε
      refine ⟨δ, hδ, fun y hy => ?_⟩
      by_cases hy0 : y ≤ 0
      · rw [hzero y hy0, hzero 0 le_rfl, dist_self]; exact hε
      · rw [hzero 0 le_rfl]
        simpa [iteratedDeriv_zero] using h1 (not_le.mp hy0) hy
    · exact (hsmooth.continuousOn.continuousAt (Ioi_mem_nhds hgt))
  | succ n ih =>
    intro g hzero hsmooth htend
    have hcont : Continuous g := by
      have := ih g hzero hsmooth htend
      exact this.continuous
    have hhas : ∀ x : ℝ, HasDerivAt g (if x ≤ 0 then 0 else deriv g x) x := by
      intro x
      rcases lt_trichotomy x 0 with hlt | rfl | hgt
      · rw [if_pos hlt.le]
        have hev : g =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
          Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => hzero y (le_of_lt hy)
        exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq hev
      · rw [if_pos le_rfl]
        rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        obtain ⟨δ, hδ, h1⟩ := Metric.tendsto_nhdsWithin_nhds.mp (htend 1) ε hε
        refine ⟨δ, hδ, fun y hy hdist => ?_⟩
        have hy_ne : y ≠ 0 := by simpa [Set.mem_compl_iff, Set.mem_singleton_iff] using hy
        rcases lt_or_gt_of_ne hy_ne with hy_lt | hy_gt
        · have hzero_s : slope g 0 y = 0 := by
            rw [slope_def_field, hzero y hy_lt.le, hzero 0 le_rfl]; simp
          rw [hzero_s, dist_self]; exact hε
        · have hdiff_oo : ∀ c ∈ Set.Ioo 0 y, HasDerivAt g (deriv g c) c := fun c hc =>
            (hsmooth.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hc.1) |>.hasDerivAt
          obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope g (deriv g) hy_gt
            hcont.continuousOn hdiff_oo
          rw [slope_def_field, ← hce]
          have hc_dist : dist c 0 < δ := by
            rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]
            rw [Real.dist_eq, sub_zero, abs_of_pos hy_gt] at hdist
            linarith [hc.2]
          simpa [iteratedDeriv_one] using h1 hc.1 hc_dist
      · rw [if_neg (not_le.mpr hgt)]
        exact ((hsmooth.differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hgt)).hasDerivAt
    have hdiff : Differentiable ℝ g := fun x => (hhas x).differentiableAt
    have hderiv_zero : ∀ x ≤ 0, deriv g x = 0 := fun x hx => by
      rw [(hhas x).deriv, if_pos hx]
    have hderiv_smooth : ContDiffOn ℝ ∞ (deriv g) (Set.Ioi 0) := by
      have h1 : ContDiffOn ℝ ∞ (derivWithin g (Set.Ioi 0)) (Set.Ioi 0) :=
        hsmooth.derivWithin isOpen_Ioi.uniqueDiffOn (by simp)
      refine h1.congr fun x hx => ?_
      exact (derivWithin_of_isOpen isOpen_Ioi hx).symm
    have hderiv_tend : ∀ k : ℕ, Tendsto (iteratedDeriv k (deriv g)) (𝓝[>] 0) (𝓝 0) := by
      intro k
      have heq : iteratedDeriv k (deriv g) = iteratedDeriv (k + 1) g := by
        ext x; exact (congrFun (iteratedDeriv_succ' (f := g) (n := k)) x).symm
      rw [heq]; exact htend (k + 1)
    have hcd_deriv : ContDiff ℝ (n : ℕ) (deriv g) := ih (deriv g) hderiv_zero hderiv_smooth hderiv_tend
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast]
    rw [contDiff_succ_iff_deriv]
    refine ⟨hdiff, fun h => by simp at h, hcd_deriv⟩

lemma contDiff_infty_of_zero_le_tendsto_zero (g : ℝ → ℝ)
    (hzero : ∀ x ≤ 0, g x = 0)
    (hsmooth : ContDiffOn ℝ ∞ g (Set.Ioi 0))
    (htend : ∀ k : ℕ, Tendsto (iteratedDeriv k g) (𝓝[>] 0) (𝓝 0)) :
    ContDiff ℝ ∞ g :=
  contDiff_infty.mpr fun n => contDiff_of_zero_le_tendsto_zero n g hzero hsmooth htend

lemma contDiff_deriv_infty {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (deriv g) :=
  contDiff_infty.mpr fun m =>
    (contDiff_succ_iff_deriv.mp (hg.of_le (by
      rw [show (m : WithTop ℕ∞) + 1 = ((m + 1 : ℕ) : WithTop ℕ∞) by norm_cast]
      exact WithTop.coe_le_coe.mpr le_top) : ContDiff ℝ ((m : ℕ) + 1) g)).2.2

lemma iteratedDeriv_const_succ (k : ℕ) (c x : ℝ) :
    iteratedDeriv (k + 1) (fun _ : ℝ => c) x = 0 := by
  have hzero : ∀ m : ℕ, iteratedDeriv m (fun _ : ℝ => (0 : ℝ)) = fun _ => 0 := by
    intro m
    induction m with
    | zero => ext t; simp
    | succ m ih => ext t; rw [iteratedDeriv_succ, ih, deriv_const]
  rw [iteratedDeriv_succ']
  have h1 : deriv (fun _ : ℝ => c) = fun _ => (0 : ℝ) := by ext t; exact deriv_const t c
  rw [h1, hzero k]

/-! ## Part 2: Smooth compactly supported oscillatory function `b(s)` -/

/-- Smooth bump equal to `1` on `[0, 1/4]` and `0` outside `(-1/3, 1/3)`. -/
noncomputable def chiBump : ContDiffBump (0 : ℝ) where
  rIn := 1 / 4
  rOut := 1 / 3
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

/-- Uncutoff oscillatory core `b₀(s) = exp(-1/s²) * sin(1/s⁴)` for `s > 0`. -/
noncomputable def b0 (s : ℝ) : ℝ :=
  Real.exp (-(s ^ 2)⁻¹) * Real.sin ((s ^ 4)⁻¹)

/-- Symbolic terms `(c, m, isCos)` representing `c * s^(-m) * exp(-s⁻²) * (sin/cos)(s⁻⁴)`. -/
def b0Terms : ℕ → List (ℤ × ℕ × Bool)
  | 0 => [(1, 0, false)]
  | k + 1 =>
    (b0Terms k).flatMap fun ⟨c, m, isCos⟩ =>
      [(-(c * (m : ℤ)), m + 1, isCos),
       (2 * c, m + 3, isCos),
       (if isCos then 4 * c else -(4 * c), m + 5, !isCos)]

noncomputable def evalB0Term (t : ℤ × ℕ × Bool) (s : ℝ) : ℝ :=
  (t.1 : ℝ) * (s ^ t.2.1)⁻¹ * Real.exp (-(s ^ 2)⁻¹) *
    (if t.2.2 then Real.cos ((s ^ 4)⁻¹) else Real.sin ((s ^ 4)⁻¹))

noncomputable def evalB0Terms (L : List (ℤ × ℕ × Bool)) (s : ℝ) : ℝ :=
  (L.map fun t => evalB0Term t s).sum

lemma hasDerivAt_evalB0Term (t : ℤ × ℕ × Bool) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (evalB0Term t)
      (evalB0Term (-(t.1 * (t.2.1 : ℤ)), t.2.1 + 1, t.2.2) s +
       evalB0Term (2 * t.1, t.2.1 + 3, t.2.2) s +
       evalB0Term (if t.2.2 then 4 * t.1 else -(4 * t.1), t.2.1 + 5, !t.2.2) s) s := by
  rcases t with ⟨c, m, isCos⟩
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
  have hsm : s ^ m ≠ 0 := pow_ne_zero m hs
  have h1 : HasDerivAt (fun x : ℝ => (x ^ m)⁻¹) (-(m : ℝ) * (s ^ (m + 1))⁻¹) s := by
    have hinv : HasDerivAt (fun x : ℝ => (x ^ m)⁻¹) (-((m : ℝ) * s ^ (m - 1)) / (s ^ m) ^ 2) s :=
      (hasDerivAt_pow m s).inv hsm
    refine hinv.congr_deriv ?_
    cases m with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp
  have h2 : HasDerivAt (fun x : ℝ => Real.exp (-(x ^ 2)⁻¹))
      (Real.exp (-(s ^ 2)⁻¹) * (2 * (s ^ 3)⁻¹)) s := by
    have hp : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (2 * (s ^ 3)⁻¹) s := by
      have h0 : HasDerivAt (fun x : ℝ => -(x ^ 2)⁻¹) (-(-((2 : ℝ) * s ^ (2 - 1)) / (s ^ 2) ^ 2)) s :=
        ((hasDerivAt_pow 2 s).inv hs2).neg
      refine h0.congr_deriv ?_
      norm_num; field_simp
    exact hp.exp
  have h3 : HasDerivAt (fun x : ℝ => if isCos then Real.cos ((x ^ 4)⁻¹) else Real.sin ((x ^ 4)⁻¹))
      ((if isCos then (4 : ℝ) else -(4 : ℝ)) * (s ^ 5)⁻¹ *
        (if !isCos then Real.cos ((s ^ 4)⁻¹) else Real.sin ((s ^ 4)⁻¹))) s := by
    have hp : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-(4 : ℝ) * (s ^ 5)⁻¹) s := by
      have h0 : HasDerivAt (fun x : ℝ => (x ^ 4)⁻¹) (-((4 : ℝ) * s ^ (4 - 1)) / (s ^ 4) ^ 2) s :=
        (hasDerivAt_pow 4 s).inv hs4
      refine h0.congr_deriv ?_
      norm_num; field_simp
    cases isCos
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      exact hp.sin.congr_deriv (by ring)
    · simp only [↓reduceIte, Bool.not_true, Bool.false_eq_true]
      exact hp.cos.congr_deriv (by ring)
  have hprod := (((hasDerivAt_const s (c : ℝ)).mul h1).mul h2).mul h3
  refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
  · simp [evalB0Term]
  · have hm1 : (s ^ (m + 1))⁻¹ = (s ^ m)⁻¹ * s⁻¹ := by rw [pow_succ, mul_inv]
    have hm3 : (s ^ (m + 3))⁻¹ = (s ^ m)⁻¹ * (s ^ 3)⁻¹ := by rw [pow_add, mul_inv]
    have hm5 : (s ^ (m + 5))⁻¹ = (s ^ m)⁻¹ * (s ^ 5)⁻¹ := by rw [pow_add, mul_inv]
    cases isCos <;>
      · simp only [evalB0Term, Pi.mul_apply, Bool.false_eq_true, ↓reduceIte, Bool.not_false,
          Bool.not_true, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
        rw [hm1, hm3, hm5]; ring

lemma hasDerivAt_evalB0Terms (L : List (ℤ × ℕ × Bool)) {s : ℝ} (hs : s ≠ 0) :
    HasDerivAt (evalB0Terms L)
      (evalB0Terms (L.flatMap fun ⟨c, m, isCos⟩ =>
        [(-(c * (m : ℤ)), m + 1, isCos),
         (2 * c, m + 3, isCos),
         (if isCos then 4 * c else -(4 * c), m + 5, !isCos)]) s) s := by
  induction L with
  | nil =>
    have heq : evalB0Terms [] = fun _ => (0 : ℝ) := by ext x; simp [evalB0Terms]
    rw [heq]; simp only [List.flatMap_nil, evalB0Terms, List.map_nil, List.sum_nil]
    exact hasDerivAt_const s (0 : ℝ)
  | cons t ts ih =>
    have hsum := (hasDerivAt_evalB0Term t hs).add ih
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)).congr_deriv ?_
    · simp [evalB0Terms]
    · simp only [evalB0Terms, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      ring

lemma iteratedDeriv_b0_eq (k : ℕ) :
    ∀ s : ℝ, 0 < s → iteratedDeriv k b0 s = evalB0Terms (b0Terms k) s := by
  induction k with
  | zero =>
    intro s _; simp [b0, b0Terms, evalB0Terms, evalB0Term]
  | succ k ih =>
    intro s hs
    rw [iteratedDeriv_succ]
    have hev : iteratedDeriv k b0 =ᶠ[𝓝 s] evalB0Terms (b0Terms k) :=
      Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx => ih x hx
    rw [hev.deriv_eq]
    exact (hasDerivAt_evalB0Terms (b0Terms k) hs.ne').deriv

lemma tendsto_evalB0Term_zero (t : ℤ × ℕ × Bool) :
    Tendsto (evalB0Term t) (𝓝[>] 0) (𝓝 0) := by
  rcases t with ⟨c, m, isCos⟩
  obtain ⟨C, hC, hbd⟩ := pow_mul_exp_neg_le (1 / 2) (by norm_num) m
  have hdom : ∀ s : ℝ, 0 < s → s ≤ 1 →
      |evalB0Term (c, m, isCos) s| ≤ |((c : ℝ))| * C * Real.exp (-(1 / 2) * (s ^ 2)⁻¹) := by
    intro s hs hs1
    simp only [evalB0Term, abs_mul]
    have htrig : |if isCos then Real.cos ((s ^ 4)⁻¹) else Real.sin ((s ^ 4)⁻¹)| ≤ 1 := by
      cases isCos <;> simp [Real.abs_sin_le_one, Real.abs_cos_le_one]
    have hsm : |(s ^ m)⁻¹| = (s ^ m)⁻¹ := abs_of_pos (by positivity)
    have hexp : |Real.exp (-(s ^ 2)⁻¹)| = Real.exp (-(s ^ 2)⁻¹) := abs_of_pos (Real.exp_pos _)
    rw [hsm, hexp]
    have hle_sq : (s ^ m)⁻¹ ≤ ((s ^ 2)⁻¹) ^ m := by
      rw [← inv_pow s m]
      have hinv_le : s⁻¹ ≤ (s ^ 2)⁻¹ := by
        rw [inv_le_inv₀ hs (pow_pos hs 2)]
        nlinarith
      exact pow_le_pow_left₀ (by positivity) hinv_le m
    have hsplit : Real.exp (-(s ^ 2)⁻¹) =
        Real.exp (-(1 / 2) * (s ^ 2)⁻¹) * Real.exp (-(1 / 2) * (s ^ 2)⁻¹) := by
      rw [← Real.exp_add]; congr 1; ring
    have hb := hbd ((s ^ 2)⁻¹) (by positivity)
    calc
      |(c : ℝ)| * (s ^ m)⁻¹ * Real.exp (-(s ^ 2)⁻¹) *
          |if isCos then Real.cos ((s ^ 4)⁻¹) else Real.sin ((s ^ 4)⁻¹)|
          ≤ |(c : ℝ)| * (s ^ m)⁻¹ * Real.exp (-(s ^ 2)⁻¹) * 1 := by
            apply mul_le_mul_of_nonneg_left htrig (by positivity)
      _ = |(c : ℝ)| * ((s ^ m)⁻¹ * Real.exp (-(1 / 2) * (s ^ 2)⁻¹)) *
            Real.exp (-(1 / 2) * (s ^ 2)⁻¹) := by rw [hsplit]; ring
      _ ≤ |(c : ℝ)| * (((s ^ 2)⁻¹) ^ m * Real.exp (-(1 / 2) * (s ^ 2)⁻¹)) *
            Real.exp (-(1 / 2) * (s ^ 2)⁻¹) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
            exact mul_le_mul_of_nonneg_right hle_sq (Real.exp_nonneg _)
      _ ≤ |(c : ℝ)| * C * Real.exp (-(1 / 2) * (s ^ 2)⁻¹) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
            exact mul_le_mul_of_nonneg_left hb (abs_nonneg _)
  have htend_exp : Tendsto (fun s : ℝ => |(c : ℝ)| * C * Real.exp (-(1 / 2) * (s ^ 2)⁻¹))
      (𝓝[>] 0) (𝓝 0) := by
    have hsq : Tendsto (fun s : ℝ => s ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun s hs => by
        change (0 : ℝ) < s ^ 2; exact pow_pos hs 2⟩
      have : Tendsto (fun s : ℝ => s ^ 2) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) ^ 2)) :=
        (continuous_pow 2).tendsto 0
      simpa using this.mono_left nhdsWithin_le_nhds
    have hinv : Tendsto (fun s : ℝ => (s ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp hsq
    have hneg : Tendsto (fun s : ℝ => -(1 / 2 : ℝ) * (s ^ 2)⁻¹) (𝓝[>] 0) atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hinv
    have hexp0 : Tendsto (fun s : ℝ => Real.exp (-(1 / 2 : ℝ) * (s ^ 2)⁻¹)) (𝓝[>] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp hneg
    simpa using hexp0.const_mul (|(c : ℝ)| * C)
  refine squeeze_zero_norm' ?_ htend_exp
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1)] with s hs
  exact hdom s hs.1 hs.2.le

lemma tendsto_evalB0Terms_zero (L : List (ℤ × ℕ × Bool)) :
    Tendsto (evalB0Terms L) (𝓝[>] 0) (𝓝 0) := by
  induction L with
  | nil =>
    have heq : evalB0Terms [] = fun _ => (0 : ℝ) := by ext s; simp [evalB0Terms]
    rw [heq]; exact tendsto_const_nhds
  | cons t ts ih =>
    have heq : evalB0Terms (t :: ts) = fun s => evalB0Term t s + evalB0Terms ts s := by
      ext s; simp [evalB0Terms]
    rw [heq]
    simpa using (tendsto_evalB0Term_zero t).add ih

/-- The smooth compactly supported oscillatory function `b(s) = χ(s) e^{-1/s²} sin(s^{-4})`. -/
noncomputable def bFun (s : ℝ) : ℝ :=
  if s ≤ 0 then 0 else chiBump s * b0 s

lemma contDiffOn_b0 : ContDiffOn ℝ ∞ b0 (Set.Ioi 0) := by
  have h1 : ContDiffOn ℝ ∞ (fun s : ℝ => -(s ^ 2)⁻¹) (Set.Ioi 0) :=
    ((contDiffOn_id.pow 2).inv fun s hs => pow_ne_zero 2 hs.ne').neg
  have h2 : ContDiffOn ℝ ∞ (fun s : ℝ => (s ^ 4)⁻¹) (Set.Ioi 0) :=
    (contDiffOn_id.pow 4).inv fun s hs => pow_ne_zero 4 hs.ne'
  exact h1.exp.mul h2.sin

lemma contDiff_bFun : ContDiff ℝ ∞ bFun := by
  apply contDiff_infty_of_zero_le_tendsto_zero
  · intro x hx; simp [bFun, hx]
  · have hmul : ContDiffOn ℝ ∞ (fun s => chiBump s * b0 s) (Set.Ioi 0) :=
      (chiBump.contDiff.contDiffOn).mul contDiffOn_b0
    exact hmul.congr fun x hx => by simp [bFun, not_le.mpr hx.out]
  · intro k
    have hev : iteratedDeriv k bFun =ᶠ[𝓝[>] 0]
        fun s => ∑ i ∈ Finset.range (k + 1),
          (k.choose i : ℝ) * iteratedDeriv i chiBump s * iteratedDeriv (k - i) b0 s := by
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hloc : bFun =ᶠ[𝓝 s] fun x => chiBump x * b0 x :=
        Filter.eventually_of_mem (Ioi_mem_nhds hs) fun x hx => by simp [bFun, not_le.mpr hx.out]
      rw [hloc.iteratedDeriv_eq]
      exact iteratedDeriv_mul (chiBump.contDiff.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
        ((contDiffOn_b0.contDiffAt (Ioi_mem_nhds hs)).of_le (WithTop.coe_le_coe.mpr le_top))
    rw [tendsto_congr' hev]
    have hsum : Tendsto (fun s => ∑ i ∈ Finset.range (k + 1),
        (k.choose i : ℝ) * iteratedDeriv i chiBump s * iteratedDeriv (k - i) b0 s)
        (𝓝[>] 0) (𝓝 (∑ _i ∈ Finset.range (k + 1), (0 : ℝ))) := by
      refine tendsto_finsetSum _ fun i _ => ?_
      have hchi : Tendsto (fun s => (k.choose i : ℝ) * iteratedDeriv i chiBump s)
          (𝓝[>] 0) (𝓝 ((k.choose i : ℝ) * iteratedDeriv i chiBump 0)) :=
        (((chiBump.contDiff.continuous_iteratedDeriv i (WithTop.coe_le_coe.mpr le_top)).continuousAt).tendsto.mono_left
          nhdsWithin_le_nhds).const_mul _
      have hb0 : Tendsto (iteratedDeriv (k - i) b0) (𝓝[>] 0) (𝓝 0) := by
        have hloc : iteratedDeriv (k - i) b0 =ᶠ[𝓝[>] 0] evalB0Terms (b0Terms (k - i)) :=
          Filter.eventually_of_mem self_mem_nhdsWithin fun s hs => iteratedDeriv_b0_eq (k - i) s hs
        exact (tendsto_evalB0Terms_zero (b0Terms (k - i))).congr' hloc.symm
      simpa using hchi.mul hb0
    simpa using hsum

lemma bFun_eq_zero_of_le_zero {s : ℝ} (hs : s ≤ 0) : bFun s = 0 := by
  simp [bFun, hs]

lemma bFun_eq_zero_of_ge_third {s : ℝ} (hs : (1 / 3 : ℝ) ≤ s) : bFun s = 0 := by
  by_cases h0 : s ≤ 0
  · exact bFun_eq_zero_of_le_zero h0
  · simp only [bFun, h0, ↓reduceIte]
    have hdist : chiBump.rOut ≤ dist s 0 := by
      simp only [chiBump, Real.dist_eq, sub_zero, abs_of_pos (not_le.mp h0)]; exact hs
    rw [chiBump.zero_of_le_dist hdist, zero_mul]

lemma bFun_eq_b0_on_Ioc {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1 / 4) : bFun s = b0 s := by
  simp only [bFun, not_le.mpr hs0, ↓reduceIte]
  have hmem : s ∈ Metric.closedBall (0 : ℝ) chiBump.rIn := by
    simp only [chiBump, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_pos hs0]; exact hs1
  rw [chiBump.one_of_mem_closedBall hmem, one_mul]

lemma hasCompactSupport_bFun : HasCompactSupport bFun := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1 / 3)) ?_
  intro s hs
  rw [Function.mem_support] at hs
  constructor
  · by_contra h; exact hs (bFun_eq_zero_of_le_zero (le_of_lt (not_le.mp h)))
  · by_contra h; exact hs (bFun_eq_zero_of_ge_third (le_of_lt (not_le.mp h)))

lemma abs_bFun_le_one (s : ℝ) : |bFun s| ≤ 1 := by
  by_cases h0 : s ≤ 0
  · simp [bFun, h0]
  · simp only [bFun, h0, ↓reduceIte, b0, abs_mul]
    have h1 : |chiBump s| ≤ 1 := by
      rw [abs_of_nonneg chiBump.nonneg]; exact chiBump.le_one
    have h2 : |Real.exp (-(s ^ 2)⁻¹)| ≤ 1 := by
      rw [abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    have h3 : |Real.sin ((s ^ 4)⁻¹)| ≤ 1 := Real.abs_sin_le_one _
    calc |chiBump s| * (|Real.exp (-(s ^ 2)⁻¹)| * |Real.sin ((s ^ 4)⁻¹)|)
        ≤ 1 * (1 * 1) := mul_le_mul h1 (mul_le_mul h2 h3 (abs_nonneg _) zero_le_one)
          (by positivity) zero_le_one
      _ = 1 := by ring

/-- Concrete point `s₀ = (501 π / 2)^(-1/4) ∈ (0, 1/4)` where `bFun s₀ > 0`. -/
noncomputable def sWitness : ℝ := ((501 * Real.pi / 2 : ℝ)) ^ (-(1 / 4 : ℝ))

lemma sWitness_pos : 0 < sWitness := Real.rpow_pos_of_pos (by positivity) _

lemma sWitness_lt_quarter : sWitness < 1 / 4 := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hbig : (256 : ℝ) < 501 * Real.pi / 2 := by linarith
  have h1 : (501 * Real.pi / 2 : ℝ) ^ (-(1 / 4 : ℝ)) < (256 : ℝ) ^ (-(1 / 4 : ℝ)) :=
    rpow_lt_rpow_of_neg (by norm_num) hbig (by norm_num)
  have h256 : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 4 := by
    rw [Real.rpow_neg (by norm_num)]
    have : (256 : ℝ) ^ ((1 / 4 : ℝ)) = 4 := by
      have h4 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [this]; norm_num
  dsimp only [sWitness]; linarith

lemma bFun_sWitness_pos : 0 < bFun sWitness := by
  rw [bFun_eq_b0_on_Ioc sWitness_pos sWitness_lt_quarter.le, b0]
  have hs4 : (sWitness ^ 4)⁻¹ = 501 * Real.pi / 2 := by
    dsimp only [sWitness]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    have hexp : -(1 / 4 : ℝ) * (4 : ℕ) = -1 := by push_cast; ring
    rw [hexp, Real.rpow_neg_one, inv_inv]
  rw [hs4]
  have hsin : Real.sin (501 * Real.pi / 2) = 1 := by
    have : 501 * Real.pi / 2 = Real.pi / 2 + (125 : ℕ) * (2 * Real.pi) := by push_cast; ring
    rw [this, Real.sin_add_nat_mul_two_pi, Real.sin_pi_div_two]
  rw [hsin, mul_one]
  exact Real.exp_pos _

/-! ## Part 3: Unified parametric differentiation of `x ↦ ∫ a, w a * cexp (c a / x) ∂μ` -/

/-- Symbolic terms `(coeff, j, m)` for `d^k/dx^k (cexp (a / x)) = (∑ coeff * a^j * x^(-m)) * cexp(a/x)`. -/
def expInvTerms : ℕ → List (ℤ × ℕ × ℕ)
  | 0 => [(1, 0, 0)]
  | k + 1 =>
    (expInvTerms k).flatMap fun ⟨c, j, m⟩ =>
      [(-(c * (m : ℤ)), j, m + 1), (-c, j + 1, m + 2)]

noncomputable def evalExpInvTerms (L : List (ℤ × ℕ × ℕ)) (a : ℂ) (x : ℝ) : ℂ :=
  (L.map fun ⟨c, j, m⟩ => (c : ℂ) * a ^ j * (((x ^ m)⁻¹ : ℝ) : ℂ)).sum

lemma expInvTerms_bounds (k : ℕ) :
    ∀ t ∈ expInvTerms k, t.2.1 ≤ k ∧ t.2.2 ≤ 2 * k := by
  induction k with
  | zero =>
    intro t ht; simp [expInvTerms] at ht; rcases ht with rfl; simp
  | succ k ih =>
    intro t ht
    simp only [expInvTerms, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with ⟨⟨c, j, m⟩, hm, rfl | rfl⟩
    · have ⟨h1, h2⟩ := ih _ hm; simp only at h1 h2 ⊢; omega
    · have ⟨h1, h2⟩ := ih _ hm; simp only at h1 h2 ⊢; omega

lemma hasDerivAt_evalExpInv_mul (L : List (ℤ × ℕ × ℕ)) (a : ℂ) {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt (fun t : ℝ => evalExpInvTerms L a t * Complex.exp (a / (t : ℂ)))
      (evalExpInvTerms (L.flatMap fun ⟨c, j, m⟩ =>
        [(-(c * (m : ℤ)), j, m + 1), (-c, j + 1, m + 2)]) a x * Complex.exp (a / (x : ℂ))) x := by
  have hxC : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx
  have hexp : HasDerivAt (fun t : ℝ => Complex.exp (a / (t : ℂ)))
      (Complex.exp (a / (x : ℂ)) * (-a * (((x ^ 2)⁻¹ : ℝ) : ℂ))) x := by
    have hdiv : HasDerivAt (fun t : ℝ => a / (t : ℂ)) (-a * (((x ^ 2)⁻¹ : ℝ) : ℂ)) x := by
      have hinv : HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-(((x ^ 2)⁻¹ : ℝ) : ℂ)) x := by
        have h0 : HasDerivAt (fun t : ℝ => ((t : ℂ))⁻¹) (-(1 : ℂ) / (x : ℂ) ^ 2) x :=
          (Complex.ofRealCLM.hasDerivAt (x := x)).inv hxC
        refine h0.congr_deriv ?_
        push_cast; field_simp
      have hmul : HasDerivAt (fun t : ℝ => a * ((t : ℂ))⁻¹) (a * -(((x ^ 2)⁻¹ : ℝ) : ℂ)) x :=
        hinv.const_mul a
      refine (hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by simp [div_eq_mul_inv])).congr_deriv ?_
      ring
    exact hdiv.cexp
  induction L with
  | nil =>
    have heq : (fun t : ℝ => evalExpInvTerms [] a t * Complex.exp (a / (t : ℂ))) = fun _ => (0 : ℂ) := by
      ext t; simp [evalExpInvTerms]
    rw [heq]; simp only [List.flatMap_nil, evalExpInvTerms, List.map_nil, List.sum_nil, zero_mul]
    exact hasDerivAt_const x (0 : ℂ)
  | cons t ts ih =>
    rcases t with ⟨c, j, m⟩
    have hterm : HasDerivAt
        (fun s : ℝ => ((c : ℂ) * a ^ j * (((s ^ m)⁻¹ : ℝ) : ℂ)) * Complex.exp (a / (s : ℂ)))
        (((-(c * (m : ℤ)) : ℂ) * a ^ j * (((x ^ (m + 1))⁻¹ : ℝ) : ℂ) +
          ((-c : ℂ) * a ^ (j + 1) * (((x ^ (m + 2))⁻¹ : ℝ) : ℂ))) * Complex.exp (a / (x : ℂ))) x := by
      have hp : HasDerivAt (fun s : ℝ => (((s ^ m)⁻¹ : ℝ) : ℂ))
          (((-(m : ℝ) * (x ^ (m + 1))⁻¹ : ℝ) : ℂ)) x := by
        have hr : HasDerivAt (fun s : ℝ => (s ^ m)⁻¹) (-(m : ℝ) * (x ^ (m + 1))⁻¹) x := by
          have h0 : HasDerivAt (fun s : ℝ => (s ^ m)⁻¹) (-((m : ℝ) * x ^ (m - 1)) / (x ^ m) ^ 2) x :=
            (hasDerivAt_pow m x).inv (pow_ne_zero m hx)
          refine h0.congr_deriv ?_
          cases m with
          | zero => simp
          | succ m => simp only [Nat.add_sub_cancel, pow_succ]; field_simp
        exact hr.ofReal_comp
      have h1 := (hp.const_mul ((c : ℂ) * a ^ j)).mul hexp
      refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => by simp)).congr_deriv ?_
      have hm2 : (((x ^ (m + 2))⁻¹ : ℝ) : ℂ) = (((x ^ m)⁻¹ : ℝ) : ℂ) * (((x ^ 2)⁻¹ : ℝ) : ℂ) := by
        rw [pow_add, mul_inv]; push_cast; rfl
      rw [hm2, pow_succ]
      push_cast; ring
    have hsum := hterm.add ih
    refine (hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)).congr_deriv ?_
    · simp [evalExpInvTerms, add_mul]
    · simp only [evalExpInvTerms, List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil, add_zero]
      push_cast; ring

lemma norm_evalExpInvTerms_le (k : ℕ) :
    ∃ C > 0, ∀ (a : ℂ) (x : ℝ), ‖a‖ ≤ 1 → 0 < x →
      ‖evalExpInvTerms (expInvTerms k) a x‖ ≤ C * (1 + x⁻¹) ^ (2 * k) := by
  let S : ℝ := ((expInvTerms k).map fun t => |(t.1 : ℝ)|).sum
  have hS_nn : 0 ≤ S := by
    dsimp only [S]
    exact List.sum_nonneg fun r hr => by
      simp only [List.mem_map] at hr; rcases hr with ⟨t, _, rfl⟩; exact abs_nonneg _
  refine ⟨S + 1, by linarith, fun a x ha hx => ?_⟩
  have h1x : 1 ≤ 1 + x⁻¹ := by linarith [inv_pos.mpr hx]
  have hsub : ∀ L : List (ℤ × ℕ × ℕ),
      (∀ t ∈ L, t.2.1 ≤ k ∧ t.2.2 ≤ 2 * k) →
      ‖evalExpInvTerms L a x‖ ≤ ((L.map fun t => |(t.1 : ℝ)|).sum) * (1 + x⁻¹) ^ (2 * k) := by
    intro L hL
    induction L with
    | nil => simp [evalExpInvTerms]
    | cons t ts ih =>
      rcases t with ⟨c, j, m⟩
      have ⟨hj, hm⟩ := hL (c, j, m) (by simp)
      have hts := ih fun u hu => hL u (by simp [hu])
      simp only [evalExpInvTerms, List.map_cons, List.sum_cons, add_mul] at hts ⊢
      refine le_trans (norm_add_le _ _) (add_le_add ?_ hts)
      rw [norm_mul, norm_mul, Complex.norm_intCast, norm_pow, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hx m))]
      have haj : ‖a‖ ^ j ≤ 1 := pow_le_one₀ (norm_nonneg a) ha
      have hxm : (x ^ m)⁻¹ ≤ (1 + x⁻¹) ^ (2 * k) := by
        rw [← inv_pow]
        calc (x⁻¹) ^ m ≤ (1 + x⁻¹) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
          _ ≤ (1 + x⁻¹) ^ (2 * k) := pow_le_pow_right₀ h1x hm
      calc
        |(c : ℝ)| * ‖a‖ ^ j * (x ^ m)⁻¹ ≤ |(c : ℝ)| * 1 * (1 + x⁻¹) ^ (2 * k) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left haj (abs_nonneg _)) hxm (by positivity) (by positivity)
        _ = |(c : ℝ)| * (1 + x⁻¹) ^ (2 * k) := by ring
  have hmain := hsub (expInvTerms k) (expInvTerms_bounds k)
  refine le_trans hmain (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Unified parametric differentiation lemma for Laplace-type integrals
`F(x) = ∫ a, w a * cexp (c a / x) ∂μ`. -/
lemma iteratedDeriv_integral_exp_inv {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w c : α → ℂ) (C_w : α → ℝ)
    (hw_meas : AEStronglyMeasurable w μ)
    (hc_meas : AEStronglyMeasurable c μ)
    (hw_bd : ∀ᵐ a ∂μ, ‖w a‖ ≤ C_w a)
    (hc_norm : ∀ᵐ a ∂μ, ‖c a‖ ≤ 1)
    (hc_re : ∀ᵐ a ∂μ, (c a).re ≤ 0)
    (hCw_int : Integrable C_w μ) :
    let F : ℝ → ℂ := fun x => ∫ a, w a * Complex.exp (c a / (x : ℂ)) ∂μ
    ContDiffOn ℝ ∞ F (Set.Ioi 0) ∧
    ∀ (k : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv k F x =
        ∫ a, w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ))) ∂μ := by
  intro F
  have hmeas_eval : ∀ (L : List (ℤ × ℕ × ℕ)) (x : ℝ),
      AEStronglyMeasurable (fun a => w a * (evalExpInvTerms L (c a) x * Complex.exp (c a / (x : ℂ)))) μ := by
    intro L x
    have h1 : AEStronglyMeasurable (fun a => evalExpInvTerms L (c a) x) μ := by
      induction L with
      | nil => simp [evalExpInvTerms]; exact aestronglyMeasurable_const
      | cons t ts ih =>
        rcases t with ⟨c₀, j, m⟩
        simp only [evalExpInvTerms, List.map_cons, List.sum_cons]
        exact ((aestronglyMeasurable_const.mul (hc_meas.pow j)).mul aestronglyMeasurable_const).add ih
    have h2 : AEStronglyMeasurable (fun a => Complex.exp (c a / (x : ℂ))) μ :=
      Complex.continuous_exp.comp_aestronglyMeasurable
        ((continuous_id.div_const (x : ℂ)).comp_aestronglyMeasurable hc_meas)
    exact hw_meas.mul (h1.mul h2)
  have hint_k : ∀ (k : ℕ) (x : ℝ), 0 < x →
      Integrable (fun a => w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ)))) μ := by
    intro k x hx
    obtain ⟨Ck, hCk, hbd⟩ := norm_evalExpInvTerms_le k
    refine (hCw_int.const_mul (Ck * (1 + x⁻¹) ^ (2 * k))).mono' (hmeas_eval _ x) ?_
    filter_upwards [hw_bd, hc_norm, hc_re] with a hwa hca hre
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hdiv_re : (c a / (x : ℂ)).re = (c a).re / x := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [hdiv_re]
    have hexp1 : Real.exp ((c a).re / x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hre hx.le)
    have hev := hbd (c a) x hca hx
    calc
      ‖w a‖ * (‖evalExpInvTerms (expInvTerms k) (c a) x‖ * Real.exp ((c a).re / x))
          ≤ C_w a * (Ck * (1 + x⁻¹) ^ (2 * k) * 1) := by
            apply mul_le_mul hwa (mul_le_mul hev hexp1 (Real.exp_nonneg _) (by positivity))
              (by positivity) (le_trans (norm_nonneg _) hwa)
      _ = Ck * (1 + x⁻¹) ^ (2 * k) * C_w a := by ring
  have hderiv_step : ∀ (k : ℕ) (x : ℝ), 0 < x →
      HasDerivAt
        (fun t => ∫ a, w a * (evalExpInvTerms (expInvTerms k) (c a) t * Complex.exp (c a / (t : ℂ))) ∂μ)
        (∫ a, w a * (evalExpInvTerms (expInvTerms (k + 1)) (c a) x * Complex.exp (c a / (x : ℂ))) ∂μ) x := by
    intro k x hx
    obtain ⟨Ck1, hCk1, hbd1⟩ := norm_evalExpInvTerms_le (k + 1)
    let s := Set.Ioo (x / 2) (2 * x)
    have hs : s ∈ 𝓝 x := Ioo_mem_nhds (by linarith) (by linarith)
    have hM := hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
      (Filter.eventually_of_mem hs fun t _ => hmeas_eval (expInvTerms k) t)
      (hint_k k x hx)
      (hmeas_eval (expInvTerms (k + 1)) x)
      (by
        filter_upwards [hw_bd, hc_norm, hc_re] with a hwa hca hre t ht
        have ht_pos : 0 < t := by linarith [ht.1]
        rw [norm_mul, norm_mul, Complex.norm_exp]
        have hdiv_re : (c a / (t : ℂ)).re = (c a).re / t := by
          rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
            Complex.ofReal_im]; ring
        rw [hdiv_re]
        have hexp1 : Real.exp ((c a).re / t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hre ht_pos.le)
        have ht_inv : 1 + t⁻¹ ≤ 1 + (x / 2)⁻¹ := by
          linarith [inv_anti₀ (by linarith : 0 < x / 2) ht.1.le]
        have hev := le_trans (hbd1 (c a) t hca ht_pos)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht_inv _) hCk1.le)
        calc
          ‖w a‖ * (‖evalExpInvTerms (expInvTerms (k + 1)) (c a) t‖ * Real.exp ((c a).re / t))
              ≤ C_w a * (Ck1 * (1 + (x / 2)⁻¹) ^ (2 * (k + 1)) * 1) := by
                apply mul_le_mul hwa (mul_le_mul hev hexp1 (Real.exp_nonneg _) (by positivity))
                  (by positivity) (le_trans (norm_nonneg _) hwa)
          _ = Ck1 * (1 + (x / 2)⁻¹) ^ (2 * (k + 1)) * C_w a := by ring)
      (hCw_int.const_mul (Ck1 * (1 + (x / 2)⁻¹) ^ (2 * (k + 1))))
      (Filter.Eventually.of_forall fun a t ht =>
        (hasDerivAt_evalExpInv_mul (expInvTerms k) (c a) (by linarith [ht.1] : t ≠ 0)).const_mul (w a))
    exact hM.2
  have hiter : ∀ (k : ℕ) (x : ℝ), 0 < x →
      iteratedDeriv k F x =
        ∫ a, w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ))) ∂μ := by
    intro k
    induction k with
    | zero =>
      intro x _; simp [F, expInvTerms, evalExpInvTerms]
    | succ k ih =>
      intro x hx
      rw [iteratedDeriv_succ]
      have hev : iteratedDeriv k F =ᶠ[𝓝 x]
          fun t => ∫ a, w a * (evalExpInvTerms (expInvTerms k) (c a) t * Complex.exp (c a / (t : ℂ))) ∂μ :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => ih t ht
      rw [hev.deriv_eq]
      exact (hderiv_step k x hx).deriv
  refine ⟨?_, hiter⟩
  rw [contDiffOn_iff_continuousOn_differentiableOn_deriv isOpen_Ioi.uniqueDiffOn]
  have heq_within : ∀ (m : ℕ) (x : ℝ), 0 < x →
      iteratedDerivWithin m F (Set.Ioi 0) x = iteratedDeriv m F x := by
    intro m x hx
    exact iteratedDerivWithin_of_isOpen isOpen_Ioi hx
  have hdiff_m : ∀ (m : ℕ), DifferentiableOn ℝ (iteratedDerivWithin m F (Set.Ioi 0)) (Set.Ioi 0) := by
    intro m x hx
    have hev : iteratedDerivWithin m F (Set.Ioi 0) =ᶠ[𝓝 x]
        fun t => ∫ a, w a * (evalExpInvTerms (expInvTerms m) (c a) t * Complex.exp (c a / (t : ℂ))) ∂μ :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by
        rw [heq_within m t ht, hiter m t ht]
    exact ((hderiv_step m x hx).congr_of_eventuallyEq hev).differentiableAt.differentiableWithinAt
  exact ⟨fun m _ => (hdiff_m m).continuousOn, fun m _ => hdiff_m m⟩

/-- Norm bound directly accompanying `iteratedDeriv_integral_exp_inv`. -/
lemma norm_iteratedDeriv_integral_exp_inv_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (w c : α → ℂ) (C_w : α → ℝ)
    (hw_meas : AEStronglyMeasurable w μ)
    (hc_meas : AEStronglyMeasurable c μ)
    (hw_bd : ∀ᵐ a ∂μ, ‖w a‖ ≤ C_w a)
    (hc_norm : ∀ᵐ a ∂μ, ‖c a‖ ≤ 1)
    (hc_re : ∀ᵐ a ∂μ, (c a).re ≤ 0)
    (hCw_int : Integrable C_w μ)
    (k : ℕ) :
    ∃ C > 0, ∀ x : ℝ, 0 < x →
      ‖iteratedDeriv k (fun t : ℝ => ∫ a, w a * Complex.exp (c a / (t : ℂ)) ∂μ) x‖ ≤
        C * (1 + x⁻¹) ^ (2 * k) * ∫ a, ‖w a‖ * Real.exp ((c a).re / x) ∂μ := by
  obtain ⟨_, hiter⟩ := iteratedDeriv_integral_exp_inv w c C_w hw_meas hc_meas hw_bd hc_norm hc_re hCw_int
  obtain ⟨Ck, hCk, hbd⟩ := norm_evalExpInvTerms_le k
  refine ⟨Ck, hCk, fun x hx => ?_⟩
  rw [hiter k x hx]
  have hint_rhs : Integrable (fun a => ‖w a‖ * Real.exp ((c a).re / x)) μ := by
    refine hCw_int.mono' (hw_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
      ((continuous_id.div_const x).comp_aestronglyMeasurable
        (Complex.continuous_re.comp_aestronglyMeasurable hc_meas)))) ?_
    filter_upwards [hw_bd, hc_re] with a hwa hre
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
    have hexp1 : Real.exp ((c a).re / x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hre hx.le)
    nlinarith [norm_nonneg (w a)]
  have hpw_le : ∀ᵐ a ∂μ,
      ‖w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ)))‖ ≤
        Ck * (1 + x⁻¹) ^ (2 * k) * (‖w a‖ * Real.exp ((c a).re / x)) := by
    filter_upwards [hc_norm] with a hca
    rw [norm_mul, norm_mul, Complex.norm_exp]
    have hdiv_re : (c a / (x : ℂ)).re = (c a).re / x := by
      rw [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im]; ring
    rw [hdiv_re]
    have h1 := hbd (c a) x hca hx
    calc
      ‖w a‖ * (‖evalExpInvTerms (expInvTerms k) (c a) x‖ * Real.exp ((c a).re / x))
          ≤ ‖w a‖ * (Ck * (1 + x⁻¹) ^ (2 * k) * Real.exp ((c a).re / x)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.exp_nonneg _)) (norm_nonneg _)
      _ = Ck * (1 + x⁻¹) ^ (2 * k) * (‖w a‖ * Real.exp ((c a).re / x)) := by ring
  have hmeas_int : AEStronglyMeasurable
      (fun a => w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ)))) μ := by
    have h1 : AEStronglyMeasurable (fun a => evalExpInvTerms (expInvTerms k) (c a) x) μ := by
      clear hbd hpw_le
      induction (expInvTerms k) with
      | nil => simp [evalExpInvTerms]; exact aestronglyMeasurable_const
      | cons t ts ih =>
        rcases t with ⟨c₀, j, m⟩
        simp only [evalExpInvTerms, List.map_cons, List.sum_cons]
        exact ((aestronglyMeasurable_const.mul (hc_meas.pow j)).mul aestronglyMeasurable_const).add ih
    exact hw_meas.mul (h1.mul (Complex.continuous_exp.comp_aestronglyMeasurable
      ((continuous_id.div_const (x : ℂ)).comp_aestronglyMeasurable hc_meas)))
  calc
    ‖∫ a, w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ))) ∂μ‖
        ≤ ∫ a, ‖w a * (evalExpInvTerms (expInvTerms k) (c a) x * Complex.exp (c a / (x : ℂ)))‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ a, Ck * (1 + x⁻¹) ^ (2 * k) * (‖w a‖ * Real.exp ((c a).re / x)) ∂μ := by
          refine integral_mono_ae ?_ (hint_rhs.const_mul _) hpw_le
          refine (hint_rhs.const_mul (Ck * (1 + x⁻¹) ^ (2 * k))).mono' hmeas_int.norm ?_
          filter_upwards [hpw_le] with a ha; rw [norm_norm]; exact ha
    _ = Ck * (1 + x⁻¹) ^ (2 * k) * ∫ a, ‖w a‖ * Real.exp ((c a).re / x) ∂μ :=
          integral_const_mul _ _

/-- `iteratedDeriv` of a `C^∞` function on `(0, ∞)` is still `C^∞` on `(0, ∞)`. -/
lemma contDiffOn_iteratedDeriv_Ioi {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0)) :
    ∀ k : ℕ, ContDiffOn ℝ ∞ (iteratedDeriv k f) (Set.Ioi 0) := by
  intro k
  induction k with
  | zero => simpa using hf
  | succ k ih =>
    have h1 : ContDiffOn ℝ ∞ (derivWithin (iteratedDeriv k f) (Set.Ioi 0)) (Set.Ioi 0) :=
      ih.derivWithin isOpen_Ioi.uniqueDiffOn (by simp)
    refine h1.congr fun x hx => ?_
    rw [iteratedDeriv_succ]
    exact (derivWithin_of_isOpen isOpen_Ioi hx).symm

/-- `iteratedDeriv` commutes with `Complex.re` and `Complex.im` for `C^∞` functions on `(0, ∞)`. -/
lemma iteratedDeriv_complex_re (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t => (f t).re) x = (iteratedDeriv k f x).re := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t => (f t).re) =ᶠ[𝓝 x] fun t => (iteratedDeriv k f t).re :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => ih ht
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      ((contDiffOn_iteratedDeriv_Ioi f hf k).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

lemma iteratedDeriv_complex_im (f : ℝ → ℂ) (hf : ContDiffOn ℝ ∞ f (Set.Ioi 0))
    (k : ℕ) {x : ℝ} (hx : 0 < x) :
    iteratedDeriv k (fun t => (f t).im) x = (iteratedDeriv k f x).im := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, iteratedDeriv_succ]
    have hev : iteratedDeriv k (fun t => (f t).im) =ᶠ[𝓝 x] fun t => (iteratedDeriv k f t).im :=
      Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => ih ht
    rw [hev.deriv_eq]
    have hdiff : DifferentiableAt ℝ (iteratedDeriv k f) x :=
      ((contDiffOn_iteratedDeriv_Ioi f hf k).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hx)
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hdiff.hasDerivAt).deriv

/-! ## Part 4: `B(x)`, `M₀(x)`, Contour Deformation (Lemma 2.3), Lower Bound (Lemma 2.4), and `η₀` -/

noncomputable def BFun (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-s / x) * bFun s

noncomputable def M0Fun (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..1, Real.exp (-s / x) * (bFun s) ^ 2

/-- Entire contour integrand `G_x(w) = e^{-w} exp(-e^{2w} - x^{-1} e^{-w} + i e^{4w})`. -/
noncomputable def GContour (x : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (-w) *
    Complex.exp (-Complex.exp (2 * w) - ((x : ℂ)⁻¹) * Complex.exp (-w) + Complex.I * Complex.exp (4 * w))

noncomputable def ICont (x : ℝ) : ℂ :=
  ∫ u in Set.Ioi (Real.log 4), GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)

noncomputable def JCont (x : ℝ) : ℂ :=
  Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)

noncomputable def B1C (x : ℝ) : ℂ :=
  ∫ s in Set.Ioc (1 / 4 : ℝ) 1, (bFun s : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ))

noncomputable def M0C (x : ℝ) : ℂ :=
  ∫ s in Set.Ioc (0 : ℝ) 1, ((bFun s ^ 2 : ℝ) : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ))

lemma norm_GContour (x u θ : ℝ) (_hx : 0 < x) :
    ‖GContour x ((u : ℂ) + (θ : ℂ) * Complex.I)‖ =
      Real.exp (-u) *
        Real.exp (-Real.exp (2 * u) * Real.cos (2 * θ) -
          Real.exp (-u) * Real.cos θ / x - Real.exp (4 * u) * Real.sin (4 * θ)) := by
  simp only [GContour, norm_mul, Complex.norm_exp]
  congr 1
  · simp
  · congr 1
    have hre1 : (-(Complex.exp (2 * ((u : ℂ) + (θ : ℂ) * Complex.I)))).re =
        -Real.exp (2 * u) * Real.cos (2 * θ) := by
      have : 2 * ((u : ℂ) + (θ : ℂ) * Complex.I) = ((2 * u : ℝ) : ℂ) + ((2 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.neg_re, Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
        Complex.exp_ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    have hre2 : (((x : ℂ)⁻¹ * Complex.exp (-((u : ℂ) + (θ : ℂ) * Complex.I)))).re =
        Real.exp (-u) * Real.cos θ / x := by
      have : -((u : ℂ) + (θ : ℂ) * Complex.I) = ((-u : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, ← Complex.ofReal_inv, Complex.re_ofReal_mul,
        Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re, Complex.exp_ofReal_im,
        Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]
      ring
    have hre3 : (Complex.I * Complex.exp (4 * ((u : ℂ) + (θ : ℂ) * Complex.I))).re =
        -Real.exp (4 * u) * Real.sin (4 * θ) := by
      have : 4 * ((u : ℂ) + (θ : ℂ) * Complex.I) = ((4 * u : ℝ) : ℂ) + ((4 * θ : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.I_mul_re, Complex.exp_add_mul_I, Complex.mul_im, Complex.exp_ofReal_re,
        Complex.exp_ofReal_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]
      ring
    rw [Complex.add_re, Complex.sub_re]
    linarith [hre1, hre2, hre3]

lemma cos_ge_half_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 4) :
    (1 / 2 : ℝ) ≤ Real.cos θ := by
  have hle : Real.cos (Real.pi / 4) ≤ Real.cos θ :=
    Real.cos_le_cos_of_nonneg_of_le_pi h0 (by linarith [Real.pi_pos]) h1
  rw [Real.cos_pi_div_four] at hle
  have hsq : (1 / 2 : ℝ) ≤ Real.sqrt 2 / 2 := by
    have : (1 : ℝ) ≤ Real.sqrt 2 := by
      rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
    linarith
  linarith

lemma sin_nonneg_of_mem_Icc {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 8) :
    0 ≤ Real.sin (4 * θ) :=
  Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)

/-- Contour identity `BFun x = (ICont x + JCont x).im + (B1C x).re` for all `x > 0`. -/
lemma BFun_eq_contour (x : ℝ) (hx : 0 < x) :
    BFun x = (ICont x + JCont x).im + (B1C x).re := by
  have hsplit : BFun x = (∫ s in (0 : ℝ)..(1 / 4), Real.exp (-s / x) * bFun s) +
      (∫ s in (1 / 4 : ℝ)..1, Real.exp (-s / x) * bFun s) := by
    unfold BFun
    have hcont : Continuous (fun s => Real.exp (-s / x) * bFun s) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const x)).mul contDiff_bFun.continuous
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have hB1 : (∫ s in (1 / 4 : ℝ)..1, Real.exp (-s / x) * bFun s) = (B1C x).re := by
    rw [intervalIntegral.integral_of_le (by norm_num : (1 / 4 : ℝ) ≤ 1)]
    unfold B1C
    have hcontC : Continuous (fun s : ℝ => (bFun s : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ))) :=
      (Complex.continuous_ofReal.comp contDiff_bFun.continuous).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.div_const _))
    have hint : IntegrableOn (fun s : ℝ => (bFun s : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ)))
        (Set.Ioc (1 / 4 : ℝ) 1) volume :=
      hcontC.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  rw [hsplit, hB1]
  congr 1
  -- Show ∫ s in 0..(1/4), exp(-s/x) * bFun s = (ICont x + JCont x).im by Cauchy rectangle + L → ∞
  have hrect : ∀ L : ℝ, 4 < L →
      (∫ u in Real.log 4..Real.log L, GContour x (u : ℂ)) =
        (∫ u in Real.log 4..Real.log L, GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
        JCont x -
        Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I) := by
    intro L _
    have hdiff : Differentiable ℂ (GContour x) := by
      unfold GContour
      fun_prop
    have hcauchy := Complex.integral_boundary_rect_eq_zero_of_differentiableOn
      (GContour x) (Real.log 4 : ℂ) ((Real.log L : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)
      hdiff.differentiableOn
    simp only [Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_zero,
      mul_zero, zero_mul, mul_one, sub_zero, add_zero, zero_add, smul_eq_mul] at hcauchy
    unfold JCont
    linear_combination hcauchy
  -- Left side imaginary part equals ∫ s in (1/L)..(1/4), exp(-s/x) * bFun s
  have hLHS : ∀ L : ℝ, 4 < L →
      (∫ u in Real.log 4..Real.log L, GContour x (u : ℂ)).im =
        ∫ s in (1 / L)..(1 / 4), Real.exp (-s / x) * bFun s := by
    intro L hL
    have hcontG : Continuous (fun u : ℝ => GContour x (u : ℂ)) := by
      unfold GContour; fun_prop
    have him : (∫ u in Real.log 4..Real.log L, GContour x (u : ℂ)).im =
        ∫ u in Real.log 4..Real.log L, (GContour x (u : ℂ)).im := by
      rw [← Complex.imCLM_apply,
        ← ContinuousLinearMap.intervalIntegral_comp_comm _ (hcontG.intervalIntegrable _ _)]
      rfl
    rw [him]
    have hval : ∀ u : ℝ, (GContour x (u : ℂ)).im =
        Real.exp (-u) * (Real.exp (-(Real.exp (-u)) / x) * b0 (Real.exp (-u))) := by
      intro u
      unfold GContour b0
      have h1 : -Complex.exp (2 * (u : ℂ)) - (x : ℂ)⁻¹ * Complex.exp (-(u : ℂ)) +
          Complex.I * Complex.exp (4 * (u : ℂ)) =
          ((-Real.exp (2 * u) - Real.exp (-u) / x : ℝ) : ℂ) +
          ((Real.exp (4 * u) : ℝ) : ℂ) * Complex.I := by
        rw [show 2 * (u : ℂ) = ((2 * u : ℝ) : ℂ) by push_cast; ring,
            show 4 * (u : ℂ) = ((4 * u : ℝ) : ℂ) by push_cast; ring,
            ← Complex.ofReal_neg, ← Complex.ofReal_exp, ← Complex.ofReal_exp,
            ← Complex.ofReal_exp, ← Complex.ofReal_inv]
        push_cast; ring
      rw [h1, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.exp_add_mul_I]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_re,
        Complex.exp_ofReal_im, Complex.add_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re,
        Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, mul_one, mul_zero, zero_mul, add_zero, zero_add]
      have he2 : (Real.exp (-u) ^ 2)⁻¹ = Real.exp (2 * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have he4 : (Real.exp (-u) ^ 4)⁻¹ = Real.exp (4 * u) := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
      have hdiv_neg : -Real.exp (-u) / x = -(Real.exp (-u) / x) := by ring
      rw [he2, he4, hdiv_neg, Real.exp_sub, Real.exp_neg (Real.exp (-u) / x)]
      ring
    simp_rw [hval]
    have hcomp := intervalIntegral.integral_deriv_smul_comp
      (f := fun u => Real.exp (-u)) (f' := fun u => -Real.exp (-u))
      (g := fun s => Real.exp (-s / x) * bFun s)
      (a := Real.log 4) (b := Real.log L)
      (fun u _ => by simpa using (hasDerivAt_neg u).exp)
      (by fun_prop)
      ((Real.continuous_exp.comp (continuous_id.neg.div_const x)).mul contDiff_bFun.continuous)
    have hlog4 : Real.exp (-Real.log 4) = 1 / 4 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    have hlogL : Real.exp (-Real.log L) = 1 / L := by
      rw [Real.exp_neg, Real.exp_log (by linarith)]; rw [one_div]
    rw [hlog4, hlogL, intervalIntegral.integral_symm (1 / L) (1 / 4)] at hcomp
    have hcongr : ∫ u in Real.log 4..Real.log L,
        (-Real.exp (-u)) • ((fun s => Real.exp (-s / x) * bFun s) ∘ fun u => Real.exp (-u)) u =
        -(∫ u in Real.log 4..Real.log L,
          Real.exp (-u) * (Real.exp (-Real.exp (-u) / x) * b0 (Real.exp (-u)))) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun u hu => ?_
      have hlog_le : Real.log 4 ≤ Real.log L := Real.log_le_log (by norm_num) hL.le
      rw [Set.uIcc_of_le hlog_le] at hu
      have hu_le : Real.exp (-u) ≤ 1 / 4 := by
        rw [← hlog4]; exact Real.exp_le_exp.mpr (neg_le_neg hu.1)
      simp only [Function.comp_apply, smul_eq_mul]
      rw [bFun_eq_b0_on_Ioc (Real.exp_pos _) hu_le]; ring
    rw [hcongr] at hcomp
    linarith
  -- Limits as L → ∞
  have hlim_LHS : Tendsto (fun L : ℝ => ∫ s in (1 / L)..(1 / 4), Real.exp (-s / x) * bFun s)
      atTop (𝓝 (∫ s in (0 : ℝ)..(1 / 4), Real.exp (-s / x) * bFun s)) := by
    have hcont : Continuous (fun s => Real.exp (-s / x) * bFun s) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const x)).mul contDiff_bFun.continuous
    have h0 : Tendsto (fun t : ℝ => ∫ s in t..(1 / 4), Real.exp (-s / x) * bFun s) (𝓝 0)
        (𝓝 (∫ s in (0 : ℝ)..(1 / 4), Real.exp (-s / x) * bFun s)) := by
      have hsub := intervalIntegral.continuous_primitive (μ := volume) (fun a b => hcont.intervalIntegrable a b) (1 / 4)
      have hneg := (hsub.neg.continuousAt (x := 0)).tendsto
      rw [Pi.neg_apply, ← intervalIntegral.integral_symm (1 / 4) 0] at hneg
      refine hneg.congr fun t => ?_
      exact (intervalIntegral.integral_symm (1 / 4) t).symm
    exact h0.comp (tendsto_const_nhds.div_atTop tendsto_id)
  have hI_int : IntegrableOn (fun u : ℝ => GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
      (Set.Ioi (Real.log 4)) volume := by
    have hcont : Continuous (fun u : ℝ => GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) := by
      unfold GContour; fun_prop
    refine (integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.log 4)).mono'
      hcont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [norm_GContour x u (Real.pi / 8) hx]
    have hpi8 : Real.sin (4 * (Real.pi / 8)) = 1 := by
      rw [show 4 * (Real.pi / 8) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hcos1 : 0 ≤ Real.cos (2 * (Real.pi / 8)) := by
      have := cos_ge_half_of_mem_Icc (by positivity : 0 ≤ 2 * (Real.pi / 8)) (by linarith [Real.pi_pos])
      linarith
    have hcos2 : 0 ≤ Real.cos (Real.pi / 8) := by
      have := cos_ge_half_of_mem_Icc (by positivity : 0 ≤ Real.pi / 8) (by linarith [Real.pi_pos])
      linarith
    have hle0 : -Real.exp (2 * u) * Real.cos (2 * (Real.pi / 8)) -
        Real.exp (-u) * Real.cos (Real.pi / 8) / x - Real.exp (4 * u) * Real.sin (4 * (Real.pi / 8)) ≤ 0 := by
      rw [hpi8, mul_one]
      have h1 : 0 ≤ Real.exp (2 * u) * Real.cos (2 * (Real.pi / 8)) := mul_nonneg (Real.exp_nonneg _) hcos1
      have h2 : 0 ≤ Real.exp (-u) * Real.cos (Real.pi / 8) / x := by positivity
      linarith [Real.exp_nonneg (4 * u)]
    have hexp1 : Real.exp _ ≤ 1 := Real.exp_le_one_iff.mpr hle0
    simpa [neg_one_mul] using mul_le_mul_of_nonneg_left hexp1 (Real.exp_nonneg (-u))
  have hlim_top : Tendsto
      (fun L : ℝ => ∫ u in Real.log 4..Real.log L, GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
      atTop (𝓝 (ICont x)) :=
    MeasureTheory.intervalIntegral_tendsto_integral_Ioi (Real.log 4) hI_int Real.tendsto_log_atTop
  have hlim_right : Tendsto
      (fun L : ℝ => Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id).const_mul (Real.pi / 8))
    filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with L hL
    rw [norm_mul, Complex.norm_I, one_mul]
    have hbd : ∀ θ ∈ Set.uIoc (0 : ℝ) (Real.pi / 8),
        ‖GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ 1 / L := by
      intro θ hθ
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 8)] at hθ
      rw [norm_GContour x (Real.log L) θ hx]
      have hLpos : 0 < L := by linarith
      have hexp_neg : Real.exp (-Real.log L) = 1 / L := by
        rw [Real.exp_neg, Real.exp_log hLpos, one_div]
      rw [hexp_neg]
      have hc1 : 0 ≤ Real.cos (2 * θ) :=
        by linarith [cos_ge_half_of_mem_Icc (by linarith [hθ.1] : (0 : ℝ) ≤ 2 * θ) (by linarith [hθ.2] : 2 * θ ≤ Real.pi / 4)]
      have hc2 : 0 ≤ Real.cos θ :=
        by linarith [cos_ge_half_of_mem_Icc (by linarith [hθ.1] : (0 : ℝ) ≤ θ) (by linarith [hθ.2, Real.pi_pos] : θ ≤ Real.pi / 4)]
      have hs4 : 0 ≤ Real.sin (4 * θ) := sin_nonneg_of_mem_Icc hθ.1.le hθ.2
      have hle0 : -Real.exp (2 * Real.log L) * Real.cos (2 * θ) -
          (1 / L) * Real.cos θ / x - Real.exp (4 * Real.log L) * Real.sin (4 * θ) ≤ 0 := by
        have h1 : 0 ≤ Real.exp (2 * Real.log L) * Real.cos (2 * θ) := mul_nonneg (Real.exp_nonneg _) hc1
        have h2 : 0 ≤ (1 / L) * Real.cos θ / x := by positivity
        have h3 : 0 ≤ Real.exp (4 * Real.log L) * Real.sin (4 * θ) := mul_nonneg (Real.exp_nonneg _) hs4
        linarith
      simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hle0) (by positivity : 0 ≤ 1 / L)
    calc
      ‖∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I)‖
          ≤ (1 / L) * |Real.pi / 8 - 0| :=
            intervalIntegral.norm_integral_le_of_norm_le_const hbd
      _ = Real.pi / 8 * L⁻¹ := by
            rw [sub_zero, abs_of_pos (by positivity), one_div]; ring
  have hlim_RHS : Tendsto
      (fun L : ℝ => ((∫ u in Real.log 4..Real.log L, GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
        JCont x -
        Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I)).im)
      atTop (𝓝 (ICont x + JCont x).im) := by
    have h1 := (hlim_top.add (tendsto_const_nhds (x := JCont x))).sub hlim_right
    rw [sub_zero] at h1
    exact Complex.continuous_im.continuousAt.tendsto.comp h1
  have hlim_LHS' : Tendsto
      (fun L : ℝ => ((∫ u in Real.log 4..Real.log L, GContour x ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
        JCont x -
        Complex.I * ∫ θ in (0 : ℝ)..(Real.pi / 8), GContour x ((Real.log L : ℂ) + (θ : ℂ) * Complex.I)).im)
      atTop (𝓝 (∫ s in (0 : ℝ)..(1 / 4), Real.exp (-s / x) * bFun s)) := by
    refine hlim_LHS.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop (4 : ℝ)] with L hL
    rw [← hLHS L hL, hrect L hL]
  exact tendsto_nhds_unique hlim_LHS' hlim_RHS

/-- Smoothness and `exp(-(1/16) * x^(-4/5))` decay of all derivatives of `BFun` on `(0, 1]` (Lemma 2.3). -/
lemma BFun_smooth_and_decay :
    ContDiffOn ℝ ∞ BFun (Set.Ioi 0) ∧
    ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, 0 < x → x ≤ 1 →
      |iteratedDeriv k BFun x| ≤ C * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
  let wI : ℝ → ℂ := fun u =>
    Complex.exp (-((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) *
      Complex.exp (-Complex.exp (2 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)) +
        Complex.I * Complex.exp (4 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)))
  let cI : ℝ → ℂ := fun u => -Complex.exp (-((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I))
  have hI_eq : ∀ x : ℝ, ICont x = ∫ u in Set.Ioi (Real.log 4), wI u * Complex.exp (cI u / (x : ℂ)) := by
    intro x; unfold ICont GContour; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    dsimp only [wI, cI]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [div_eq_mul_inv]; ring
  have hwI_norm : ∀ u : ℝ, ‖wI u‖ =
      Real.exp (-u) * Real.exp (-Real.exp (2 * u) * Real.cos (Real.pi / 4) - Real.exp (4 * u)) := by
    intro u; dsimp only [wI]
    rw [norm_mul, Complex.norm_exp, Complex.norm_exp]
    congr 1
    · simp
    · congr 1
      have hre1 : (-Complex.exp (2 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I))).re =
          -Real.exp (2 * u) * Real.cos (Real.pi / 4) := by
        have : 2 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
            ((2 * u : ℝ) : ℂ) + ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.neg_re, Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
          Complex.exp_ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hre2 : (Complex.I * Complex.exp (4 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I))).re =
          -Real.exp (4 * u) := by
        have : 4 * ((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
            ((4 * u : ℝ) : ℂ) + ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.I_mul_re, Complex.exp_add_mul_I, Complex.mul_im, Complex.exp_ofReal_re,
          Complex.exp_ofReal_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Real.sin_pi_div_two]
        ring
      rw [Complex.add_re, hre1, hre2]; ring
  have hcI_re : ∀ u : ℝ, (cI u).re = -Real.exp (-u) * Real.cos (Real.pi / 8) := by
    intro u; dsimp only [cI]
    have : -((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
        ((-u : ℝ) : ℂ) + ((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.neg_re, Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
      Complex.exp_ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]; ring
  have hwI_meas : AEStronglyMeasurable wI (volume.restrict (Set.Ioi (Real.log 4))) := by unfold wI; fun_prop
  have hcI_meas : AEStronglyMeasurable cI (volume.restrict (Set.Ioi (Real.log 4))) := by unfold cI; fun_prop
  have hwI_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioi (Real.log 4))), ‖wI u‖ ≤ Real.exp (-u) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
    rw [hwI_norm]
    have hle0 : -Real.exp (2 * u) * Real.cos (Real.pi / 4) - Real.exp (4 * u) ≤ 0 := by
      have h1 : 0 ≤ Real.exp (2 * u) * Real.cos (Real.pi / 4) :=
        mul_nonneg (Real.exp_nonneg _) (by linarith [cos_ge_half_of_mem_Icc (by positivity) le_rfl])
      linarith [Real.exp_nonneg (4 * u)]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hle0) (Real.exp_nonneg (-u))
  have hcI_norm : ∀ᵐ u ∂(volume.restrict (Set.Ioi (Real.log 4))), ‖cI u‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    dsimp only [cI]; rw [norm_neg, Complex.norm_exp]
    have hre : (-((u : ℂ) + ((Real.pi / 8 : ℝ) : ℂ) * Complex.I)).re = -u := by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    rw [hre]
    have hlog : Real.exp (-u) ≤ 1 / 4 := by
      have : Real.exp (-Real.log 4) = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
      rw [← this]; exact Real.exp_le_exp.mpr (neg_le_neg hu.le)
    linarith
  have hcI_re_ae : ∀ᵐ u ∂(volume.restrict (Set.Ioi (Real.log 4))), (cI u).re ≤ 0 := by
    filter_upwards with u; rw [hcI_re]
    have := cos_ge_half_of_mem_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 8) (by linarith [Real.pi_pos])
    nlinarith [Real.exp_nonneg (-u)]
  have hI_Cw_int : Integrable (fun u => Real.exp (-u)) (volume.restrict (Set.Ioi (Real.log 4))) := by
    have h := integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.log 4)
    simpa [IntegrableOn, neg_one_mul] using h
  let wJ : ℝ → ℂ := fun θ =>
    Complex.I * Complex.exp (-((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)) *
      Complex.exp (-Complex.exp (2 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)) +
        Complex.I * Complex.exp (4 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)))
  let cJ : ℝ → ℂ := fun θ => -Complex.exp (-((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I))
  have hJ_eq : ∀ x : ℝ, JCont x = ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 8), wJ θ * Complex.exp (cJ θ / (x : ℂ)) := by
    intro x; unfold JCont GContour
    rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 8), ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioc fun θ _ => ?_
    dsimp only [wJ, cJ]
    simp only [mul_assoc]
    congr 1
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1; rw [div_eq_mul_inv]; ring
  have hcJ_re : ∀ θ : ℝ, (cJ θ).re = -(1 / 4 : ℝ) * Real.cos θ := by
    intro θ; dsimp only [cJ]
    have : -((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I) =
        ((-Real.log 4 : ℝ) : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.neg_re, Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
      Complex.exp_ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im, Real.cos_neg]
    have h4 : Real.exp (-Real.log 4) = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [h4]; ring
  have hwJ_meas : AEStronglyMeasurable wJ (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))) := by unfold wJ; fun_prop
  have hcJ_meas : AEStronglyMeasurable cJ (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))) := by unfold cJ; fun_prop
  have hwJ_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))), ‖wJ θ‖ ≤ 1 / 4 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
    dsimp only [wJ]
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp, Complex.norm_exp]
    have hre0 : (-((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)).re = -Real.log 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have h4 : Real.exp (-Real.log 4) = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hre0, h4]
    have hre1 : (-Complex.exp (2 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)) +
        Complex.I * Complex.exp (4 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I))).re ≤ 0 := by
      have ha : (-Complex.exp (2 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I))).re =
          -Real.exp (2 * Real.log 4) * Real.cos (2 * θ) := by
        have : 2 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I) =
            ((2 * Real.log 4 : ℝ) : ℂ) + ((2 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.neg_re, Complex.exp_add_mul_I, Complex.mul_re, Complex.exp_ofReal_re,
          Complex.exp_ofReal_im, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
      have hb : (Complex.I * Complex.exp (4 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I))).re =
          -Real.exp (4 * Real.log 4) * Real.sin (4 * θ) := by
        have : 4 * ((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I) =
            ((4 * Real.log 4 : ℝ) : ℂ) + ((4 * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.I_mul_re, Complex.exp_add_mul_I, Complex.mul_im, Complex.exp_ofReal_re,
          Complex.exp_ofReal_im, Complex.add_im, Complex.cos_ofReal_im, Complex.mul_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re, Complex.I_im]; ring
      rw [Complex.add_re, ha, hb]
      have hc := cos_ge_half_of_mem_Icc (by linarith [hθ.1] : (0 : ℝ) ≤ 2 * θ) (by linarith [hθ.2] : 2 * θ ≤ Real.pi / 4)
      have hs := sin_nonneg_of_mem_Icc hθ.1.le hθ.2
      nlinarith [Real.exp_nonneg (2 * Real.log 4), Real.exp_nonneg (4 * Real.log 4)]
    simpa using mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr hre1) (by norm_num : (0 : ℝ) ≤ 1 / 4)
  have hcJ_norm : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))), ‖cJ θ‖ ≤ 1 := by
    filter_upwards with θ; dsimp only [cJ]; rw [norm_neg, Complex.norm_exp]
    have hre0 : (-((Real.log 4 : ℂ) + (θ : ℂ) * Complex.I)).re = -Real.log 4 := by
      simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
        Complex.ofReal_im, Complex.I_im]; ring
    have h4 : Real.exp (-Real.log 4) = 1 / 4 := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
    rw [hre0, h4]; norm_num
  have hcJ_re_ae : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))), (cJ θ).re ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ; rw [hcJ_re]
    have := cos_ge_half_of_mem_Icc (by linarith [hθ.1] : (0 : ℝ) ≤ θ) (by linarith [hθ.2, Real.pi_pos])
    linarith
  have hJ_Cw_int : Integrable (fun _ : ℝ => (1 / 4 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hwB1_meas : AEStronglyMeasurable (fun s : ℝ => (bFun s : ℂ)) (volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)) :=
    (Complex.continuous_ofReal.comp contDiff_bFun.continuous).aestronglyMeasurable
  have hcB1_meas : AEStronglyMeasurable (fun s : ℝ => -(s : ℂ)) (volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)) :=
    (Complex.continuous_ofReal.neg).aestronglyMeasurable
  have hwB1_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)), ‖(bFun s : ℂ)‖ ≤ 1 := by
    filter_upwards with s; rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_bFun_le_one s
  have hcB1_norm : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)), ‖-(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hs.1])]; exact hs.2
  have hcB1_re : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)), (-(s : ℂ)).re ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp; linarith [hs.1]
  have hB1_Cw_int : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hI_cd : ContDiffOn ℝ ∞ ICont (Set.Ioi 0) :=
    (iteratedDeriv_integral_exp_inv wI cI _ hwI_meas hcI_meas hwI_ae hcI_norm hcI_re_ae hI_Cw_int).1.congr
      fun x _ => hI_eq x
  have hJ_cd : ContDiffOn ℝ ∞ JCont (Set.Ioi 0) :=
    (iteratedDeriv_integral_exp_inv wJ cJ _ hwJ_meas hcJ_meas hwJ_ae hcJ_norm hcJ_re_ae hJ_Cw_int).1.congr
      fun x _ => hJ_eq x
  have hB1_cd : ContDiffOn ℝ ∞ B1C (Set.Ioi 0) :=
    (iteratedDeriv_integral_exp_inv _ _ _ hwB1_meas hcB1_meas hwB1_ae hcB1_norm hcB1_re hB1_Cw_int).1
  have hB_cd : ContDiffOn ℝ ∞ BFun (Set.Ioi 0) := by
    have h1 : ContDiffOn ℝ ∞ (fun x => (ICont x + JCont x).im + (B1C x).re) (Set.Ioi 0) :=
      (Complex.imCLM.contDiff.comp_contDiffOn (hI_cd.add hJ_cd)).add
        (Complex.reCLM.contDiff.comp_contDiffOn hB1_cd)
    exact h1.congr fun x hx => BFun_eq_contour x hx
  refine ⟨hB_cd, fun k => ?_⟩
  obtain ⟨CI, hCI, hI_bd⟩ := norm_iteratedDeriv_integral_exp_inv_le
    wI cI _ hwI_meas hcI_meas hwI_ae hcI_norm hcI_re_ae hI_Cw_int k
  obtain ⟨CJ, hCJ, hJ_bd⟩ := norm_iteratedDeriv_integral_exp_inv_le
    wJ cJ _ hwJ_meas hcJ_meas hwJ_ae hcJ_norm hcJ_re_ae hJ_Cw_int k
  obtain ⟨CB1, hCB1, hB1_bd⟩ := norm_iteratedDeriv_integral_exp_inv_le
    _ _ _ hwB1_meas hcB1_meas hwB1_ae hcB1_norm hcB1_re hB1_Cw_int k
  obtain ⟨Cabs, hCabs, habs⟩ := inv_pow_mul_exp_neg_rpow_le (1 / 8) (4 / 5) (by norm_num) (by norm_num) (2 * k)
  let Ctot : ℝ := (CI * (1 / 4) + CJ * (Real.pi / 32) + CB1 * (3 / 4)) * Cabs
  refine ⟨Ctot, by positivity, fun x hx hx1 => ?_⟩
  have hB_loc : BFun =ᶠ[𝓝 x] fun t => (ICont t).im + (JCont t).im + (B1C t).re :=
    Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => by
      rw [BFun_eq_contour t ht, Complex.add_im]
  have hI_at : ContDiffAt ℝ k ICont x := (hI_cd.contDiffAt (Ioi_mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hJ_at : ContDiffAt ℝ k JCont x := (hJ_cd.contDiffAt (Ioi_mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hB1_at : ContDiffAt ℝ k B1C x := (hB1_cd.contDiffAt (Ioi_mem_nhds hx)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hderiv_split : iteratedDeriv k BFun x =
      (iteratedDeriv k ICont x).im + (iteratedDeriv k JCont x).im + (iteratedDeriv k B1C x).re := by
    rw [hB_loc.iteratedDeriv_eq]
    have h1 := iteratedDeriv_add (f := fun t => (ICont t).im) (g := fun t => (JCont t).im)
      (Complex.imCLM.contDiff.contDiffAt.comp x hI_at)
      (Complex.imCLM.contDiff.contDiffAt.comp x hJ_at)
    have h2 := iteratedDeriv_add (f := fun t => (ICont t).im + (JCont t).im) (g := fun t => (B1C t).re)
      ((Complex.imCLM.contDiff.contDiffAt.comp x hI_at).add
        (Complex.imCLM.contDiff.contDiffAt.comp x hJ_at))
      (Complex.reCLM.contDiff.contDiffAt.comp x hB1_at)
    change iteratedDeriv k ((fun t => (ICont t).im + (JCont t).im) + (fun t => (B1C t).re)) x = _
    rw [h2]
    change iteratedDeriv k ((fun t => (ICont t).im) + (fun t => (JCont t).im)) x +
      iteratedDeriv k (fun t => (B1C t).re) x = _
    rw [h1, iteratedDeriv_complex_im _ hI_cd k hx, iteratedDeriv_complex_im _ hJ_cd k hx,
      iteratedDeriv_complex_re _ hB1_cd k hx]
  have hx_rpow : x ^ (-(4 / 5 : ℝ)) ≤ x⁻¹ := by
    rw [← Real.rpow_neg_one x]
    exact Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
  -- Bound each piece by const * (1 + x⁻¹)^(2k) * exp(-(1/8) x^(-4/5))
  have hI_piece : |(iteratedDeriv k ICont x).im| ≤
      CI * (1 / 4) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
    have h1 : |(iteratedDeriv k ICont x).im| ≤ ‖iteratedDeriv k ICont x‖ := Complex.abs_im_le_norm _
    have h2 : iteratedDeriv k ICont x =
        iteratedDeriv k (fun t : ℝ => ∫ u in Set.Ioi (Real.log 4), wI u * Complex.exp (cI u / (t : ℂ))) x := by
      congr 1; ext t; exact hI_eq t
    rw [h2] at h1
    have h3 := le_trans h1 (hI_bd x hx)
    have hint_le : ∫ u in Set.Ioi (Real.log 4), ‖wI u‖ * Real.exp ((cI u).re / x) ≤
        (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
      have hpw : ∀ u : ℝ, ‖wI u‖ * Real.exp ((cI u).re / x) ≤
          Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) * Real.exp (-u) := by
        intro u
        rw [hwI_norm, hcI_re, mul_assoc, ← Real.exp_add]
        have hcos4 : 0 ≤ Real.cos (Real.pi / 4) := by linarith [cos_ge_half_of_mem_Icc (by positivity) le_rfl]
        have hcos8 : (1 / 2 : ℝ) ≤ Real.cos (Real.pi / 8) :=
          cos_ge_half_of_mem_Icc (by positivity) (by linarith [Real.pi_pos])
        have h_exp_le : -Real.exp (2 * u) * Real.cos (Real.pi / 4) - Real.exp (4 * u) +
            -Real.exp (-u) * Real.cos (Real.pi / 8) / x ≤ -(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ)) := by
          have hsad := saddle_lower_bound u x hx
          have hinv_u : Real.exp (-u) = (Real.exp u)⁻¹ := Real.exp_neg u
          have hterm2 : 1 / (2 * x * Real.exp u) ≤ Real.exp (-u) * Real.cos (Real.pi / 8) / x := by
            rw [hinv_u]
            have : 1 / (2 * x * Real.exp u) = (Real.exp u)⁻¹ * (1 / 2) / x := by
              have : Real.exp u ≠ 0 := (Real.exp_pos u).ne'
              field_simp
            rw [this]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hcos8 (by positivity)) hx.le
          have hterm1 : 0 ≤ Real.exp (2 * u) * Real.cos (Real.pi / 4) := mul_nonneg (Real.exp_nonneg _) hcos4
          have hneg_div : -Real.exp (-u) * Real.cos (Real.pi / 8) / x = -(Real.exp (-u) * Real.cos (Real.pi / 8) / x) := by ring
          linarith
        have := Real.exp_le_exp.mpr h_exp_le
        calc Real.exp (-u) * Real.exp _ ≤ Real.exp (-u) * Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) :=
              mul_le_mul_of_nonneg_left this (Real.exp_nonneg _)
          _ = Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) * Real.exp (-u) := by ring
      have hint_lhs : Integrable (fun u => ‖wI u‖ * Real.exp ((cI u).re / x))
          (volume.restrict (Set.Ioi (Real.log 4))) := by
        refine (hI_Cw_int.const_mul (Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))))).mono'
          (hwI_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
            ((continuous_id.div_const x).comp_aestronglyMeasurable
              (Complex.continuous_re.comp_aestronglyMeasurable hcI_meas)))) ?_
        filter_upwards with u
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]
        exact hpw u
      calc ∫ u in Set.Ioi (Real.log 4), ‖wI u‖ * Real.exp ((cI u).re / x)
          ≤ ∫ u in Set.Ioi (Real.log 4), Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) * Real.exp (-u) :=
            integral_mono hint_lhs (hI_Cw_int.const_mul _) hpw
        _ = Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) * ∫ u in Set.Ioi (Real.log 4), Real.exp (-u) :=
            integral_const_mul _ _
        _ = (1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
            have hval : ∫ u in Set.Ioi (Real.log 4), Real.exp (-u) = 1 / 4 := by
              have h0 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) (Real.log 4)
              simp only [neg_one_mul] at h0
              rw [h0, Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
            rw [hval]; ring
    have hexp_cmp : Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ))) ≤
        Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.rpow_nonneg hx.le (-(4 / 5 : ℝ))])
    rw [h2]
    calc |(iteratedDeriv k (fun t : ℝ => ∫ u in Set.Ioi (Real.log 4), wI u * Complex.exp (cI u / (t : ℂ))) x).im|
        ≤ CI * (1 + x⁻¹) ^ (2 * k) * ((1 / 4 : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          le_trans h3 (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ ≤ CI * (1 + x⁻¹) ^ (2 * k) * ((1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp_cmp (by norm_num)) (by positivity)
      _ = CI * (1 / 4) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by ring
  have hJ_piece : |(iteratedDeriv k JCont x).im| ≤
      CJ * (Real.pi / 32) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
    have h1 : |(iteratedDeriv k JCont x).im| ≤ ‖iteratedDeriv k JCont x‖ := Complex.abs_im_le_norm _
    have h2 : iteratedDeriv k JCont x =
        iteratedDeriv k (fun t : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 8), wJ θ * Complex.exp (cJ θ / (t : ℂ))) x := by
      congr 1; ext t; exact hJ_eq t
    rw [h2] at h1
    have h3 := le_trans h1 (hJ_bd x hx)
    have hint_le : ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 8), ‖wJ θ‖ * Real.exp ((cJ θ).re / x) ≤
        (Real.pi / 32 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
      have hconst_int : Integrable (fun _ : ℝ => (1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))))
          (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hpw : ∀ᵐ θ ∂(volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))),
          ‖wJ θ‖ * Real.exp ((cJ θ).re / x) ≤
          (1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
        filter_upwards [hwJ_ae, ae_restrict_mem measurableSet_Ioc] with θ hw hθ
        rw [hcJ_re]
        have hcos := cos_ge_half_of_mem_Icc (by linarith [hθ.1] : (0 : ℝ) ≤ θ) (by linarith [hθ.2, Real.pi_pos])
        have hle : -(1 / 4 : ℝ) * Real.cos θ / x ≤ -(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)) := by
          have h1 : -(1 / 4 : ℝ) * Real.cos θ / x ≤ -(1 / 8 : ℝ) * x⁻¹ := by
            rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr hx]
          linarith
        exact mul_le_mul hw (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) (by norm_num)
      have hint_lhs : Integrable (fun θ => ‖wJ θ‖ * Real.exp ((cJ θ).re / x))
          (volume.restrict (Set.Ioc (0 : ℝ) (Real.pi / 8))) :=
        hconst_int.mono' (hwJ_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
          ((continuous_id.div_const x).comp_aestronglyMeasurable
            (Complex.continuous_re.comp_aestronglyMeasurable hcJ_meas))))
          (by filter_upwards [hpw] with θ h; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]; exact h)
      calc ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 8), ‖wJ θ‖ * Real.exp ((cJ θ).re / x)
          ≤ ∫ _ in Set.Ioc (0 : ℝ) (Real.pi / 8), (1 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) :=
            integral_mono_ae hint_lhs hconst_int hpw
        _ = (Real.pi / 32 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity)]
            ring
    rw [h2]
    calc |(iteratedDeriv k (fun t : ℝ => ∫ θ in Set.Ioc (0 : ℝ) (Real.pi / 8), wJ θ * Complex.exp (cJ θ / (t : ℂ))) x).im|
        ≤ CJ * (1 + x⁻¹) ^ (2 * k) * ((Real.pi / 32 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          le_trans h3 (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ = CJ * (Real.pi / 32) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by ring
  have hB1_piece : |(iteratedDeriv k B1C x).re| ≤
      CB1 * (3 / 4) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
    have h1 : |(iteratedDeriv k B1C x).re| ≤ ‖iteratedDeriv k B1C x‖ := Complex.abs_re_le_norm _
    have h3 := le_trans h1 (hB1_bd x hx)
    have hint_le : ∫ s in Set.Ioc (1 / 4 : ℝ) 1, ‖(bFun s : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x) ≤
        (3 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
      have hconst_int : Integrable (fun _ : ℝ => Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))))
          (volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)) := integrableOn_const (hs := measure_Ioc_lt_top.ne)
      have hpw : ∀ᵐ s ∂(volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)),
          ‖(bFun s : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x) ≤
          Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
        filter_upwards [hwB1_ae, ae_restrict_mem measurableSet_Ioc] with s hw hs
        have hre : (-(s : ℂ)).re = -s := by simp
        rw [hre]
        have hle : -s / x ≤ -(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)) := by
          have h1 : -s / x ≤ -(1 / 4 : ℝ) * x⁻¹ := by rw [div_eq_mul_inv]; nlinarith [hs.1, inv_pos.mpr hx]
          linarith [Real.rpow_nonneg hx.le (-(4 / 5 : ℝ))]
        simpa using mul_le_mul hw (Real.exp_le_exp.mpr hle) (Real.exp_nonneg _) zero_le_one
      have hint_lhs : Integrable (fun s => ‖(bFun s : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x))
          (volume.restrict (Set.Ioc (1 / 4 : ℝ) 1)) :=
        hconst_int.mono' (hwB1_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
          ((continuous_id.div_const x).comp_aestronglyMeasurable
            (Complex.continuous_re.comp_aestronglyMeasurable hcB1_meas))))
          (by filter_upwards [hpw] with s h; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]; exact h)
      calc ∫ s in Set.Ioc (1 / 4 : ℝ) 1, ‖(bFun s : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x)
          ≤ ∫ _ in Set.Ioc (1 / 4 : ℝ) 1, Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) :=
            integral_mono_ae hint_lhs hconst_int hpw
        _ = (3 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
            rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]
            ring
    calc |(iteratedDeriv k B1C x).re|
        ≤ CB1 * (1 + x⁻¹) ^ (2 * k) * ((3 / 4 : ℝ) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          le_trans h3 (mul_le_mul_of_nonneg_left hint_le (by positivity))
      _ = CB1 * (3 / 4) * (1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by ring
  rw [hderiv_split]
  have htri : |(iteratedDeriv k ICont x).im + (iteratedDeriv k JCont x).im + (iteratedDeriv k B1C x).re| ≤
      |(iteratedDeriv k ICont x).im| + |(iteratedDeriv k JCont x).im| + |(iteratedDeriv k B1C x).re| :=
    le_trans (abs_add_le _ _) (add_le_add (abs_add_le _ _) le_rfl)
  have hsum : |(iteratedDeriv k ICont x).im| + |(iteratedDeriv k JCont x).im| + |(iteratedDeriv k B1C x).re| ≤
      (CI * (1 / 4) + CJ * (Real.pi / 32) + CB1 * (3 / 4)) *
        ((1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)))) := by
    linarith [hI_piece, hJ_piece, hB1_piece]
  have habs_x := habs x hx hx1
  have h16 : -((1 / 8 : ℝ) / 2) = -(1 / 16 : ℝ) := by norm_num
  rw [h16] at habs_x
  calc
    |(iteratedDeriv k ICont x).im + (iteratedDeriv k JCont x).im + (iteratedDeriv k B1C x).re|
        ≤ (CI * (1 / 4) + CJ * (Real.pi / 32) + CB1 * (3 / 4)) *
            ((1 + x⁻¹) ^ (2 * k) * Real.exp (-(1 / 8 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          le_trans htri hsum
    _ ≤ (CI * (1 / 4) + CJ * (Real.pi / 32) + CB1 * (3 / 4)) *
          (Cabs * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)))) :=
          mul_le_mul_of_nonneg_left habs_x (by positivity)
    _ = Ctot * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by dsimp only [Ctot]; ring

/-- `M0Fun x > 0` for every `x > 0`. -/
lemma M0Fun_pos {x : ℝ} (_hx : 0 < x) : 0 < M0Fun x := by
  unfold M0Fun
  refine intervalIntegral.integral_pos (by norm_num : (0 : ℝ) < 1) ?_ ?_ ?_
  · exact ((Real.continuous_exp.comp (continuous_id.neg.div_const x)).mul
      (contDiff_bFun.continuous.pow 2)).continuousOn
  · intro s _; positivity
  · refine ⟨sWitness, ⟨sWitness_pos.le, by linarith [sWitness_lt_quarter]⟩, ?_⟩
    exact mul_pos (Real.exp_pos _) (pow_pos bFun_sWitness_pos 2)

/-- Helper inequality `(1/6) exp(-x^(-2/3)) ≤ x^(5/3)` for `0 < x ≤ 1`. -/
lemma exp_neg_rpow_le_rpow_five_thirds {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) :
    (1 / 6 : ℝ) * Real.exp (-x ^ (-(2 / 3 : ℝ))) ≤ x ^ ((5 / 3 : ℝ)) := by
  have h1 := Real.pow_div_factorial_le_exp (x ^ (-(2 / 3 : ℝ))) (Real.rpow_nonneg hx.le _) 3
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le] at h1
  have he : -(2 / 3 : ℝ) * (3 : ℕ) = -2 := by push_cast; ring
  have hfac : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  rw [he, hfac] at h1
  have hle : x ^ (-(5 / 3 : ℝ)) ≤ x ^ (-(2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_ge hx hx1 (by norm_num)
  have h2 : x ^ (-(5 / 3 : ℝ)) / 6 ≤ Real.exp (x ^ (-(2 / 3 : ℝ))) := by linarith
  have hmul := mul_le_mul_of_nonneg_right h2 (mul_pos (Real.rpow_pos_of_pos hx (5 / 3 : ℝ))
    (Real.exp_pos (-x ^ (-(2 / 3 : ℝ))))).le
  have hL : x ^ (-(5 / 3 : ℝ)) / 6 * (x ^ ((5 / 3 : ℝ)) * Real.exp (-x ^ (-(2 / 3 : ℝ)))) =
      (1 / 6 : ℝ) * Real.exp (-x ^ (-(2 / 3 : ℝ))) := by
    have : x ^ (-(5 / 3 : ℝ)) * x ^ ((5 / 3 : ℝ)) = 1 := by
      rw [← Real.rpow_add hx]; simp
    calc x ^ (-(5 / 3 : ℝ)) / 6 * (x ^ ((5 / 3 : ℝ)) * Real.exp (-x ^ (-(2 / 3 : ℝ))))
        = (1 / 6 : ℝ) * (x ^ (-(5 / 3 : ℝ)) * x ^ ((5 / 3 : ℝ))) * Real.exp (-x ^ (-(2 / 3 : ℝ))) := by ring
      _ = (1 / 6 : ℝ) * Real.exp (-x ^ (-(2 / 3 : ℝ))) := by rw [this, mul_one]
  have hR : Real.exp (x ^ (-(2 / 3 : ℝ))) * (x ^ ((5 / 3 : ℝ)) * Real.exp (-x ^ (-(2 / 3 : ℝ)))) =
      x ^ ((5 / 3 : ℝ)) := by
    have : Real.exp (x ^ (-(2 / 3 : ℝ))) * Real.exp (-x ^ (-(2 / 3 : ℝ))) = 1 := by
      rw [← Real.exp_add]; simp
    calc Real.exp (x ^ (-(2 / 3 : ℝ))) * (x ^ ((5 / 3 : ℝ)) * Real.exp (-x ^ (-(2 / 3 : ℝ))))
        = x ^ ((5 / 3 : ℝ)) * (Real.exp (x ^ (-(2 / 3 : ℝ))) * Real.exp (-x ^ (-(2 / 3 : ℝ)))) := by ring
      _ = x ^ ((5 / 3 : ℝ)) := by rw [this, mul_one]
  linarith

/-- Helper: existence of an oscillation window `[s1, s2] ⊂ (0, 1/4)` of length `≥ (1/16) x^(5/3)`
where `sin(s⁻⁴)² ≥ 1/2` and `x^(1/3) ≤ s ≤ 2 x^(1/3)`. -/
lemma M0Fun_window_exists {x : ℝ} (hx : 0 < x) (hx_small : x ≤ 1 / 10000) :
    ∃ s1 s2 : ℝ, 0 < s1 ∧ s1 < s2 ∧ s2 < 1 / 4 ∧
      (1 / 16 : ℝ) * x ^ ((5 / 3 : ℝ)) ≤ s2 - s1 ∧
      ∀ s ∈ Set.Icc s1 s2,
        (1 / 2 : ℝ) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ))) ≤ Real.exp (-s / x) * (bFun s) ^ 2 := by
  let T : ℝ := (4 * x) ^ (-(4 / 3 : ℝ))
  have h4x_pos : 0 < 4 * x := by linarith
  have h4x_le : 4 * x ≤ 1 / 2500 := by linarith
  have hT_gt : (10000 : ℝ) < T := by
    have h1 : (2500 : ℝ) ^ ((4 / 3 : ℝ)) ≤ T := by
      dsimp only [T]
      rw [Real.rpow_neg h4x_pos.le, ← Real.inv_rpow h4x_pos.le]
      exact Real.rpow_le_rpow (by norm_num) (by rw [le_inv_comm₀ (by norm_num) h4x_pos]; linarith) (by norm_num)
    have h2 : (10000 : ℝ) < (2500 : ℝ) ^ ((4 / 3 : ℝ)) := by
      by_contra hle; push Not at hle
      have h3 : ((2500 : ℝ) ^ ((4 / 3 : ℝ))) ^ (3 : ℕ) ≤ (10000 : ℝ) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by positivity) hle 3
      rw [← Real.rpow_natCast ((2500 : ℝ) ^ ((4 / 3 : ℝ))) 3, ← Real.rpow_mul (by norm_num)] at h3
      have hexp : (4 / 3 : ℝ) * (3 : ℕ) = (4 : ℕ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast] at h3
      norm_num at h3
    linarith
  have hT_pos : 0 < T := by linarith
  let N : ℕ := Nat.floor (T / (2 * Real.pi)) + 1
  have hN_gt : T / (2 * Real.pi) < (N : ℝ) := by
    dsimp only [N]; push_cast; exact Nat.lt_floor_add_one _
  have hN_le : (N : ℝ) ≤ T / (2 * Real.pi) + 1 := by
    dsimp only [N]; push_cast
    linarith [Nat.floor_le (by positivity : 0 ≤ T / (2 * Real.pi))]
  let a : ℝ := 2 * Real.pi * (N : ℝ) + Real.pi / 4
  let b : ℝ := 2 * Real.pi * (N : ℝ) + 3 * Real.pi / 4
  have ha_gt_T : T < a := by
    have h1 : T < 2 * Real.pi * (N : ℝ) := by
      have := (div_lt_iff₀ (by positivity : 0 < 2 * Real.pi)).mp hN_gt
      linarith
    dsimp only [a]; linarith [Real.pi_pos]
  have hb_lt_2T : b < 2 * T := by
    have h1 : 2 * Real.pi * (N : ℝ) ≤ T + 2 * Real.pi := by
      have := mul_le_mul_of_nonneg_left hN_le (by positivity : 0 ≤ 2 * Real.pi)
      have hsimp : 2 * Real.pi * (T / (2 * Real.pi) + 1) = T + 2 * Real.pi := by
        have : Real.pi ≠ 0 := Real.pi_pos.ne'
        field_simp
      linarith
    have hpi4 : Real.pi < 4 := Real.pi_lt_four
    dsimp only [b]; linarith
  have ha_pos : 0 < a := by linarith
  have hab : a < b := by dsimp only [a, b]; linarith [Real.pi_pos]
  have hb_pos : 0 < b := by linarith
  let s1 : ℝ := b ^ (-(1 / 4 : ℝ))
  let s2 : ℝ := a ^ (-(1 / 4 : ℝ))
  have hs1_pos : 0 < s1 := Real.rpow_pos_of_pos hb_pos _
  have hs1_lt_s2 : s1 < s2 := rpow_lt_rpow_of_neg ha_pos hab (by norm_num)
  have hs2_lt_quarter : s2 < 1 / 4 := by
    have ha256 : (256 : ℝ) < a := by linarith
    have h1 : a ^ (-(1 / 4 : ℝ)) < (256 : ℝ) ^ (-(1 / 4 : ℝ)) :=
      rpow_lt_rpow_of_neg (by norm_num) ha256 (by norm_num)
    have h256 : (256 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / 4 := by
      rw [Real.rpow_neg (by norm_num)]
      have : (256 : ℝ) ^ ((1 / 4 : ℝ)) = 4 := by
        have h4 : (256 : ℝ) = (4 : ℝ) ^ (4 : ℕ) := by norm_num
        rw [h4, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
      rw [this]; norm_num
    dsimp only [s2]; linarith
  have hs1_pow4 : s1 ^ 4 = b⁻¹ := by
    dsimp only [s1]; rw [← Real.rpow_natCast, ← Real.rpow_mul hb_pos.le]
    have : -(1 / 4 : ℝ) * (4 : ℕ) = -1 := by push_cast; ring
    rw [this, Real.rpow_neg_one]
  have hs2_pow4 : s2 ^ 4 = a⁻¹ := by
    dsimp only [s2]; rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le]
    have : -(1 / 4 : ℝ) * (4 : ℕ) = -1 := by push_cast; ring
    rw [this, Real.rpow_neg_one]
  have hT_q : T ^ (-(1 / 4 : ℝ)) = (4 * x) ^ ((1 / 3 : ℝ)) := by
    dsimp only [T]; rw [← Real.rpow_mul h4x_pos.le]; congr 1; ring
  have hs2_le_4x : s2 ≤ (4 * x) ^ ((1 / 3 : ℝ)) := by
    rw [← hT_q]; exact (rpow_lt_rpow_of_neg hT_pos ha_gt_T (by norm_num)).le
  have hs2_le_2x : s2 ≤ 2 * x ^ ((1 / 3 : ℝ)) := by
    have h4 : (4 * x) ^ ((1 / 3 : ℝ)) = (4 : ℝ) ^ ((1 / 3 : ℝ)) * x ^ ((1 / 3 : ℝ)) :=
      Real.mul_rpow (by norm_num) hx.le
    have h4le2 : (4 : ℝ) ^ ((1 / 3 : ℝ)) ≤ 2 := by
      by_contra hlt; push Not at hlt
      have h3 : (2 : ℝ) ^ (3 : ℕ) < ((4 : ℝ) ^ ((1 / 3 : ℝ))) ^ (3 : ℕ) :=
        pow_lt_pow_left₀ hlt (by norm_num) (by omega)
      rw [← Real.rpow_natCast ((4 : ℝ) ^ ((1 / 3 : ℝ))) 3, ← Real.rpow_mul (by norm_num)] at h3
      norm_num at h3
    rw [h4] at hs2_le_4x
    nlinarith [Real.rpow_nonneg hx.le (1 / 3 : ℝ)]
  have hs1_ge_x : x ^ ((1 / 3 : ℝ)) ≤ s1 := by
    have h1 : (2 * T) ^ (-(1 / 4 : ℝ)) ≤ s1 :=
      (rpow_lt_rpow_of_neg hb_pos hb_lt_2T (by norm_num)).le
    have h2 : (2 * T) ^ (-(1 / 4 : ℝ)) =
        ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (4 : ℝ) ^ ((1 / 3 : ℝ))) * x ^ ((1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by norm_num) hT_pos.le, hT_q, Real.mul_rpow (by norm_num) hx.le]; ring
    have hc : (1 : ℝ) ≤ (2 : ℝ) ^ (-(1 / 4 : ℝ)) * (4 : ℝ) ^ ((1 / 3 : ℝ)) := by
      by_contra hlt; push Not at hlt
      have h12 : ((2 : ℝ) ^ (-(1 / 4 : ℝ)) * (4 : ℝ) ^ ((1 / 3 : ℝ))) ^ (12 : ℕ) < (1 : ℝ) ^ (12 : ℕ) :=
        pow_lt_pow_left₀ hlt (by positivity) (by omega)
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ (-(1 / 4 : ℝ))) 12,
        ← Real.rpow_natCast ((4 : ℝ) ^ ((1 / 3 : ℝ))) 12,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)] at h12
      have e1 : -(1 / 4 : ℝ) * (12 : ℕ) = -(3 : ℝ) := by push_cast; ring
      have e2 : (1 / 3 : ℝ) * (12 : ℕ) = (4 : ℕ) := by push_cast; ring
      rw [e1, e2, Real.rpow_neg (by norm_num), Real.rpow_natCast] at h12
      norm_num at h12
    rw [h2] at h1
    nlinarith [Real.rpow_nonneg hx.le (1 / 3 : ℝ)]
  refine ⟨s1, s2, hs1_pos, hs1_lt_s2, hs2_lt_quarter, ?_, ?_⟩
  · have hdiff4 : (1 : ℝ) / (4 * T ^ 2) ≤ s2 ^ 4 - s1 ^ 4 := by
      rw [hs2_pow4, hs1_pow4]
      have heq : a⁻¹ - b⁻¹ = (b - a) / (a * b) := by field_simp
      rw [heq]
      have hba : (1 : ℝ) ≤ b - a := by dsimp only [a, b]; linarith [Real.pi_gt_three]
      have hab_le : a * b ≤ 4 * T ^ 2 := by nlinarith only [ha_pos, hb_pos, ha_gt_T, hb_lt_2T, hab]
      calc (1 : ℝ) / (4 * T ^ 2) ≤ 1 / (a * b) := one_div_le_one_div_of_le (mul_pos ha_pos hb_pos) hab_le
        _ ≤ (b - a) / (a * b) := div_le_div_of_nonneg_right hba (mul_pos ha_pos hb_pos).le
    have hfac : s2 ^ 4 - s1 ^ 4 ≤ 4 * s2 ^ 3 * (s2 - s1) := by
      have hid : s2 ^ 4 - s1 ^ 4 = (s2 - s1) * (s2 + s1) * (s2 ^ 2 + s1 ^ 2) := by ring
      rw [hid]
      have h1 : s2 + s1 ≤ 2 * s2 := by linarith only [hs1_lt_s2]
      have h2 : s2 ^ 2 + s1 ^ 2 ≤ 2 * s2 ^ 2 := by nlinarith only [hs1_pos, hs1_lt_s2]
      have h3 : (s2 + s1) * (s2 ^ 2 + s1 ^ 2) ≤ 4 * s2 ^ 3 := by nlinarith only [h1, h2, hs1_pos, hs1_lt_s2]
      nlinarith only [h3, hs1_lt_s2]
    have hs2_cub : s2 ^ 3 ≤ T ^ (-(3 / 4 : ℝ)) := by
      have h1 : s2 ≤ T ^ (-(1 / 4 : ℝ)) := (rpow_lt_rpow_of_neg hT_pos ha_gt_T (by norm_num)).le
      have h2 := pow_le_pow_left₀ (by linarith) h1 3
      rw [← Real.rpow_natCast (T ^ (-(1 / 4 : ℝ))) 3, ← Real.rpow_mul hT_pos.le] at h2
      have hexp : -(1 / 4 : ℝ) * (3 : ℕ) = -(3 / 4 : ℝ) := by push_cast; ring
      rw [hexp] at h2; exact h2
    have h4s : 4 * T ^ (-(3 / 4 : ℝ)) * (s2 - s1) ≥ 1 / (4 * T ^ 2) := by
      have : 4 * s2 ^ 3 * (s2 - s1) ≤ 4 * T ^ (-(3 / 4 : ℝ)) * (s2 - s1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs2_cub (by norm_num)) (by linarith)
      linarith
    have hdiv : (1 / 16 : ℝ) * T ^ (-(5 / 4 : ℝ)) ≤ s2 - s1 := by
      have hT34_pos : 0 < 4 * T ^ (-(3 / 4 : ℝ)) := by positivity
      have h1 := (div_le_iff₀ hT34_pos).mpr (by linarith : 1 / (4 * T ^ 2) ≤ (s2 - s1) * (4 * T ^ (-(3 / 4 : ℝ))))
      have hsimp : 1 / (4 * T ^ 2) / (4 * T ^ (-(3 / 4 : ℝ))) = (1 / 16 : ℝ) * T ^ (-(5 / 4 : ℝ)) := by
        have hT2 : T ^ 2 = T ^ (2 : ℝ) := (Real.rpow_natCast T 2).symm
        rw [hT2, div_div, show 4 * T ^ (2 : ℝ) * (4 * T ^ (-(3 / 4 : ℝ))) =
          16 * (T ^ (2 : ℝ) * T ^ (-(3 / 4 : ℝ))) by ring, ← Real.rpow_add hT_pos]
        have he : (2 : ℝ) + -(3 / 4 : ℝ) = 5 / 4 := by norm_num
        rw [he, Real.rpow_neg hT_pos.le]; field_simp
      linarith
    have hT54 : T ^ (-(5 / 4 : ℝ)) = (4 * x) ^ ((5 / 3 : ℝ)) := by
      dsimp only [T]; rw [← Real.rpow_mul h4x_pos.le]; congr 1; ring
    have h4x53 : x ^ ((5 / 3 : ℝ)) ≤ (4 * x) ^ ((5 / 3 : ℝ)) :=
      Real.rpow_le_rpow hx.le (by linarith) (by norm_num)
    rw [hT54] at hdiv
    linarith
  · intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le hs1_pos hs.1
    rw [bFun_eq_b0_on_Ioc hs_pos (le_trans hs.2 hs2_lt_quarter.le), b0, mul_pow, ← Real.exp_nat_mul]
    have hsin2 : (1 / 2 : ℝ) ≤ Real.sin ((s ^ 4)⁻¹) ^ 2 := by
      have ha_le : a ≤ (s ^ 4)⁻¹ := by
        rw [← inv_inv a, ← hs2_pow4]
        exact inv_anti₀ (pow_pos hs_pos 4) (pow_le_pow_left₀ hs_pos.le hs.2 4)
      have hb_ge : (s ^ 4)⁻¹ ≤ b := by
        rw [← inv_inv b, ← hs1_pow4]
        exact inv_anti₀ (pow_pos hs1_pos 4) (pow_le_pow_left₀ hs1_pos.le hs.1 4)
      let θ : ℝ := (s ^ 4)⁻¹ - (N : ℕ) * (2 * Real.pi)
      have hsin_eq : Real.sin ((s ^ 4)⁻¹) = Real.sin θ := by
        have : (s ^ 4)⁻¹ = θ + (N : ℕ) * (2 * Real.pi) := by dsimp only [θ]; ring
        rw [this, Real.sin_add_nat_mul_two_pi]
      rw [hsin_eq]
      have hθ1 : Real.pi / 4 ≤ θ := by dsimp only [θ, a] at ha_le ⊢; linarith
      have hθ2 : θ ≤ 3 * Real.pi / 4 := by dsimp only [θ, b] at hb_ge ⊢; linarith
      have hsin_ge : Real.sqrt 2 / 2 ≤ Real.sin θ := by
        by_cases hmid : θ ≤ Real.pi / 2
        · rw [← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) hmid hθ1
        · push Not at hmid
          rw [← Real.sin_pi_sub, ← Real.sin_pi_div_four]
          exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
            (by linarith) (by linarith)
      have hsq := pow_le_pow_left₀ (by positivity) hsin_ge 2
      have hsq2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      linarith
    have hexp_ge : Real.exp (-4 * x ^ (-(2 / 3 : ℝ))) ≤
        Real.exp (-s / x) * Real.exp ((2 : ℕ) * -(s ^ 2)⁻¹) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 : s / x ≤ 2 * x ^ (-(2 / 3 : ℝ)) := by
        have hsx : s ≤ 2 * x ^ ((1 / 3 : ℝ)) := le_trans hs.2 hs2_le_2x
        have : 2 * x ^ ((1 / 3 : ℝ)) / x = 2 * x ^ (-(2 / 3 : ℝ)) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one x, mul_assoc, ← Real.rpow_add hx]; congr 2; norm_num
        rw [← this]; exact div_le_div_of_nonneg_right hsx hx.le
      have h2 : (s ^ 2)⁻¹ ≤ x ^ (-(2 / 3 : ℝ)) := by
        have hsq : x ^ ((2 / 3 : ℝ)) ≤ s ^ 2 := by
          have := pow_le_pow_left₀ (Real.rpow_nonneg hx.le _) (le_trans hs1_ge_x hs.1) 2
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le] at this
          have hexp : (1 / 3 : ℝ) * (2 : ℕ) = 2 / 3 := by push_cast; ring
          rw [hexp] at this
          exact this
        rw [Real.rpow_neg hx.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hx _) hsq
      have hneg_sx : -s / x = -(s / x) := by ring
      push_cast; linarith only [h1, h2, hneg_sx]
    have hmul := mul_le_mul hexp_ge hsin2 (by norm_num) (by positivity)
    linarith

/-- Lower bound `M0Fun x ≥ (1 / 192) * exp (-5 * x^(-2/3))` for `0 < x ≤ 1 / 10000` (Lemma 2.4). -/
lemma M0Fun_lower_bound {x : ℝ} (hx : 0 < x) (hx_small : x ≤ 1 / 10000) :
    (1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) ≤ M0Fun x := by
  obtain ⟨s1, s2, hs1_pos, hs1_lt_s2, hs2_lt_quarter, hlen, hpw⟩ := M0Fun_window_exists hx hx_small
  have hcont : Continuous (fun s => Real.exp (-s / x) * (bFun s) ^ 2) :=
    (Real.continuous_exp.comp (continuous_id.neg.div_const x)).mul (contDiff_bFun.continuous.pow 2)
  have hint_sub : ∫ s in s1..s2, Real.exp (-s / x) * (bFun s) ^ 2 ≤ M0Fun x := by
    unfold M0Fun
    have h01 : ∫ s in (0 : ℝ)..1, Real.exp (-s / x) * (bFun s) ^ 2 =
        (∫ s in (0 : ℝ)..s1, Real.exp (-s / x) * (bFun s) ^ 2) +
        (∫ s in s1..s2, Real.exp (-s / x) * (bFun s) ^ 2) +
        (∫ s in s2..1, Real.exp (-s / x) * (bFun s) ^ 2) := by
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 s1) (hcont.intervalIntegrable (μ := volume) s1 s2)
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable (μ := volume) 0 s2) (hcont.intervalIntegrable (μ := volume) s2 1)
      linarith
    have hn1 : 0 ≤ ∫ s in (0 : ℝ)..s1, Real.exp (-s / x) * (bFun s) ^ 2 :=
      intervalIntegral.integral_nonneg hs1_pos.le fun s _ => by positivity
    have hn2 : 0 ≤ ∫ s in s2..1, Real.exp (-s / x) * (bFun s) ^ 2 :=
      intervalIntegral.integral_nonneg (by linarith [hs2_lt_quarter]) fun s _ => by positivity
    linarith
  have hint_ge : (s2 - s1) * ((1 / 2 : ℝ) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ)))) ≤
      ∫ s in s1..s2, Real.exp (-s / x) * (bFun s) ^ 2 := by
    have h1 := intervalIntegral.integral_mono_on hs1_lt_s2.le
      (continuous_const.intervalIntegrable (μ := volume) s1 s2) (hcont.intervalIntegrable (μ := volume) s1 s2) hpw
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    linarith
  have hx53 : (1 / 6 : ℝ) * Real.exp (-x ^ (-(2 / 3 : ℝ))) ≤ x ^ ((5 / 3 : ℝ)) :=
    exp_neg_rpow_le_rpow_five_thirds hx (by linarith)
  have hexp5 : Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) =
      Real.exp (-x ^ (-(2 / 3 : ℝ))) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  calc
    (1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ)))
        = (1 / 32 : ℝ) * ((1 / 6 : ℝ) * Real.exp (-x ^ (-(2 / 3 : ℝ)))) *
            Real.exp (-4 * x ^ (-(2 / 3 : ℝ))) := by rw [hexp5]; ring
    _ ≤ (1 / 32 : ℝ) * x ^ ((5 / 3 : ℝ)) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ))) := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_nonneg _)
          exact mul_le_mul_of_nonneg_left hx53 (by norm_num)
    _ = ((1 / 16 : ℝ) * x ^ ((5 / 3 : ℝ))) * ((1 / 2 : ℝ) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ)))) := by ring
    _ ≤ (s2 - s1) * ((1 / 2 : ℝ) * Real.exp (-4 * x ^ (-(2 / 3 : ℝ)))) :=
          mul_le_mul_of_nonneg_right hlen (by positivity)
    _ ≤ ∫ s in s1..s2, Real.exp (-s / x) * (bFun s) ^ 2 := hint_ge
    _ ≤ M0Fun x := hint_sub

/-- Smoothness and polynomial-in-`x⁻¹` derivative bounds for `M0Fun` on `(0, ∞)` (Lemma 2.5). -/
lemma M0Fun_smooth_and_deriv_bound :
    ContDiffOn ℝ ∞ M0Fun (Set.Ioi 0) ∧
    ∀ k : ℕ, ∃ C > 0, ∀ x : ℝ, 0 < x → |iteratedDeriv k M0Fun x| ≤ C * (1 + x⁻¹) ^ (2 * k) := by
  have hM0_eq : ∀ x : ℝ, M0Fun x = (M0C x).re := by
    intro x; unfold M0Fun M0C
    rw [intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    have hcontC : Continuous (fun s : ℝ => ((bFun s ^ 2 : ℝ) : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ))) :=
      (Complex.continuous_ofReal.comp (contDiff_bFun.continuous.pow 2)).mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.neg.div_const _))
    have hint : IntegrableOn (fun s : ℝ => ((bFun s ^ 2 : ℝ) : ℂ) * Complex.exp (-(s : ℂ) / (x : ℂ)))
        (Set.Ioc (0 : ℝ) 1) volume :=
      hcontC.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
    rw [← Complex.reCLM_apply, ← ContinuousLinearMap.integral_comp_comm _ hint]
    refine setIntegral_congr_fun measurableSet_Ioc fun s _ => ?_
    simp only [Complex.reCLM_apply, ← Complex.ofReal_neg, ← Complex.ofReal_div, ← Complex.ofReal_exp,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hw_meas : AEStronglyMeasurable (fun s : ℝ => ((bFun s ^ 2 : ℝ) : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (Complex.continuous_ofReal.comp (contDiff_bFun.continuous.pow 2)).aestronglyMeasurable
  have hc_meas : AEStronglyMeasurable (fun s : ℝ => -(s : ℂ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    (Complex.continuous_ofReal.neg).aestronglyMeasurable
  have hw_ae : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖((bFun s ^ 2 : ℝ) : ℂ)‖ ≤ 1 := by
    filter_upwards with s
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have := abs_bFun_le_one s
    nlinarith [abs_nonneg (bFun s), sq_abs (bFun s)]
  have hc_norm : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), ‖-(s : ℂ)‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
  have hc_re : ∀ᵐ (s : ℝ) ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)), (-(s : ℂ)).re ≤ 0 := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; simp; linarith [hs.1]
  have hCw_int : Integrable (fun _ : ℝ => (1 : ℝ)) (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
    integrableOn_const (hs := measure_Ioc_lt_top.ne)
  have hM0C_cd : ContDiffOn ℝ ∞ M0C (Set.Ioi 0) :=
    (iteratedDeriv_integral_exp_inv _ _ _ hw_meas hc_meas hw_ae hc_norm hc_re hCw_int).1
  refine ⟨(Complex.reCLM.contDiff.comp_contDiffOn hM0C_cd).congr fun x _ => hM0_eq x, fun k => ?_⟩
  obtain ⟨Ck, hCk, hbd⟩ := norm_iteratedDeriv_integral_exp_inv_le
    _ _ _ hw_meas hc_meas hw_ae hc_norm hc_re hCw_int k
  refine ⟨Ck, hCk, fun x hx => ?_⟩
  have h1 : iteratedDeriv k M0Fun x = (iteratedDeriv k M0C x).re := by
    have heq : M0Fun = fun t => (M0C t).re := funext hM0_eq
    rw [heq]
    exact iteratedDeriv_complex_re M0C hM0C_cd k hx
  rw [h1]
  have h2 := le_trans (Complex.abs_re_le_norm _) (hbd x hx)
  have hint_le : ∫ s in Set.Ioc (0 : ℝ) 1, ‖((bFun s ^ 2 : ℝ) : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x) ≤ 1 := by
    have hpw : ∀ᵐ s ∂(volume.restrict (Set.Ioc (0 : ℝ) 1)),
        ‖((bFun s ^ 2 : ℝ) : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x) ≤ 1 := by
      filter_upwards [hw_ae, hc_re] with s hw hre
      have hexp1 : Real.exp ((-(s : ℂ)).re / x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg hre hx.le)
      nlinarith [norm_nonneg ((bFun s ^ 2 : ℝ) : ℂ), Real.exp_nonneg ((-(s : ℂ)).re / x)]
    have hint_lhs : Integrable (fun s => ‖((bFun s ^ 2 : ℝ) : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x))
        (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      hCw_int.mono' (hw_meas.norm.mul (Real.continuous_exp.comp_aestronglyMeasurable
        ((continuous_id.div_const x).comp_aestronglyMeasurable
          (Complex.continuous_re.comp_aestronglyMeasurable hc_meas))))
        (by filter_upwards [hpw] with s h; rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))]; exact h)
    calc ∫ s in Set.Ioc (0 : ℝ) 1, ‖((bFun s ^ 2 : ℝ) : ℂ)‖ * Real.exp ((-(s : ℂ)).re / x)
        ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, (1 : ℝ) := integral_mono_ae hint_lhs hCw_int hpw
      _ = 1 := by rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)]; ring
  calc |(iteratedDeriv k M0C x).re|
      ≤ Ck * (1 + x⁻¹) ^ (2 * k) * 1 := le_trans h2 (mul_le_mul_of_nonneg_left hint_le (by positivity))
    _ = Ck * (1 + x⁻¹) ^ (2 * k) := by ring

/-- Reciprocal `R(x) = 1 / M₀(x)` and its `exp(A_k * x^(-2/3))` derivative bounds (Lemma 2.6). -/
noncomputable def RFun (x : ℝ) : ℝ := (M0Fun x)⁻¹

lemma RFun_smooth : ContDiffOn ℝ ∞ RFun (Set.Ioi 0) :=
  M0Fun_smooth_and_deriv_bound.1.inv fun _ hx => (M0Fun_pos hx).ne'

lemma RFun_deriv_bound :
    ∀ k : ℕ, ∃ C > 0, ∃ A ≥ 0, ∀ x : ℝ, 0 < x → x ≤ 1 / 10000 →
      |iteratedDeriv k RFun x| ≤ C * Real.exp (A * x ^ (-(2 / 3 : ℝ))) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero =>
      refine ⟨192, by norm_num, 5, by norm_num, fun x hx hx_sm => ?_⟩
      simp only [iteratedDeriv_zero, RFun, abs_of_pos (inv_pos.mpr (M0Fun_pos hx))]
      have hlb := M0Fun_lower_bound hx hx_sm
      have h1 : (M0Fun x)⁻¹ ≤ ((1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))))⁻¹ :=
        inv_anti₀ (by positivity) hlb
      have h2 : ((1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))))⁻¹ =
          192 * Real.exp (5 * x ^ (-(2 / 3 : ℝ))) := by
        rw [mul_inv, ← Real.exp_neg]; norm_num
      linarith
    | succ k =>
      -- Use Leibniz rule on `M0Fun * RFun = 1` on `Ioi 0`
      have hih_all : ∀ j ∈ Finset.Icc 1 (k + 1),
          ∃ Cj > 0, ∃ Aj ≥ 0, ∀ x : ℝ, 0 < x → x ≤ 1 / 10000 →
            ((k + 1).choose j : ℝ) * |iteratedDeriv j M0Fun x| * |iteratedDeriv (k + 1 - j) RFun x| ≤
              Cj * Real.exp (Aj * x ^ (-(2 / 3 : ℝ))) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        obtain ⟨CM, hCM, hMbd⟩ := M0Fun_smooth_and_deriv_bound.2 j
        obtain ⟨CR, hCR, AR, hAR, hRbd⟩ := ih (k + 1 - j) (by omega)
        obtain ⟨Cp, hCp, hpbd⟩ := pow_mul_exp_neg_le 1 (by norm_num) (5 * (2 * j))
        obtain ⟨Cabs, hCabs, habs⟩ := inv_pow_mul_exp_neg_rpow_le 2 (2 / 3) (by norm_num) (by norm_num) (2 * j)
        -- Specifically `(1 + x⁻¹)^(2j) ≤ Cabs * exp (1 * x^(-2/3))`
        refine ⟨(((k + 1).choose j : ℝ) + 1) * CM * Cabs * CR, by positivity, AR + 1, by linarith,
          fun x hx hx_sm => ?_⟩
        have hM := hMbd x hx
        have hR := hRbd x hx hx_sm
        have hpow : (1 + x⁻¹) ^ (2 * j) ≤ Cabs * Real.exp (x ^ (-(2 / 3 : ℝ))) := by
          have ha := habs x hx (by linarith)
          have h1 : (1 + x⁻¹) ^ (2 * j) * Real.exp (-2 * x ^ (-(2 / 3 : ℝ))) ≤
              Cabs * Real.exp (-x ^ (-(2 / 3 : ℝ))) := by
            simpa [show -((2 : ℝ) / 2) = -1 by norm_num] using ha
          have hmul := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (2 * x ^ (-(2 / 3 : ℝ)))).le
          have hL : (1 + x⁻¹) ^ (2 * j) * Real.exp (-2 * x ^ (-(2 / 3 : ℝ))) *
              Real.exp (2 * x ^ (-(2 / 3 : ℝ))) = (1 + x⁻¹) ^ (2 * j) := by
            rw [mul_assoc, ← Real.exp_add]; simp
          have hR' : Cabs * Real.exp (-x ^ (-(2 / 3 : ℝ))) * Real.exp (2 * x ^ (-(2 / 3 : ℝ))) =
              Cabs * Real.exp (x ^ (-(2 / 3 : ℝ))) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
          linarith
        have hcho : ((k + 1).choose j : ℝ) ≤ ((k + 1).choose j : ℝ) + 1 := by linarith
        have hexp_add : Real.exp (x ^ (-(2 / 3 : ℝ))) * Real.exp (AR * x ^ (-(2 / 3 : ℝ))) =
            Real.exp ((AR + 1) * x ^ (-(2 / 3 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc
          ((k + 1).choose j : ℝ) * |iteratedDeriv j M0Fun x| * |iteratedDeriv (k + 1 - j) RFun x|
              ≤ (((k + 1).choose j : ℝ) + 1) * (CM * (Cabs * Real.exp (x ^ (-(2 / 3 : ℝ))))) *
                  (CR * Real.exp (AR * x ^ (-(2 / 3 : ℝ)))) := by
                apply mul_le_mul
                · apply mul_le_mul hcho (le_trans hM (mul_le_mul_of_nonneg_left hpow hCM.le))
                    (abs_nonneg _) (by positivity)
                · exact hR
                · exact abs_nonneg _
                · positivity
          _ = (((k + 1).choose j : ℝ) + 1) * CM * Cabs * CR *
                Real.exp ((AR + 1) * x ^ (-(2 / 3 : ℝ))) := by
                rw [← hexp_add]; ring
      choose Cj hCj Aj hAj hJbd using hih_all
      let Csum : ℝ := ∑ j ∈ (Finset.Icc 1 (k + 1)).attach, Cj j.1 j.2
      let Amax : ℝ := (Finset.Icc 1 (k + 1)).attach.sup' ⟨⟨1, by simp⟩, by simp⟩ fun j => Aj j.1 j.2
      have hAmax_nn : 0 ≤ Amax := by
        have hmem : (⟨1, by simp⟩ : {j // j ∈ Finset.Icc 1 (k + 1)}) ∈ (Finset.Icc 1 (k + 1)).attach := by simp
        exact le_trans (hAj 1 (by simp)) (Finset.le_sup' (fun j : {j // j ∈ Finset.Icc 1 (k + 1)} => Aj j.1 j.2) hmem)
      have hCsum_pos : 0 < Csum := by
        have hmem : (⟨1, by simp⟩ : {j // j ∈ Finset.Icc 1 (k + 1)}) ∈ (Finset.Icc 1 (k + 1)).attach := by simp
        have hle : Cj 1 (by simp) ≤ Csum :=
          Finset.single_le_sum (fun j _ => (hCj j.1 j.2).le) hmem
        linarith [hCj 1 (by simp)]
      refine ⟨192 * Csum, by positivity, Amax + 5, by linarith, fun x hx hx_sm => ?_⟩
      have hprod_eq : (M0Fun * RFun) =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx) fun t ht => mul_inv_cancel₀ (M0Fun_pos ht).ne'
      have hzero : iteratedDeriv (k + 1) (M0Fun * RFun) x = 0 := by
        rw [hprod_eq.iteratedDeriv_eq, iteratedDeriv_const_succ]
      have hle_inf : ((k + 1 : ℕ) : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hleib := iteratedDeriv_mul (n := k + 1)
        ((M0Fun_smooth_and_deriv_bound.1.contDiffAt (Ioi_mem_nhds hx)).of_le hle_inf)
        ((RFun_smooth.contDiffAt (Ioi_mem_nhds hx)).of_le hle_inf)
      rw [hzero] at hleib
      have hsplit : ∑ i ∈ Finset.range (k + 2),
          ((k + 1).choose i : ℝ) * iteratedDeriv i M0Fun x * iteratedDeriv (k + 1 - i) RFun x =
          M0Fun x * iteratedDeriv (k + 1) RFun x +
          ∑ j ∈ Finset.Icc 1 (k + 1),
            ((k + 1).choose j : ℝ) * iteratedDeriv j M0Fun x * iteratedDeriv (k + 1 - j) RFun x := by
        rw [Finset.sum_range_succ']
        simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, iteratedDeriv_zero, Nat.sub_zero]
        rw [add_comm]
        congr 1
        refine Finset.sum_nbij (fun i => i + 1) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro i hi; simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega
        · intro _ _ _ _ h; dsimp only at h; omega
        · intro j hj
          simp only [Finset.mem_coe, Finset.mem_Icc] at hj
          refine ⟨j - 1, ?_, ?_⟩
          · simp only [Finset.mem_coe, Finset.mem_range]; omega
          · dsimp only; omega
      have hisol : M0Fun x * iteratedDeriv (k + 1) RFun x =
          -(∑ j ∈ Finset.Icc 1 (k + 1),
            ((k + 1).choose j : ℝ) * iteratedDeriv j M0Fun x * iteratedDeriv (k + 1 - j) RFun x) := by
        linarith [hleib, hsplit]
      have habs_sum : |M0Fun x * iteratedDeriv (k + 1) RFun x| ≤
          Csum * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))) := by
        rw [hisol, abs_neg]
        calc
          |∑ j ∈ Finset.Icc 1 (k + 1),
              ((k + 1).choose j : ℝ) * iteratedDeriv j M0Fun x * iteratedDeriv (k + 1 - j) RFun x|
              ≤ ∑ j ∈ Finset.Icc 1 (k + 1),
                  |((k + 1).choose j : ℝ) * iteratedDeriv j M0Fun x * iteratedDeriv (k + 1 - j) RFun x| :=
                Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ (Finset.Icc 1 (k + 1)).attach,
                ((k + 1).choose j.1 : ℝ) * |iteratedDeriv j.1 M0Fun x| * |iteratedDeriv (k + 1 - j.1) RFun x| := by
                rw [← Finset.sum_attach (Finset.Icc 1 (k + 1))]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ j ∈ (Finset.Icc 1 (k + 1)).attach, Cj j.1 j.2 * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))) := by
                refine Finset.sum_le_sum fun j _ => ?_
                refine le_trans (hJbd j.1 j.2 x hx hx_sm) ?_
                apply mul_le_mul_of_nonneg_left _ (hCj j.1 j.2).le
                apply Real.exp_le_exp.mpr
                exact mul_le_mul_of_nonneg_right
                  (Finset.le_sup' (fun u : {u // u ∈ Finset.Icc 1 (k + 1)} => Aj u.1 u.2) (Finset.mem_attach _ j))
                  (Real.rpow_nonneg hx.le _)
          _ = Csum * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))) := by
                rw [← Finset.sum_mul]
      rw [abs_mul, abs_of_pos (M0Fun_pos hx)] at habs_sum
      have hlb := M0Fun_lower_bound hx hx_sm
      have h1 : (1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) * |iteratedDeriv (k + 1) RFun x| ≤
          Csum * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))) :=
        le_trans (mul_le_mul_of_nonneg_right hlb (abs_nonneg _)) habs_sum
      have hmul := mul_le_mul_of_nonneg_left h1 (mul_pos (by norm_num : (0 : ℝ) < 192)
        (Real.exp_pos (5 * x ^ (-(2 / 3 : ℝ))))).le
      have hL : 192 * Real.exp (5 * x ^ (-(2 / 3 : ℝ))) *
          ((1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) * |iteratedDeriv (k + 1) RFun x|) =
          |iteratedDeriv (k + 1) RFun x| := by
        have : Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) = 1 := by
          rw [← Real.exp_add]; simp
        calc 192 * Real.exp (5 * x ^ (-(2 / 3 : ℝ))) *
              ((1 / 192 : ℝ) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ))) * |iteratedDeriv (k + 1) RFun x|)
            = (Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * Real.exp (-5 * x ^ (-(2 / 3 : ℝ)))) *
                |iteratedDeriv (k + 1) RFun x| := by ring
          _ = |iteratedDeriv (k + 1) RFun x| := by rw [this, one_mul]
      have hR : 192 * Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * (Csum * Real.exp (Amax * x ^ (-(2 / 3 : ℝ)))) =
          192 * Csum * Real.exp ((Amax + 5) * x ^ (-(2 / 3 : ℝ))) := by
        have : Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))) =
            Real.exp ((Amax + 5) * x ^ (-(2 / 3 : ℝ))) := by
          rw [← Real.exp_add]; congr 1; ring
        calc 192 * Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * (Csum * Real.exp (Amax * x ^ (-(2 / 3 : ℝ))))
            = 192 * Csum * (Real.exp (5 * x ^ (-(2 / 3 : ℝ))) * Real.exp (Amax * x ^ (-(2 / 3 : ℝ)))) := by ring
          _ = 192 * Csum * Real.exp ((Amax + 5) * x ^ (-(2 / 3 : ℝ))) := by rw [this]
      linarith

/-- The smooth ratio `η₀(x) = -B(x)/M₀(x)` for `x > 0` and `0` for `x ≤ 0` (Lemma 2.7). -/
noncomputable def eta0 (x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else -(BFun x * RFun x)

lemma eta0_contDiff : ContDiff ℝ ∞ eta0 := by
  apply contDiff_infty_of_zero_le_tendsto_zero
  · intro x hx; simp [eta0, hx]
  · exact (BFun_smooth_and_decay.1.mul RFun_smooth).neg.congr fun x hx => by
      simp [eta0, not_le.mpr hx.out]
  · intro k
    -- Bound every derivative on `(0, δ_k]` by `C * exp(-(1/32) * x^(-4/5))`
    have hterms : ∀ i ∈ Finset.range (k + 1),
        ∃ Ci > 0, ∃ Ai ≥ 0, ∀ x : ℝ, 0 < x → x ≤ 1 / 10000 →
          (k.choose i : ℝ) * |iteratedDeriv i BFun x| * |iteratedDeriv (k - i) RFun x| ≤
            Ci * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)) + Ai * x ^ (-(2 / 3 : ℝ))) := by
      intro i _
      obtain ⟨CB, hCB, hBbd⟩ := BFun_smooth_and_decay.2 i
      obtain ⟨CR, hCR, AR, hAR, hRbd⟩ := RFun_deriv_bound (k - i)
      refine ⟨((k.choose i : ℝ) + 1) * CB * CR, by positivity, AR, hAR, fun x hx hx_sm => ?_⟩
      have hB := hBbd x hx (by linarith)
      have hR := hRbd x hx hx_sm
      rw [Real.exp_add]
      have hcho : (k.choose i : ℝ) ≤ (k.choose i : ℝ) + 1 := by linarith
      calc
        (k.choose i : ℝ) * |iteratedDeriv i BFun x| * |iteratedDeriv (k - i) RFun x|
            ≤ ((k.choose i : ℝ) + 1) * (CB * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)))) *
                (CR * Real.exp (AR * x ^ (-(2 / 3 : ℝ)))) := by
              apply mul_le_mul (mul_le_mul hcho hB (abs_nonneg _) (by positivity)) hR (abs_nonneg _) (by positivity)
        _ = ((k.choose i : ℝ) + 1) * CB * CR *
              (Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ))) * Real.exp (AR * x ^ (-(2 / 3 : ℝ)))) := by ring
    choose Ci hCi Ai hAi hIbd using hterms
    let Csum : ℝ := ∑ i ∈ (Finset.range (k + 1)).attach, Ci i.1 i.2
    let Amax : ℝ := (Finset.range (k + 1)).attach.sup' ⟨⟨0, by simp⟩, by simp⟩ fun i => Ai i.1 i.2
    have hAmax_nn : 0 ≤ Amax := by
      have hmem : (⟨0, by simp⟩ : {i // i ∈ Finset.range (k + 1)}) ∈ (Finset.range (k + 1)).attach := by simp
      exact le_trans (hAi 0 (by simp))
        (Finset.le_sup' (fun i : {i // i ∈ Finset.range (k + 1)} => Ai i.1 i.2) hmem)
    let δk : ℝ := min (1 / 10000 : ℝ) ((32 * (Amax + 1)) ^ (-(15 / 2 : ℝ)))
    have hδk_pos : 0 < δk := lt_min (by norm_num) (Real.rpow_pos_of_pos (by positivity) _)
    have hdom : ∀ᶠ x in 𝓝[>] (0 : ℝ),
        ‖iteratedDeriv k eta0 x‖ ≤ Csum * Real.exp (-(1 / 32 : ℝ) * x ^ (-(4 / 5 : ℝ))) := by
      filter_upwards [Ioo_mem_nhdsGT hδk_pos] with x hx
      have hx_pos : 0 < x := hx.1
      have hx_sm : x ≤ 1 / 10000 := le_trans hx.2.le (min_le_left _ _)
      have hx_a : x ≤ (32 * (Amax + 1)) ^ (-(15 / 2 : ℝ)) := le_trans hx.2.le (min_le_right _ _)
      have hloc : eta0 =ᶠ[𝓝 x] -(BFun * RFun) :=
        Filter.eventually_of_mem (Ioi_mem_nhds hx_pos) fun t ht => by
          simp [eta0, not_le.mpr ht.out, Pi.neg_apply, Pi.mul_apply]
      rw [Real.norm_eq_abs, hloc.iteratedDeriv_eq, iteratedDeriv_neg, abs_neg,
        iteratedDeriv_mul ((BFun_smooth_and_decay.1.contDiffAt (Ioi_mem_nhds hx_pos)).of_le (WithTop.coe_le_coe.mpr le_top))
          ((RFun_smooth.contDiffAt (Ioi_mem_nhds hx_pos)).of_le (WithTop.coe_le_coe.mpr le_top))]
      have hle_sum : |∑ i ∈ Finset.range (k + 1),
            (k.choose i : ℝ) * iteratedDeriv i BFun x * iteratedDeriv (k - i) RFun x| ≤
          Csum * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)) + Amax * x ^ (-(2 / 3 : ℝ))) := by
        calc
          _ ≤ ∑ i ∈ Finset.range (k + 1),
                |(k.choose i : ℝ) * iteratedDeriv i BFun x * iteratedDeriv (k - i) RFun x| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i ∈ (Finset.range (k + 1)).attach,
                (k.choose i.1 : ℝ) * |iteratedDeriv i.1 BFun x| * |iteratedDeriv (k - i.1) RFun x| := by
              rw [← Finset.sum_attach (Finset.range (k + 1))]
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          _ ≤ ∑ i ∈ (Finset.range (k + 1)).attach,
                Ci i.1 i.2 * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)) + Amax * x ^ (-(2 / 3 : ℝ))) := by
              refine Finset.sum_le_sum fun i _ => le_trans (hIbd i.1 i.2 x hx_pos hx_sm) ?_
              apply mul_le_mul_of_nonneg_left _ (hCi i.1 i.2).le
              apply Real.exp_le_exp.mpr
              have hAi_le := Finset.le_sup' (fun u : {u // u ∈ Finset.range (k + 1)} => Ai u.1 u.2)
                (Finset.mem_attach _ i)
              nlinarith [Real.rpow_nonneg hx_pos.le (-(2 / 3 : ℝ))]
          _ = Csum * Real.exp (-(1 / 16 : ℝ) * x ^ (-(4 / 5 : ℝ)) + Amax * x ^ (-(2 / 3 : ℝ))) := by
              rw [← Finset.sum_mul]
      have hpow_cmp : Amax * x ^ (-(2 / 3 : ℝ)) ≤ (1 / 32 : ℝ) * x ^ (-(4 / 5 : ℝ)) := by
        have h215 : 32 * (Amax + 1) ≤ x ^ (-(2 / 15 : ℝ)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos hx_pos hx_a (by norm_num : -(2 / 15 : ℝ) ≤ 0)
          rw [← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 32 * (Amax + 1))] at h1
          have he : -(15 / 2 : ℝ) * -(2 / 15 : ℝ) = 1 := by norm_num
          rw [he, Real.rpow_one] at h1
          exact h1
        have hsplit : x ^ (-(4 / 5 : ℝ)) = x ^ (-(2 / 3 : ℝ)) * x ^ (-(2 / 15 : ℝ)) := by
          rw [← Real.rpow_add hx_pos]; congr 1; norm_num
        rw [hsplit]
        nlinarith [Real.rpow_nonneg hx_pos.le (-(2 / 3 : ℝ))]
      refine le_trans hle_sum ?_
      have hCsum_nn : 0 ≤ Csum := Finset.sum_nonneg fun i _ => (hCi i.1 i.2).le
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hCsum_nn
    have htend_rhs : Tendsto (fun x : ℝ => Csum * Real.exp (-(1 / 32 : ℝ) * x ^ (-(4 / 5 : ℝ))))
        (𝓝[>] 0) (𝓝 0) := by
      have hpow : Tendsto (fun x : ℝ => x ^ (-(4 / 5 : ℝ))) (𝓝[>] 0) atTop := by
        have h1 : Tendsto (fun x : ℝ => x ^ ((4 / 5 : ℝ))) (𝓝[>] 0) (𝓝[>] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨?_, eventually_of_mem self_mem_nhdsWithin fun x hx => Real.rpow_pos_of_pos hx _⟩
          have := (Real.continuous_rpow_const (by norm_num : (0 : ℝ) ≤ 4 / 5)).tendsto 0
          simpa [Real.zero_rpow (by norm_num : (4 / 5 : ℝ) ≠ 0)] using this.mono_left nhdsWithin_le_nhds
        refine (tendsto_inv_nhdsGT_zero.comp h1).congr' ?_
        filter_upwards [self_mem_nhdsWithin] with x hx
        exact (Real.rpow_neg hx.le (4 / 5)).symm
      have hneg : Tendsto (fun x : ℝ => -(1 / 32 : ℝ) * x ^ (-(4 / 5 : ℝ))) (𝓝[>] 0) atBot :=
        Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hpow
      simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul Csum
    exact squeeze_zero_norm' hdom htend_rhs

/-! ## Part 5: Global smoothness and integral identities for `H_g(t, x) = ∫_0^∞ e^{-u} g(t + x u) du` -/

lemma integrableOn_pow_mul_exp_neg_Ioi (m : ℕ) :
    IntegrableOn (fun u : ℝ => u ^ m * Real.exp (-u)) (Set.Ioi 0) volume := by
  obtain ⟨C, hC, hbd⟩ := pow_mul_exp_neg_le (1 / 2) (by norm_num) m
  refine ((integrableOn_exp_mul_Ioi (by norm_num : -(1 / 2 : ℝ) < 0) 0).const_mul C).mono'
    ((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hu.le _) (Real.exp_nonneg _))]
  have hsplit : Real.exp (-u) = Real.exp (-(1 / 2 : ℝ) * u) * Real.exp (-(1 / 2 : ℝ) * u) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hsplit, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hbd u hu.le) (Real.exp_nonneg _)

noncomputable def laplaceShift (m : ℕ) (g : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), u ^ m * Real.exp (-u) * g (p.1 + p.2 * u)

lemma hasFDerivAt_laplaceShift (m : ℕ) (g : ℝ → ℝ) (hg_cd : ContDiff ℝ ∞ g)
    (hg_supp : HasCompactSupport g) (p : ℝ × ℝ) :
    HasFDerivAt (laplaceShift m g)
      ((laplaceShift m (deriv g) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
       (laplaceShift (m + 1) (deriv g) p) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
  obtain ⟨Cg, hCg⟩ := hg_supp.exists_bound_of_continuous hg_cd.continuous
  obtain ⟨Cg', hCg'⟩ := hg_supp.deriv.exists_bound_of_continuous (hg_cd.continuous_deriv (by simp))
  let F : (ℝ × ℝ) → ℝ → ℝ := fun q u => u ^ m * Real.exp (-u) * g (q.1 + q.2 * u)
  let F' : (ℝ × ℝ) → ℝ → ((ℝ × ℝ) →L[ℝ] ℝ) := fun q u =>
    (u ^ m * Real.exp (-u) * deriv g (q.1 + q.2 * u)) •
      (ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ)
  let bound : ℝ → ℝ := fun u =>
    (max Cg' 0) * (u ^ m * Real.exp (-u) + u ^ (m + 1) * Real.exp (-u))
  have hint_F : ∀ q : ℝ × ℝ, Integrable (F q) (volume.restrict (Set.Ioi 0)) := by
    intro q
    refine ((integrableOn_pow_mul_exp_neg_Ioi m).const_mul (max Cg 0)).mono'
      (by unfold F; exact (((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).mul
        (hg_cd.continuous.comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu_pos : 0 < u := hu.out
    dsimp only [F]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hu_pos.le _) (Real.exp_nonneg _))]
    have h1 : |g (q.1 + q.2 * u)| ≤ max Cg 0 := le_trans (hCg _) (le_max_left _ _)
    calc u ^ m * Real.exp (-u) * |g (q.1 + q.2 * u)|
        ≤ u ^ m * Real.exp (-u) * max Cg 0 := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = max Cg 0 * (u ^ m * Real.exp (-u)) := by ring
  have hint_bound : Integrable bound (volume.restrict (Set.Ioi 0)) :=
    ((integrableOn_pow_mul_exp_neg_Ioi m).add (integrableOn_pow_mul_exp_neg_Ioi (m + 1))).const_mul _
  have hmeas_F' : AEStronglyMeasurable (F' p) (volume.restrict (Set.Ioi 0)) := by
    dsimp only [F']
    have h1 : Continuous (fun u : ℝ => u ^ m * Real.exp (-u) * deriv g (p.1 + p.2 * u)) :=
      ((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).mul
        ((hg_cd.continuous_deriv (by simp)).comp (continuous_const.add (continuous_const.mul continuous_id)))
    have h2 : Continuous (fun u : ℝ => ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) :=
      continuous_const.add (continuous_id.smul continuous_const)
    exact (h1.smul h2).aestronglyMeasurable
  have hM := hasFDerivAt_integral_of_dominated_of_fderiv_le
    (μ := volume.restrict (Set.Ioi 0)) (F := F) (F' := F') (bound := bound) (s := Set.univ)
    Filter.univ_mem
    (Filter.Eventually.of_forall fun q => (hint_F q).aestronglyMeasurable)
    (hint_F p)
    hmeas_F'
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu q _
      have hu_pos : 0 < u := hu.out
      dsimp only [F', bound]
      rw [norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (mul_nonneg (pow_nonneg hu_pos.le _) (Real.exp_nonneg _))]
      have hfst : ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_fst_le v
      have hsnd : ‖ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by simpa using norm_snd_le v
      have hlin : ‖ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ‖ ≤ 1 + u := by
        calc ‖ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ‖
            ≤ ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ + ‖u • ContinuousLinearMap.snd ℝ ℝ ℝ‖ := norm_add_le _ _
          _ ≤ 1 + |u| * 1 := by
              rw [norm_smul, Real.norm_eq_abs]
              exact add_le_add hfst (mul_le_mul_of_nonneg_left hsnd (abs_nonneg _))
          _ = 1 + u := by rw [mul_one, abs_of_pos hu_pos]
      have h1 : |deriv g (q.1 + q.2 * u)| ≤ max Cg' 0 := le_trans (hCg' _) (le_max_left _ _)
      have h2 : u ^ m * Real.exp (-u) * |deriv g (q.1 + q.2 * u)| * (1 + u) ≤
          max Cg' 0 * (u ^ m * Real.exp (-u) + u ^ (m + 1) * Real.exp (-u)) := by
        calc u ^ m * Real.exp (-u) * |deriv g (q.1 + q.2 * u)| * (1 + u)
            ≤ u ^ m * Real.exp (-u) * max Cg' 0 * (1 + u) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by positivity)) (by positivity)
          _ = max Cg' 0 * (u ^ m * Real.exp (-u) + u ^ (m + 1) * Real.exp (-u)) := by
              rw [pow_succ]; ring
      exact le_trans (mul_le_mul_of_nonneg_left hlin (by positivity)) h2)
    hint_bound
    (Filter.Eventually.of_forall fun u q _ => by
      dsimp only [F, F']
      have hlin : HasFDerivAt (fun r : ℝ × ℝ => r.1 + r.2 * u)
          (ContinuousLinearMap.fst ℝ ℝ ℝ + u • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
        have h1 : HasFDerivAt (fun r : ℝ × ℝ => r.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) q :=
          hasFDerivAt_fst
        have h2 : HasFDerivAt (fun r : ℝ × ℝ => r.2 * u) (u • ContinuousLinearMap.snd ℝ ℝ ℝ) q := by
          simpa [mul_comm] using (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := q)).const_mul u
        exact h1.add h2
      have hcomp := (hg_cd.differentiable (by simp) (q.1 + q.2 * u)).hasDerivAt.comp_hasFDerivAt q hlin
      have hmul := hcomp.const_mul (u ^ m * Real.exp (-u))
      exact hmul.congr_fderiv (ContinuousLinearMap.ext fun v => by simp [mul_assoc]))
  have hint_eq : ∫ u in Set.Ioi (0 : ℝ), F' p u =
      (laplaceShift m (deriv g) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      (laplaceShift (m + 1) (deriv g) p) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
    have hsplit : ∀ u : ℝ, F' p u =
        (u ^ m * Real.exp (-u) * deriv g (p.1 + p.2 * u)) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (u ^ (m + 1) * Real.exp (-u) * deriv g (p.1 + p.2 * u)) • ContinuousLinearMap.snd ℝ ℝ ℝ := by
      intro u; dsimp only [F']; exact ContinuousLinearMap.ext fun v => by simp [pow_succ]; ring
    simp_rw [hsplit]
    have hint1 : Integrable (fun u => u ^ m * Real.exp (-u) * deriv g (p.1 + p.2 * u))
        (volume.restrict (Set.Ioi 0)) := by
      refine ((integrableOn_pow_mul_exp_neg_Ioi m).const_mul (max Cg' 0)).mono'
        (((continuous_pow m).mul (Real.continuous_exp.comp continuous_neg)).mul
          ((hg_cd.continuous_deriv (by simp)).comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu.out
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hu_pos.le _) (Real.exp_nonneg _))]
      have h1 : |deriv g (p.1 + p.2 * u)| ≤ max Cg' 0 := le_trans (hCg' _) (le_max_left _ _)
      calc u ^ m * Real.exp (-u) * |deriv g (p.1 + p.2 * u)|
          ≤ u ^ m * Real.exp (-u) * max Cg' 0 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = max Cg' 0 * (u ^ m * Real.exp (-u)) := by ring
    have hint2 : Integrable (fun u => u ^ (m + 1) * Real.exp (-u) * deriv g (p.1 + p.2 * u))
        (volume.restrict (Set.Ioi 0)) := by
      refine ((integrableOn_pow_mul_exp_neg_Ioi (m + 1)).const_mul (max Cg' 0)).mono'
        (((continuous_pow (m + 1)).mul (Real.continuous_exp.comp continuous_neg)).mul
          ((hg_cd.continuous_deriv (by simp)).comp (continuous_const.add (continuous_const.mul continuous_id)))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hu_pos : 0 < u := hu.out
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg (pow_nonneg hu_pos.le _) (Real.exp_nonneg _))]
      have h1 : |deriv g (p.1 + p.2 * u)| ≤ max Cg' 0 := le_trans (hCg' _) (le_max_left _ _)
      calc u ^ (m + 1) * Real.exp (-u) * |deriv g (p.1 + p.2 * u)|
          ≤ u ^ (m + 1) * Real.exp (-u) * max Cg' 0 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = max Cg' 0 * (u ^ (m + 1) * Real.exp (-u)) := by ring
    rw [integral_add (hint1.smul_const _) (hint2.smul_const _),
      integral_smul_const, integral_smul_const]
    rfl
  rw [hint_eq] at hM
  exact hM

lemma contDiff_laplaceShift_nat :
    ∀ n : ℕ, ∀ (m : ℕ) (g : ℝ → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      ContDiff ℝ (n : ℕ) (laplaceShift m g) := by
  intro n
  induction n with
  | zero =>
    intro m g hg_cd hg_supp
    simp only [Nat.cast_zero, contDiff_zero]
    exact Differentiable.continuous fun p => (hasFDerivAt_laplaceShift m g hg_cd hg_supp p).differentiableAt
  | succ n ih =>
    intro m g hg_cd hg_supp
    rw [show ((n + 1 : ℕ) : WithTop ℕ∞) = (n : ℕ) + 1 by norm_cast]
    rw [contDiff_succ_iff_fderiv]
    refine ⟨fun p => (hasFDerivAt_laplaceShift m g hg_cd hg_supp p).differentiableAt,
      fun h => by simp at h, ?_⟩
    have hfderiv_eq : fderiv ℝ (laplaceShift m g) =
        fun p => (laplaceShift m (deriv g) p) • ContinuousLinearMap.fst ℝ ℝ ℝ +
          (laplaceShift (m + 1) (deriv g) p) • ContinuousLinearMap.snd ℝ ℝ ℝ :=
      funext fun p => (hasFDerivAt_laplaceShift m g hg_cd hg_supp p).fderiv
    rw [hfderiv_eq]
    have hg'_cd : ContDiff ℝ ∞ (deriv g) := contDiff_deriv_infty hg_cd
    have hg'_supp : HasCompactSupport (deriv g) := hg_supp.deriv
    exact ((ih m (deriv g) hg'_cd hg'_supp).smul contDiff_const).add
      ((ih (m + 1) (deriv g) hg'_cd hg'_supp).smul contDiff_const)

lemma contDiff_laplaceShift (g : ℝ → ℝ) (hg_cd : ContDiff ℝ ∞ g) (hg_supp : HasCompactSupport g) :
    ContDiff ℝ ∞ (laplaceShift 0 g) :=
  contDiff_infty.mpr fun n => contDiff_laplaceShift_nat n 0 g hg_cd hg_supp

lemma laplaceShift_zero_x (g : ℝ → ℝ) (t : ℝ) : laplaceShift 0 g (t, 0) = g t := by
  unfold laplaceShift
  simp only [pow_zero, one_mul, zero_mul, add_zero]
  rw [integral_mul_const]
  have h1 : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) = 1 := by
    have h0 := integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0
    simp only [neg_one_mul, mul_zero, Real.exp_zero] at h0
    linarith
  rw [h1, one_mul]

lemma laplaceShift_pos_x (g : ℝ → ℝ) (_hg_cont : Continuous g) (hg_zero : ∀ s ≥ 1, g s = 0)
    (t x : ℝ) (hx : 0 < x) :
    laplaceShift 0 g (t, x) =
      x⁻¹ * Real.exp (t / x) * ∫ s in t..1, Real.exp (-s / x) * g s := by
  unfold laplaceShift
  simp only [pow_zero, one_mul]
  by_cases ht1 : 1 ≤ t
  · have hL : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * g (t + x * u) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hge : 1 ≤ t + x * u := by nlinarith [hu.out]
      rw [hg_zero _ hge, mul_zero]
    have hR : ∫ s in t..1, Real.exp (-s / x) * g s = 0 := by
      rw [intervalIntegral.integral_symm]
      have : ∫ s in (1 : ℝ)..t, Real.exp (-s / x) * g s = 0 := by
        rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun s hs => by
          rw [Set.uIcc_of_le ht1] at hs
          rw [hg_zero _ hs.1, mul_zero], intervalIntegral.integral_zero]
      rw [this, neg_zero]
    rw [hL, hR, mul_zero]
  · push Not at ht1
    have hR_pos : 0 < (1 - t) / x := div_pos (by linarith) hx
    have hrestrict : ∫ u in Set.Ioi (0 : ℝ), Real.exp (-u) * g (t + x * u) =
        ∫ u in Set.Ioc (0 : ℝ) ((1 - t) / x), Real.exp (-u) * g (t + x * u) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
        Set.Ioc_subset_Ioi_self ?_
      filter_upwards with u hu
      have hgt : (1 - t) / x < u := by
        by_contra hle; push Not at hle
        exact hu.2 ⟨hu.1, hle⟩
      have hge : 1 ≤ t + x * u := by
        have := (div_lt_iff₀ hx).mp hgt
        linarith
      rw [hg_zero _ hge, mul_zero]
    rw [hrestrict, ← intervalIntegral.integral_of_le hR_pos.le]
    have hsub := intervalIntegral.integral_comp_mul_add
      (f := fun s => Real.exp (-(s - t) / x) * g s) hx.ne' t (a := (0 : ℝ)) (b := (1 - t) / x)
    have htop : x * ((1 - t) / x) + t = 1 := by field_simp; ring
    have hbot : x * 0 + t = t := by ring
    rw [htop, hbot, smul_eq_mul] at hsub
    have hcongr : ∫ u in (0 : ℝ)..((1 - t) / x), Real.exp (-u) * g (t + x * u) =
        ∫ u in (0 : ℝ)..((1 - t) / x), Real.exp (-(x * u + t - t) / x) * g (x * u + t) := by
      refine intervalIntegral.integral_congr fun u _ => ?_
      have he : -(x * u + t - t) / x = -u := by rw [add_sub_cancel_right]; field_simp
      rw [he, add_comm t (x * u)]
    rw [hcongr, hsub]
    have hexp_pull : ∫ s in t..1, Real.exp (-(s - t) / x) * g s =
        Real.exp (t / x) * ∫ s in t..1, Real.exp (-s / x) * g s := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun s _ => ?_
      have : Real.exp (-(s - t) / x) = Real.exp (t / x) * Real.exp (-s / x) := by
        rw [← Real.exp_add]; congr 1; ring
      rw [this]; ring
    rw [hexp_pull]; ring

/-! ## Part 6: Constructing `(M, f)` on `[0, 1]²` and proving `the target theorem` -/

theorem main_proof :
    ∃ M f : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ∞ M OMA.S_arxiv_2605_04810.square ∧
      ContDiffOn ℝ ∞ f OMA.S_arxiv_2605_04810.square ∧
      (∀ p ∈ OMA.S_arxiv_2605_04810.square, 0 < M p) ∧
      OMA.S_arxiv_2605_04810.SatisfiesEquation M f ∧
      (∃ t ∈ OMA.S_arxiv_2605_04810.interval, f (t, 0) ≠ 0) ∧
      (∀ x ∈ OMA.S_arxiv_2605_04810.interval, f (0, x) = 0 ∧ f (1, x) = 0) := by
  -- Global bounds on |bFun| and |deriv bFun|
  obtain ⟨Cb1_raw, hCb1_raw⟩ := hasCompactSupport_bFun.deriv.exists_bound_of_continuous
    (contDiff_bFun.continuous_deriv (by simp))
  let Cb1 : ℝ := max Cb1_raw 0
  have hCb1_nn : 0 ≤ Cb1 := le_max_right _ _
  have hCb1 : ∀ t : ℝ, |deriv bFun t| ≤ Cb1 := fun t => le_trans (hCb1_raw t) (le_max_left _ _)
  -- Choose δ ∈ (0, 1/2) so |eta0 x| ≤ 1 / (4 * (2 + Cb1)) on (-2δ, 2δ)
  let eps_eta : ℝ := 1 / (4 * (2 + Cb1))
  have heps_pos : 0 < eps_eta := by positivity
  have hcont0 : ContinuousAt eta0 0 := eta0_contDiff.continuous.continuousAt
  have heta0_zero : eta0 0 = 0 := by simp [eta0]
  rw [Metric.continuousAt_iff] at hcont0
  obtain ⟨r0, hr0_pos, hr0⟩ := hcont0 eps_eta heps_pos
  let δ : ℝ := min (1 / 2 : ℝ) (r0 / 4)
  have hδ_pos : 0 < δ := lt_min (by norm_num) (by linarith)
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_r0 : 2 * δ < r0 := by linarith [min_le_right (1 / 2 : ℝ) (r0 / 4)]
  -- Bump cutoff ψ_δ = 1 on [0, δ], 0 outside (-2δ, 2δ)
  let psiDelta : ContDiffBump (0 : ℝ) := ⟨δ, 2 * δ, hδ_pos, by linarith⟩
  let etaDelta : ℝ → ℝ := fun x => psiDelta x * eta0 x
  have hetaDelta_cd : ContDiff ℝ ∞ etaDelta := psiDelta.contDiff.mul eta0_contDiff
  have hetaDelta_eq : ∀ x : ℝ, 0 ≤ x → x ≤ δ → etaDelta x = eta0 x := by
    intro x hx0 hxδ
    dsimp only [etaDelta]
    have hmem : x ∈ Metric.closedBall (0 : ℝ) psiDelta.rIn := by
      simp only [psiDelta, Metric.mem_closedBall, Real.dist_eq, sub_zero, abs_of_nonneg hx0]; exact hxδ
    rw [psiDelta.one_of_mem_closedBall hmem, one_mul]
  have hetaDelta_zero : etaDelta 0 = 0 := by rw [hetaDelta_eq 0 le_rfl hδ_pos.le, heta0_zero]
  have hetaDelta_bd : ∀ x : ℝ, |etaDelta x| ≤ eps_eta := by
    intro x
    dsimp only [etaDelta]
    by_cases hle : 2 * δ ≤ |x|
    · have hdist : psiDelta.rOut ≤ dist x 0 := by simpa [psiDelta, Real.dist_eq] using hle
      rw [psiDelta.zero_of_le_dist hdist, zero_mul, abs_zero]; exact heps_pos.le
    · push Not at hle
      have hdist : dist x 0 < r0 := by rw [Real.dist_eq, sub_zero]; linarith
      have h0 := hr0 hdist
      rw [heta0_zero, Real.dist_eq, sub_zero] at h0
      rw [abs_mul, abs_of_nonneg psiDelta.nonneg]
      calc psiDelta x * |eta0 x| ≤ 1 * eps_eta :=
            mul_le_mul psiDelta.le_one h0.le (abs_nonneg _) zero_le_one
        _ = eps_eta := one_mul _
  -- Q(t, x) = 1 + etaDelta x * bFun t ≥ 3/4 everywhere
  let Q : ℝ × ℝ → ℝ := fun p => 1 + etaDelta p.2 * bFun p.1
  have hQ_ge : ∀ p : ℝ × ℝ, (3 / 4 : ℝ) ≤ Q p := by
    intro p; dsimp only [Q]
    have h1 : |etaDelta p.2 * bFun p.1| ≤ 1 / 4 := by
      rw [abs_mul]
      have h2 : eps_eta * 1 ≤ 1 / 4 := by
        dsimp only [eps_eta]
        rw [mul_one, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      exact le_trans (mul_le_mul (hetaDelta_bd p.2) (abs_bFun_le_one p.1) (abs_nonneg _) heps_pos.le) h2
    linarith [neg_abs_le (etaDelta p.2 * bFun p.1)]
  have hQ_pos : ∀ p : ℝ × ℝ, 0 < Q p := fun p => by linarith [hQ_ge p]
  have hQ_cd : ContDiff ℝ ∞ Q :=
    contDiff_const.add ((hetaDelta_cd.comp contDiff_snd).mul (contDiff_bFun.comp contDiff_fst))
  -- M1(t, x) = 1 - x * (etaDelta x * deriv bFun t) / Q(t, x)
  let M1 : ℝ × ℝ → ℝ := fun p => 1 - p.2 * (etaDelta p.2 * deriv bFun p.1) / Q p
  have hM1_cd : ContDiff ℝ ∞ M1 := by
    have hb'_cd : ContDiff ℝ ∞ (deriv bFun) := contDiff_deriv_infty contDiff_bFun
    exact contDiff_const.sub ((contDiff_snd.mul ((hetaDelta_cd.comp contDiff_snd).mul
      (hb'_cd.comp contDiff_fst))).div hQ_cd fun p => (hQ_pos p).ne')
  have hM1_pos : ∀ p : ℝ × ℝ, 0 ≤ p.2 → p.2 ≤ 1 → 0 < M1 p := by
    intro p hp0 hp1
    dsimp only [M1]
    have hnum : |p.2 * (etaDelta p.2 * deriv bFun p.1)| ≤ 1 / 4 := by
      rw [abs_mul, abs_mul, abs_of_nonneg hp0]
      have h1 : eps_eta * Cb1 ≤ 1 / 4 := by
        dsimp only [eps_eta]
        rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
      calc p.2 * (|etaDelta p.2| * |deriv bFun p.1|)
          ≤ 1 * (eps_eta * Cb1) :=
            mul_le_mul hp1 (mul_le_mul (hetaDelta_bd p.2) (hCb1 p.1) (abs_nonneg _) heps_pos.le)
              (by positivity) zero_le_one
        _ ≤ 1 / 4 := by linarith
    have hdiv : p.2 * (etaDelta p.2 * deriv bFun p.1) / Q p ≤ 1 / 3 := by
      rw [div_le_iff₀ (hQ_pos p)]
      linarith [le_abs_self (p.2 * (etaDelta p.2 * deriv bFun p.1)), hQ_ge p]
    linarith
  have hM1_zero : ∀ t : ℝ, M1 (t, 0) = 1 := fun t => by simp [M1]
  -- f1(t, x) = (H_b(t, x) + etaDelta x * H_{b^2}(t, x)) / Q(t, x)
  have hb2_cd : ContDiff ℝ ∞ (fun s => bFun s ^ 2) := contDiff_bFun.pow 2
  have hb2_supp : HasCompactSupport (fun s => bFun s ^ 2) := by
    have : (fun s => bFun s ^ 2) = fun s => bFun s * bFun s := by ext s; ring
    rw [this]; exact hasCompactSupport_bFun.mul_left
  let f1 : ℝ × ℝ → ℝ := fun p =>
    (laplaceShift 0 bFun p + etaDelta p.2 * laplaceShift 0 (fun s => bFun s ^ 2) p) / Q p
  have hf1_cd : ContDiff ℝ ∞ f1 :=
    ((contDiff_laplaceShift bFun contDiff_bFun hasCompactSupport_bFun).add
      ((hetaDelta_cd.comp contDiff_snd).mul
        (contDiff_laplaceShift _ hb2_cd hb2_supp))).div hQ_cd fun p => (hQ_pos p).ne'
  have hf1_zero_x : ∀ t : ℝ, f1 (t, 0) = bFun t := by
    intro t; dsimp only [f1, Q]
    rw [laplaceShift_zero_x, laplaceShift_zero_x, hetaDelta_zero]
    simp
  have hf1_pos_x : ∀ t y : ℝ, 0 < y →
      f1 (t, y) = (Real.exp (t / y) / (y * Q (t, y))) *
        ∫ s in t..1, Real.exp (-s / y) * (Q (s, y) * bFun s) := by
    intro t y hy
    dsimp only [f1]
    have h1 := laplaceShift_pos_x bFun contDiff_bFun.continuous
      (fun s hs => bFun_eq_zero_of_ge_third (by linarith)) t y hy
    have h2 := laplaceShift_pos_x (fun s => bFun s ^ 2) hb2_cd.continuous
      (fun s hs => by rw [bFun_eq_zero_of_ge_third (by linarith)]; ring) t y hy
    rw [h1, h2]
    have hcomb : ∫ s in t..1, Real.exp (-s / y) * (Q (s, y) * bFun s) =
        (∫ s in t..1, Real.exp (-s / y) * bFun s) +
        etaDelta y * (∫ s in t..1, Real.exp (-s / y) * bFun s ^ 2) := by
      have hc1 : Continuous (fun s => Real.exp (-s / y) * bFun s) :=
        (Real.continuous_exp.comp (continuous_id.neg.div_const y)).mul contDiff_bFun.continuous
      have hc2 : Continuous (fun s => Real.exp (-s / y) * bFun s ^ 2) :=
        (Real.continuous_exp.comp (continuous_id.neg.div_const y)).mul hb2_cd.continuous
      rw [← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add (hc1.intervalIntegrable t 1) ((hc2.const_mul _).intervalIntegrable t 1)]
      refine intervalIntegral.integral_congr fun s _ => ?_
      dsimp only [Q]; ring
    rw [hcomb]
    have hQne : Q (t, y) ≠ 0 := (hQ_pos (t, y)).ne'
    have hyne : y ≠ 0 := hy.ne'
    field_simp
  -- ODE for f1 at any y > 0 and t ∈ ℝ
  have hf1_ode : ∀ t y : ℝ, 0 < y →
      HasDerivAt (fun s => f1 (s, y))
        ((M1 (t, y) * f1 (t, y) - M1 (t, 0) * f1 (t, 0)) / y) t := by
    intro t y hy
    have hfun : (fun s => f1 (s, y)) =
        fun s => (Real.exp (s / y) / (y * Q (s, y))) *
          ∫ u in s..1, Real.exp (-u / y) * (Q (u, y) * bFun u) := by
      ext s; exact hf1_pos_x s y hy
    rw [hfun]
    have hQ_deriv : HasDerivAt (fun s => Q (s, y)) (etaDelta y * deriv bFun t) t := by
      have h1 := (hasDerivAt_const t (1 : ℝ)).add
        (((contDiff_bFun.differentiable (by simp) t).hasDerivAt).const_mul (etaDelta y))
      exact (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => by simp [Q])).congr_deriv (by ring)
    have hpre : HasDerivAt (fun s => Real.exp (s / y) / (y * Q (s, y)))
        ((Real.exp (t / y) / (y * Q (t, y))) * (M1 (t, y) / y)) t := by
      have hexp : HasDerivAt (fun s => Real.exp (s / y)) (Real.exp (t / y) * y⁻¹) t := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id t).div_const y).exp
      have hden : HasDerivAt (fun s => y * Q (s, y)) (y * (etaDelta y * deriv bFun t)) t :=
        hQ_deriv.const_mul y
      have hdiv := hexp.div hden (mul_ne_zero hy.ne' (hQ_pos (t, y)).ne')
      refine (hdiv.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
      dsimp only [M1]
      have hQne : Q (t, y) ≠ 0 := (hQ_pos (t, y)).ne'
      have hyne : y ≠ 0 := hy.ne'
      field_simp
    have hcont_int : Continuous (fun u => Real.exp (-u / y) * (Q (u, y) * bFun u)) :=
      (Real.continuous_exp.comp (continuous_id.neg.div_const y)).mul
        (((hQ_cd.continuous.comp (continuous_id.prodMk continuous_const))).mul contDiff_bFun.continuous)
    have hint_deriv : HasDerivAt (fun s => ∫ u in s..1, Real.exp (-u / y) * (Q (u, y) * bFun u))
        (-(Real.exp (-t / y) * (Q (t, y) * bFun t))) t :=
      intervalIntegral.integral_hasDerivAt_left (hcont_int.intervalIntegrable t 1)
        (hcont_int.stronglyMeasurableAtFilter volume (𝓝 t)) hcont_int.continuousAt
    have hprod := hpre.mul hint_deriv
    refine (hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ => rfl)).congr_deriv ?_
    symm
    rw [hf1_pos_x t y hy, hM1_zero t, hf1_zero_x t, one_mul]
    have hQne : Q (t, y) ≠ 0 := (hQ_pos (t, y)).ne'
    have hyne : y ≠ 0 := hy.ne'
    have hexp_cancel : Real.exp (t / y) * Real.exp (-t / y) = 1 := by
      rw [← Real.exp_add]; simp [neg_div]
    calc
      (M1 (t, y) * (Real.exp (t / y) / (y * Q (t, y)) *
          ∫ u in t..1, Real.exp (-u / y) * (Q (u, y) * bFun u)) - bFun t) / y
          = Real.exp (t / y) / (y * Q (t, y)) * (M1 (t, y) / y) *
              (∫ u in t..1, Real.exp (-u / y) * (Q (u, y) * bFun u)) -
            (Real.exp (t / y) * Real.exp (-t / y)) * bFun t / y := by rw [hexp_cancel, one_mul]; ring
      _ = Real.exp (t / y) / (y * Q (t, y)) * (M1 (t, y) / y) *
              (∫ u in t..1, Real.exp (-u / y) * (Q (u, y) * bFun u)) +
            Real.exp (t / y) / (y * Q (t, y)) * -(Real.exp (-t / y) * (Q (t, y) * bFun t)) := by
            field_simp; ring
  -- Boundary values of f1
  have hf1_at_zero : ∀ y : ℝ, 0 ≤ y → y ≤ δ → f1 (0, y) = 0 := by
    intro y hy0 hyδ
    rcases eq_or_lt_of_le hy0 with rfl | hy
    · rw [hf1_zero_x 0, bFun_eq_zero_of_le_zero le_rfl]
    · rw [hf1_pos_x 0 y hy]
      have hint_zero : ∫ s in (0 : ℝ)..1, Real.exp (-s / y) * (Q (s, y) * bFun s) = 0 := by
        have hc1 : Continuous (fun s => Real.exp (-s / y) * bFun s) :=
          (Real.continuous_exp.comp (continuous_id.neg.div_const y)).mul contDiff_bFun.continuous
        have hc2 : Continuous (fun s => Real.exp (-s / y) * bFun s ^ 2) :=
          (Real.continuous_exp.comp (continuous_id.neg.div_const y)).mul hb2_cd.continuous
        have hcomb : ∫ s in (0 : ℝ)..1, Real.exp (-s / y) * (Q (s, y) * bFun s) =
            BFun y + etaDelta y * M0Fun y := by
          unfold BFun M0Fun
          rw [← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_add (hc1.intervalIntegrable 0 1) ((hc2.const_mul _).intervalIntegrable 0 1)]
          refine intervalIntegral.integral_congr fun s _ => ?_
          dsimp only [Q]; ring
        rw [hcomb, hetaDelta_eq y hy.le hyδ]
        simp only [eta0, not_le.mpr hy, ↓reduceIte, RFun]
        have hMne : M0Fun y ≠ 0 := (M0Fun_pos hy).ne'
        field_simp; ring
      rw [hint_zero, mul_zero]
  have hf1_at_one : ∀ y : ℝ, 0 ≤ y → f1 (1, y) = 0 := by
    intro y hy0
    rcases eq_or_lt_of_le hy0 with rfl | hy
    · rw [hf1_zero_x 1, bFun_eq_zero_of_ge_third (by norm_num)]
    · rw [hf1_pos_x 1 y hy, intervalIntegral.integral_same, mul_zero]
  -- Rescale x ↦ δ * x onto [0, 1]²
  let M : ℝ × ℝ → ℝ := fun p => δ⁻¹ * M1 (p.1, δ * p.2)
  let f : ℝ × ℝ → ℝ := fun p => f1 (p.1, δ * p.2)
  refine ⟨M, f, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- ContDiffOn ℝ ∞ M square
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, δ * p.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact (contDiff_const.mul (hM1_cd.comp hmap)).contDiffOn
  · -- ContDiffOn ℝ ∞ f square
    have hmap : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.1, δ * p.2)) :=
      contDiff_fst.prodMk (contDiff_const.mul contDiff_snd)
    exact (hf1_cd.comp hmap).contDiffOn
  · -- ∀ p ∈ square, 0 < M p
    intro p hp
    dsimp only [M]
    have hp2_0 : 0 ≤ p.2 := hp.2.1
    have hp2_1 : p.2 ≤ 1 := hp.2.2
    exact mul_pos (inv_pos.mpr hδ_pos) (hM1_pos (p.1, δ * p.2) (mul_nonneg hδ_pos.le hp2_0) (by nlinarith))
  · -- SatisfiesEquation M f
    intro t _ x _ hx
    have hδx : 0 < δ * x := mul_pos hδ_pos hx
    have hderiv := hf1_ode t (δ * x) hδx
    have hval : (M1 (t, δ * x) * f1 (t, δ * x) - M1 (t, 0) * f1 (t, 0)) / (δ * x) =
        (M (t, x) * f (t, x) - M (t, 0) * f (t, 0)) / x := by
      dsimp only [M, f]
      rw [mul_zero]
      have hδne : δ ≠ 0 := hδ_pos.ne'
      have hxne : x ≠ 0 := hx.ne'
      field_simp
    rw [hval] at hderiv
    exact hderiv.hasDerivWithinAt
  · -- ∃ t ∈ interval, f (t, 0) ≠ 0
    refine ⟨sWitness, ⟨sWitness_pos.le, by linarith [sWitness_lt_quarter]⟩, ?_⟩
    dsimp only [f]
    rw [mul_zero, hf1_zero_x]
    exact bFun_sWitness_pos.ne'
  · -- ∀ x ∈ interval, f (0, x) = 0 ∧ f (1, x) = 0
    intro x hx
    dsimp only [f]
    refine ⟨hf1_at_zero (δ * x) (mul_nonneg hδ_pos.le hx.1) (by nlinarith [hx.2]),
      hf1_at_one (δ * x) (mul_nonneg hδ_pos.le hx.1)⟩

end ARXIV260504810

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_04810.main := ARXIV260504810.main_proof
