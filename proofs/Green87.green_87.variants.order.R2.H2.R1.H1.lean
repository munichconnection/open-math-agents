import OMAReductions.R_Green87_green_87_variants_order_R2_H2_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Log
import Mathlib.LinearAlgebra.Finsupp.LSum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic

/-! Step H1 of reduction Green87.green_87.variants.order.R2.H2.R1 (lower comparison scale = O(mass)).
Everything below is copied unchanged from the merged proof
`proofs/Green87.green_87.variants.order.R2.H2.lean` on main (its final theorem omitted); its lemma
`Green87Blocks.h2_lower` is this step, with `EFG.delta` unfolding to `Green87.δ`. -/

/-! Green 87. HymnOfLight. H2 follows from the dyadic ordered simplex bound of Ford. Includes both halves and needs only Mathlib. -/

/-! # Green 87: a uniform Poisson subset-sum lower bound
HymnOfLight. Based on Eberhard, Ford and Green, arXiv:1507.04465, Section 4.
The central block collision estimate is transferred to the exact Poisson mass
by applying the multinomial theorem twice in a count-vector algebra.
-/

namespace EFG
theorem boxes {k : ℕ} (f : Fin k → ℕ → ℝ) (s : Fin k → ℝ)
    (hp : ∀ j m, 0 ≤ f j m) (hs : ∀ j, HasSum (f j) (s j)) :
    HasSum (fun a : Fin k → ℕ ↦ ∏ j, f j (a j)) (∏ j, s j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have t := ih (fun j ↦ f j.succ) (fun j ↦ s j.succ)
      (fun j ↦ hp j.succ) (fun j ↦ hs j.succ)
    have sm := (hs 0).summable.mul_of_nonneg t.summable (hp 0)
      (fun a ↦ Finset.prod_nonneg (fun j _ ↦ hp j.succ (a j)))
    apply (Fin.consEquiv (fun _ : Fin (k+1) ↦ ℕ)).hasSum_iff.mp
    simpa only [Fin.prod_univ_succ, Function.comp_def, Fin.consEquiv_apply,
      Fin.cons_zero, Fin.cons_succ] using (hs 0).mul t sm

noncomputable def wt (x : ℝ) (n : ℕ) : ℝ := Real.exp (-x) * (x^n / n.factorial)

theorem wt_sum (x : ℝ) : HasSum (wt x) 1 := by
  change HasSum (fun n : ℕ ↦ Real.exp (-x) * (x^n / n.factorial)) 1
  have h := (NormedSpace.expSeries_div_hasSum_exp x).mul_left (Real.exp (-x))
  simpa [wt, ←Real.exp_eq_exp_ℝ, ←Real.exp_add] using h

theorem wt_first (x : ℝ) : HasSum (fun n : ℕ ↦ (n : ℝ) * wt x n) x := by
  rw [← hasSum_nat_add_iff' 1]
  simp only [Finset.sum_range_one, Nat.cast_zero, zero_mul, sub_zero]
  have he (n : ℕ) : ((n + 1 : ℕ) : ℝ) * wt x (n+1) = x * wt x n := by
    simp [wt, Nat.factorial_succ, pow_succ]
    field_simp
  simp_rw [he]
  simpa using (wt_sum x).mul_left x

theorem wt_plus (x : ℝ) : HasSum (fun n : ℕ ↦ (1+(n:ℝ)) * wt x n) (1+x) := by
  simpa only [add_mul, one_mul] using (wt_sum x).add (wt_first x)
end EFG
namespace EFG
noncomputable def rate {k : ℕ} (j : Fin k) : ℝ := 1 / (j.val + 1 : ℕ)
noncomputable def weight {k : ℕ} (a : Fin k → ℕ) : ℝ := ∏ j, wt (rate j) (a j)
def N {k : ℕ} (a : Fin k → ℕ) : ℕ :=
  (Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦
    ∑ j, (j.val + 1) * (b j).val)).card

theorem weight_nonneg {k : ℕ} (a : Fin k → ℕ) : 0 ≤ weight a := by
  unfold weight wt rate
  positivity

theorem telesc (k : ℕ) : (∏ j : Fin k, (1 + rate j)) = (k+1:ℕ) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.prod_univ_castSucc]
    change (∏ j : Fin k, (1 + rate j)) * (1 + 1 / ((k+1:ℕ):ℝ)) = _
    rw [ih]
    push_cast
    field_simp

theorem mass_bounds (k : ℕ) :
    Summable (fun a : Fin k → ℕ ↦ (N a : ℝ) * weight a) ∧
    1 ≤ ∑' a : Fin k → ℕ, (N a : ℝ) * weight a ∧
    (∑' a : Fin k → ℕ, (N a : ℝ) * weight a) ≤ ((k+1:ℕ):ℝ) := by
  classical
  have h0 : HasSum (@weight k) 1 := by
    unfold weight
    simpa [weight] using boxes (fun j : Fin k ↦ wt (rate j)) (fun _ ↦ 1)
      (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_sum (rate j))
  have h1 := boxes (fun (j : Fin k) (n : ℕ) ↦ (1+(n:ℝ))*wt (rate j) n)
    (fun j ↦ 1+rate j) (by intro j n; unfold wt rate; positivity) (fun j ↦ wt_plus (rate j))
  have hi (a : Fin k → ℕ) : (N a : ℝ) * weight a ≤ ∏ j, ((1+(a j:ℝ))*wt (rate j) (a j)) := by
    rw [Finset.prod_mul_distrib]
    apply mul_le_mul_of_nonneg_right _ (weight_nonneg a)
    have hn : N a ≤ ∏ j, (a j+1) := by
      exact Finset.card_image_le.trans (by simp [Fintype.card_pi])
    exact_mod_cast (by simpa [Nat.add_comm] using hn : N a ≤ ∏ j, (1+a j))
  have s := h1.summable.of_nonneg_of_le (fun a ↦ mul_nonneg (Nat.cast_nonneg (N a)) (weight_nonneg a)) hi
  refine ⟨s, ?_, ?_⟩
  · rw [← h0.tsum_eq]
    apply h0.summable.tsum_le_tsum _ s
    intro a
    have hn : 0 < N a := Finset.card_pos.mpr (Finset.univ_nonempty.image _)
    exact le_mul_of_one_le_left (weight_nonneg a) (by exact_mod_cast hn)
  · rw [← telesc, ← h1.tsum_eq]
    exact s.tsum_le_tsum hi h1.summable
end EFG
namespace EFG
def L {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  Finset.univ.image (fun b : (j : Fin k) → Fin (a j + 1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem cut {k : ℕ} (a : Fin (k+1) → ℕ) :
    N a ≤ N (fun j : Fin k ↦ a j.castSucc) * (a (Fin.last k)+1) := by
  classical
  let S := L (fun j : Fin k ↦ a j.castSucc)
  let T := S ×ˢ Finset.range (a (Fin.last k)+1)
  let F (p : ℕ × ℕ) := p.1 + (k+1)*p.2
  have hs : L a ⊆ T.image F := by
    intro z hz
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hz
    let u := ∑ j : Fin k, (j.val+1)*(b j.castSucc).val
    refine Finset.mem_image.mpr ⟨(u,(b (Fin.last k)).val), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · exact Finset.mem_image.mpr ⟨fun j ↦ b j.castSucc, Finset.mem_univ _, rfl⟩
    · exact Finset.mem_range.mpr (b _).isLt
    · rw [Fin.sum_univ_castSucc]; rfl
  calc
    N a ≤ (T.image F).card := Finset.card_le_card hs
    _ ≤ T.card := Finset.card_image_le
    _ = _ := by simp [T,S,N,L]

noncomputable def E (k : ℕ) := ∑' a : Fin k → ℕ, (N a : ℝ)*weight a

theorem grow (k : ℕ) : E (k+1) ≤ (1 + 1 / ((k+1:ℕ):ℝ)) * E k := by
  let f (n : ℕ) := (1+(n:ℝ)) * wt (1 / ((k+1:ℕ):ℝ)) n
  let g (a : Fin k → ℕ) := (N a:ℝ)*weight a
  have hf : HasSum f (1+1/((k+1:ℕ):ℝ)) := wt_plus _
  have hg : HasSum g (E k) := (mass_bounds k).1.hasSum
  have sm := hf.summable.mul_of_nonneg hg.summable (fun n ↦ by dsimp [f,wt]; positivity)
    (fun a ↦ mul_nonneg (Nat.cast_nonneg _) (weight_nonneg a))
  let e := Fin.snocEquiv (fun _ : Fin (k+1) ↦ ℕ)
  have ht := e.symm.hasSum_iff.mpr (hf.mul hg sm)
  apply ((mass_bounds (k+1)).1.tsum_le_tsum _ ht.summable).trans_eq ht.tsum_eq
  intro a
  change (N a:ℝ)*weight a ≤ f (a (Fin.last k)) * g (fun j ↦ a j.castSucc)
  have hc : (N a:ℝ) ≤ (N (fun j : Fin k ↦ a j.castSucc):ℝ) * ((a (Fin.last k):ℝ)+1) := by exact_mod_cast cut a
  refine (mul_le_mul_of_nonneg_right hc (weight_nonneg a)).trans_eq ?_
  have hw : weight a = weight (fun j : Fin k ↦ a j.castSucc) * wt (1 / ((k+1:ℕ):ℝ)) (a (Fin.last k)) := by
    unfold weight; rw [Fin.prod_univ_castSucc]; rfl
  rw [hw]; dsimp [f,g]; ring
end EFG
namespace EFG
theorem scale_antitone : Antitone (fun k : ℕ ↦ E k / ((k:ℝ)+1)) := by
  apply antitone_nat_of_succ_le
  intro k
  have h := grow k
  push_cast at h ⊢
  have h₁ : (0:ℝ) < k+1 := by positivity
  have h₂ : (0:ℝ) < k+1+1 := by positivity
  apply (div_le_div_iff₀ h₂ h₁).mpr
  calc
    _ ≤ ((1 + 1 / ((k:ℝ)+1)) * E k) * (k+1) := mul_le_mul_of_nonneg_right h h₁.le
    _ = _ := by field_simp

theorem scale_ratio {l k : ℕ} (hl : 0 < l) (h : l ≤ k) :
    E k / (k:ℝ) ≤ E l / (l:ℝ) := by
  have hn : 0 ≤ E l := le_trans zero_le_one (mass_bounds l).2.1
  have h₁ : (0:ℝ) < l := by exact_mod_cast hl
  have h₂ : (0:ℝ) < k := by exact_mod_cast lt_of_lt_of_le hl h
  have h₃ : (l:ℝ) ≤ k := by exact_mod_cast h
  have hh := (div_le_div_iff₀ (by positivity) (by positivity)).mp (scale_antitone h)
  apply (div_le_div_iff₀ h₂ h₁).mpr
  apply (mul_le_mul_iff_left₀ (show 0 < (l:ℝ)+1 by positivity)).mp
  calc
    _ = (E k * ((l:ℝ)+1)) * l := by ring
    _ ≤ (E l * ((k:ℝ)+1)) * l := mul_le_mul_of_nonneg_right hh h₁.le
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h₃ hn]
end EFG
namespace EFG
theorem weight_eq {k : ℕ} (a : Fin k → ℕ) :
    weight a = ∏ j : Fin k, Real.exp (-(1 / ((j.val+1:ℕ):ℝ))) /
      ((a j).factorial * (((j.val+1:ℕ):ℝ) ^ a j)) := by
  apply Finset.prod_congr rfl
  intro j _
  simp only [wt,rate, div_eq_mul_inv, mul_inv_rev]
  ring
noncomputable def delta : ℝ := 1-(1+Real.log (Real.log 2))/Real.log 2
open Finset
noncomputable def layer {k : ℕ} (q : ℕ) : Finset (Fin k → ℕ) :=
  piAntidiag univ q

end EFG

namespace Green87Blocks
open Finset
end Green87Blocks

namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

/-- Product of the first n entries of the periodically extended block vector. -/
def pref (x : Fin J → ℝ) (n : ℕ) := ∏ i ∈ range n, x (i : Fin J)

def denom (x : Fin J → ℝ) (t : Fin J) : ℝ :=
  ∑ i : Fin J, ∏ j ∈ range (i.val+1), x (t+(j : Fin J))

theorem pref_period (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (n : ℕ) :
    pref x (n+J) = pref x n := by
  rw [Nat.add_comm, pref, prod_range_add]
  have hbase : ∏ i ∈ range J, x (i : Fin J) = 1 := by
    rw [← Fin.prod_univ_eq_prod_range]
    simpa using hx
  rw [hbase,one_mul]
  simp [pref]

theorem pref_cast (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (n : ℕ) :
    pref x ((n : Fin J).val) = pref x n := by
  change pref x (n%J) = pref x n
  induction n using Nat.strong_induction_on
  rename_i n ih
  ·
    by_cases h : n < J
    · rw [Nat.mod_eq_of_lt h]
    · have hj := NeZero.pos J
      have hle : J ≤ n := by omega
      rw [Nat.mod_eq_sub_mod hle, ih (n-J) (by omega)]
      simpa [Nat.sub_add_cancel hle] using (pref_period x hx (n-J)).symm

theorem denom_times_pref (x : Fin J → ℝ) (hx : ∏ j, x j = 1) (t : Fin J) :
    pref x t.val * denom x t = ∑ i : Fin J, pref x i.val := by
  rw [denom,mul_sum]
  calc
    _ = ∑ i : Fin J, pref x (t+(i+1)).val := by
      apply sum_congr rfl
      intro i _
      have h := prod_range_add (fun j : ℕ ↦ x (j:Fin J)) t.val (i.val+1)
      have hcast : ((t.val+(i.val+1):ℕ):Fin J) = t+(i+1) := by simp
      rw [← hcast, pref_cast x hx]
      simpa [pref] using h.symm
    _ = _ := by
      simp_rw [← add_assoc, add_comm t, add_assoc]
      exact Fintype.sum_equiv (Equiv.addRight (t+1)) _ _ (fun i ↦ rfl)

theorem reciprocal_cycle (x : Fin J → ℝ) (hp : ∀ i, 0 < x i) (hx : ∏ j, x j = 1) :
    ∑ t : Fin J, (denom x t)⁻¹ = 1 := by
  let S := ∑ j : Fin J, pref x j.val
  have hP (n : ℕ) : 0 < pref x n := Finset.prod_pos (fun _ _ ↦ hp _)
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ hP _) univ_nonempty
  have hD (t : Fin J) : (denom x t)⁻¹ = pref x t.val / S := by
    have h : pref x t.val * denom x t = S := denom_times_pref x hx t
    rw [← h]
    have hd : denom x t ≠ 0 := by intro hz; rw [hz,mul_zero] at h; linarith
    field_simp [hd, (hP t.val).ne']
  simp_rw [hD]
  rw [← Finset.sum_div]
  exact div_self hS.ne'
end Green87Blocks
namespace Green87Blocks
open Finset
open Fin.NatCast
variable {J : ℕ} [NeZero J]

noncomputable def paths (J : ℕ) : Finset (Fin J → ℕ) := piAntidiag univ J

theorem mem_paths (b : Fin J → ℕ) : b ∈ paths J ↔ ∑ i, b i = J := by simp [paths]

def rotate (t : Fin J) (b : Fin J → ℕ) (i : Fin J) := b (t+i)

theorem sum_rotate {M : Type*} [AddCommMonoid M] (t : Fin J) (f : Fin J → M) :
    (∑ i, f (t+i)) = ∑ i, f i :=
  Fintype.sum_equiv (Equiv.addLeft t) _ _ (fun i ↦ rfl)

theorem prod_rotate {M : Type*} [CommMonoid M] (t : Fin J) (f : Fin J → M) :
    (∏ i, f (t+i)) = ∏ i, f i :=
  Fintype.prod_equiv (Equiv.addLeft t) _ _ (fun i ↦ rfl)

theorem path_sum_rotate (t : Fin J) (f : (Fin J → ℕ) → ℝ) :
    ∑ b ∈ paths J, f (rotate t b) = ∑ b ∈ paths J, f b := by
  classical
  refine sum_bij' (fun b _ ↦ rotate t b) (fun b _ ↦ rotate (-t) b) ?_ ?_ ?_ ?_ ?_
  · intro b hb
    exact (mem_paths _).mpr ((sum_rotate t b).trans ((mem_paths b).mp hb))
  · intro b hb
    exact (mem_paths _).mpr ((sum_rotate (-t) b).trans ((mem_paths b).mp hb))
  · intro b hb; funext i; simp [rotate]
  · intro b hb; funext i; simp [rotate]
  · intro b hb; rfl

noncomputable def step (b : Fin J → ℕ) (i : Fin J) : ℝ := (2:ℝ)^(b i)/2
noncomputable def mass (b : Fin J → ℕ) : ℝ := (∏ j, ((b j).factorial:ℝ))⁻¹

theorem step_prod (b : Fin J → ℕ) (hb : b ∈ paths J) : ∏ i, step b i = 1 := by
  simp only [step,prod_div_distrib,prod_pow_eq_pow_sum, (mem_paths b).mp hb,prod_const,card_univ,Fintype.card_fin]
  exact div_self (by positivity)

theorem weighted_orbit (t : Fin J) :
    ∑ b ∈ paths J, mass b * (denom (step b) t)⁻¹ =
    ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹ := by
  rw [← path_sum_rotate t (fun b ↦ mass b * (denom (step b) 0)⁻¹)]
  apply sum_congr rfl
  intro b _
  have hmass : mass (rotate t b) = mass b := by
    unfold mass
    rw [show (∏ j, (↑((rotate t b j).factorial):ℝ)) = ∏ j, (↑((b j).factorial):ℝ) from
      prod_rotate t (fun j ↦ (↑((b j).factorial):ℝ))]
  simp [hmass,denom,step,rotate]

theorem path_mass_total (J : ℕ) :
    ∑ b ∈ paths J, mass b = (J:ℝ)^J / J.factorial := by
  classical
  have hx := sum_pow_eq_sum_piAntidiag (univ : Finset (Fin J)) (fun _ ↦ (1:ℝ)) J
  simp at hx
  apply (eq_div_iff (by positivity)).mpr
  rw [sum_mul]
  calc
    _ = ∑ b ∈ paths J, (Nat.multinomial univ b:ℝ) := by
      apply sum_congr rfl
      intro b hb
      have hh := Nat.multinomial_spec univ b
      rw [(by simpa [paths] using (mem_piAntidiag.mp hb).1 : ∑ i, b i = J)] at hh
      have hr : (∏ j, ((b j).factorial:ℝ)) * (Nat.multinomial univ b:ℝ) = J.factorial := by exact_mod_cast hh
      rw [mass, ← hr, inv_mul_cancel_left₀ (by positivity)]
    _ = _ := hx.symm

/-- Exact weighted cycle sum appearing after (4.8) in Eberhard–Ford–Green. -/
theorem weighted_cycle (J : ℕ) [NeZero J] :
    ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹ =
       (J:ℝ)^J / (J.factorial * (J:ℝ)) := by
  have hJ : (J:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne J
  let S := ∑ b ∈ paths J, mass b * (denom (step b) 0)⁻¹
  have h : (J:ℝ)*S = ∑ b ∈ paths J, mass b := by
    calc
      _ = ∑ _t : Fin J, S := by simp
      _ = ∑ t : Fin J, ∑ b ∈ paths J, mass b * (denom (step b) t)⁻¹ := by
        apply sum_congr rfl; intro t _; exact (weighted_orbit t).symm
      _ = ∑ b ∈ paths J, ∑ t : Fin J, mass b * (denom (step b) t)⁻¹ := sum_comm
      _ = _ := by
        apply sum_congr rfl; intro b hb
        rw [← mul_sum,reciprocal_cycle _ (by intro i; unfold step; positivity) (step_prod b hb),mul_one]
  rw [path_mass_total] at h
  change S = _
  field_simp at h ⊢
  linarith
end Green87Blocks
namespace Green87Blocks
open Real
theorem factorial_upper (J : ℕ) (hJ : 0 < J) :
    (J.factorial:ℝ) ≤ exp 1 * sqrt J * ((J:ℝ)/exp 1)^J := by
  have hj : 0 < (J:ℝ) := by exact_mod_cast hJ
  have h : Stirling.stirlingSeq J ≤ Stirling.stirlingSeq 1 := by
    cases J with
    | zero => omega
    | succ n => exact Stirling.stirlingSeq'_antitone (Nat.zero_le n)
  rw [Stirling.stirlingSeq_one, Stirling.stirlingSeq] at h
  have hh := (div_le_iff₀ (by positivity)).mp h
  rw [Real.sqrt_mul (by norm_num)] at hh
  convert (preTransparency := .instances) hh using 1
  field_simp

theorem factorial_lower (J : ℕ) :
    sqrt (J:ℝ) * ((J:ℝ)/exp 1)^J ≤ J.factorial := by
  refine le_trans ?_ (Stirling.le_factorial_stirling J)
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply sqrt_le_sqrt
  have := Real.pi_gt_three
  nlinarith [mul_nonneg (sub_nonneg.mpr this.le) (Nat.cast_nonneg (α:=ℝ) J)]

theorem efg_factor_bounds (J : ℕ) (hj : 0 < J) :
    (exp 1*log 2)^J / (exp 1 * J * sqrt J) ≤
      (log 2)^J * ((J:ℝ)^J / ((J.factorial:ℝ)*J)) ∧
    (log 2)^J * ((J:ℝ)^J / ((J.factorial:ℝ)*J)) ≤
      (exp 1*log 2)^J / (J * sqrt J) := by
  have hJ : 0 < (J:ℝ) := by exact_mod_cast hj
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hu := factorial_upper J hj
  have hd := factorial_lower J
  rw [div_pow] at hu hd
  have h₁ : (J.factorial:ℝ)*(exp 1)^J ≤ exp 1*sqrt J*(J:ℝ)^J := by
    apply (le_div_iff₀ (by positivity)).mp
    simpa [mul_div_assoc] using hu
  have h₂ : sqrt J*(J:ℝ)^J ≤ (J.factorial:ℝ)*(exp 1)^J := by
    apply (div_le_iff₀ (by positivity)).mp
    simpa [mul_div_assoc] using hd
  rw [mul_pow]
  constructor
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linear_combination (norm := ring_nf) (log 2)^J*(J:ℝ)*h₁ <;> norm_num
  · rw [← mul_div_assoc]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    linear_combination (norm := ring_nf) (log 2)^J*(J:ℝ)*h₂ <;> norm_num
end Green87Blocks
namespace Green87Blocks
open Finset Real Fin.NatCast

/-- The denominator in (4.8), with i+1 occupied dyadic blocks in the prefix. -/
noncomputable def blockDen {J : ℕ} [NeZero J] (b : Fin J → ℕ) : ℝ :=
  ∑ i : Fin J, (2:ℝ)^(∑ j ∈ range (i.val+1), b (j:Fin J)) / 2^(i.val+1)

theorem blockDen_eq {J : ℕ} [NeZero J] (b : Fin J → ℕ) :
    blockDen b = denom (step b) 0 := by
  simp [blockDen,denom,step,prod_div_distrib,prod_pow_eq_pow_sum]

theorem efg_block_sum (J : ℕ) [NeZero J] :
    ∑ b ∈ piAntidiag (univ : Finset (Fin J)) J,
      ((∏ j, ((b j).factorial:ℝ)) * blockDen b)⁻¹ = (J:ℝ)^J / (J.factorial * (J:ℝ)) := by
  simpa only [paths,mass,mul_inv_rev,blockDen_eq,mul_comm] using weighted_cycle J

noncomputable def blockScale (J : ℕ) [NeZero J] : ℝ := (log 2)^J *
    ∑ b ∈ piAntidiag (univ : Finset (Fin J)) J, ((∏ j, ((b j).factorial:ℝ)) * blockDen b)⁻¹

theorem blockScale_bounds (J : ℕ) [NeZero J] :
    (exp 1*log 2)^J / (exp 1 * J * sqrt J) ≤ blockScale J ∧
    blockScale J ≤ (exp 1*log 2)^J / (J * sqrt J) := by
  simpa only [blockScale,efg_block_sum] using efg_factor_bounds J (NeZero.pos J)

theorem green_dyadic_power (J : ℕ) :
    (exp 1 * log 2)^J = ((2:ℝ)^J)^((1 + log (log 2))/log 2) := by
  have hlog : 0 < log 2 := log_pos (by norm_num)
  rw [Real.rpow_def_of_pos (by positivity),Real.log_pow,
      show (J:ℝ)*log 2*((1+log (log 2))/log 2)=(J:ℝ)*(1+log (log 2)) by field_simp,
      Real.exp_nat_mul,Real.exp_add,Real.exp_log hlog]
end Green87Blocks

namespace Green87Blocks
open Finset
variable {α : Type*} [Fintype α]

/-- The number of pairs of subset choices whose sums differ by d. -/
def crossCount (f : α → ℕ) (d : ℕ) : ℝ :=
  ∑ i, ∑ j, if f i = f j + d then 1 else 0

def extend (f : α → ℕ) (d : ℕ) (p : Bool × α) : ℕ :=
  if p.1 then f p.2 + d else f p.2

theorem collision_double (f : α → ℕ) (d : ℕ) :
    crossCount (extend f d) 0 = 2*crossCount f 0 + 2*crossCount f d := by
  classical
  simp only [crossCount,Fintype.sum_prod_type,Fintype.sum_bool,extend,ite_true,ite_false,
    Bool.false_eq_true,add_zero,Nat.add_right_cancel_iff,sum_add_distrib]
  have h : (∑ i, ∑ j, (if f i + d = f j then (1:ℝ) else 0)) =
      ∑ i, ∑ j, (if f i = f j+d then 1 else 0) := by
    rw [sum_comm]
    simp_rw [eq_comm (a:=f _ + d)]
  rw [h]
  ring

/-- Under a law with largest atom p, each off-diagonal collision fixes the new length. -/
theorem cross_mean (f : α → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ d ∈ s, w d ≤ p) :
    ∑ d ∈ s, w d * crossCount f d ≤ p * (Fintype.card α:ℝ)^2 := by
  classical
  have pair (i j : α) :
      ∑ d ∈ s, w d * (if f i = f j + d then 1 else 0) ≤ p := by
    by_cases h : f j ≤ f i
    · have hf (d : ℕ) : f i = f j+d ↔ d=f i-f j := by omega
      simp_rw [hf,mul_ite,mul_one,mul_zero]
      by_cases hs : f i - f j ∈ s
      · simpa [hs] using hw _ hs
      · simpa [hs] using hp
    · have hf (d : ℕ) : f i ≠ f j+d := by omega
      simpa [hf] using hp
  simp only [crossCount,mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i : α, ∑ j : α, ∑ d ∈ s, w d * (if f i = f j + d then 1 else 0) := by
      apply sum_congr rfl; intro i _; rw [sum_comm]
    _ ≤ ∑ _i : α, ∑ _j : α, p := sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ pair i j
    _ = _ := by simp; ring

theorem one_step_collision_bound (f : α → ℕ) (s : Finset ℕ) (w : ℕ → ℝ) (p : ℝ)
    (hp : 0 ≤ p) (hw : ∀ d ∈ s, w d ≤ p) (hnorm : ∑ d ∈ s, w d = 1) :
    ∑ d ∈ s, w d * crossCount (extend f d) 0 ≤
      2 * crossCount f 0 + 2*p*(Fintype.card α:ℝ)^2 := by
  simp_rw [collision_double,mul_add,show ∀ d, w d * (2*crossCount f d) = 2*(w d*crossCount f d) by intro; ring]
  rw [sum_add_distrib,← sum_mul,hnorm,one_mul,← mul_sum]
  linarith [cross_mean f s w p hp hw]

end Green87Blocks
namespace Green87Blocks
open Finset

structure LengthLaw where
  support : Finset ℕ
  weight : ℕ → ℝ
  nonneg : ∀ d ∈ support, 0 ≤ weight d
  norm : ∑ d ∈ support, weight d = 1
  peak : ℝ
  peak_nonneg : 0 ≤ peak
  peak_bound : ∀ d ∈ support, weight d ≤ peak

def cost : List LengthLaw → ℝ
  | [] => 0
  | μ :: l => μ.peak + 2*cost l

noncomputable def av (stat : (α : Type) → [Fintype α] → (α → ℕ) → ℝ) :
    List LengthLaw → (α : Type) → [Fintype α] → (α → ℕ) → ℝ
  | [], α, _, f => stat α f
  | μ::l, α, _, f => ∑ d ∈ μ.support, μ.weight d * av stat l (Bool × α) (extend f d)

noncomputable def energy (α : Type) [Fintype α] (f : α → ℕ) := crossCount f 0
noncomputable def distinct (α : Type) [Fintype α] (f : α → ℕ) := ((univ.image f).card:ℝ)

theorem av_nonneg (stat : (α : Type) → [Fintype α] → (α → ℕ) → ℝ)
    (h : ∀ (α : Type) [Fintype α] (f : α → ℕ), 0 ≤ stat α f) (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ), 0 ≤ av stat l α f := by
  induction l with
  | nil => exact h
  | cons μ l ih =>
    intro α _ f
    exact sum_nonneg fun d hd ↦ mul_nonneg (μ.nonneg d hd) (ih _ _)

theorem energy_rec (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ),
      av energy l α f ≤ (2:ℝ)^l.length*(crossCount f 0 + (Fintype.card α:ℝ)^2*cost l) := by
  induction l with
  | nil => intro α _ f; simp [av,energy,cost]
  | cons μ l ih =>
    intro α _ f
    let A : ℝ := (Fintype.card α:ℝ)
    have hc : (Fintype.card (Bool × α):ℝ) = 2*A := by simp [A]
    calc
      _ ≤ ∑ d ∈ μ.support, μ.weight d * ((2:ℝ)^l.length * (crossCount (extend f d) 0 + (2*A)^2 * cost l)) := by
        apply sum_le_sum
        intro d hd
        exact mul_le_mul_of_nonneg_left (by simpa only [hc] using ih (Bool × α) (extend f d)) (μ.nonneg d hd)
      _ = (2:ℝ)^l.length * ((∑ d ∈ μ.support, μ.weight d * crossCount (extend f d) 0) + (2*A)^2*cost l) := by
        rw [mul_add, mul_sum]
        simp_rw [show ∀ d, μ.weight d * ((2:ℝ)^l.length*(crossCount (extend f d) 0+(2*A)^2*cost l)) =
          (2:ℝ)^l.length*(μ.weight d * crossCount (extend f d) 0)+μ.weight d*((2:ℝ)^l.length*((2*A)^2*cost l)) by intro; ring]
        rw [sum_add_distrib, ← sum_mul, μ.norm,one_mul]
      _ ≤ (2:ℝ)^l.length * ((2*crossCount f 0 + 2*μ.peak*A^2)+(2*A)^2*cost l) := by
        gcongr
        exact one_step_collision_bound f _ _ _ μ.peak_nonneg μ.peak_bound μ.norm
      _ = _ := by simp [cost,A,pow_succ]; ring

theorem fiber_cs {α : Type} [Fintype α] (f : α → ℕ) :
    (Fintype.card α:ℝ)^2 ≤ distinct α f * energy α f := by
  classical
  let T := univ.image f
  let r (z : ℕ) : ℝ := ((univ.filter (fun i ↦ f i = z)).card:ℝ)
  have hcount : ∑ z ∈ T, r z = (Fintype.card α:ℝ) := by
    dsimp only [r]
    rw [← Nat.cast_sum]
    congr 1
    exact_mod_cast (card_eq_sum_card_fiberwise (s:=univ) (t:=T) (f:=f) (fun i _ ↦ mem_image_of_mem _ (mem_univ i))).symm
  have hsum : ∑ i, r (f i) = ∑ z ∈ T, (r z)^2 := by
    rw [← sum_fiberwise_of_maps_to (s:=univ) (t:=T) (g:=f) (fun i _ ↦ mem_image_of_mem _ (mem_univ i)) (fun i ↦ r (f i))]
    apply sum_congr rfl; intro z _
    calc
      _ = ∑ i ∈ univ.filter (fun i ↦ f i = z), r z := by
        apply sum_congr rfl; intro i hi; rw [(mem_filter.mp hi).2]
      _ = _ := by simp [r,pow_two]
  have he : energy α f = ∑ i, r (f i) := by
    apply sum_congr rfl; intro i _
    simp [r,Finset.sum_ite,eq_comm]
  rw [← hcount,he,hsum]
  exact sq_sum_le_card_mul_sum_sq

theorem av_cs (l : List LengthLaw) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ),
      ((2:ℝ)^l.length * (Fintype.card α:ℝ))^2 ≤ av distinct l α f * av energy l α f := by
  induction l with
  | nil => intro α _ f; simpa [av] using fiber_cs f
  | cons μ l ih =>
    intro α _ f
    have hd (d : ℕ) : 0 ≤ av distinct l (Bool × α) (extend f d) :=
      av_nonneg _ (fun _ _ _ ↦ Nat.cast_nonneg _) _ _ _
    have he (d : ℕ) : 0 ≤ av energy l (Bool × α) (extend f d) := by
      apply av_nonneg
      intro β _ g; unfold energy crossCount; positivity
    have hc := sum_sq_le_sum_mul_sum_of_sq_le_mul μ.support
      (r:=fun d ↦ μ.weight d * ((2:ℝ)^l.length * (Fintype.card (Bool × α):ℝ)))
      (fun d hd' ↦ mul_nonneg (μ.nonneg d hd') (hd d))
      (fun d hd' ↦ mul_nonneg (μ.nonneg d hd') (he d)) (by
        intro d _
        rw [mul_pow]
        convert (preTransparency := .instances) mul_le_mul_of_nonneg_left (ih (Bool × α) (extend f d)) (sq_nonneg (μ.weight d)) using 1 <;> ring)
    rw [← sum_mul,μ.norm,one_mul] at hc
    simpa [av,pow_succ,mul_assoc] using hc

/-- A lower bound on the expected number of distinct subset sums of independent lengths. -/
theorem independent_subset_lower (l : List LengthLaw) :
    (2:ℝ)^l.length / (1+cost l) ≤ av distinct l Unit (fun _ ↦ 0) := by
  have hp : 0 ≤ cost l := by
    induction l with
    | nil => exact le_rfl
    | cons μ l ih => dsimp [cost]; linarith [μ.peak_nonneg]
  have h := av_cs l Unit (fun _ ↦ 0)
  have h' := energy_rec l Unit (fun _ ↦ 0)
  have ha := av_nonneg distinct (fun _ _ _ ↦ Nat.cast_nonneg _) l Unit (fun _ ↦ 0)
  simp [crossCount] at h'
  simp at h
  apply (div_le_iff₀ (by linarith)).mpr
  have hh := h.trans (mul_le_mul_of_nonneg_left h' ha)
  apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^l.length by positivity)).mp
  nlinarith only [hh]
end Green87Blocks
namespace Green87Blocks
open Real Finset

def block (i : ℕ) : Finset ℕ := Ico (2^i) (2^(i+1))
noncomputable def blockMass (i : ℕ) : ℝ := ∑ d ∈ block i, (d:ℝ)⁻¹

theorem blockMass_lower (i : ℕ) : log 2 ≤ blockMass i := by
  let a : ℕ := 2^i
  have ha : 0 < a := by dsimp [a]; positivity
  have hreal : 0 < (a:ℝ) := by exact_mod_cast ha
  have he := (inv_antitoneOn_Icc_right (show 0 < (a:ℝ) by exact hreal)).integral_le_sum_Ico
    (show a ≤ 2*a by omega)
  unfold blockMass block
  rw [pow_succ, Nat.mul_comm (2^i)]
  convert (preTransparency := .instances) he using 1
  rw [integral_inv]
  · push_cast
    congr 1
    field_simp
  · rw [Set.uIcc_of_le (by exact_mod_cast (show a ≤ 2*a by omega))]
    simp [hreal.not_ge]

end Green87Blocks
namespace Green87Blocks
open Real Finset
open Fin.NatCast

noncomputable def dyadLaw (i : ℕ) : LengthLaw where
  support := block i
  weight := fun d ↦ (d:ℝ)⁻¹ / blockMass i
  nonneg := by
    intro d _
    have h : 0 < blockMass i := (log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)
    positivity
  norm := by
    rw [← sum_div]
    exact div_self ((log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)).ne'
  peak := 1 / ((2:ℝ)^i * log 2)
  peak_nonneg := by have h := log_pos (by norm_num : (1:ℝ)<2); positivity
  peak_bound := by
    intro d hd
    have hl := log_pos (by norm_num : (1:ℝ)<2)
    have hh : (2:ℝ)^i ≤ d := by exact_mod_cast (mem_Ico.mp hd).1
    have hM : 0 < blockMass i := hl.trans_le (blockMass_lower i)
    have hdpos : 0 < (d:ℝ) := lt_of_lt_of_le (by positivity : 0 < (2:ℝ)^i) hh
    rw [← one_div, div_div]
    exact one_div_le_one_div_of_le (by positivity) (mul_le_mul hh (blockMass_lower i) hl.le hdpos.le)

noncomputable def laws (i : ℕ) : List ℕ → List LengthLaw
  | [] => []
  | b::bs => List.replicate b (dyadLaw i) ++ laws (i+1) bs

noncomputable def D : List ℕ → ℝ
  | [] => 0
  | b::bs => ((2:ℝ)^b/2) * (1+D bs)

theorem laws_len (i : ℕ) (bs : List ℕ) : (laws i bs).length = bs.sum := by
  induction bs generalizing i with
  | nil => rfl
  | cons b l ih => simp [laws,ih]

theorem repeat_cost (μ : LengthLaw) (b : ℕ) (l : List LengthLaw) :
    cost (List.replicate b μ ++ l) = ((2:ℝ)^b-1)*μ.peak + 2^b*cost l := by
  induction b with
  | zero => simp
  | succ n ih => simp only [List.replicate_succ,List.cons_append,cost,ih,pow_succ]; ring

theorem block_cost (bs : List ℕ) (i : ℕ) :
    cost (laws i bs) ≤ (2 / ((2:ℝ)^i * log 2))*D bs := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  induction bs generalizing i with
  | nil => simp [cost,laws,D]
  | cons b bs ih =>
    rw [laws,repeat_cost,D]
    change ((2:ℝ)^b-1)*(1/(2^i*log 2)) + _ ≤ _
    calc
      _ ≤ (2:ℝ)^b * (1/(2^i*log 2)) + 2^b*((2/((2:ℝ)^(i+1)*log 2))*D bs) := by
        gcongr
        · linarith
        · exact ih _
      _ = _ := by rw [pow_succ]; field_simp

theorem list_prefix (n : ℕ) (f : ℕ → ℕ) :
    D (List.ofFn (fun j : Fin n ↦ f j.val)) =
      ∑ i ∈ range n, ∏ j ∈ range (i+1), ((2:ℝ)^(f j)/2) := by
  induction n generalizing f with
  | zero => simp [D]
  | succ n ih =>
    rw [List.ofFn_succ, D, sum_range_succ']
    simp only [Fin.val_zero,Fin.val_succ]
    rw [ih (fun j ↦ f (j+1))]
    simp only [Nat.zero_add,Nat.reduceAdd,prod_range_one]
    rw [mul_add,mul_one,mul_sum]
    rw [add_comm _ ((2:ℝ)^f 0/2)]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [prod_range_succ' (fun i ↦ (2:ℝ)^(f i)/2) (j+1)]
    ring

theorem D_eq (J : ℕ) [NeZero J] (b : Fin J → ℕ) : D (List.ofFn b) = blockDen b := by
  have h := list_prefix J (fun j ↦ b (j:Fin J))
  simp only [Fin.natCast_self, Fin.cast_val_eq_self] at h
  rw [blockDen_eq, denom]
  simp only [zero_add,step]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦
    ∏ j ∈ range (i+1), ((2:ℝ)^b (j:Fin J)/2)) J]
  simpa [step] using h

theorem one_le_blockDen {J : ℕ} [NeZero J] (b : Fin J → ℕ) (hb : b ∈ paths J) :
    1 ≤ blockDen b := by
  let z : Fin J := ⟨J-1,by have := NeZero.pos J; omega⟩
  have hz : z.val+1=J := by dsimp [z]; have := NeZero.pos J; omega
  rw [blockDen_eq,denom]
  have h := single_le_sum (s:=univ) (f:=fun i : Fin J ↦
    ∏ j ∈ range (i.val+1), step b (0+(j:Fin J)))
    (fun i _ ↦ by unfold step; positivity) (mem_univ z)
  rw [hz,← Fin.prod_univ_eq_prod_range] at h
  simpa [step_prod b hb] using h

noncomputable def expectedDistinct {J : ℕ} (b : Fin J → ℕ) :=
  av distinct (laws 0 (List.ofFn b)) Unit (fun _ ↦ 0)

theorem block_distinct_lower {J : ℕ} [NeZero J] (b : Fin J → ℕ) (hb : b ∈ paths J) :
    (2:ℝ)^J / ((1+2/log 2)*blockDen b) ≤ expectedDistinct b := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hD := one_le_blockDen b hb
  have hc := block_cost (List.ofFn b) 0
  rw [D_eq] at hc
  simp only [pow_zero,one_mul] at hc
  have h := independent_subset_lower (laws 0 (List.ofFn b))
  rw [laws_len,List.sum_ofFn,(mem_paths b).mp hb] at h
  apply le_trans _ h
  apply div_le_div_of_nonneg_left (by positivity) _ _
  · have hnon (l : List LengthLaw) : 0 ≤ cost l := by
      induction l with
      | nil => exact le_rfl
      | cons μ l ih => dsimp [cost]; linarith [μ.peak_nonneg]
    linarith [hnon (laws 0 (List.ofFn b))]
  · nlinarith

end Green87Blocks
namespace Green87Blocks
open Real Finset
variable {J : ℕ} [NeZero J]

noncomputable def blockWeight (b : Fin J → ℕ) : ℝ :=
  (∏ i, (blockMass i.val)^(b i)) * mass b

noncomputable def centralSum (J : ℕ) [NeZero J] : ℝ :=
  (∑ b ∈ paths J, blockWeight b * expectedDistinct b) / (2:ℝ)^J

theorem scale_le_central (J : ℕ) [NeZero J] :
    blockScale J / (1+2/log 2) ≤ centralSum J := by
  let C := 1 + 2 / log 2
  have hl : 0 < log 2 := log_pos (by norm_num)
  have hC : 0 < C := by dsimp [C]; positivity
  unfold centralSum
  apply (le_div_iff₀ (by positivity)).mpr
  have he : blockScale J / C * (2:ℝ)^J =
      ∑ b ∈ paths J, (((log 2)^J)*mass b)*((2:ℝ)^J/(C * blockDen b)) := by
    unfold blockScale
    simp only [paths,mass,mul_inv_rev,div_eq_mul_inv]
    simp only [Finset.mul_sum,Finset.sum_mul]
    apply sum_congr rfl; intro b _; ring
  rw [he]
  apply sum_le_sum
  intro b hb
  have hpos := one_le_blockDen b hb
  have hprod : (log 2)^J ≤ ∏ i, (blockMass i.val)^(b i) := by
    calc
      _ = ∏ i, (log 2)^(b i) := by rw [prod_pow_eq_pow_sum,(mem_paths b).mp hb]
      _ ≤ _ := ?_
    first | apply prod_le_prod₀ | apply Finset.prod_le_prod
    · intro i _; positivity
    · intro i _; exact pow_le_pow_left₀ hl.le (blockMass_lower i.val) _
  have hmass : 0 ≤ mass b := by unfold mass; positivity
  have hpre : 0 ≤ ((2:ℝ)^J)/(C * blockDen b) := div_nonneg (by positivity) (mul_nonneg hC.le (zero_le_one.trans hpos))
  exact mul_le_mul (mul_le_mul_of_nonneg_right hprod hmass) (block_distinct_lower b hb)
    hpre (mul_nonneg (by apply prod_nonneg; intro i _; exact pow_nonneg (hl.trans_le (blockMass_lower i.val)).le _) hmass)

theorem central_lower (J : ℕ) [NeZero J] :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      ((1+2/log 2)*exp 1*(J:ℝ)*sqrt J) ≤ centralSum J := by
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  refine le_trans ?_ (scale_le_central J)
  rw [← green_dyadic_power]
  convert (preTransparency := .instances) div_le_div_of_nonneg_right (blockScale_bounds J).1 (show 0 ≤ 1+2/log 2 by positivity) using 1
  rw [div_div]; congr 1; ring
end Green87Blocks
namespace Green87Blocks
open Finset

def reachable {k : ℕ} (a : Fin k → ℕ) : Finset ℕ :=
  univ.image (fun b : (j : Fin k) → Fin (a j+1) ↦ ∑ j, (j.val+1)*(b j).val)

theorem reachable_iff {k : ℕ} {a : Fin k → ℕ} {z : ℕ} :
    z ∈ reachable a ↔ ∃ u : Fin k → ℕ, (∀ i, u i ≤ a i) ∧ ∑ i, (i.val+1)*u i = z := by
  constructor
  · intro h; obtain ⟨b,_,hb⟩ := mem_image.mp h
    exact ⟨fun i ↦ (b i).val, fun i ↦ Nat.le_of_lt_succ (b i).isLt, hb⟩
  · rintro ⟨u,hu,hz⟩
    exact mem_image.mpr ⟨fun i ↦ ⟨u i,Nat.lt_succ_of_le (hu i)⟩,mem_univ _,hz⟩

def inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) (i : Fin k) : ℕ :=
  a i + if i = j then 1 else 0

theorem reachable_inc {k : ℕ} (a : Fin k → ℕ) (j : Fin k) :
    reachable (inc a j) =
      reachable a ∪ (reachable a).image (fun z ↦ z + (j.val+1)) := by
  ext z
  constructor
  · intro h
    obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
    by_cases h : u j ≤ a j
    · apply mem_union_left; apply reachable_iff.mpr
      exact ⟨u, fun i ↦ by by_cases he : i=j; subst i; exact h; simpa [inc,he] using hu i,hs⟩
    · let v := Function.update u j (u j-1)
      have hv (i : Fin k) : v i ≤ a i := by
        by_cases he : i=j
        · subst i; have ht := hu j; simp [inc] at ht; simp [v]; omega
        · simpa [v,Function.update_of_ne he,inc,he] using hu i
      have heq (i : Fin k) : u i = inc v j i := by
        by_cases he : i=j
        · subst i; simp [inc,v]; omega
        · simp [inc,v,he]
      have hsum : (∑ i, (i.val+1)*v i) + (j.val+1) = z := by
        conv_rhs => rw [← hs]
        conv_rhs => enter [2,i]; rw [heq i]
        simp [inc,mul_add,mul_ite,sum_add_distrib]
      exact mem_union_right _ (mem_image.mpr ⟨_,reachable_iff.mpr ⟨v,hv,rfl⟩,hsum⟩)
  · intro hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨u,hu,hs⟩ := reachable_iff.mp h
      exact reachable_iff.mpr ⟨u,fun i ↦ (hu i).trans (Nat.le_add_right _ _),hs⟩
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h
      obtain ⟨u,hu,rfl⟩ := reachable_iff.mp hy
      refine reachable_iff.mpr ⟨inc u j,fun i ↦ Nat.add_le_add_right (hu i) _,?_⟩
      simp [inc,mul_add,mul_ite,sum_add_distrib]

theorem extend_image {α : Type} [Fintype α] (f : α → ℕ) (d : ℕ) :
    univ.image (extend f d) = univ.image f ∪ (univ.image f).image (fun z ↦ z+d) := by
  ext z
  constructor
  · intro h
    obtain ⟨⟨b,i⟩,_,rfl⟩ := mem_image.mp h
    cases b with
    | false => exact mem_union_left _ (mem_image_of_mem _ (mem_univ i))
    | true => exact mem_union_right _ (mem_image_of_mem _ (mem_image_of_mem _ (mem_univ i)))
  · intro hz; rcases mem_union.mp hz with h|h
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h; exact mem_image.mpr ⟨(false,i),mem_univ _,rfl⟩
    · obtain ⟨_,hy,rfl⟩ := mem_image.mp h
      obtain ⟨i,_,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(true,i),mem_univ _,rfl⟩

theorem choices_eq_counts {α : Type} [Fintype α] {k : ℕ} (f : α → ℕ) (a : Fin k → ℕ)
    (hf : univ.image f = reachable a) (j : Fin k) :
    univ.image (extend f (j.val+1)) = reachable (inc a j) := by
  rw [extend_image,hf,reachable_inc]
end Green87Blocks
namespace Green87Blocks
open Finset

/-- Expected reachable-cardinality for the same draws, accumulated as a count vector. -/
noncomputable def countAv {k : ℕ} [NeZero k] : List LengthLaw → (Fin k → ℕ) → ℝ
  | [], a => (reachable a).card
  | μ::l, a => ∑ d ∈ μ.support, μ.weight d * countAv l (inc a (Fin.ofNat k (d-1)))

theorem av_to_counts {k : ℕ} [NeZero k] (l : List LengthLaw)
    (valid : ∀ μ ∈ l, ∀ d ∈ μ.support, 0 < d ∧ d ≤ k) :
    ∀ (α : Type) [Fintype α] (f : α → ℕ) (a : Fin k → ℕ),
      univ.image f = reachable a → av distinct l α f = countAv l a := by
  induction l with
  | nil =>
    intro α _ f a hf
    simpa [av,distinct,countAv] using congrArg (fun z : Finset ℕ ↦ (z.card:ℝ)) hf
  | cons μ l ih =>
    intro α _ f a hf
    apply sum_congr rfl
    intro d hd
    congr 1
    have ⟨h₁,h₂⟩ := valid μ (List.mem_cons_self ..) d hd
    have hidx : (Fin.ofNat k (d-1)).val + 1 = d := by
      change (d-1)%k + 1 = d
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    apply ih (fun ν hν ↦ valid ν (List.mem_cons_of_mem μ hν))
    simpa only [hidx] using choices_eq_counts f a hf (Fin.ofNat k (d-1))

theorem laws_valid (i : ℕ) (bs : List ℕ) :
    ∀ μ ∈ laws i bs, ∀ d ∈ μ.support, 0 < d ∧ d ≤ 2^(i+bs.length) := by
  induction bs generalizing i with
  | nil => simp [laws]
  | cons b bs ih =>
    intro μ hμ d hd
    rw [laws, List.mem_append] at hμ
    rcases hμ with h|h
    · have he : μ = dyadLaw i := (List.eq_of_mem_replicate h)
      subst μ
      have ⟨hlo,hhi⟩ := mem_Ico.mp (show d ∈ block i from hd)
      refine ⟨lt_of_lt_of_le (by positivity) hlo, hhi.le.trans ?_⟩
      apply Nat.pow_le_pow_right (by decide : 0 < 2)
      simp
    · simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (i+1) μ h d hd

theorem reachable_zero (k : ℕ) : reachable (fun _ : Fin k ↦ 0) = {0} := by
  ext z
  rw [reachable_iff]
  constructor
  · rintro ⟨u,hu,hs⟩
    have he (i) : u i = 0 := Nat.eq_zero_of_le_zero (hu i)
    simpa [he] using hs.symm
  · intro hz
    exact ⟨fun _ ↦ 0,fun _ ↦ le_rfl, by simpa using (mem_singleton.mp hz).symm⟩

theorem expectedDistinct_eq_counts {J : ℕ} (b : Fin J → ℕ) :
    expectedDistinct b = countAv (k:=2^J) (laws 0 (List.ofFn b)) (fun _ ↦ 0) := by
  apply av_to_counts _ (fun μ hμ d hd ↦ by simpa using laws_valid 0 (List.ofFn b) μ hμ d hd)
  simp [reachable_zero]

end Green87Blocks
namespace Green87Blocks
open Real Finset

/-- The central slice has exactly J cycles and no cycle of length 2^J.
The occupied lengths 1,...,2^J-1 lie in the J disjoint dyadic blocks. -/
noncomputable def poissonSlice (J : ℕ) : ℝ := ∑ a ∈
    (EFG.layer (k:=2^J) J).filter (fun a ↦ ∀ j, j.val+1=2^J → a j=0),
    (EFG.N a:ℝ)*EFG.weight a

theorem slice_le_E (J : ℕ) : poissonSlice J ≤ EFG.E (2^J) :=
  (EFG.mass_bounds (2^J)).1.sum_le_tsum _ (fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (EFG.weight_nonneg a))

/-- It suffices to identify the finite block sum with the unordered Poisson slice.
This hypothesis is a finite counting identity for each J. -/
theorem dyadic_lower_of_slice {J : ℕ} [NeZero J]
    (hcount : (2:ℝ)^J*centralSum J = exp (harmonic (2^J):ℝ)*poissonSlice J) :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      (exp 1*((1+2/log 2)*exp 1*(J:ℝ)*sqrt J)) ≤ EFG.E (2^J) := by
  have ha : 0 ≤ poissonSlice J := by unfold poissonSlice; exact sum_nonneg fun a _ ↦ mul_nonneg (Nat.cast_nonneg _) (EFG.weight_nonneg a)
  have h := harmonic_le_one_add_log (2^J)
  push_cast at h
  have hfac : exp (harmonic (2^J):ℝ) ≤ exp 1*(2:ℝ)^J := by
    simpa only [exp_add,exp_log (by positivity : 0 < (2:ℝ)^J)] using Real.exp_le_exp.mpr h
  have hcentral : centralSum J ≤ exp 1*poissonSlice J := by
    apply (mul_le_mul_iff_right₀ (show 0 < (2:ℝ)^J by positivity)).mp
    rw [hcount]
    convert (preTransparency := .instances) mul_le_mul_of_nonneg_right hfac ha using 1; ring
  refine le_trans ?_ (slice_le_E J)
  rw [mul_comm (exp 1),← div_div]
  apply (div_le_iff₀ (exp_pos 1)).mpr
  simpa only [mul_comm (exp 1)] using (central_lower J).trans hcentral
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
abbrev P (k : ℕ) := AddMonoidAlgebra ℝ (Fin k → ℕ)
def unitVec {k : ℕ} (j : Fin k) : Fin k → ℕ := fun i ↦ if i=j then 1 else 0
def evalP {k : ℕ} (a : Fin k → ℕ) : P k →ₗ[ℝ] ℝ :=
  (Finsupp.linearCombination ℝ (fun u ↦ ((reachable (a+u)).card:ℝ))).comp (coeffLinearEquiv ℝ).toLinearMap
theorem eval_single {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) :
    evalP a (single u c) = c * (reachable (a+u)).card := by
  change Finsupp.linearCombination ℝ _ (Finsupp.single u c) = _
  exact Finsupp.linearCombination_single .. 
theorem eval_shift {k : ℕ} (a u : Fin k → ℕ) (c : ℝ) (p : P k) :
    evalP a (single u c*p) = c * evalP (a+u) p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add _ _ h g => simp [mul_add,h,g,map_add]
  | single v r => rw [single_mul_single,eval_single,eval_single,add_assoc,mul_assoc]

def lawP (k : ℕ) [NeZero k] (μ : LengthLaw) : P k :=
  ∑ d ∈ μ.support, single (unitVec (Fin.ofNat k (d-1))) (μ.weight d)

theorem eval_draws {k : ℕ} [NeZero k] (l : List LengthLaw) (a : Fin k → ℕ) :
    evalP a (l.map (lawP k)).prod = countAv l a := by
  induction l generalizing a with
  | nil => simpa only [List.map_nil,List.prod_nil,AddMonoidAlgebra.one_def,countAv,add_zero,one_mul] using eval_single a 0 1
  | cons μ l ih =>
    simp only [List.map_cons,List.prod_cons,lawP,sum_mul,map_sum,eval_shift,ih,countAv]
    rfl

def C {k : ℕ} (r : ℝ) : P k := algebraMap ℝ _ r
theorem eval_const {k : ℕ} (a : Fin k → ℕ) (r : ℝ) (p : P k) :
    evalP a (C r * p) = r * evalP a p := by
  change evalP a (single 0 r * p) = _
  simpa using eval_shift a 0 r p

def raw (k : ℕ) [NeZero k] (i : ℕ) : P k :=
  ∑ d ∈ block i, single (unitVec (Fin.ofNat k (d-1))) ((d:ℝ)⁻¹)
theorem raw_norm (k : ℕ) [NeZero k] (i : ℕ) :
    raw k i = C (blockMass i) * lawP k (dyadLaw i) := by
  have hpos := (Real.log_pos (by norm_num : (1:ℝ)<2)).trans_le (blockMass_lower i)
  change _ = single 0 (blockMass i) * ∑ d ∈ block i, single _ (_ / _)
  rw [mul_sum]
  apply sum_congr rfl
  intro d _
  rw [single_mul_single,zero_add]
  congr 1; field_simp

theorem laws_product (k : ℕ) [NeZero k] {J : ℕ} (b : Fin J → ℕ) (s : ℕ) :
    ((laws s (List.ofFn b)).map (lawP k)).prod =
       ∏ i, (lawP k (dyadLaw (s+i.val)))^(b i) := by
  induction J generalizing s with
  | zero => simp [laws]
  | succ n ih =>
    rw [List.ofFn_succ,laws,List.map_append,List.prod_append, Fin.prod_univ_succ]
    simp only [List.map_replicate,List.prod_replicate,Fin.val_zero,add_zero,Fin.val_succ,ih]
    simp [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra
noncomputable section
theorem divided_multi {k n q : ℕ} (x : Fin n → P k) :
    C ((q.factorial:ℝ)⁻¹)*(∑ i, x i)^q =
    ∑ a ∈ piAntidiag univ q, C ((∏ i, ((a i).factorial:ℝ))⁻¹) * ∏ i, x i ^ a i := by
  rw [sum_pow_eq_sum_piAntidiag,mul_sum]
  apply sum_congr rfl; intro a ha
  rw [← mul_assoc]
  congr 1
  have hh := Nat.multinomial_spec univ a
  rw [(mem_piAntidiag.mp ha).1] at hh
  have hr : (∏ i, ((a i).factorial:ℝ))*(Nat.multinomial univ a:ℝ) = q.factorial := by exact_mod_cast hh
  change algebraMap ℝ _ _ * _ = algebraMap ℝ _ _
  rw [← map_natCast (algebraMap ℝ (P k)), ← map_mul]
  congr 1
  field_simp
  linarith

theorem central_polynomial (J : ℕ) [NeZero J] :
    (2:ℝ)^J * centralSum J =
    evalP (0 : Fin (2^J) → ℕ) (C ((J.factorial:ℝ)⁻¹) * (∑ i : Fin J, raw (2^J) i.val)^J) := by
  rw [centralSum, mul_comm ((2:ℝ)^J),div_mul_cancel₀ _ (by positivity), divided_multi,map_sum]
  apply sum_congr rfl
  intro b hb
  rw [eval_const,expectedDistinct_eq_counts,← eval_draws,laws_product]
  simp only [zero_add,raw_norm,mul_pow,prod_mul_distrib]
  have hc : (∏ i, (C (k:=2^J) (blockMass i.val))^(b i)) = C (∏ i, (blockMass i.val)^(b i)) := by
    simp [C]
  rw [hc,eval_const]
  unfold blockWeight mass
  change _ * evalP (0 : Fin (2^J) → ℕ) _ = _
  ring

theorem union_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (J : ℕ) :
    (∑ i : Fin J, ∑ d ∈ block i.val, f d) = ∑ d ∈ Ico 1 (2^J), f d := by
  induction J with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ i : Fin n, ∑ d ∈ block i.val, f d) + (∑ d ∈ Ico (2^n) (2^(n+1)), f d) = _
    rw [ih]
    apply sum_Ico_consecutive
    · exact (by positivity : 0 < (2:ℕ)^n)
    · rw [pow_succ]; omega
end
end Green87Blocks
namespace Green87Blocks
open Finset AddMonoidAlgebra Real
noncomputable section
def masked {k : ℕ} (j : Fin k) : ℝ := if j.val+1=k then 0 else EFG.rate j

theorem raw_flat (J : ℕ) :
    (∑ i : Fin J, raw (2^J) i.val) =
      ∑ j : Fin (2^J), single (unitVec j) (masked j) := by
  let k := 2^J
  let f (d : ℕ) : P k := single (unitVec (Fin.ofNat k (d-1))) ((d:ℝ)⁻¹)
  change (∑ i : Fin J, ∑ d ∈ block i.val, f d) = _
  rw [union_blocks]
  let g (n : ℕ) : P k := if n+1=k then 0 else f (n+1)
  have hg : ∀ j : Fin k, single (unitVec j) (masked j) = g j.val := by
    intro j
    by_cases h : j.val+1=k <;> simp [g,f,masked,h,EFG.rate,Fin.ofNat_eq_cast]
  simp_rw [hg]
  rw [Fin.sum_univ_eq_sum_range g]
  have h0 : 0 < k := by dsimp [k]; positivity
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  change ∑ d ∈ Ico 1 k, f d = ∑ m ∈ range k, g m
  rw [congrArg (Ico 1) hn,congrArg range hn,sum_range_succ]
  have hlast : g n = 0 := by simp only [g,if_pos (show n+1=k from hn.symm)]
  rw [hlast,add_zero]
  have hshift := sum_Ico_add f 0 n 1
  simp only [zero_add,Nat.add_comm 1] at hshift
  calc
    _ = ∑ m ∈ range n, f (m+1) := by simpa only [range_eq_Ico, Nat.zero_add, Nat.add_zero, Nat.succ_eq_add_one] using hshift.symm
    _ = _ := by
      apply sum_congr rfl; intro m hm
      have h : m+1 ≠ k := by have := mem_range.mp hm; omega
      simp [g,h]

theorem vector_mono {k : ℕ} (a : Fin k → ℕ) :
    ∑ j, a j • unitVec j = a := by
  funext i
  simp [Finset.sum_apply,Pi.smul_apply,unitVec,mul_ite]

theorem flat_eval {k : ℕ} (q : ℕ) (w : Fin k → ℝ) :
    evalP (0 : Fin k → ℕ) (C ((q.factorial:ℝ)⁻¹)*(∑ j, single (unitVec j) (w j))^q) =
      ∑ a ∈ EFG.layer q, (EFG.N a:ℝ) * ((∏ j, w j ^ a j) / ∏ j, ((a j).factorial:ℝ)) := by
  rw [divided_multi,map_sum]
  apply sum_congr rfl; intro a _
  rw [eval_const]
  simp only [single_pow,prod_single,vector_mono,eval_single,zero_add]
  change _ = (↑(reachable a).card:ℝ)*_
  ring
end
end Green87Blocks
namespace Green87Blocks
open Real Finset
theorem weight_flat {k : ℕ} (a : Fin k → ℕ) :
    exp (harmonic k:ℝ)*EFG.weight a = (∏ j, (EFG.rate j)^(a j)) / ∏ j, ((a j).factorial:ℝ) := by
  have hr : ∑ j : Fin k, EFG.rate j = (harmonic k:ℝ) := by
    simp [EFG.rate,harmonic,one_div]
    exact Fin.sum_univ_eq_sum_range (fun n : ℕ ↦ ((n:ℝ)+1)⁻¹) k
  simp only [EFG.weight,EFG.wt,prod_mul_distrib,prod_div_distrib,← exp_sum,sum_neg_distrib,hr,← mul_assoc,← exp_add,add_neg_cancel,exp_zero,one_mul]

theorem exact_slice (J : ℕ) [NeZero J] :
    (2:ℝ)^J * centralSum J = exp (harmonic (2^J):ℝ) * poissonSlice J := by
  rw [central_polynomial,raw_flat,flat_eval,poissonSlice,mul_sum,sum_filter]
  apply sum_congr rfl
  intro a _
  split_ifs with h
  · have hm (j : Fin (2^J)) : (masked j)^(a j) = (EFG.rate j)^(a j) := by
      by_cases he : j.val+1=2^J
      · simp [h j he]
      · simp [masked,he]
    simp_rw [hm]
    rw [← weight_flat]; ring
  · push_neg at h
    obtain ⟨j,hj,hn⟩ := h
    have hz : ∏ i, (masked i)^(a i) = 0 := prod_eq_zero (mem_univ j) (by simp [masked,hj,zero_pow hn])
    simp [hz]

theorem dyadic_lower (J : ℕ) [NeZero J] :
    ((2:ℝ)^J)^((1+log (log 2))/log 2) /
      (exp 1*((1+2/log 2)*exp 1*(J:ℝ)*sqrt J)) ≤ EFG.E (2^J) :=
  dyadic_lower_of_slice (exact_slice J)
end Green87Blocks
namespace Green87Blocks
open Real
theorem all_lower (k : ℕ) (hk : 0 < k) :
    (k:ℝ)^(-EFG.delta) / ((16*(exp 1*((1+2/log 2)*exp 1))) *
      ((1+log k)*sqrt (1+log k))) ≤ EFG.E k/k := by
  let n := Nat.log 2 k
  let J := n+1
  let d := 2^J
  haveI : NeZero J := ⟨Nat.succ_ne_zero _⟩
  have hn : 2^n ≤ k := Nat.pow_log_le_self 2 hk.ne'
  have hkd : k ≤ d := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) k).le
  have hdk : d ≤ 2*k := by dsimp [d,J]; rw [pow_succ]; omega
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hd : 0 < (d:ℝ) := by dsimp [d]; positivity
  have hj : 0 < (J:ℝ) := by dsimp [J]; positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  let K := 1+log k
  let B := exp 1*((1+2/log 2)*exp 1)
  have hB : 0 < B := by dsimp [B]; positivity
  have hK : 1 ≤ K := by dsimp [K]; linarith [Real.log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)]
  have hnlog := Real.log_le_log (show 0 < (2:ℝ)^n by positivity) (show (2:ℝ)^n ≤ k by exact_mod_cast hn)
  rw [Real.log_pow] at hnlog
  have hJ : (J:ℝ) ≤ 2*K := by
    dsimp [J,K]; push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (show 0 ≤ log 2-1/2 by linarith [Real.log_two_gt_d9])]
  have hS : sqrt J ≤ 2*sqrt K := by
    nlinarith [sqrt_nonneg (J:ℝ),sqrt_nonneg K,sq_sqrt hj.le,sq_sqrt (show 0 ≤ K by linarith)]
  have hC : (J:ℝ)*sqrt J ≤ 4*(K*sqrt K) := by
    convert (preTransparency := .instances) mul_le_mul hJ hS (sqrt_nonneg _) (by linarith : 0 ≤ 2*K) using 1; ring
  have hex : 0 ≤ 1-EFG.delta := by
    dsimp [EFG.delta]; rw [sub_sub_cancel]
    apply div_nonneg _ hl.le
    have hu := Real.log_le_sub_one_of_pos (show 0 < 1/log 2 by positivity)
    rw [Real.log_div (by norm_num) hl.ne',Real.log_one] at hu
    have h2 : 1/log 2 ≤ 2 := (div_le_iff₀ hl).mpr (by linarith [Real.log_two_gt_d9])
    linarith
  have hden : 0 < K*sqrt K := by
    have hp : 0 < K := by linarith
    positivity
  have hpow : (k:ℝ)^(1-EFG.delta) ≤ (d:ℝ)^(1-EFG.delta) :=
    rpow_le_rpow hk'.le (by exact_mod_cast hkd) hex
  have hdy : (d:ℝ)^(1-EFG.delta) ≤ EFG.E d * (B*((J:ℝ)*sqrt J)) := by
    apply (div_le_iff₀ (by positivity)).mp
    simpa [d,B,EFG.delta,mul_assoc] using dyadic_lower J
  have hE : 0 ≤ EFG.E d := zero_le_one.trans (EFG.mass_bounds d).2.1
  have hstep : (k:ℝ)^(1-EFG.delta) ≤ EFG.E d * (B*(4*(K*sqrt K))) :=
    hpow.trans (hdy.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hB.le) hE))
  have hcoef : (d:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast hdk
  have ha := mul_le_mul hstep hcoef hd.le (by positivity)
  rw [show 1-EFG.delta = -EFG.delta+1 by ring,rpow_add hk',rpow_one] at ha
  apply le_trans _ (EFG.scale_ratio hk hkd)
  change (k:ℝ)^(-EFG.delta) / ((16*B)*(K*sqrt K)) ≤ EFG.E d / d
  apply (div_le_div_iff₀ (by positivity) hd).mpr
  apply (mul_le_mul_iff_right₀ hk').mp
  nlinarith only [ha, mul_nonneg (mul_nonneg (mul_nonneg hE hB.le) hden.le) hk'.le]
end Green87Blocks
namespace Green87Blocks
open Real Asymptotics Filter
theorem lower_bigO :
    (fun k : ℕ ↦ (k:ℝ)^(-EFG.delta)*(1+log k)^(-(3/2:ℝ))) =O[atTop]
      fun k : ℕ ↦ EFG.E k/(k:ℝ) := by
  let c := 16*(exp 1*((1+2/log 2)*exp 1))
  have hl := log_pos (by norm_num : (1:ℝ)<2)
  have hc : 0 < c := by dsimp [c]; positivity
  apply IsBigO.of_bound c
  filter_upwards [eventually_ge_atTop (1:ℕ)] with k hk
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hx : 0 < 1+log (k:ℝ) := by linarith [log_nonneg (by exact_mod_cast hk : (1:ℝ) ≤ k)]
  have hE : 0 ≤ EFG.E k/(k:ℝ) := div_nonneg (zero_le_one.trans (EFG.mass_bounds k).2.1) hk'.le
  simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (rpow_nonneg hk'.le _) (rpow_nonneg hx.le _)),abs_of_nonneg hE]
  rw [Real.rpow_neg hx.le,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hx,Real.rpow_one,← Real.sqrt_eq_rpow,← div_eq_mul_inv]
  apply (div_le_iff₀ (by positivity)).mpr
  have h := (div_le_iff₀ (mul_pos hc (mul_pos hx (sqrt_pos.2 hx)))).mp (all_lower k hk)
  linarith only [show (k:ℝ)^(-EFG.delta) ≤ (c*(EFG.E k/(k:ℝ)))*((1+log k)*sqrt (1+log k)) by convert (preTransparency := .instances) h using 1; ring]
end Green87Blocks
open Real Asymptotics Filter
theorem Green87Blocks.h2_lower :
    (fun k : ℕ ↦ (k:ℝ)^(-EFG.delta)*(1+log k)^(-(3/2:ℝ))) =O[atTop]
      fun k : ℕ ↦ (∑' a : Fin k → ℕ,
        ((Finset.univ.image (fun b : (j : Fin k) → Fin (a j+1) ↦
          ∑ j, (j.val+1)*(b j).val)).card:ℝ) *
        ∏ j, exp (-(1/((j.val+1:ℕ):ℝ))) /
          ((a j).factorial * (((j.val+1:ℕ):ℝ)^a j))) / (k:ℝ) := by
  simpa only [EFG.E,EFG.N,EFG.weight_eq] using Green87Blocks.lower_bigO

namespace EFG
open Finset Real
theorem mem_layer {k q : ℕ} (a : Fin k → ℕ) : a ∈ layer q ↔ ∑ j, a j = q := by
  simp [layer]

theorem layer_hasSum {k : ℕ} (f : (Fin k → ℕ) → ℝ) (z : ℝ) (h : HasSum f z) :
    HasSum (fun q ↦ ∑ a ∈ layer q, f a) z := by
  classical
  have h' := h.tsum_fiberwise (fun a : Fin k → ℕ ↦ ∑ i, a i)
  convert (preTransparency := .instances) h' using 1
  funext q
  have hs : ((fun a : Fin k → ℕ ↦ ∑ i, a i) ⁻¹' {q}) = (↑(layer (k:=k) q) : Set (Fin k → ℕ)) := by
    ext a; simp [mem_layer]
  rw [hs]
  exact (Finset.tsum_subtype (layer q) f).symm

end EFG

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def H (n : ℕ) : ℝ := harmonic n
theorem H_step (n : ℕ) : H (n+1) = H n + ((n:ℝ)+1)⁻¹ := by simp [H,harmonic_succ]
theorem H_mono : Monotone H := monotone_nat_of_le_succ fun n ↦ by rw [H_step]; exact le_add_of_nonneg_right (by positivity)
theorem H_pos {k : ℕ} (hk : 0 < k) : 0 < H k :=
  lt_of_lt_of_le (by norm_num [H,harmonic] : 0 < H 1) (H_mono hk)

def cell {k r : ℕ} (a : Fin r → Fin k) : Set (Fin r → ℝ) :=
  Set.univ.pi (fun i ↦ Set.Ioc (H (a i).val/H k) (H ((a i).val+1)/H k))

theorem mem_cell {k r} (a : Fin r → Fin k) (x : Fin r → ℝ) :
    x ∈ cell a ↔ ∀ i, H (a i).val/H k < x i ∧ x i ≤ H ((a i).val+1)/H k := by simp [cell,Set.mem_pi]

theorem cell_meas {k r} (a : Fin r → Fin k) : MeasurableSet (cell a) :=
  MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc

theorem cell_unique {k r} (hk : 0 < k) {a b : Fin r → Fin k} {x : Fin r → ℝ}
    (ha : x ∈ cell a) (hb : x ∈ cell b) : a=b := by
  have haux {u v : Fin k} {y : ℝ} (hl : H u.val/H k < y) (hr : y ≤ H (v.val+1)/H k) : u ≤ v := by
    by_contra! hh
    have h := div_le_div_of_nonneg_right (H_mono (show v.val+1 ≤ u.val from hh)) (H_pos hk).le
    linarith
  funext i
  exact le_antisymm (haux ((mem_cell _ _).mp ha i).1 ((mem_cell _ _).mp hb i).2)
    (haux ((mem_cell _ _).mp hb i).1 ((mem_cell _ _).mp ha i).2)

theorem cell_mass {k r} (hk : 0 < k) (a : Fin r → Fin k) :
    volume.real (cell a) * (H k)^r = ∏ i, (((a i).val:ℝ)+1)⁻¹ := by
  rw [Measure.real,cell,volume_pi_pi,ENNReal.toReal_prod]
  rw [show H k ^ r = ∏ _i : Fin r, H k by simp]
  simp only [Real.volume_Ioc,card_univ,Fintype.card_fin]
  rw [← prod_mul_distrib]
  apply prod_congr rfl; intro i _
  rw [ENNReal.toReal_ofReal (sub_nonneg.mpr (div_le_div_of_nonneg_right (H_mono (Nat.le_succ _)) (H_pos hk).le)),H_step]
  field_simp [(H_pos hk).ne']
  <;> ring
end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def count {r} (a : Fin r → ℕ) : ℕ := (univ.image fun s : Finset (Fin r) ↦ ∑ i ∈ s, a i).card

theorem subset_cut {r} (a : Fin r → ℕ) (s : Finset (Fin r)) :
    count a ≤ (1+∑ i ∈ s, a i)*2^(r-s.card) := by
  classical
  let T := range (1+∑ i ∈ s, a i) ×ˢ sᶜ.powerset
  let f (p : ℕ × Finset (Fin r)) := p.1 + ∑ i ∈ p.2, a i
  have h : (univ.image fun u : Finset (Fin r) ↦ ∑ i ∈ u, a i) ⊆ T.image f := by
    intro z hz; obtain ⟨u,_,rfl⟩ := mem_image.mp hz
    refine mem_image.mpr ⟨(∑ i ∈ u ∩ s, a i,u \ s), mem_product.mpr ⟨mem_range.mpr ?_,mem_powerset.mpr ?_⟩,?_⟩
    · have h := sum_le_sum_of_subset (inter_subset_right (s₁:=u) (s₂:=s)) (f:=a)
      omega
    · intro i hi; exact mem_compl.mpr (mem_sdiff.mp hi).2
    · exact sum_inter_add_sum_sdiff u s a
  exact (card_le_card h).trans (card_image_le.trans (by simp [T,Finset.card_compl]))

theorem count_perm {r} (a : Fin r → ℕ) (σ : Equiv.Perm (Fin r)) :
    count (a ∘ σ) = count a := by
  classical
  unfold count
  congr 1; ext z
  constructor
  · rintro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨s.map σ.toEmbedding,mem_univ _,by simp [Function.comp_def]⟩
  · rintro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz
    exact mem_image.mpr ⟨s.map σ.symm.toEmbedding,mem_univ _,by simp [Function.comp_def]⟩

def pre {r} (j : Fin (r+1)) := (univ : Finset (Fin r)).filter fun i ↦ i.val < j.val
theorem card_pre {r} (j : Fin (r+1)) : (pre j).card = j.val := by
  classical
  have h : (pre j).map Fin.valEmbedding = range j.val := by
    ext n
    constructor
    · intro hn; obtain ⟨i,hi,rfl⟩ := mem_map.mp hn; exact mem_range.mpr (mem_filter.mp hi).2
    · intro hn; have ht := mem_range.mp hn
      exact mem_map.mpr ⟨⟨n,by omega⟩,mem_filter.mpr ⟨mem_univ _,ht⟩,rfl⟩
  simpa using congrArg card h

def integrand (k r : ℕ) (x : Fin r → ℝ) :=
    univ.inf' univ_nonempty (fun j : Fin (r+1) ↦
      (1+∑ i ∈ pre j, (k:ℝ)^(x i)) / (2:ℝ)^j.val)

theorem integrand_nonneg {k r} (x : Fin r → ℝ) : 0 ≤ integrand k r x := by
  apply le_inf'; intro j _; positivity

theorem integrand_cont {k r} (hk : 0 < k) : Continuous (integrand k r) := by
  apply Continuous.finset_inf'_apply; intro j _
  fun_prop (disch := positivity)

theorem cut_cell {k r} (hk : 0 < k) (a : Fin r → Fin k) (x : Fin r → ℝ)
    (hx : x ∈ cell a) (σ : Equiv.Perm (Fin r)) :
    (count (fun i ↦ (a i).val+1):ℝ) ≤ exp 1*(2:ℝ)^r*integrand k r (x ∘ σ) := by
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have h0 (i) : 0 ≤ x i := by
    have h := ((mem_cell _ _).mp hx i).1
    have hH : 0 ≤ H (a i).val := by unfold H harmonic; positivity
    exact (div_nonneg hH (H_pos hk).le).trans h.le
  have h1 (i) : x i ≤ 1 := ((mem_cell _ _).mp hx i).2.trans ((div_le_one (H_pos hk)).mpr (H_mono (a i).isLt))
  have hlen (i) : ((a i).val:ℝ)+1 ≤ exp 1*(k:ℝ)^(x i) := by
    have hh := log_add_one_le_harmonic (a i).val
    push_cast at hh
    have ha := (div_lt_iff₀ (H_pos hk)).mp (((mem_cell _ _).mp hx i).1)
    have hb := mul_le_mul_of_nonneg_left (harmonic_le_one_add_log k) (h0 i)
    rw [Real.rpow_def_of_pos hk', ← exp_add,← Real.log_le_iff_le_exp (by positivity)]
    dsimp [H] at ha; nlinarith [h1 i]
  apply (div_le_iff₀' (by positivity)).mp
  apply le_inf'; intro j _
  have hc := subset_cut ((fun i ↦ (a i).val+1) ∘ σ) (pre j)
  rw [count_perm,card_pre] at hc
  have hreal : (count (fun i ↦ (a i).val+1):ℝ) ≤
      (1+∑ i ∈ pre j, (((a (σ i)).val:ℝ)+1))*(2:ℝ)^(r-j.val) := by exact_mod_cast hc
  apply (div_le_iff₀ (by positivity)).mpr
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  have hs := sum_le_sum (s:=pre j) (fun i _ ↦ hlen (σ i))
  rw [← mul_sum] at hs
  have hb : (1+∑ i ∈ pre j, (((a (σ i)).val:ℝ)+1)) ≤ exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))) := by
    rw [mul_add,mul_one]; linarith [Real.one_le_exp (by norm_num : (0:ℝ) ≤ 1)]
  have hpow : (2:ℝ)^(r-j.val)*2^j.val=2^r := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  dsimp [Function.comp_def]
  calc
    _ ≤ ((exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))))*2^(r-j.val))*2^j.val :=
      mul_le_mul_of_nonneg_right (hreal.trans (mul_le_mul_of_nonneg_right hb (by positivity))) (by positivity)
    _ = _ := by linear_combination (exp 1*(1+∑ i ∈ pre j,(k:ℝ)^(x (σ i))))*hpow
end
end Green87Upper

namespace Green87Upper
open Real Finset MeasureTheory
noncomputable section
def cube (r : ℕ) : Set (Fin r → ℝ) := Set.Icc 0 1
def simplex (r : ℕ) : Set (Fin r → ℝ) := cube r ∩ {x | Monotone x}
theorem simplex_closed (r : ℕ) : IsClosed (simplex r) := by
  apply isClosed_Icc.inter
  simp only [Monotone,Set.setOf_forall]
  exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦
    isClosed_le (continuous_apply i) (continuous_apply j)
theorem cell_cube {r k} (hk : 0 < k) (a : Fin r → Fin k) {x} (hx : x ∈ cell a) : x ∈ cube r := by
  constructor <;> intro i
  · exact (div_nonneg (by unfold H harmonic; positivity) (H_pos hk).le).trans (((mem_cell _ _).mp hx i).1.le)
  · exact ((mem_cell _ _).mp hx i).2.trans ((div_le_one (H_pos hk)).mpr (H_mono (a i).isLt))
def permute {r} (σ : Equiv.Perm (Fin r)) := MeasurableEquiv.piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm
theorem permute_eq {r} (σ : Equiv.Perm (Fin r)) (x : Fin r → ℝ) : permute σ x = x ∘ σ := by
  funext i; simp [permute,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply]
def U (k r : ℕ) := ∫ x in simplex r, integrand k r x
def Lsum (k r : ℕ) := ∑ a : Fin r → Fin k,
  (count (fun i ↦ (a i).val+1):ℝ) * ∏ i, (((a i).val:ℝ)+1)⁻¹

/-- Eberhard–Ford–Green Lemma 5.1, including the empty tuple, with explicit constant e. -/
theorem lemma51 (k r : ℕ) (hk : 0 < k) :
    Lsum k r ≤ exp 1 * (2*H k)^r * r.factorial * U k r := by
  classical
  let n (a : Fin r → Fin k) : ℝ := count (fun i ↦ (a i).val+1)
  let F (a : Fin r → Fin k) := (cell a).indicator (fun _ ↦ n a)
  let g := (simplex r).indicator (integrand k r)
  let G (σ : Equiv.Perm (Fin r)) := g ∘ permute σ
  let C := exp 1*(2:ℝ)^r
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hg : Integrable g := (integrable_indicator_iff (simplex_closed r).measurableSet).mpr
    (((integrand_cont hk).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:Fin r → ℝ)) (b:=1))).mono_set Set.inter_subset_left)
  have hG (σ) : Integrable (G σ) := (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integrable_comp_emb
    (permute σ).measurableEmbedding |>.2 hg
  have hF (a : Fin r → Fin k) : Integrable (F a) := (integrable_indicator_iff (cell_meas a)).mpr
    (integrableOn_const (ne_of_lt ((measure_mono (show cell a ⊆ cube r from fun _ h ↦ cell_cube hk a h)).trans_lt isCompact_Icc.measure_lt_top)))
  have hGn (σ) (x) : 0 ≤ G σ x := Set.indicator_nonneg (fun y _ ↦ integrand_nonneg y) _
  have hpoint (x : Fin r → ℝ) : ∑ a, F a x ≤ C * ∑ σ, G σ x := by
    by_cases ex : ∃ a : Fin r → Fin k, x ∈ cell a
    · obtain ⟨a,ha⟩ := ex
      rw [sum_eq_single a]
      · rw [show F a x = n a from Set.indicator_of_mem ha _]
        let σ := Tuple.sort x
        have hs : permute σ x ∈ simplex r := by
          rw [permute_eq]
          exact ⟨⟨fun i ↦ (cell_cube hk a ha).1 (σ i),fun i ↦ (cell_cube hk a ha).2 (σ i)⟩,Tuple.monotone_sort x⟩
        have hh : G σ x = integrand k r (x ∘ σ) := by
          change (simplex r).indicator _ (permute σ x) = _
          rw [Set.indicator_of_mem hs,permute_eq]
        exact (cut_cell hk a x ha σ).trans (mul_le_mul_of_nonneg_left (hh ▸ single_le_sum (fun t _ ↦ hGn t x) (mem_univ σ)) hC)
      · intro b _ hb; exact Set.indicator_of_notMem (fun h ↦ hb (cell_unique hk h ha)) _
      · simp
    · push_neg at ex
      simp only [F,Set.indicator_of_notMem (ex _),sum_const_zero]
      exact mul_nonneg hC (sum_nonneg fun σ _ ↦ hGn σ x)
  have h := integral_mono (integrable_finsetSum _ (fun a _ ↦ hF a))
    ((integrable_finsetSum _ (fun σ _ ↦ hG σ)).const_mul C) hpoint
  rw [integral_finsetSum,integral_const_mul,integral_finsetSum] at h
  · have hfi (a) : ∫ x, F a x = volume.real (cell a) * n a := by
      exact integral_indicator_const _ (cell_meas a)
    have hgi (σ) : ∫ x, G σ x = U k r := by
      exact ((volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integral_comp (permute σ).measurableEmbedding _).trans
        (integral_indicator (simplex_closed r).measurableSet)
    simp_rw [hfi,hgi] at h
    simp only [sum_const,card_univ,Fintype.card_perm,Fintype.card_fin,nsmul_eq_mul] at h
    calc
      Lsum k r = (∑ a, volume.real (cell a)*n a) * (H k)^r := by
        rw [sum_mul]; apply sum_congr rfl; intro a _
        rw [mul_right_comm,cell_mass hk]; ring
      _ ≤ _ := by
        convert (preTransparency := .instances) mul_le_mul_of_nonneg_right h (pow_nonneg (H_pos hk).le r) using 1
        dsimp [C]; rw [mul_pow]; ring
  · exact fun σ _ ↦ hG σ
  · exact fun a _ ↦ hF a
end
end Green87Upper

namespace Green87Upper
open Finset Green87Blocks AddMonoidAlgebra Real
noncomputable section
def hist {k r} (a : Fin r → Fin k) := ∑ i, unitVec (a i)
def sums {r} (v : Fin r → ℕ) := univ.image fun s : Finset (Fin r) ↦ ∑ i ∈ s, v i
theorem sums_next {r} (v : Fin (r+1) → ℕ) :
    sums v = sums (fun i ↦ v i.succ) ∪ (sums (fun i ↦ v i.succ)).image (fun z ↦ z+v 0) := by
  classical
  ext z; constructor
  · intro h; obtain ⟨s,_,rfl⟩ := mem_image.mp h
    let t := s.preimage Fin.succ (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
    have he : (∑ i ∈ s, v i) = (if 0 ∈ s then v 0 else 0) + ∑ i ∈ t, v i.succ := by
      rw [← sum_filter_add_sum_filter_not s (fun i ↦ i=0)]
      have hu : s.filter (fun i ↦ i ≠ 0) = t.map (Fin.succEmb _) := by
        ext i; refine Fin.cases ?_ (fun i ↦ ?_) i <;> simp [t]
        exact (Finset.mem_preimage).symm
      rw [hu,sum_map]; simp [Finset.sum_filter]
    by_cases hz : 0 ∈ s
    · apply mem_union_right
      exact mem_image.mpr ⟨_,mem_image.mpr ⟨t,mem_univ _,rfl⟩,by simpa [hz,add_comm] using he.symm⟩
    · exact mem_union_left _ (mem_image.mpr ⟨t,mem_univ _,by simpa [hz] using he.symm⟩)
  · intro h
    rcases mem_union.mp h with h|h
    · obtain ⟨t,_,rfl⟩ := mem_image.mp h
      exact mem_image.mpr ⟨t.map (Fin.succEmb _),mem_univ _,by simp⟩
    · obtain ⟨_,ht,rfl⟩ := mem_image.mp h
      obtain ⟨t,_,rfl⟩ := mem_image.mp ht
      exact mem_image.mpr ⟨insert 0 (t.map (Fin.succEmb _)),mem_univ _,by simp [add_comm]⟩

theorem hist_sums {k r} (a : Fin r → Fin k) :
    reachable (hist a) = sums (fun i ↦ (a i).val+1) := by
  induction r with
  | zero =>
    have he : hist a = (fun _ ↦ 0) := by simp [hist]; rfl
    rw [he,reachable_zero]; unfold sums; ext z; constructor
    · intro hz; exact mem_image.mpr ⟨∅,mem_univ _,by simpa using (mem_singleton.mp hz).symm⟩
    · intro hz; obtain ⟨s,_,rfl⟩ := mem_image.mp hz; have : s = ∅ := Subsingleton.elim _ _; simp [this]
  | succ r ih =>
    rw [sums_next,← ih (fun i ↦ a i.succ)]
    have h : hist a = inc (hist (fun i ↦ a i.succ)) (a 0) := by
      rw [hist,Fin.sum_univ_succ]; funext i; simp [inc,hist,unitVec,add_comm,Finset.sum_apply]
    rw [h,reachable_inc]

theorem layer_eq (k r : ℕ) :
    (∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a) =
      exp (-H k) / r.factorial * Lsum k r := by
  let p : P k := ∑ j, single (unitVec j) (EFG.rate j)
  have h := flat_eval r (@EFG.rate k)
  change evalP 0 (C _ * p^r) = _ at h
  rw [eval_const] at h
  have hsum : evalP 0 (p^r) = Lsum k r := by
    dsimp [p]
    rw [Finset.sum_pow']
    simp only [Fintype.piFinset_univ,map_sum,prod_single,eval_single,zero_add]
    apply sum_congr rfl; intro a _
    change _ * ((reachable (hist a)).card:ℝ) = _
    rw [hist_sums]; dsimp [EFG.rate,count,sums]; push_cast; ring
  rw [hsum] at h
  simp_rw [← weight_flat,← mul_assoc] at h
  have hh : (r.factorial:ℝ)⁻¹ * Lsum k r = exp (H k) * ∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a := by
    rw [mul_sum]; convert (preTransparency := .instances) h using 1
    apply sum_congr rfl; intro a _; unfold H; ring
  rw [exp_neg]; unfold H at *
  field_simp at hh ⊢
  linarith
end
end Green87Upper

namespace Green87Upper
open Finset Real Filter
noncomputable section
theorem layer_upper (k r : ℕ) (hk : 0 < k) :
    (∑ a ∈ EFG.layer r, (EFG.N (k:=k) a:ℝ)*EFG.weight a) ≤
    exp 1 * exp (-H k) * (2*H k)^r * U k r := by
  rw [layer_eq]
  calc
    _ ≤ exp (-H k) / r.factorial * (exp 1 * (2*H k)^r * r.factorial * U k r) :=
      mul_le_mul_of_nonneg_left (lemma51 k r hk) (by positivity)
    _ = _ := by field_simp

/-- Partial-sum version of (5.4): any uniform majorant passes to the Poisson expectation. -/
theorem expectation_upper (k : ℕ) (hk : 0 < k) (B : ℝ)
    (hb : ∀ R, exp 1 * exp (-H k) * ∑ r ∈ range R, (2*H k)^r * U k r ≤ B) :
    EFG.E k ≤ B := by
  let f := fun a : Fin k → ℕ ↦ (EFG.N a : ℝ) * EFG.weight a
  have hs := EFG.layer_hasSum f (EFG.E k) (EFG.mass_bounds k).1.hasSum
  apply le_of_tendsto hs.tendsto_sum_nat
  apply Eventually.of_forall
  intro R
  apply le_trans _ (hb R)
  rw [mul_sum]
  apply sum_le_sum
  intro r _
  simpa [mul_assoc] using layer_upper k r hk
end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory Filter
noncomputable section
theorem ae_coords (r : ℕ) : ∀ᵐ x : Fin r → ℝ, Function.Injective x := by
  have H (i j : Fin r) (h : i ≠ j) : ∀ᵐ x : Fin r → ℝ, x i ≠ x j := by
    let l : (Fin r → ℝ) →ₗ[ℝ] ℝ := (LinearMap.proj i : (Fin r → ℝ) →ₗ[ℝ] ℝ) - (LinearMap.proj j : (Fin r → ℝ) →ₗ[ℝ] ℝ)
    have hn : LinearMap.ker l ≠ ⊤ := by
      intro he
      have hm : (Pi.single i (1:ℝ)) ∈ LinearMap.ker l := he ▸ Submodule.mem_top
      simpa [LinearMap.mem_ker,l,Pi.single_eq_of_ne h.symm] using hm
    have hh := Measure.addHaar_submodule volume _ hn
    rw [ae_iff]
    convert (preTransparency := .instances) hh using 2
    ext x; simp [l,LinearMap.mem_ker,sub_eq_zero]
  change ∀ᵐ x : Fin r → ℝ, ∀ ⦃i j : Fin r⦄, x i = x j → i = j
  apply ae_all_iff.mpr; intro i
  apply ae_all_iff.mpr; intro j
  by_cases h : i=j
  · exact Eventually.of_forall fun _ _ ↦ h
  · filter_upwards [H i j h] with x hx using fun he ↦ (hx he).elim

theorem simplex_vol (r : ℕ) : (r.factorial:ℝ) * volume.real (simplex r) = 1 := by
  classical
  let g := (simplex r).indicator (fun _ ↦ (1:ℝ))
  let G (σ : Equiv.Perm (Fin r)) := g ∘ permute σ
  have hg : Integrable g := (integrable_indicator_iff (simplex_closed r).measurableSet).mpr
    (integrableOn_const ((measure_mono (show simplex r ⊆ cube r from Set.inter_subset_left)).trans_lt isCompact_Icc.measure_lt_top).ne)
  have hi (σ) : Integrable (G σ) := (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integrable_comp_emb
    (permute σ).measurableEmbedding |>.2 hg
  have he : (fun x ↦ ∑ σ, G σ x) =ᵐ[volume] (cube r).indicator (fun _ ↦ (1:ℝ)) := by
    filter_upwards [ae_coords r] with x hx
    by_cases hc : x ∈ cube r
    · rw [Set.indicator_of_mem hc, sum_eq_single (Tuple.sort x)]
      · change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute _ x) = 1
        refine Set.indicator_of_mem ?_ _
        rw [permute_eq]
        exact ⟨⟨fun i ↦ hc.1 (Tuple.sort x i), fun i ↦ hc.2 (Tuple.sort x i)⟩,Tuple.monotone_sort _⟩
      · intro σ _ hn
        change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute σ x) = 0
        refine Set.indicator_of_notMem ?_ _
        intro hs; apply hn; apply Equiv.ext; intro i; apply hx
        have h : Monotone (x ∘ σ) := by simpa [permute_eq] using hs.2
        exact congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr h) i
      · simp
    · rw [Set.indicator_of_notMem hc]
      apply sum_eq_zero; intro σ _
      change (simplex r).indicator (fun _ ↦ (1:ℝ)) (permute σ x) = 0
      refine Set.indicator_of_notMem ?_ _
      intro hs; apply hc
      rw [permute_eq] at hs
      exact ⟨fun i ↦ by simpa using hs.1.1 (σ.symm i),fun i ↦ by simpa using hs.1.2 (σ.symm i)⟩
  have h := integral_congr_ae he
  rw [integral_finsetSum _ (fun σ _ ↦ hi σ),integral_indicator_const _ (show MeasurableSet (cube r) from measurableSet_Icc)] at h
  have hg' (σ) : ∫ x, G σ x = volume.real (simplex r) := by
    rw [show ∫ x, G σ x = ∫ x, g x from (volume_measurePreserving_piCongrLeft (fun _ : Fin r ↦ ℝ) σ.symm).integral_comp (permute σ).measurableEmbedding g]
    simp [g,integral_indicator_const _ (simplex_closed r).measurableSet]
  simpa [hg',Fintype.card_perm,cube,Measure.real,Real.volume_Icc_pi] using h
end
end Green87Upper

namespace Green87Upper
open Finset Real MeasureTheory
noncomputable section
theorem U_nonneg (k r : ℕ) : 0 ≤ U k r := integral_nonneg fun _ ↦ integrand_nonneg _

theorem U_le (k r : ℕ) (hk : 0 < k) : U k r ≤ 1 / (r.factorial : ℝ) := by
  have him (x : Fin r → ℝ) : integrand k r x ≤ 1 := by
    have h := Finset.inf'_le (s:=univ) (f:=fun j : Fin (r+1) ↦ (1+∑ i ∈ pre j, (k:ℝ)^(x i)) / (2:ℝ)^j.val) (mem_univ 0)
    change integrand k r x ≤ _ at h
    simpa [pre] using h
  have hg : IntegrableOn (integrand k r) (simplex r) :=
    (((integrand_cont hk).continuousOn.integrableOn_compact (isCompact_Icc (a:=(0:Fin r → ℝ)) (b:=1))).mono_set Set.inter_subset_left)
  have hc : IntegrableOn (fun _ : Fin r → ℝ ↦ (1:ℝ)) (simplex r) := integrableOn_const
    ((measure_mono (show simplex r ⊆ cube r from Set.inter_subset_left)).trans_lt isCompact_Icc.measure_lt_top).ne
  calc
    U k r ≤ ∫ _x in simplex r, (1:ℝ) := integral_mono hg hc him
    _ = _ := by simp only [setIntegral_const,smul_eq_mul,mul_one]; apply (eq_div_iff (by positivity)).2; rw [mul_comm,simplex_vol]

theorem simplex_summable (k : ℕ) (hk : 0 < k) : Summable (fun r : ℕ ↦ (2*H k)^r * U k r) := by
  have hH := H_pos hk
  apply Summable.of_nonneg_of_le (fun r ↦ mul_nonneg (by positivity) (U_nonneg k r)) _ (Real.summable_pow_div_factorial (2*H k))
  intro r
  simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (U_le k r hk) (show 0 ≤ (2*H k)^r by positivity)

/-- EFG (5.4), with the exact Poisson factor and an absolutely convergent right-hand side. -/
theorem eq54 (k : ℕ) (hk : 0 < k) :
    EFG.E k ≤ exp 1 * exp (-H k) * ∑' r : ℕ, (2*H k)^r * U k r := by
  refine expectation_upper k hk _ (fun R ↦ mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hH := H_pos hk
  apply (simplex_summable k hk).sum_le_tsum
  intro r _
  exact mul_nonneg (by positivity) (U_nonneg k r)
end
end Green87Upper

namespace Green87Upper
open Real Finset
noncomputable section
def cutoff (k : ℕ) := Nat.clog 4 (k^20)
theorem large_tail (k : ℕ) (hk : 0 < k) :
    (∑' n : ℕ, (2*H k)^(n+cutoff k) * U k (n+cutoff k)) ≤ exp 8 / (k:ℝ)^12 := by
  let T := cutoff k
  have hk' : 0 < (k:ℝ) := by exact_mod_cast hk
  have hH := H_pos hk
  let b := fun n : ℕ ↦ (8*H k)^n / (n.factorial:ℝ)
  have hb : HasSum b (exp (8*H k)) := by simpa [b,← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (8*H k)
  have hT : (k:ℝ)^20 ≤ (4:ℝ)^T := by
    exact_mod_cast Nat.le_pow_clog (b:=4) (by decide) (k^20)
  have hcomp (n : ℕ) : (2*H k)^(n+T)*U k (n+T) ≤ ((4:ℝ)^T)⁻¹ * b (n+T) := by
    apply (mul_le_mul_of_nonneg_left (U_le k _ hk) (show 0 ≤ (2*H k)^(n+T) by positivity)).trans
    rw [← div_eq_inv_mul]
    apply (le_div_iff₀ (by positivity)).mpr
    dsimp [b]; rw [show 8*H k = (2*H k)*4 by ring, mul_pow]
    rw [mul_right_comm]; simp only [one_div,div_eq_mul_inv,← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    simp only [mul_pow,mul_one]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show (1:ℝ) ≤ 4 by norm_num) (show T ≤ n+T by omega)) (by positivity)
  have hshift := (summable_nat_add_iff T).2 hb.summable
  have htail := ((simplex_summable k hk).comp_injective (add_left_injective T)).tsum_le_tsum hcomp (hshift.mul_left _)
  rw [tsum_mul_left] at htail
  have he : (∑' n : ℕ, b (n+T)) ≤ exp (8*H k) := by
    have h := hb.summable.sum_add_tsum_nat_add T
    rw [hb.tsum_eq] at h
    have hz : 0 ≤ ∑ i ∈ range T, b i := sum_nonneg fun i _ ↦ by dsimp [b]; positivity
    linarith
  have hexp : exp (8*H k) ≤ exp 8 * (k:ℝ)^8 := by
    have h := harmonic_le_one_add_log k
    calc
      _ ≤ exp (8+8*log (k:ℝ)) := by apply exp_le_exp.mpr; unfold H; linarith
      _ = _ := by rw [exp_add,show 8*log (k:ℝ) = (8:ℕ)*log (k:ℝ) by norm_num,exp_nat_mul,exp_log hk']
  apply htail.trans
  apply (mul_le_mul_of_nonneg_left (he.trans hexp) (inv_nonneg.mpr (by positivity))).trans
  rw [← div_eq_inv_mul, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    exp 8 * (k:ℝ)^8 * (k:ℝ)^12 = exp 8 * (k:ℝ)^20 := by ring
    _ ≤ _ := by gcongr

end
end Green87Upper


namespace EFG
open Real

theorem poisson_peak_count (x : ℝ) (hx : 0 ≤ x) (n : ℕ) (hn : 0 < n) :
    sqrt (n:ℝ) * wt x n ≤ 1 := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h := Real.add_one_le_exp (x/n-1)
  have h1 : x/n ≤ exp (x/n-1) := by linarith
  have hp := pow_le_pow_left₀ (div_nonneg hx hn'.le) h1 n
  rw [div_pow, ← Real.exp_nat_mul] at hp
  have hxpow : x^n ≤ exp (x-n) * (n:ℝ)^n := by
    rw [show (n:ℝ)*(x/n-1)=x-n by field_simp] at hp
    exact (div_le_iff₀ (by positivity)).mp hp
  have hsmall : exp (-x) * x^n ≤ ((n:ℝ)/exp 1)^n := by
    refine (mul_le_mul_of_nonneg_left hxpow (exp_pos _).le).trans_eq ?_
    rw [← mul_assoc, ← exp_add, show -x+(x-(n:ℝ)) = -n by ring, div_pow, ← Real.exp_nat_mul, mul_one, exp_neg]
    ring
  have hsqrt : sqrt (n:ℝ) ≤ sqrt (2*π*n) := by
    apply Real.sqrt_le_sqrt
    nlinarith [mul_nonneg (sub_nonneg.mpr Real.pi_gt_three.le) hn'.le]
  have hf := Stirling.le_factorial_stirling n
  have hbound := (mul_le_mul hsqrt hsmall (by positivity) (by positivity)).trans hf
  unfold wt
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact (div_le_one (by positivity)).mpr (by simpa only [mul_assoc] using hbound)

theorem wt_succ_mul (x : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * wt x (n+1) = x * wt x n := by
  unfold wt
  rw [Nat.factorial_succ,pow_succ]
  push_cast
  field_simp
  <;> ring

theorem poisson_peak_rate (x : ℝ) (hx : 0 < x) (n : ℕ) :
    sqrt x * wt x n ≤ 2 := by
  have hn : 0 ≤ wt x n := by unfold wt; positivity
  have hs : 0 ≤ wt x (n+1) := by unfold wt; positivity
  have hnext := poisson_peak_count x hx.le (n+1) (by omega)
  push_cast at hnext
  have sq := Real.sq_sqrt (show 0 ≤ (n:ℝ)+1 by positivity)
  have hx' := Real.sq_sqrt hx.le
  by_cases h : x ≤ (n:ℝ)+1
  · cases n with
    | zero =>
      have h' : sqrt x ≤ 1 := by simpa using Real.sqrt_le_sqrt h
      have hw : wt x 0 ≤ 1 := by simp [wt,hx.le]
      nlinarith [mul_le_mul_of_nonneg_right h' hn]
    | succ n =>
      have hh := poisson_peak_count x hx.le (n+1) (by omega)
      have hle : sqrt x ≤ 2*sqrt ((n+1:ℕ):ℝ) := by
        have hsq := Real.sq_sqrt (show 0 ≤ ((n+1:ℕ):ℝ) by positivity)
        push_cast at h hsq ⊢
        nlinarith [Real.sqrt_nonneg x, Real.sqrt_nonneg ((n:ℝ)+1)]
      nlinarith [mul_le_mul_of_nonneg_right hle hn]
  · have hle := Real.sqrt_le_sqrt (le_of_not_ge h)
    have hmul := mul_le_mul_of_nonneg_left hnext (Real.sqrt_nonneg ((n:ℝ)+1))
    have hstep := wt_succ_mul x n
    have h' : x*wt x n ≤ sqrt x := by
      calc
        _ = ((n:ℝ)+1)*wt x (n+1) := hstep.symm
        _ ≤ sqrt ((n:ℝ)+1) := by rw [← mul_assoc, ← pow_two, sq, mul_one] at hmul; exact hmul
        _ ≤ _ := hle
    have hpos := Real.sqrt_pos.2 hx
    have hh : sqrt x * (sqrt x * wt x n) ≤ sqrt x * 1 := by
      rw [← mul_assoc, ← pow_two, hx', mul_one]; exact h'
    linarith [(mul_le_mul_iff_right₀ hpos).mp hh]
end EFG

open Finset Real
namespace EFG

noncomputable def kernelW (m q : ℕ) : ℝ :=
  if q < m then (3/4:ℝ)^(m-1-q) else (3/4:ℝ)^(q-m)

theorem kernel_sum (m : ℕ) : ∃ s : ℝ, HasSum (kernelW m) s ∧ s ≤ 8 := by
  have hg := hasSum_geometric_of_lt_one (show 0 ≤ (3/4:ℝ) by norm_num) (by norm_num)
  rw [show (1-(3/4:ℝ))⁻¹ = 4 by norm_num] at hg
  have tail : HasSum (fun n ↦ kernelW m (n+m)) 4 := by simpa [kernelW] using hg
  have hf : (∑ q ∈ range m, kernelW m q) = ∑ q ∈ range m, (3/4:ℝ)^q := by
    rw [← sum_range_reflect (fun q ↦ (3/4:ℝ)^q) m]
    apply sum_congr rfl
    intro q hq
    simp [kernelW,mem_range.mp hq]
  refine ⟨4 + ∑ q ∈ range m, kernelW m q, (hasSum_nat_add_iff m).mp tail, ?_⟩
  rw [hf]
  have h := hg.summable.sum_le_tsum (range m) (fun n _ ↦ by positivity)
  rw [hg.tsum_eq] at h
  norm_num at h
  linarith

theorem kernel_major (m q : ℕ) (t : ℝ) (h1 : 4/3 ≤ t) (h2 : t ≤ 3/2) :
    min ((2:ℝ)^q) (2^m) ≤ (2/t)^m * kernelW m q * t^q := by
  have ht : 0 < t := by linarith
  have he (a : ℕ) : (2/t)^a * t^a = (2:ℝ)^a := by rw [← mul_pow, div_mul_cancel₀ _ ht.ne']
  by_cases h : q < m
  · obtain ⟨b, hb⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt h)
    have hand : m-1-q=b := by omega
    rw [kernelW, if_pos h, hand, hb]
    refine (min_le_left _ _).trans ?_
    have hbase : 1 ≤ (2/t)*(3/4) := by field_simp; linarith
    have hp := one_le_pow₀ hbase (n:=b)
    have hge : 1 ≤ 2/t := (one_le_div ht).mpr (by linarith)
    calc
      (2:ℝ)^q = ((2/t)^q*t^q) * 1 := by simp [he]
      _ ≤ ((2/t)^q*t^q) * ((2/t)*(((2/t)*(3/4))^b)) := by
        gcongr; exact one_le_mul_of_one_le_of_one_le hge hp
      _ = _ := by rw [mul_pow,pow_add,pow_succ]; ring
  · obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt h)
    rw [kernelW,if_neg h,Nat.add_sub_cancel_left]
    refine (min_le_right _ _).trans ?_
    have hbase : 1 ≤ (3/4)*t := by linarith
    calc
      (2:ℝ)^m = ((2/t)^m*t^m) * 1 := by simp [he]
      _ ≤ ((2/t)^m*t^m) * (((3/4)*t)^b) := by gcongr; exact one_le_pow₀ hbase
      _ = _ := by rw [mul_pow,pow_add]; ring

end EFG

namespace Green87Ford
open EFG Real Finset
noncomputable section
def W (m r : ℕ) := (1+((m:ℝ)-r)^2)*kernelW m r
def G (n : ℕ) := (1+((n:ℝ)+1)^2)*(3/4:ℝ)^n
def B := 2*∑' n, G n

theorem Gsum : Summable G := by
  have h : ‖(3/4:ℝ)‖ < 1 := by norm_num
  convert (preTransparency := .instances) ((summable_pow_mul_geometric_of_norm_lt_one 2 h).add
    ((summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left 2)).add
    ((summable_geometric_of_norm_lt_one h).mul_left 2) using 1
  funext n; dsimp [G]; ring

theorem Wnonneg (m r : ℕ) : 0 ≤ W m r := by unfold W kernelW; split <;> positivity
theorem Wsum (m R : ℕ) : ∑ r ∈ range R, W m r ≤ B := by
  have ht (n : ℕ) : W m (n+m) ≤ G n := by
    simp [W,kernelW,G]; gcongr <;> nlinarith
  have hs := Summable.of_nonneg_of_le (fun n ↦ Wnonneg m (n+m)) ht Gsum
  have hrest := hs.tsum_le_tsum ht Gsum
  have hall := (summable_nat_add_iff m).1 hs
  have hf : ∑ r ∈ range m, W m r = ∑ n ∈ range m, G n := by
    rw [← sum_range_reflect (W m) m]; apply sum_congr rfl; intro n hn
    have h := mem_range.mp hn
    have h1 : m-1-n < m := by omega
    have h2 : m-1-(m-1-n)=n := by omega
    have h3 : ((m-1-n:ℕ):ℝ) = (m:ℝ)-1-n := by rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),Nat.cast_one]
    simp [W,kernelW,h1,h2,h3,G]; ring
  apply (hall.sum_le_tsum _ (fun r _ ↦ Wnonneg m r)).trans
  rw [← hall.sum_add_tsum_nat_add m,hf]
  have := Gsum.sum_le_tsum (range m) (fun r _ ↦ by unfold G; positivity)
  unfold B; linarith

def F (m r : ℕ) (x : ℝ) := (1+((m:ℝ)-r)^2)*min ((2:ℝ)^r) (2^m)*x^r/(r+1).factorial

theorem scalar (m R : ℕ) (t x : ℝ) (h1 : 4/3 ≤ t) (h2 : t ≤ 3/2) (hx : 0 < x) :
    (t*x)*sqrt (t*x) * ∑ r ∈ range R, F m r x ≤
      2*B*(2/t)^m*exp (t*x) := by
  have ht : 0 < t := by linarith
  let A := 2*(2/t)^m*exp (t*x)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  calc
    _ ≤ ∑ r ∈ range R, A * W m r := by
      rw [mul_sum]; apply sum_le_sum; intro r _
      have h := kernel_major m r t h1 h2
      have hp := poisson_peak_rate (t*x) (by positivity) (r+1)
      have he : exp (t*x)*exp (-(t*x)) = 1 := by rw [←exp_add]; simp
      calc
        _ ≤ (t*x)*sqrt (t*x)*((1+((m:ℝ)-r)^2)*((2/t)^m*kernelW m r*t^r)*x^r/(r+1).factorial) := by
          unfold F; gcongr
        _ = ((2/t)^m*W m r*exp (t*x))*(sqrt (t*x)*wt (t*x) (r+1)) := by
          unfold W wt; rw [pow_succ,mul_pow]; linear_combination -( (2/t)^m*(1+((m:ℝ)-r)^2)*kernelW m r*sqrt (t*x)*t^r*x^r*(t*x)/(r+1).factorial )*he
        _ ≤ A * W m r := by
          apply (mul_le_mul_of_nonneg_left hp (mul_nonneg (mul_nonneg (by positivity) (Wnonneg _ _)) (exp_pos _).le)).trans_eq
          unfold A; ring
    _ ≤ A * B := by rw [← mul_sum]; gcongr; exact Wsum m R
    _ = _ := by dsimp [A]; ring
end
end Green87Ford

namespace Green87Ford
open Real Finset EFG Green87Upper
noncomputable section
/-- Dyadic specialization of Ford's simplex estimate, with a two-piece denominator. -/
def Ford (D : ℝ) : Prop := ∀ m r : ℕ, r < cutoff (2^m) →
  U (2^m) r ≤ D*(1+((m:ℝ)-r)^2)/(r+1).factorial * min 1 ((2:ℝ)^m/2^r)

theorem ford_finite {D : ℝ} (hf : Ford D) (m : ℕ) :
    ∑ r ∈ range (cutoff (2^m)), (2*H (2^m))^r * U (2^m) r ≤
      D * ∑ r ∈ range (cutoff (2^m)), F m r (H (2^m)) := by
  rw [mul_sum]; apply sum_le_sum; intro r hr
  have hH := H_pos (show 0<2^m by positivity)
  have he : (2:ℝ)^r * min 1 (2^m/2^r) = min (2^r) (2^m) := by
    rw [mul_min_of_nonneg _ _ (by positivity),mul_one,mul_div_cancel₀ _ (by positivity)]
  apply (mul_le_mul_of_nonneg_left (hf _ _ (mem_range.mp hr)) (show 0 ≤ (2*H (2^m))^r by positivity)).trans_eq
  unfold F; rw [mul_pow,← he]; ring

theorem dyadic {D : ℝ} (hd : 0 ≤ D) (hf : Ford D) (m : ℕ) :
  let k := 2^m
  let t := 1/log 2
  let x := H k
  (t*x)*sqrt (t*x)*E k ≤ exp 1*(2*D*B+4*exp 8)*((2/t)^m*exp ((t-1)*x)) := by
  intro k t x
  have hk : 0<k := by dsimp [k]; positivity
  have hx : 0<x := H_pos hk
  have hl : 0 < log 2 := log_pos (by norm_num)
  have h1 : 4/3 ≤ t := by dsimp [t]; apply (le_div_iff₀ hl).mpr; linarith [Real.log_two_lt_d9]
  have h2 : t ≤ 3/2 := by dsimp [t]; apply (div_le_iff₀ hl).mpr; linarith [Real.log_two_gt_d9]
  have ht : 0<t := by linarith
  let y := t*x
  have hy : 0 ≤ y := mul_nonneg ht.le hx.le
  let Z := (2/t)^m*exp y
  have hZ : exp y ≤ Z := le_mul_of_one_le_left (exp_pos _).le (one_le_pow₀ ((one_le_div ht).2 (by linarith)))
  have htail : y*sqrt y * (exp 8 / (k:ℝ)^12) ≤ 4*exp 8*Z := by
    have hhalf := add_one_le_exp (y/2)
    have he : exp (y/2)*exp (y/2) = exp y := by rw [←exp_add]; congr 1; ring
    have hy1 : y ≤ 2*exp (y/2) := by linarith
    have hy2 : sqrt y ≤ 2*exp (y/2) := by nlinarith [sq_sqrt hy,sq_nonneg (sqrt y-1)]
    have h3 := mul_le_mul hy1 hy2 (sqrt_nonneg _) (by positivity)
    have h4 : y*sqrt y ≤ 4*Z := by nlinarith [hZ,he,h3]
    have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
    have h5 := div_le_self (exp_pos 8).le (one_le_pow₀ hk1 (n:=12))
    nlinarith [mul_le_mul h4 h5 (by positivity) (by dsimp [Z]; positivity)]
  have hmain : y*sqrt y*(∑ r ∈ range (cutoff k), (2*x)^r*U k r) ≤ 2*D*B*Z := by
    calc
      _ ≤ y*sqrt y*(D*∑ r ∈ range (cutoff k), F m r x) := mul_le_mul_of_nonneg_left (ford_finite hf m) (by positivity)
      _ = D*(y*sqrt y*∑ r ∈ range (cutoff k), F m r x) := by ring
      _ ≤ _ := by convert (preTransparency := .instances) mul_le_mul_of_nonneg_left (scalar m (cutoff k) t x h1 h2 hx) hd using 1; dsimp [Z,y]; ring
  have hbig : y*sqrt y*E k ≤ exp 1 * exp (-x) * ((2*D*B+4*exp 8)*Z) := by
    apply (mul_le_mul_of_nonneg_left (eq54 k hk) (show 0 ≤ y*sqrt y by positivity)).trans
    rw [← (simplex_summable k hk).sum_add_tsum_nat_add (cutoff k)]
    change y*sqrt y*(exp 1*exp (-x)*(_+_)) ≤ _
    rw [←mul_assoc, mul_comm (y*sqrt y),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [mul_add,add_mul]
    exact add_le_add hmain ((mul_le_mul_of_nonneg_left (large_tail k hk) (by positivity)).trans htail)
  apply hbig.trans_eq
  have he : exp (-x)*exp y = exp ((t-1)*x) := by rw [←exp_add]; congr 1; dsimp [y]; ring
  dsimp [Z]; rw [←he]; ring
end
end Green87Ford

namespace Green87Ford
open Real EFG Green87Upper
end Green87Ford

namespace Green87Ford
open Real EFG Asymptotics Filter
end Green87Ford

namespace Green87Ford
open Asymptotics Real Finset EFG Green87Upper MeasureTheory
noncomputable section
def M (m r : ℕ) := (1+((m:ℝ)-r)^2)/(r+1).factorial * min 1 ((2:ℝ)^m/2^r)
end
end Green87Ford

namespace Green87Level
open Green87Upper Green87Ford Finset MeasureTheory Real
noncomputable section
def prefixMass (m : ℕ) {r : ℕ} (j : Fin (r+1)) (x : Fin r → ℝ) :=
  ∑ i ∈ pre j, ((2^m:ℕ):ℝ)^(x i)
def T (r m g : ℕ) := simplex r ∩ {x | ∀ j : Fin (r+1), 0 < j.val →
  (2:ℝ)^j.val ≤ (2:ℝ)^g * prefixMass m j x}
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
def p (j : ℕ) := ((j:ℝ)+6)^3
def w (j : ℕ) := p j / (2:ℝ)^j
def K := 2 * ∑' j, w j
end
end Green87Level

namespace Green87Level
open Real Finset
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Level
open Real Finset EFG Green87Upper Green87Ford
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Real Finset
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford Finset Real MeasureTheory
noncomputable section
/-- Ford 4.4 at gamma=n+1, dropping the denominator (at least one) in its polynomial regime. -/
def Y (m r n : ℕ) : ℝ := if m+n+6 ≤ r then
    ((r:ℝ)-m)/(2:ℝ)^(2^(r-m-n-1):ℕ)
  else (((n:ℝ)+6+m-r)^2)*((n:ℝ)+2)
end
end Green87Level

namespace Green87Level
open Green87Upper Real Finset
noncomputable section
end
end Green87Level

namespace Green87Level
open Green87Upper Green87Ford MeasureTheory
noncomputable section
end
end Green87Level

namespace Green87Measure
open Finset MeasureTheory Real Green87Upper Green87Level
noncomputable section
def S (r m u : ℕ) := simplex r ∩ {x | ∀ i : Fin r, (i.val:ℝ)+1 ≤ u+m*x i}
def R (r m u b t : ℕ) := S r m u ∩ {x | ∃ i : Fin r, ∃ hb : b ≤ i.val,
  u+m*x i ≤ (i.val:ℝ)+2 ∧
  (i.val:ℝ)+1 ≤ u+t+m*x ⟨i.val-b,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩}
end
end Green87Measure
namespace Green87Measure
open Finset Real
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Level Finset Real
noncomputable section
def poly (r m u : ℕ) := ((u:ℝ)+1)*((u:ℝ)+1+m-r)^2
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section
def Z (s : ℕ) := ((s:ℝ)+8)^3/(2:ℝ)^s
theorem rate (d n s : ℕ) (h : d-n ≤ s+4) :
    (1:ℝ)/8^s ≤ 256/(4:ℝ)^(d-n) /2^s := by
  apply (div_le_iff₀ (by positivity)).2
  rw [div_div,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  have hh := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤4) h
  rw [pow_add] at hh
  calc
    _ ≤ ((4:ℝ)^s*4^4)*2^s := by simpa using mul_le_mul_of_nonneg_right hh (by positivity : (0:ℝ) ≤ 2^s)
    _ = _ := by rw [show (8:ℝ)=4*2 by norm_num,mul_pow]; ring
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Finset Real MeasureTheory
noncomputable section
end
end Green87Measure
namespace Green87Measure
open Green87Upper Green87Level Green87Ford Real
end Green87Measure
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
def region (r : ℕ) (a u t : ℝ) : Set (Fin r → ℝ) :=
  {x | Monotone x ∧ ∀ i, x i ∈ Icc (max 0 (((i.val:ℝ)+1)*a-u)) t}
theorem closed_region (r : ℕ) (a u t : ℝ) : IsClosed (region r a u t) := by
  unfold region
  rw [setOf_and]
  apply IsClosed.inter
  · change IsClosed {x : Fin r → ℝ | ∀ i j, i ≤ j → x i ≤ x j}
    simp only [setOf_forall]; exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_iInter fun _ ↦ isClosed_le (continuous_apply _) (continuous_apply _)
  · simp only [setOf_forall]; exact isClosed_iInter fun i ↦ isClosed_Icc.preimage (continuous_apply i)
theorem finite_region (r : ℕ) (a u t : ℝ) : volume (region r a u t) ≠ ⊤ := by
  apply ne_of_lt
  apply lt_of_le_of_lt (measure_mono (t := Icc (0:Fin r → ℝ) (fun _ ↦ t)) _) isCompact_Icc.measure_lt_top
  intro x hx; exact ⟨fun i ↦ (le_max_left ..).trans (hx.2 i).1,fun i ↦ (hx.2 i).2⟩
def split (r : ℕ) := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r+1) ↦ ℝ) (Fin.last r)
theorem parts (r : ℕ) (a u t : ℝ) (x : Fin (r+1) → ℝ) :
    x ∈ region (r+1) a u t ↔ (split r x).1 ∈ Icc (max 0 (((r:ℝ)+1)*a-u)) t ∧
    (split r x).2 ∈ region r a u (split r x).1 := by
  change _ ↔ x (Fin.last r) ∈ _ ∧ (fun j ↦ x ((Fin.last r).succAbove j)) ∈ _
  simp only [Fin.succAbove_last]
  unfold region
  simp only [mem_setOf_eq, Set.mem_Icc]
  constructor
  · intro h
    exact ⟨h.2 (Fin.last r),fun i j ij ↦ (show Monotone x from h.1) (a:=i.castSucc) (b:=j.castSucc) (Fin.castSucc_le_castSucc_iff.mpr ij),fun i ↦ ⟨(h.2 i.castSucc).1,h.1 (Fin.le_last i.castSucc)⟩⟩
  · rintro ⟨hl,hm,hb⟩
    constructor
    · intro i j hij
      induction j using Fin.lastCases with
      | last => exact Fin.lastCases le_rfl (fun k ↦ (hb k).2) i
      | cast j =>
        revert hij
        exact Fin.lastCases (by simp [Fin.not_le.mpr (Fin.castSucc_lt_last j)]) (fun k hk ↦ hm (Fin.castSucc_le_castSucc_iff.mp hk)) i
    · exact Fin.lastCases hl (fun k ↦ ⟨(hb k).1,(hb k).2.trans hl.2⟩)
theorem recurse (r : ℕ) (a u t : ℝ) :
    volume.real (region (r+1) a u t) =
      ∫ y in Icc (max 0 (((r:ℝ)+1)*a-u)) t, volume.real (region r a u y) := by
  classical
  let e := split r
  let f := (region (r+1) a u t).indicator (1 : (Fin (r+1) → ℝ) → ℝ)
  have hp : MeasurePreserving e := volume_preserving_piFinSuccAbove _ _
  have hf : Integrable f := (integrable_indicator_iff (closed_region ..).measurableSet).2
    (integrableOn_const (finite_region (r+1) a u t))
  have he := hp.symm e
  rw [← integral_indicator_one (closed_region ..).measurableSet]
  change (∫ x, f x) = _
  rw [← he.integral_comp']
  change (∫ z, (f ∘ e.symm) z ∂volume.prod volume) = _
  rw [integral_prod _ (he.integrable_comp_emb e.symm.measurableEmbedding |>.2 hf),
      ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ Icc (max 0 (((r:ℝ)+1)*a-u)) t
  · rw [indicator_of_mem h, ← integral_indicator_one (closed_region ..).measurableSet]
    apply integral_congr_ae
    filter_upwards with z
    have hh := parts r a u t (e.symm (y,z))
    change _ ↔ (e (e.symm (y,z))).1 ∈ _ ∧ (e (e.symm (y,z))).2 ∈ region r a u (e (e.symm (y,z))).1 at hh
    simp only [MeasurableEquiv.apply_symm_apply,h,true_and] at hh
    simp [f,Set.indicator,hh]
  · rw [indicator_of_notMem h]
    apply integral_eq_zero_of_ae
    filter_upwards with z
    have hh := parts r a u t (e.symm (y,z))
    change _ ↔ (e (e.symm (y,z))).1 ∈ _ ∧ (e (e.symm (y,z))).2 ∈ region r a u (e (e.symm (y,z))).1 at hh
    simp only [MeasurableEquiv.apply_symm_apply,h,false_and] at hh
    simp [f,Set.indicator,hh]
end
end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
theorem one_volume {a u t : ℝ} (hu : u ≤ a) (ht : a-u ≤ t) :
  volume.real (region 1 a u t) = t+u-a := by
  have hem (y : ℝ) : region 0 a u y = univ := by
    ext x; simp [region,Monotone,Fin.forall_fin_zero]
  rw [recurse]; simp only [Nat.cast_zero,zero_add,one_mul,max_eq_right (sub_nonneg.mpr hu),hem]
  have hv : volume (univ : Set (Fin 0 → ℝ)) = 1 := by change Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1; simp [Measure.pi_univ]
  simp [Measure.real,hv,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr ht)]
  <;> ring
end
end Green87Ball
open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section
theorem eq_region {r m u : ℕ} (hm : 0 < m) : S r m u = region r (1/m) (u/m) 1 := by
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  ext x
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,hmo⟩,hh⟩
    refine ⟨hmo,fun i ↦ ⟨max_le (h0 i) ?_,h1 i⟩⟩
    have := hh i; field_simp; nlinarith
  · rintro ⟨hmo,h⟩
    refine ⟨⟨⟨fun i ↦ (le_max_left ..).trans (h i).1,fun i ↦ (h i).2⟩,hmo⟩,fun i ↦ ?_⟩
    have hi := (le_max_right ..).trans (h i).1
    field_simp at hi; nlinarith
end
end Green87Ball

open MeasureTheory Set Real Green87Measure
namespace Green87Ball
noncomputable section
def term (d : ℕ) (t : ℝ) := t^d/(d.factorial:ℝ)
def evalP (a u : ℝ) : ℕ → ℕ → ℝ → ℝ
  | 0,d,t => term d t
  | r+1,d,t => evalP a u r (d+1) t -
      evalP a u r 1 (max 0 (((r:ℝ)+1)*a-u)) * term d t
theorem deriv_term (d : ℕ) (t : ℝ) : HasDerivAt (term (d+1)) (term d t) t := by
  unfold term
  convert (preTransparency := .instances) ((hasDerivAt_pow (d+1) t).div_const ((d+1).factorial:ℝ)) using 1
  rw [Nat.factorial_succ]; push_cast; field_simp
theorem deriv_P (a u : ℝ) (r d : ℕ) (t : ℝ) :
    HasDerivAt (evalP a u r (d+1)) (evalP a u r d t) t := by
  induction r generalizing d with
  | zero => exact deriv_term d t
  | succ r ih =>
    exact (ih (d+1)).sub ((deriv_term d t).const_mul _)
theorem cont_P (a u : ℝ) (r d : ℕ) : Continuous (evalP a u r d) := by
  induction r generalizing d with
  | zero => change Continuous (fun t : ℝ ↦ t^d/(d.factorial:ℝ)); fun_prop
  | succ r ih =>
    exact (ih (d+1)).sub (continuous_const.mul (show Continuous (term d) by unfold term; fun_prop))
theorem volume_P (r : ℕ) (a u t : ℝ) (ha : 0≤a)
    (ht : max 0 ((r:ℝ)*a-u) ≤ t) :
    volume.real (region r a u t) = evalP a u r 0 t := by
  induction r generalizing t with
  | zero =>
    have he : region 0 a u t = Set.univ := by ext; simp [region,Monotone]
    rw [he]; change (Measure.pi (fun _ : Fin 0 ↦ (volume : Measure ℝ)) Set.univ).toReal = _
    simp [evalP,term]
  | succ r ih =>
    let b := max 0 (((r:ℝ)+1)*a-u)
    have hb : b ≤ t := by simpa [b] using ht
    rw [recurse]
    calc
      _ = ∫ y in Icc b t, evalP a u r 0 y := by
        apply setIntegral_congr_fun measurableSet_Icc
        intro y hy; apply ih; exact (max_le_max_left 0 (by change (r:ℝ)*a-u ≤ ((r:ℝ)+1)*a-u; nlinarith)).trans hy.1
      _ = evalP a u r 1 t - evalP a u r 1 b := by
        rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hb]
        exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ deriv_P a u r 0 y) ((cont_P ..).intervalIntegrable ..)
      _ = _ := by simp [evalP,term,b]
end
end Green87Ball

open MeasureTheory Real Set
namespace Green87Ball
noncomputable section
def knot (a u : ℝ) (i : ℕ) := max 0 ((i:ℝ)*a-u)
def P (a u : ℝ) (i : ℕ) := evalP a u i 0
def truncP (a u : ℝ) (i : ℕ) (t : ℝ) := if knot a u i ≤ t then P a u i t else 0
def tailM (a u : ℝ) (i d : ℕ) (t : ℝ) :=
  ∫ x in min t (knot a u i)..t, P a u i x * term d (t-x)
def crossM (a u : ℝ) (i d : ℕ) (t : ℝ) :=
  ∫ x in min t (knot a u i)..min t (knot a u (i+1)), P a u i x * term d (t-x)
theorem Pder (a u : ℝ) (i : ℕ) (x : ℝ) :
    HasDerivAt (P a u (i+1)) (P a u i x) x := by
  simpa [P,evalP,term] using (deriv_P a u i 0 x).sub_const (evalP a u i 1 (knot a u (i+1)))
theorem Pknot (a u : ℝ) (i : ℕ) : P a u (i+1) (knot a u (i+1)) = 0 := by simp [P,knot,evalP,term]
theorem cont_term13 (d : ℕ) : Continuous (term d) := by unfold term; fun_prop
theorem ct (a u : ℝ) (i d : ℕ) (t : ℝ) : Continuous (fun x ↦ P a u i x * term d (t-x)) :=
  (cont_P ..).mul ((cont_term13 d).comp (continuous_const.sub continuous_id))
theorem tail_step (a u : ℝ) (i d : ℕ) (t : ℝ) :
    tailM a u i (d+1) t = crossM a u i (d+1) t + tailM a u (i+1) d t := by
  let b := min t (knot a u (i+1))
  have hder (x : ℝ) : HasDerivAt (fun y ↦ P a u (i+1) y * term (d+1) (t-y))
      (P a u i x * term (d+1) (t-x) - P a u (i+1) x * term d (t-x)) x := by
    convert (preTransparency := .instances) (Pder a u i x).mul ((deriv_term d (t-x)).comp x ((hasDerivAt_id x).const_sub t)) using 1 <;> try rfl
    simp only [Function.comp_apply,id_eq]; ring
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=b) (b:=t) (fun x _ ↦ hder x)
    (((ct a u i (d+1) t).sub (ct a u (i+1) d t)).intervalIntegrable ..)
  rw [intervalIntegral.integral_sub ((ct ..).intervalIntegrable ..) ((ct ..).intervalIntegrable ..)] at he
  have hb : P a u (i+1) b * term (d+1) (t-b) = 0 := by
    by_cases h : t ≤ knot a u (i+1)
    · simp [b,min_eq_left h,term]
    · simp [b,min_eq_right (le_of_not_ge h),Pknot]
  rw [hb,sub_zero] at he
  have ht : term (d+1) (t-t) = 0 := by simp [term]
  rw [ht,mul_zero,sub_eq_zero] at he
  unfold tailM crossM
  rw [←he,intervalIntegral.integral_add_adjacent_intervals ((ct ..).intervalIntegrable ..) ((ct ..).intervalIntegrable ..)]
theorem tail_end (a u : ℝ) (i : ℕ) (t : ℝ) :
    tailM a u i 0 t = crossM a u i 0 t + truncP a u (i+1) t := by
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:= min t (knot a u (i+1))) (b:=t)
    (fun x _ ↦ Pder a u i x) ((cont_P ..).intervalIntegrable ..)
  unfold tailM crossM truncP
  simp only [term,pow_zero,Nat.factorial_zero,Nat.cast_one,div_one,mul_one]
  split_ifs with h
  · rw [min_eq_right h,Pknot,sub_zero] at he
    rw [min_eq_right h,←he,intervalIntegral.integral_add_adjacent_intervals ((show Continuous (P a u i) from cont_P ..).intervalIntegrable ..) ((show Continuous (P a u i) from cont_P ..).intervalIntegrable ..)]
  · simp [min_eq_left (le_of_not_ge h)]
def crossings (a u : ℝ) (i d : ℕ) (t : ℝ) : ℝ := ∑ j ∈ Finset.range i, crossM a u j (i-1-j+d) t
end
end Green87Ball
open Real Set MeasureTheory
namespace Green87Ball
theorem log_mid {z : ℝ} (hz : 1 ≤ z) : 2*(z-1)/(z+1) ≤ log z := by
  let f := fun x : ℝ ↦ log x - 2*(x-1)/(x+1)
  have hd (x : ℝ) (hx : 0<x) : HasDerivAt f ((x-1)^2/(x*(x+1)^2)) x := by
    have hh := (hasDerivAt_log hx.ne').sub (((((hasDerivAt_id x).sub_const 1).const_mul 2).div ((hasDerivAt_id x).add_const 1) (by dsimp; linarith)))
    convert (preTransparency := .instances) hh using 1
    · rfl
    · simp only [id_eq]; field_simp; ring
  have h : MonotoneOn f (Ici 1) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f':=fun x ↦ (x-1)^2/(x*(x+1)^2)) (convex_Ici _)
    · intro x hx; exact (hd x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt
    · intro x hx; exact (hd x (lt_of_lt_of_le zero_lt_one (interior_subset hx))).hasDerivWithinAt
    · intro x hx; have : 0<x := lt_of_lt_of_le zero_lt_one (interior_subset hx); positivity
  have he := h (by simp : (1:ℝ) ∈ Set.Ici 1) hz hz
  dsimp [f] at he; simp at he; linarith

end Green87Ball
open MeasureTheory Set Real
namespace Green87Ball
noncomputable section
end
end Green87Ball
open Green87Measure Green87Ball MeasureTheory Real Set
namespace Green87Ball
noncomputable section
end
end Green87Ball
open MeasureTheory Real Set Green87Measure
namespace Green87Ball
noncomputable section
end
end Green87Ball

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
def weight (p : ℕ) := 1/(((p:ℝ)+1)*sqrt ((p:ℝ)+1))
theorem weight_sum : Summable weight := by
  have h := (Real.summable_one_div_nat_rpow.mpr (by norm_num : 1<(3/2:ℝ)))
  apply (summable_nat_add_iff 1).2 h |>.congr
  intro n; unfold weight; push_cast
  rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by positivity),Real.rpow_one,←Real.sqrt_eq_rpow]
theorem peak (n : ℕ) {x : ℝ} (hx : 0≤x) :
    sqrt ((n:ℝ)+1)*x^n/(n.factorial:ℝ) ≤ 2*exp x := by
  cases n with
  | zero => simp; linarith [Real.add_one_le_exp x]
  | succ k =>
    let n := k+1
    have hn : (0:ℝ)<n := by dsimp [n]; positivity
    have he : x ≤ ((n:ℝ)/exp 1)*exp (x/n) := by
      have h := add_one_le_exp (x/n-1)
      rw [exp_sub] at h
      calc
        x = (x/n)*n := by field_simp
        _ ≤ (exp (x/n)/exp 1)*n := mul_le_mul_of_nonneg_right (by linarith) hn.le
        _ = _ := by ring
    have hpow := pow_le_pow_left₀ hx he n
    rw [mul_pow,←exp_nat_mul,show (n:ℝ)*(x/n)=x by field_simp] at hpow
    have hs : sqrt ((n:ℝ)+1) ≤ 2*sqrt n := by
      have hh : 1≤(n:ℝ) := by dsimp [n]; exact_mod_cast (show 1≤k+1 by omega)
      nlinarith [sq_sqrt hn.le,sq_sqrt (by positivity : 0≤(n:ℝ)+1),sqrt_nonneg (n:ℝ),sqrt_nonneg ((n:ℝ)+1)]
    change sqrt ((n:ℝ)+1)*x^n/(n.factorial:ℝ) ≤ _
    rw [div_le_iff₀ (by positivity)]
    have h1 := mul_le_mul hs hpow (pow_nonneg hx _) (by positivity)
    have h2 := mul_le_mul_of_nonneg_right (factorial_lower n) (exp_pos x).le
    nlinarith only [h1,h2]
theorem term_bound (p : ℕ) {x : ℝ} (hx : 0≤x) :
    x^p / ((p+1).factorial:ℝ) ≤ 2*exp x*weight p := by
  have h := peak p hx
  rw [div_le_iff₀ (by positivity)] at h
  unfold weight; rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp; nlinarith [mul_le_mul_of_nonneg_left h (by positivity : (0:ℝ)≤p+1)]
theorem weights (p q : ℕ) : ((p+q:ℝ)+1)*sqrt ((p+q:ℝ)+1)*weight p*weight q ≤
    4*(weight p+weight q) := by
  have aux (i j : ℕ) (hij : i≤j) :
      ((i+j:ℝ)+1)*sqrt ((i+j:ℝ)+1)*weight i*weight j ≤ 4*weight i := by
    have hnat : (i:ℝ)≤j := by exact_mod_cast hij
    have h1 : (i+j:ℝ)+1 ≤ 2*((j:ℝ)+1) := by linarith
    have h2 : sqrt ((i+j:ℝ)+1) ≤ 2*sqrt ((j:ℝ)+1) := by
      nlinarith [sq_sqrt (by positivity : 0≤(i+j:ℝ)+1),sq_sqrt (by positivity : 0≤(j:ℝ)+1),sqrt_nonneg ((j:ℝ)+1),sqrt_nonneg ((i+j:ℝ)+1)]
    have hh := mul_le_mul h1 h2 (sqrt_nonneg _) (by positivity)
    unfold weight; field_simp; nlinarith only [hh]
  have hp : 0≤weight p := by unfold weight; positivity
  have hq : 0≤weight q := by unfold weight; positivity
  rcases le_total p q with h|h
  · linarith [aux p q h]
  · have hh := aux q p h; rw [add_comm (q:ℝ) p] at hh; linarith [show ((p+q:ℝ)+1)*sqrt ((p+q:ℝ)+1)*weight p*weight q = ((p+q:ℝ)+1)*sqrt ((p+q:ℝ)+1)*weight q*weight p by ring]
end
end Green87Cluster
end

section
open Real Finset Green87Blocks
namespace Green87Cluster
noncomputable section
def pair (p q : ℕ) (X Y : ℝ) := X^p / ((p+1).factorial:ℝ) * (Y^q / ((q+1).factorial:ℝ))
theorem pair_le {p q : ℕ} {X Y M : ℝ} (hX : 0≤X) (hY : 0≤Y) (hM : 0<M) (hs : X+Y≤M) :
    pair p q X Y ≤ 16*exp 1*(weight p+weight q)*M^(p+q)/((p+q+1).factorial:ℝ) := by
  let N := p+q
  by_cases hn : N=0
  · have hp : p=0 := by dsimp [N] at hn; omega
    have hq : q=0 := by dsimp [N] at hn; omega
    subst p; subst q; simp [pair,weight]; linarith [add_one_le_exp 1]
  have hN : (0:ℝ)<N := by exact_mod_cast Nat.pos_of_ne_zero hn
  let L : ℝ := M/N
  have hL : 0<L := div_pos hM hN
  have hxy : X/L+Y/L ≤ N := by rw [←add_div,div_le_iff₀ hL]; dsimp [L]; field_simp; nlinarith [mul_le_mul_of_nonneg_right hs hN.le]
  have hb := mul_le_mul (term_bound p (div_nonneg hX hL.le)) (term_bound q (div_nonneg hY hL.le))
    (by positivity) (show 0≤2*exp (X/L)*weight p by unfold weight; positivity)
  have hpq : pair p q X Y ≤ (4*exp (N:ℝ)*weight p*weight q)*L^N := by
    calc
      _ = ( (X/L)^p / ((p+1).factorial:ℝ) * ((Y/L)^q / ((q+1).factorial:ℝ))) * L^N := by
        unfold pair N; simp only [div_pow,pow_add]; field_simp [hL.ne']
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply hb.trans
        have he := mul_le_mul_of_nonneg_right (exp_le_exp.mpr hxy)
            (show 0≤4*weight p*weight q by unfold weight; positivity)
        rw [exp_add] at he; linarith only [show 2*exp (X/L)*weight p*(2*exp (Y/L)*weight q) = (exp (X/L)*exp (Y/L))*(4*weight p*weight q) by ring,he,show 4*exp (N:ℝ)*weight p*weight q = exp (N:ℝ)*(4*weight p*weight q) by ring]
  have hfac := factorial_upper N (Nat.pos_of_ne_zero hn)
  have hl : L^N * ((N:ℝ)/exp 1)^N * exp (N:ℝ) = M^N := by
    rw [←mul_pow,show exp (N:ℝ) = (exp 1)^N by simpa using exp_nat_mul 1 N,←mul_pow]
    congr 1; dsimp [L]; field_simp
  change _ ≤ _ / ((N+1).factorial:ℝ)
  rw [le_div_iff₀ (by positivity),Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hpp := mul_le_mul hpq (mul_le_mul_of_nonneg_left hfac (by positivity : 0≤(N:ℝ)+1))
    (by positivity) (by unfold weight; positivity)
  apply hpp.trans
  have hw := weights p q
  have hw' : ((N:ℝ)+1)*sqrt N*weight p*weight q ≤ 4*(weight p+weight q) := by
    have hs' : sqrt (N:ℝ) ≤ sqrt ((N:ℝ)+1) := sqrt_le_sqrt (by linarith)
    have hprod := mul_le_mul_of_nonneg_right hs' (show 0≤((N:ℝ)+1)*weight p*weight q by unfold weight; positivity)
    dsimp [N] at *; push_cast at *; nlinarith only [hw,hprod]
  have hmain := mul_le_mul_of_nonneg_right hw' (show 0≤4*exp 1*M^N by positivity)
  calc
    _ = (((N:ℝ)+1)*sqrt N*weight p*weight q)*(4*exp 1*(L^N*((N:ℝ)/exp 1)^N*exp (N:ℝ))) := by ring
    _ = _ := by rw [hl]
    _ ≤ _ := hmain.trans_eq (by ring)
def K := 32*exp 1*∑' t, weight t
theorem kernel_sum (N : ℕ) (X Y : ℕ → ℝ) {M : ℝ} (hM : 0<M)
    (hx : ∀ i≤N, 0≤X i) (hy : ∀ i≤N, 0≤Y i) (hs : ∀ i≤N, X i + Y i ≤ M) :
    ∑ i ∈ range (N+1), pair i (N-i) (X i) (Y i) ≤ K*M^N/(N+1).factorial := by
  let V := 16*exp 1*M^N/((N+1).factorial:ℝ)
  have hV : 0≤V := by dsimp [V]; positivity
  have he : ∑ i ∈ range (N+1), weight (N-i) = ∑ i ∈ range (N+1), weight i := by
    simpa using sum_range_reflect weight (N+1)
  have hh := weight_sum.sum_le_tsum (range (N+1)) fun i _ ↦ by unfold weight; positivity
  calc
    _ ≤ ∑ i ∈ range (N+1), (weight i+weight (N-i))*V := by
      apply sum_le_sum; intro i hi
      have hi' : i≤N := by have := mem_range.mp hi;omega
      have h := pair_le (p:=i) (q:=N-i) (hx i hi') (hy i hi') hM (hs i hi')
      rw [Nat.add_sub_of_le hi'] at h
      exact h.trans_eq (by dsimp [V];ring)
    _ = ((∑ i ∈ range (N+1), weight i) + ∑ i ∈ range (N+1), weight i)*V := by rw [←sum_mul,sum_add_distrib,he]
    _ ≤ _ := (mul_le_mul_of_nonneg_right (add_le_add hh hh) hV).trans_eq (by dsimp [V,K];ring)
end
end Green87Cluster
end

section
open MeasureTheory Set Green87Ball Real
namespace Green87Cluster
noncomputable section
abbrev Cell (r : ℕ) := Set (Fin r → ℝ)
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section
def atom (r m u b t p : ℕ) : Cell r :=
  S r m u ∩ {x | ∃ i : Fin r, i.val=p+b ∧ ∃ hb : b≤ i.val,
      u≤ i.val+1 ∧ u+m*x i ≤ (i.val:ℝ)+2 ∧
      (i.val:ℝ)+1 ≤ u+t+m*x ⟨i.val-b,lt_of_le_of_lt (Nat.sub_le ..) i.isLt⟩}
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set
namespace Green87Cluster
noncomputable section
def factor (r m u b t : ℕ) := 65536*(b:ℝ)^2*poly r m u*((t:ℝ)+1)^b/b.factorial/(m:ℝ)^r
end
end Green87Cluster
end

section
open Green87Measure Green87Ball Green87Upper MeasureTheory Real Set Finset
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

section
open MeasureTheory Real Finset Green87Measure
namespace Green87Cluster
noncomputable section
end
end Green87Cluster
end

theorem OMA.solution : OMA.R_Green87_green_87_variants_order_R2_H2_R1.H1 := by
  have e : EFG.delta = Green87.δ := rfl
  have h := Green87Blocks.h2_lower
  rw [e] at h
  exact h
