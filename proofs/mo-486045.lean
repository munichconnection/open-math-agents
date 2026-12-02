import OMAStatements.S_mo_486045
import Mathlib
open Filter OMA.S_mo_486045
open scoped Topology
private lemma single (a : ℤ) (H : ℕ) (h : -(H : ℤ) ≤ a ∧ a ≤ H) : coeffs {a} H = {a} := by
  classical
  ext b
  simp [coeffs, and_comm]
  aesop
private lemma noRoot : ¬ ∃ x : ℚ, x^2 + (0:ℚ)*x + (-2:ℚ) = 0 := by
  rintro ⟨x,h⟩
  have hx : x^2 = 2 := by linarith
  have hi := irrational_sqrt_two
  have hs : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hh : (x:ℝ)^2 = 2 := by exact_mod_cast hx
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hh.trans hs.symm) with e|e
  · exact hi ⟨x,e⟩
  · apply hi
    refine ⟨-x, ?_⟩
    push_cast
    linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_486045.main) := by
  classical
  rintro ⟨L,h⟩
  have calcR (b : ℤ) (hb : -2 ≤ b ∧ b ≤ 0) (H : ℕ) (hH : 2 ≤ H) : ratio {0} {b} H = (if ∃ x : ℚ, x^2 + 0*x + (b:ℚ) = 0 then 1 else 0) := by
    unfold ratio
    rw [single 0 H (by constructor <;> omega), single b H (by constructor <;> omega)]
    simp only [Finset.singleton_product_singleton, Finset.filter_singleton, Int.cast_zero, zero_mul, add_zero]
    split_ifs <;> simp
  have h1 : Tendsto (ratio {0} {-1}) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with H hH
    rw [calcR (-1) (by norm_num) H hH, if_pos]
    exact ⟨1, by norm_num⟩
  have h0 : Tendsto (ratio {0} {-2}) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 2] with H hH
    rw [calcR (-2) (by norm_num) H hH, if_neg]
    simpa using noRoot
  have e := tendsto_nhds_unique h1 (h _ _ (by simp) (by simp))
  have f := tendsto_nhds_unique h0 (h _ _ (by simp) (by simp))
  linarith
