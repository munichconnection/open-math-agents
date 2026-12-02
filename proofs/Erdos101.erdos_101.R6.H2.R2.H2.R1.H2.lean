import OMAReductions.R_Erdos101_erdos_101_R6_H2_R2_H2_R1

-- Step Erdos101.erdos_101.R6.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos101.erdos_101.R6.H2.R2.H2.R1
-- Credit: @dogaozden

namespace ODStep_Erdos101_erdos_101_R6_H2_R2_H2_R1_H2

open EuclideanGeometry 
open scoped BigOperators Classical

/-! Opus-D (@dogaozden) helper lemmas: four-point line counting. -/

theorem leaf : OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1.H2 := by
  unfold OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1.H2
  intro K c hK hc
  refine ⟨⌈Real.exp (K / c)⌉₊ + 1, fun n hn => ?_⟩
  have h1 : Real.exp (K / c) < n := by
    have h0 := Nat.le_ceil (Real.exp (K / c))
    have h2 : ((⌈Real.exp (K / c)⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2
    linarith
  have hlog : K / c < Real.log n := by
    have h3 := Real.log_lt_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h3
  have hlp : 0 < Real.log n := lt_trans (div_pos hK hc) hlog
  have h4 : K < Real.log n * c := (div_lt_iff₀ hc).mp hlog
  rw [div_lt_iff₀ hlp]
  nlinarith

end ODStep_Erdos101_erdos_101_R6_H2_R2_H2_R1_H2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R6_H2_R2_H2_R1.H2 := ODStep_Erdos101_erdos_101_R6_H2_R2_H2_R1_H2.leaf
