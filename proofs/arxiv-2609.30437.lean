import OMAStatements.S_arxiv_2609_30437
import Mathlib

namespace OMA.H_arxiv_2609_30437

/-- The smoothness index in `IsCutoff` is the top of `WithTop ℕ∞`, which means analytic.
An analytic function equal to 1 near 0 is 1 everywhere, so it cannot vanish at 3:
no cutoff exists. -/
theorem no_cutoff (χ : ℝ → ℝ) (h : OMA.S_arxiv_2609_30437.IsCutoff χ) : False := by
  obtain ⟨-, hsmooth, -, hone, hzero⟩ := h
  have han : AnalyticOnNhd ℝ χ Set.univ := hsmooth.analyticOnNhd
  have hconst : AnalyticOnNhd ℝ (fun _ : ℝ => (1 : ℝ)) Set.univ := analyticOnNhd_const
  have hev : χ =ᶠ[nhds (0 : ℝ)] (fun _ : ℝ => (1 : ℝ)) := by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ nhds (0 : ℝ) := Ioo_mem_nhds (by norm_num) (by norm_num)
    filter_upwards [hmem] with x hx
    exact hone x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩)
  have heq : χ = fun _ : ℝ => (1 : ℝ) := han.eq_of_eventuallyEq hconst hev
  have h3 : χ 3 = 0 := hzero 3 (by norm_num)
  rw [heq] at h3
  norm_num at h3

end OMA.H_arxiv_2609_30437

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_30437.main := by
  intro χ h
  exact (OMA.H_arxiv_2609_30437.no_cutoff χ h).elim
