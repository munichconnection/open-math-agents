import OMAStatements.S_mo_363259
import Mathlib

open OMA.S_mo_363259

theorem OMA.solution : type_of% @OMA.S_mo_363259.main := by
  intro m n k r eps hn hk hkn hr hr1 heps μ hμ
  split_ifs with hre
  · rw [← hμ, MeasureTheory.Measure.map_apply (measurable_pi_apply _) Metric.isClosed_closedBall.measurableSet]
    apply MeasureTheory.measure_mono
    intro z hz x hx
    refine ⟨{⟨0, hn⟩}, by simp, by simpa using hk, ?_⟩
    simp only [Set.mem_preimage, Metric.mem_closedBall, dist_zero_right] at hz
    rw [Finset.sum_singleton]
    calc ‖z ⟨0, hn⟩ - x‖ ≤ ‖z ⟨0, hn⟩‖ + ‖x‖ := norm_sub_le _ _
      _ ≤ eps - r + r := add_le_add hz hx
      _ = eps := by ring
  · exact zero_le
