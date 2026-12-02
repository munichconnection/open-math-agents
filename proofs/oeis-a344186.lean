import OMAStatements.S_oeis_a344186

open OMA.S_oeis_a344186

set_option maxRecDepth 25000 in
set_option maxHeartbeats 0 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a344186.main) := by
  intro h
  exact h 5 2 1 (by decide) (by decide) (by decide) (by decide +kernel)
