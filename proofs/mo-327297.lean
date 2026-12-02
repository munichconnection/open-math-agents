import OMAStatements.S_mo_327297

namespace OMA.Mo327297
open OMA.S_mo_327297

private def witness : Adj 6 := fun a b =>
  (![38,45,27,22,44,19] : Fin 6 → Nat) a |>.testBit b.val

end OMA.Mo327297

open OMA.S_mo_327297 in
/-- The one-expansion recursion exists for deletion-contraction, and no one-expansion
addition-identification computation can end with both children chordal. -/
theorem OMA.solution : type_of% @OMA.S_mo_327297.main := by
  refine ⟨6, 1, OMA.Mo327297.witness, ?_, ?_, ?_, ?_⟩ <;> decide +kernel
