import OMAStatements.S_arxiv_2308_11005

open OMA.S_arxiv_2308_11005

namespace AnnularColorings

private def four : Table 4 where
  op a b c := a + b - c
  forward a b d := a + b - d
  backward a c d := d + c - a
  latin₁ b c := by
    constructor
    · intro x y h
      simpa using h
    · intro d
      exact ⟨d + c - b, by abel⟩
  forward_spec a b c d := by constructor <;> intro h <;> rw [← h] <;> abel
  backward_spec a b c d := by constructor <;> intro h <;> rw [← h] <;> abel
  reidemeister a b c d := by constructor <;> abel
  entropic a b c d e f g h i := by abel

private def first : Word 1 := List.replicate 4 (0, true)
private def second : Word 2 := [(0, true), (0, true), (1, true), (1, true)]

private def fiber {n : ℕ} (w : Word n) (x : Row 4 n) : Finset (Row 4 n) :=
  (colorings four w).filter (fun y => ∀ j, y j + y j - x j = x j)

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem card_first : (colorings four first).card = 64 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem card_second : (colorings four second).card = 64 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem first_fibers : ∀ x : Row 4 1, (fiber first x).card = 8 := by decide +kernel

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1800000 in
private theorem second_fiber : (fiber second (fun _ => 0)).card = 16 := by decide +kernel

private theorem fiber_invariant {n m : ℕ} {v : Word n} {w : Word m}
    (e : ↥(colorings four v) ≃ ↥(colorings four w))
    (he : ∀ a b c d, graph four a.val b.val c.val d.val ↔
      graph four (e a).val (e b).val (e c).val (e d).val)
    (x : ↥(colorings four v)) : (fiber v x.val).card = (fiber w (e x).val).card := by
  have aux (y : ↥(colorings four v)) :
      y.val ∈ fiber v x.val ↔ (e y).val ∈ fiber w (e x).val := by
    simp only [fiber, Finset.mem_filter, y.property, (e y).property, true_and]
    simpa only [graph, four] using (he y y x x)
  let f (y : ↥(fiber v x.val)) : ↥(colorings four v) := ⟨y.val, (Finset.mem_filter.mp y.property).1⟩
  let g (z : ↥(fiber w (e x).val)) : ↥(colorings four w) := ⟨z.val, (Finset.mem_filter.mp z.property).1⟩
  let eqv : ↥(fiber v x.val) ≃ ↥(fiber w (e x).val) := {
    toFun := fun y => ⟨(e (f y)).val, (aux (f y)).mp y.property⟩
    invFun := fun z => ⟨(e.symm (g z)).val, (aux (e.symm (g z))).mpr (by rw [e.apply_symm_apply]; exact z.property)⟩
    left_inv := fun y => by
      apply Subtype.ext
      change (e.symm (e (f y))).val = y.val
      simp [f]
    right_inv := fun z => by
      apply Subtype.ext
      change (e (e.symm (g z))).val = z.val
      simp [g] }
  simpa using Fintype.card_congr eqv

end AnnularColorings

open AnnularColorings

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_11005.main := by
  refine ⟨4, four, 1, 2, first, second, card_first.trans card_second.symm, ?_⟩
  rintro ⟨e, he⟩
  let z : ↥(colorings four second) := ⟨fun _ => 0, by decide +kernel⟩
  have h := fiber_invariant e he (e.symm z)
  rw [e.apply_symm_apply, first_fibers] at h
  change 8 = (fiber second (fun _ => 0)).card at h
  have h16 := second_fiber
  omega
