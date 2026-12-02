import OMAStatements.S_mo_357671

theorem OMA.solution : type_of% @OMA.S_mo_357671.main := by
  intro A _ _ q hq x y h
  refine ⟨fun f => ?_⟩
  have hf := congrArg f h
  simp only [map_mul, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply] at hf
  have hx0 : f (x : A) ≠ 0 := by
    intro hx
    have h1 : f ((x : A) * (x⁻¹ : Aˣ)) = f 1 := congrArg f x.mul_inv
    rw [map_mul, map_one, hx, zero_mul] at h1
    exact zero_ne_one h1
  have hy0 : f (y : A) ≠ 0 := by
    intro hy
    have h1 : f ((y : A) * (y⁻¹ : Aˣ)) = f 1 := congrArg f y.mul_inv
    rw [map_mul, map_one, hy, zero_mul] at h1
    exact zero_ne_one h1
  have hmul : f (x : A) * f (y : A) = q ^ 2 * (f (x : A) * f (y : A)) := by
    linear_combination hf
  have hxy : f (x : A) * f (y : A) ≠ 0 := mul_ne_zero hx0 hy0
  apply hq
  exact mul_left_cancel₀ hxy (by linear_combination -hmul)
