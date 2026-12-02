import FormalConjectures.ErdosProblems.«189»

/-! The first formal solution used the rectangle colouring of Vjekoslav Kovač,
formalized by Alexeev and Kovač with Aristotle. This direct proof for squares
colours half-unit cells periodically in each coordinate. -/
namespace OMA

noncomputable def stripe (x : ℝ) : Fin 3 :=
  ⟨(⌊2 * x⌋ % 3).toNat, by omega⟩

lemma stripe_close {x y : ℝ} (same : stripe x = stripe y)
    (unit : (x - y)^2 ≤ 1) : (x - y)^2 < 1/4 := by
  have residue := congrArg Fin.val same
  simp only [stripe] at residue
  have bound (a b : ℝ) (h : a - b ≤ 1) : ⌊2 * a⌋ < ⌊2 * b⌋ + 3 := by
    rw [Int.floor_lt, Int.cast_add]
    norm_num
    linarith [Int.lt_floor_add_one (2 * b)]
  obtain ⟨lo, hi⟩ := abs_le.mp ((sq_le_one_iff_abs_le_one _).mp unit)
  have eq : ⌊2 * x⌋ = ⌊2 * y⌋ := by
    have := bound x y hi
    have := bound y x (by linarith)
    omega
  have close (a b : ℝ) (h : ⌊2 * a⌋ = ⌊2 * b⌋) : a - b < 1/2 := by
    linarith [Int.lt_floor_add_one (2 * a), Int.floor_le (2 * b), congrArg (Int.cast : ℤ → ℝ) h]
  calc
    (x - y)^2 < (1/2 : ℝ)^2 := sq_lt_sq' (by linarith [close y x eq.symm]) (close x y eq)
    _ = 1/4 := by norm_num

end OMA

theorem OMA.solution : type_of% @Erdos189.erdos_189.variants.square := by
  classical
  intro h
  let encode := Fintype.equivFin (Fin 2 → Fin 3)
  obtain ⟨k, hk⟩ := h _ (by decide) (fun x => encode (fun i => stripe (x i)))
  obtain ⟨a,b,c,d,mono,_,area,shape⟩ := hk 1 zero_lt_one
  have ha := mono (show a ∈ _ by simp)
  have hb := mono (show b ∈ _ by simp)
  have colors := encode.injective (ha.trans hb.symm)
  change dist a b * dist b c = 1 at area
  rw [← shape.2.2.2, ← sq, EuclideanSpace.dist_sq_eq] at area
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs] at area
  have small (i : Fin 2) (hi : (a i-b i)^2 ≤ 1) :=
    stripe_close (congrFun colors i) hi
  linarith [small 0 (by nlinarith [sq_nonneg (a 1-b 1)]),
    small 1 (by nlinarith [sq_nonneg (a 0-b 0)])]
