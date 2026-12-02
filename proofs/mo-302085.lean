import OMAStatements.S_mo_302085

open Matrix OMA.S_mo_302085

private def U {R : Type} [Zero R] [One R] (z : R) : Matrix I₂ I₂ R := !![1,z;0,1]
private def L {R : Type} [Zero R] [One R] (z : R) : Matrix I₂ I₂ R := !![1,0;z,1]
private def E (x : ℝ) : Matrix I₂ I₂ ℝ := !![0,x;0,0]
private def Q : Quad := ⟨0,1⟩

private theorem evalU : tau (U (1:Quad)) = fromBlocks (U (1:ℝ)) 0 0 (U (1:ℝ)) := by
  unfold tau
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [U]

private theorem evalL : tau (L (1:Quad)) = fromBlocks (L (1:ℝ)) 0 0 (L (1:ℝ)) := by
  unfold tau
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [L]

private theorem evalQ : tau (U Q) = fromBlocks (1:Matrix I₂ I₂ ℝ) (E 2) (E 1) 1 := by
  unfold tau
  apply Matrix.fromBlocks_inj.mpr
  refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [U,Q,E,Matrix.one_apply]

private theorem diag_scalar (A : Matrix I₂ I₂ ℝ)
    (h : A * U 1 = U 1 * A) (h' : A * L 1 = L 1 * A) : A = scal (A 0 0) := by
  have e₁ := congrFun (congrFun h 0) 0
  have e₂ := congrFun (congrFun h 0) 1
  have e₃ := congrFun (congrFun h' 0) 0
  norm_num [Matrix.mul_apply,Fin.sum_univ_two,U,L] at e₁ e₂ e₃
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [scal,Matrix.diagonal_apply] <;> linarith

private theorem scal_left (a : ℝ) (A : Matrix I₂ I₂ ℝ) : scal a * A = a • A := by
  ext i j; simp [scal,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul]
private theorem scal_right (a : ℝ) (A : Matrix I₂ I₂ ℝ) : A * scal a = a • A := by
  ext i j; simp [scal,Matrix.mul_apply,Matrix.diagonal_apply,Matrix.smul_apply,smul_eq_mul,mul_comm]

set_option maxHeartbeats 85000 in
theorem OMA.solution : type_of% @OMA.S_mo_302085.main := by
  intro M
  constructor
  · intro H
    let A := M.toBlocks₁₁
    let B := M.toBlocks₁₂
    let C := M.toBlocks₂₁
    let D := M.toBlocks₂₂
    have hM : M = fromBlocks A B C D := (Matrix.fromBlocks_toBlocks M).symm
    have hU := H (U (1:Quad)) (by simp [U,det_fin_two])
    have hL := H (L (1:Quad)) (by simp [L,det_fin_two])
    rw [hM,evalU] at hU
    rw [hM,evalL] at hL
    simp only [fromBlocks_multiply,fromBlocks_inj,zero_mul,mul_zero,add_zero,zero_add] at hU hL
    let a := A 0 0
    let b := B 0 0
    let c := C 0 0
    let d := D 0 0
    have hS : M = fromBlocks (scal a) (scal b) (scal c) (scal d) := by
      rw [hM, diag_scalar A hU.1 hL.1, diag_scalar B hU.2.1 hL.2.1,
        diag_scalar C hU.2.2.1 hL.2.2.1, diag_scalar D hU.2.2.2 hL.2.2.2]
    have hQ := H (U Q) (by simp [U,det_fin_two])
    rw [hS,evalQ] at hQ
    simp only [fromBlocks_multiply,fromBlocks_inj,one_mul,mul_one,scal_left,scal_right] at hQ
    have e₁ := congrFun (congrFun hQ.1 0) 1
    have e₂ := congrFun (congrFun hQ.2.1 0) 1
    norm_num [E,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] at e₁ e₂
    have hb : b = 2*c := by linarith only [e₁]
    have hd : d = a := by linarith only [e₂]
    exact ⟨a,c,by rw [hS,hb,hd]⟩
  · rintro ⟨a,b,rfl⟩ G _
    let X : Matrix I₂ I₂ ℝ := fun i j => (G i j).re
    let Y : Matrix I₂ I₂ ℝ := fun i j => (G i j).im
    let Z : Matrix I₂ I₂ ℝ := fun i j => 2 * Y i j
    have hG : tau G = fromBlocks X Z Y X := rfl
    rw [hG, fromBlocks_multiply, fromBlocks_multiply]
    apply Matrix.fromBlocks_inj.mpr
    simp only [scal_left,scal_right]
    refine ⟨?_,?_,?_,?_⟩ <;> ext i j <;> simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul] <;> (try dsimp [Z]) <;> ring
