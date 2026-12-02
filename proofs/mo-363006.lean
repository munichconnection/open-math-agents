import OMAStatements.S_mo_363006
import Mathlib
open OMA.S_mo_363006
open Matrix
open scoped Matrix.Norms.Elementwise
private def R : Mat 2 := !![1,0;0,-1]
private lemma hR : R ∈ orth 2 := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;> norm_num [R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
private lemma reflect' (M : Mat 2) : (R * M * R.transpose) 0 1 = -(M 0 1) := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply]
  simp [R]
private lemma zero_of_entry (M : Mat 2) (h : M.transpose = -M) (e : M 0 1 = 0) : M = 0 := by
  have h' (i j : Fin 2) : M j i = -M i j := congrFun (congrFun h i) j
  have diag (i : Fin 2) : M i i = 0 := by linarith only [h' i i]
  have other : M 1 0 = 0 := by rw [h' 0 1, e, neg_zero]
  ext i j
  fin_cases i <;> fin_cases j <;> first | exact diag _ | exact e | exact other

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_363006.main) := by
  intro h
  obtain ⟨H,h0⟩ := h 2 (by decide)
  let f : V 2 → ℝ := fun z => H.mu z 0 1
  have hf : Continuous f := (continuous_apply 1).comp ((continuous_apply 0).comp H.smooth_mu.continuous)
  have hn (z : V 2) (hz : f z = 0) : z = 0 := (h0 z).1 (zero_of_entry _ (H.skew _) hz)
  let a : V 2 := fun _ => 1
  have ha : a ≠ 0 := by intro e; simpa [a] using congrFun e (0 : Fin 2)
  let b := H.act R a
  have hb : f b = - f a := by simpa only [b, f, H.equivariant R hR] using reflect' (H.mu a)
  have hfa : f a ≠ 0 := fun e => ha (hn _ e)
  have hfb : b ≠ 0 := by
    intro e
    have hb0 : f b = 0 := by simp [f, (h0 b).2 e]
    exact hfa (by linarith)
  have hr : 1 < Module.finrank ℝ (V 2) := by norm_num [V, Module.finrank_pi_fintype]
  have hc := (isPathConnected_compl_singleton_of_one_lt_rank (Module.one_lt_rank_of_one_lt_finrank hr) (0 : V 2)).isConnected.isPreconnected
  have hi := hc.image f hf.continuousOn
  have ia : f a ∈ f '' ({0}ᶜ : Set (V 2)) := ⟨a, ha, rfl⟩
  have ib : f b ∈ f '' ({0}ᶜ : Set (V 2)) := ⟨b, hfb, rfl⟩
  have iz : (0:ℝ) ∈ f '' ({0}ᶜ : Set (V 2)) := by
    rcases le_total (f a) 0 with hl|hl
    · exact hi.ordConnected.out ia ib ⟨hl, by linarith⟩
    · exact hi.ordConnected.out ib ia ⟨by linarith, hl⟩
  obtain ⟨z,hz,ez⟩ := iz
  exact hz (hn _ ez)
