import OMAStatements.S_mo_343774
import Mathlib

set_option maxHeartbeats 300000 in
theorem OMA.solution : type_of% @OMA.S_mo_343774.main := by
  rintro ⟨f, hf, hp1, hpi, hv⟩
  let g : ℂ → ℂ := fun z => f (z, 0)
  have hg : Differentiable ℂ g := hf.comp (differentiable_id.prodMk (differentiable_const 0))
  let n : ℂ → ℝ := fun z => ‖g z‖
  have hper1 : Function.Periodic n 1 := by
    intro z
    change ‖f (z + 1, 0)‖ = ‖f (z, 0)‖
    rw [hp1, norm_neg]
  have hperi : Function.Periodic n Complex.I := by
    intro z
    change ‖f (z + Complex.I, 0)‖ = ‖f (z, 0)‖
    rw [hpi]
  let e : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  let K : Set (ℝ × ℝ) := Set.Icc 0 1 ×ˢ Set.Icc 0 1
  have he : Continuous e := (Complex.continuous_ofReal.comp continuous_fst).add
    ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hcompact : IsCompact (g '' (e '' K)) := (hK.image he).image hg.continuous
  obtain ⟨R, hR⟩ := hcompact.isBounded.subset_closedBall 0
  have hbounded : Bornology.IsBounded (Set.range g) := by
    apply (Metric.isBounded_iff_subset_closedBall 0).2
    refine ⟨R, ?_⟩
    rintro _ ⟨z, rfl⟩
    let a : ℤ := Int.floor z.re
    let b : ℤ := Int.floor z.im
    let u : ℂ := z - (a : ℂ) - (b : ℂ) * Complex.I
    have hu : u ∈ e '' K := by
      refine ⟨(Int.fract z.re, Int.fract z.im), ?_, ?_⟩
      · exact ⟨⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩,
          ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩⟩
      · apply Complex.ext <;> simp [e, u, a, b, Int.fract, -Int.self_sub_floor]
    have hn : ‖g u‖ = ‖g z‖ := by
      have hb' := (hperi.int_mul b) u
      have ha' := (hper1.int_mul a) (z - (a : ℂ))
      have eu : u + (b : ℂ) * Complex.I = z - (a : ℂ) := sub_add_cancel _ _
      rw [eu] at hb'
      simp only [mul_one, sub_add_cancel] at ha'
      exact hb'.symm.trans ha'.symm
    have hr := hR (Set.mem_image_of_mem g hu)
    simpa only [Metric.mem_closedBall, dist_zero_right, hn] using hr
  obtain ⟨c, hconst⟩ := hg.exists_eq_const_of_bounded hbounded
  have hzero : g 0 = 1 := hv
  have hone : g (0 + 1) = -g 0 := hp1 0 0
  rw [hconst] at hzero hone
  simp only [Function.const_apply] at hzero hone
  rw [hzero] at hone
  norm_num at hone
