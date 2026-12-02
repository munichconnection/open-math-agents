import OMAStatements.S_mo_365681

/-! Martin Hairer observed that solutions with separated supports can be combined.
The original Lean disproof by @xor2k implements this with bump functions in both
coordinates. Two disjoint supports in the second coordinate suffice. The example
below is smooth and nonnegative on the plane, and positive off the horizontal axis. -/

open OMA.S_mo_365681
open scoped Topology

private theorem partials (a b : ℝ → ℝ) (ha : Differentiable ℝ a)
    (hb : Differentiable ℝ b) (p : ℝ × ℝ) :
    dx (fun q => Real.exp q.1 * a q.2 + b q.2) p = Real.exp p.1 * a p.2 ∧
    dy (fun q => Real.exp q.1 * a q.2 + b q.2) p =
      Real.exp p.1 * deriv a p.2 + deriv b p.2 := by
  have hx := (Real.hasDerivAt_exp p.1).comp_hasFDerivAt p (hasFDerivAt_fst (𝕜 := ℝ))
  have hy := (ha p.2).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have hz := (hb p.2).hasDerivAt.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ))
  have h := (hx.mul hy).add hz
  change HasFDerivAt (fun q : ℝ × ℝ => Real.exp q.1 * a q.2 + b q.2) _ p at h
  rw [dx, dy, h.fderiv]
  simp [smul_eq_mul, mul_comm]

private theorem separated (y : ℝ) :
    deriv expNegInvGlue y * expNegInvGlue (-y) = 0 := by
  rcases lt_or_ge y 0 with hy | hy
  · have hz : expNegInvGlue =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [Iio_mem_nhds hy] with t ht
      exact expNegInvGlue.zero_of_nonpos ht.le
    rw [hz.deriv_eq]
    simp
  · simp [expNegInvGlue.zero_of_nonpos (neg_nonpos.mpr hy)]

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_365681.main) := by
  intro claim
  let g := expNegInvGlue
  let b (y : ℝ) := g (-y)
  let φ (p : ℝ × ℝ) := Real.exp p.1 * g p.2 + b p.2
  have hg₂ : ContDiff ℝ (1 + 1) g := expNegInvGlue.contDiff
  have hb₂ : ContDiff ℝ (1 + 1) b := hg₂.comp contDiff_neg
  have hg := (contDiff_succ_iff_deriv.mp hg₂).1
  have hb := (contDiff_succ_iff_deriv.mp hb₂).1
  have hg' := (contDiff_succ_iff_deriv.mp hg₂).2.2.differentiable (by norm_num)
  have hb' := (contDiff_succ_iff_deriv.mp hb₂).2.2.differentiable (by norm_num)
  have hφ : ContDiff ℝ 2 φ :=
    ((Real.contDiff_exp.comp contDiff_fst).mul (hg₂.comp contDiff_snd)).add
      (hb₂.comp contDiff_snd)
  have hy : dy φ = fun q => Real.exp q.1 * deriv g q.2 + deriv b q.2 :=
    funext fun p => (partials g b hg hb p).2
  have hPDE (p : ℝ × ℝ) : dx (dy φ) p * φ p = dx φ p * dy φ p := by
    rw [hy, (partials (deriv g) (deriv b) hg' hb' p).1, (partials g b hg hb p).1]
    have hneg : deriv b p.2 = -deriv g (-p.2) := by
      simpa [b] using (deriv_comp_neg (f := g) (x := p.2))
    have h₁ : deriv g p.2 * b p.2 = 0 := separated p.2
    have h₂ : deriv g (-p.2) * g p.2 = 0 := by simpa [g] using separated (-p.2)
    dsimp only [φ]
    rw [hneg]
    linear_combination Real.exp p.1 * h₁ + Real.exp p.1 * h₂
  obtain ⟨l, r, hr⟩ := claim Set.univ isOpen_univ φ hφ.contDiffOn (fun p _ => hPDE p)
  have hcross : φ (1, 1) * φ (0, -1) = φ (0, 1) * φ (1, -1) := by
    simp only [hr _ (Set.mem_univ _)]
    ring
  have hz : g (-1) = 0 := expNegInvGlue.zero_of_nonpos (by norm_num)
  have hgpos : 0 < g 1 := expNegInvGlue.pos_of_pos zero_lt_one
  have hexp : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  simp only [φ, b, hz, Real.exp_zero, one_mul, add_zero, mul_zero, zero_add, neg_neg] at hcross
  nlinarith [mul_pos (sub_pos.mpr hexp) (mul_pos hgpos hgpos)]
