import OMAStatements.S_mo_306367
import Mathlib
open scoped ContDiff
private noncomputable def F (q : ℝ × ℝ) : ℝ := q.2 ^ 2 / (1 + q.1 ^ 2 * q.2 ^ 2)
private theorem smoothF : ContDiff ℝ ∞ F := by
  unfold F
  apply ContDiff.div <;> first | fun_prop | intro q; positivity
private theorem vert (x v : ℝ) : deriv (fun w : ℝ => F (x,w)) v = 0 ↔ v = 0 := by
  have hv := (hasDerivAt_id v).pow 2
  have hd := ((hv.const_mul (x^2)).const_add 1)
  have hn : 1 + x^2 * v^2 ≠ 0 := by positivity
  have h := (hv.div hd hn).deriv
  change deriv (fun w : ℝ => w^2 / (1 + x^2 * w^2)) v = _ at h
  unfold F
  rw [h, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · simp only [id_eq] at h
      ring_nf at h
      linarith
    · exact False.elim ((pow_ne_zero 2 hn) h)
  · intro h
    subst v
    simp
private theorem crit (q : ℝ × ℝ) : fderiv ℝ F q = 0 ↔ q.2 = 0 := by
  rcases q with ⟨x,v⟩
  constructor
  · intro h
    apply (vert x v).mp
    have hf := (smoothF.differentiable (by simp)).differentiableAt (x := (x,v))
    have h0 : HasFDerivAt F 0 (x,v) := h ▸ hf.hasFDerivAt
    have hg := (hasDerivAt_const v x).prodMk (hasDerivAt_id v)
    simpa [Function.comp_def] using (h0.comp_hasDerivAt v hg).deriv
  · intro h
    change v = 0 at h
    subst v
    apply IsLocalMin.fderiv_eq_zero
    apply Filter.Eventually.of_forall
    intro q
    change F (x,0) ≤ F q
    simp only [F, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_div]
    positivity

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_306367.main) := by
  intro hall
  obtain ⟨A, -, hl⟩ := hall F smoothF crit vert
  obtain ⟨w, -, hw⟩ := hl id contDiff_id 2
  have h := (hw 1 (by constructor <;> norm_num)).2
  change (w 1)^2 / (1 + (1:ℝ)^2 * (w 1)^2) = (2:ℝ)^2 / (1 + (0:ℝ)^2 * 2^2) at h
  norm_num at h
  have hd : 0 < 1 + (w 1)^2 := by positivity
  have hh := (div_eq_iff (ne_of_gt hd)).mp h
  nlinarith [sq_nonneg (w 1)]
