import OMAStatements.S_mo_72930

open OMA.S_mo_72930 Set Filter Topology
open scoped Manifold ContDiff

namespace OMA_mo_72930_Proof

/-! ### Section 1: Basic Geometry of `S2`, `rot`, `sigma`, `tau`, and `signReflect` -/

private lemma finrank_R3 : Fact (Module.finrank ℝ R3 = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

private lemma mkR3_zero (x y z : ℝ) : (mkR3 x y z) 0 = x := rfl
private lemma mkR3_one (x y z : ℝ) : (mkR3 x y z) 1 = y := rfl
private lemma mkR3_two (x y z : ℝ) : (mkR3 x y z) 2 = z := rfl

private lemma mkR3_eq_linComb (x y z : ℝ) :
    mkR3 x y z = x • mkR3 1 0 0 + y • mkR3 0 1 0 + z • mkR3 0 0 1 := by
  ext i
  match i with
  | 0 => change x = x * 1 + y * 0 + z * 0; ring
  | 1 => change y = x * 0 + y * 1 + z * 0; ring
  | 2 => change z = x * 0 + y * 0 + z * 1; ring

private lemma mem_S2_iff (v : R3) :
    v ∈ Metric.sphere (0 : R3) 1 ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
  rw [Metric.mem_sphere, dist_zero_right]
  constructor
  · intro h
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [h, one_pow, Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    linarith
  · intro h
    have hsq := EuclideanSpace.norm_sq_eq v
    rw [Fin.sum_univ_three] at hsq
    simp only [Real.norm_eq_abs, sq_abs] at hsq
    have h1 : ‖v‖ ^ 2 = 1 ^ 2 := by linarith
    exact (sq_eq_sq₀ (norm_nonneg v) zero_le_one).mp h1

private lemma S2_norm_sq (p : S2) :
    (p : R3) 0 ^ 2 + (p : R3) 1 ^ 2 + (p : R3) 2 ^ 2 = 1 :=
  (mem_S2_iff p.1).mp p.2

private lemma S2_z_mem (p : S2) : (p : R3) 2 ∈ Icc (-1 : ℝ) 1 := by
  have h := S2_norm_sq p
  have hsq : (p : R3) 2 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((p : R3) 0), sq_nonneg ((p : R3) 1)]
  constructor <;> nlinarith

private lemma S2_ext {p q : S2}
    (h0 : (p : R3) 0 = (q : R3) 0)
    (h1 : (p : R3) 1 = (q : R3) 1)
    (h2 : (p : R3) 2 = (q : R3) 2) : p = q := by
  apply Subtype.ext
  ext i
  match i with
  | 0 => exact h0
  | 1 => exact h1
  | 2 => exact h2

private noncomputable def northPole : S2 :=
  ⟨mkR3 0 0 1, (mem_S2_iff _).mpr (by simp [mkR3_zero, mkR3_one, mkR3_two])⟩

private noncomputable def southPole : S2 :=
  ⟨mkR3 0 0 (-1), (mem_S2_iff _).mpr (by simp [mkR3_zero, mkR3_one, mkR3_two])⟩

private noncomputable def equatorPt : S2 :=
  ⟨mkR3 1 0 0, (mem_S2_iff _).mpr (by simp [mkR3_zero, mkR3_one, mkR3_two])⟩

private lemma northPole_ne_southPole : northPole ≠ southPole := by
  intro h
  have h2 : (northPole : R3) 2 = (southPole : R3) 2 := congrArg (fun p : S2 => (p : R3) 2) h
  change (1 : ℝ) = -1 at h2
  norm_num at h2

private lemma eq_northPole_of_z_eq_one {p : S2} (hz : (p : R3) 2 = 1) : p = northPole := by
  have h := S2_norm_sq p
  rw [hz] at h
  have h0 : (p : R3) 0 = 0 := by nlinarith [sq_nonneg ((p : R3) 0), sq_nonneg ((p : R3) 1)]
  have h1 : (p : R3) 1 = 0 := by nlinarith [sq_nonneg ((p : R3) 0), sq_nonneg ((p : R3) 1)]
  exact S2_ext h0 h1 hz

private lemma eq_southPole_of_z_eq_neg_one {p : S2} (hz : (p : R3) 2 = -1) : p = southPole := by
  have h := S2_norm_sq p
  rw [hz] at h
  have h0 : (p : R3) 0 = 0 := by nlinarith [sq_nonneg ((p : R3) 0), sq_nonneg ((p : R3) 1)]
  have h1 : (p : R3) 1 = 0 := by nlinarith [sq_nonneg ((p : R3) 0), sq_nonneg ((p : R3) 1)]
  exact S2_ext h0 h1 hz

private lemma rot_coord0 (θ : ℝ) (p : S2) :
    ((rot θ p : S2) : R3) 0 = (p : R3) 0 * Real.cos θ - (p : R3) 1 * Real.sin θ := rfl

private lemma rot_coord1 (θ : ℝ) (p : S2) :
    ((rot θ p : S2) : R3) 1 = (p : R3) 0 * Real.sin θ + (p : R3) 1 * Real.cos θ := rfl

private lemma rot_coord2 (θ : ℝ) (p : S2) :
    ((rot θ p : S2) : R3) 2 = (p : R3) 2 := rfl

private lemma sigma_coord0 (p : S2) : ((sigma p : S2) : R3) 0 = (p : R3) 0 := rfl
private lemma sigma_coord1 (p : S2) : ((sigma p : S2) : R3) 1 = -(p : R3) 1 := rfl
private lemma sigma_coord2 (p : S2) : ((sigma p : S2) : R3) 2 = (p : R3) 2 := rfl

private lemma tau_coord0 (p : S2) : ((tau p : S2) : R3) 0 = (p : R3) 0 := rfl
private lemma tau_coord1 (p : S2) : ((tau p : S2) : R3) 1 = (p : R3) 1 := rfl
private lemma tau_coord2 (p : S2) : ((tau p : S2) : R3) 2 = -(p : R3) 2 := rfl

private lemma rot_zero : rot 0 = Diffeomorph.refl (𝓡 2) S2 ∞ := by
  refine Diffeomorph.ext fun p => ?_
  apply S2_ext
  · simp [rot_coord0]
  · simp [rot_coord1]
  · rfl

private lemma rot_add (θ₁ θ₂ : ℝ) : rot (θ₁ + θ₂) = (rot θ₁).trans (rot θ₂) := by
  refine Diffeomorph.ext fun p => ?_
  apply S2_ext
  · change (p : R3) 0 * Real.cos (θ₁ + θ₂) - (p : R3) 1 * Real.sin (θ₁ + θ₂) =
      ((p : R3) 0 * Real.cos θ₁ - (p : R3) 1 * Real.sin θ₁) * Real.cos θ₂ -
      ((p : R3) 0 * Real.sin θ₁ + (p : R3) 1 * Real.cos θ₁) * Real.sin θ₂
    rw [Real.cos_add, Real.sin_add]; ring
  · change (p : R3) 0 * Real.sin (θ₁ + θ₂) + (p : R3) 1 * Real.cos (θ₁ + θ₂) =
      ((p : R3) 0 * Real.cos θ₁ - (p : R3) 1 * Real.sin θ₁) * Real.sin θ₂ +
      ((p : R3) 0 * Real.sin θ₁ + (p : R3) 1 * Real.cos θ₁) * Real.cos θ₂
    rw [Real.cos_add, Real.sin_add]; ring
  · rfl

private lemma rot_two_pi : rot (2 * Real.pi) = Diffeomorph.refl (𝓡 2) S2 ∞ := by
  refine Diffeomorph.ext fun p => ?_
  apply S2_ext
  · simp [rot_coord0, Real.cos_two_pi, Real.sin_two_pi]
  · simp [rot_coord1, Real.cos_two_pi, Real.sin_two_pi]
  · rfl

private lemma rot_northPole (θ : ℝ) : rot θ northPole = northPole := by
  apply S2_ext
  · change (0 : ℝ) * Real.cos θ - 0 * Real.sin θ = 0; ring
  · change (0 : ℝ) * Real.sin θ + 0 * Real.cos θ = 0; ring
  · rfl

private lemma rot_southPole (θ : ℝ) : rot θ southPole = southPole := by
  apply S2_ext
  · change (0 : ℝ) * Real.cos θ - 0 * Real.sin θ = 0; ring
  · change (0 : ℝ) * Real.sin θ + 0 * Real.cos θ = 0; ring
  · rfl

private lemma rot_eq_iff (θ₁ θ₂ : ℝ) :
    rot θ₁ = rot θ₂ ↔ Real.cos θ₁ = Real.cos θ₂ ∧ Real.sin θ₁ = Real.sin θ₂ := by
  constructor
  · intro h
    have he := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ equatorPt) h
    have h0 := congrArg (fun p : S2 => (p : R3) 0) he
    have h1 := congrArg (fun p : S2 => (p : R3) 1) he
    change 1 * Real.cos θ₁ - 0 * Real.sin θ₁ = 1 * Real.cos θ₂ - 0 * Real.sin θ₂ at h0
    change 1 * Real.sin θ₁ + 0 * Real.cos θ₁ = 1 * Real.sin θ₂ + 0 * Real.cos θ₂ at h1
    constructor <;> linarith
  · rintro ⟨hc, hs⟩
    refine Diffeomorph.ext fun p => ?_
    apply S2_ext
    · simp [rot_coord0, hc, hs]
    · simp [rot_coord1, hc, hs]
    · rfl

private lemma rot_eq_refl_iff (θ : ℝ) :
    rot θ = Diffeomorph.refl (𝓡 2) S2 ∞ ↔ Real.cos θ = 1 ∧ Real.sin θ = 0 := by
  rw [← rot_zero, rot_eq_iff, Real.cos_zero, Real.sin_zero]

private lemma rot_pi_ne_refl : rot Real.pi ≠ Diffeomorph.refl (𝓡 2) S2 ∞ := by
  intro h
  rw [rot_eq_refl_iff, Real.cos_pi] at h
  norm_num at h

private lemma rot_fixed_point {θ : ℝ} {p : S2}
    (hne : rot θ ≠ Diffeomorph.refl (𝓡 2) S2 ∞) (hfix : rot θ p = p) :
    p = northPole ∨ p = southPole := by
  have h0 : (p : R3) 0 * Real.cos θ - (p : R3) 1 * Real.sin θ = (p : R3) 0 :=
    congrArg (fun q : S2 => (q : R3) 0) hfix
  have h1 : (p : R3) 0 * Real.sin θ + (p : R3) 1 * Real.cos θ = (p : R3) 1 :=
    congrArg (fun q : S2 => (q : R3) 1) hfix
  have hprod : 2 * (1 - Real.cos θ) * ((p : R3) 0 ^ 2 + (p : R3) 1 ^ 2) = 0 := by
    have hsq : ((p : R3) 0 * Real.cos θ - (p : R3) 1 * Real.sin θ - (p : R3) 0) ^ 2 +
        ((p : R3) 0 * Real.sin θ + (p : R3) 1 * Real.cos θ - (p : R3) 1) ^ 2 = 0 := by
      rw [h0, h1]; ring
    linear_combination hsq - ((p : R3) 0 ^ 2 + (p : R3) 1 ^ 2) * Real.cos_sq_add_sin_sq θ
  have hcos : Real.cos θ ≠ 1 := by
    intro hc
    apply hne
    rw [rot_eq_refl_iff]
    refine ⟨hc, ?_⟩
    have hs := Real.cos_sq_add_sin_sq θ
    rw [hc] at hs
    nlinarith
  have hxy : (p : R3) 0 ^ 2 + (p : R3) 1 ^ 2 = 0 := by
    rcases mul_eq_zero.mp hprod with h | h
    · exfalso; apply hcos; linarith
    · exact h
  have hzsq : (p : R3) 2 ^ 2 = 1 := by linarith [S2_norm_sq p]
  have hz : (p : R3) 2 = 1 ∨ (p : R3) 2 = -1 := by
    rcases sq_eq_one_iff.mp hzsq with h | h <;> simp [h]
  rcases hz with h | h
  · left; exact eq_northPole_of_z_eq_one h
  · right; exact eq_southPole_of_z_eq_neg_one h

private lemma signReflect_trans_self (ε δ : Bool) :
    (signReflect ε δ).trans (signReflect ε δ) = Diffeomorph.refl (𝓡 2) S2 ∞ := by
  cases ε <;> cases δ <;> refine Diffeomorph.ext fun p => ?_ <;> apply S2_ext <;>
    simp [signReflect, sigma_coord0, sigma_coord1, sigma_coord2,
      tau_coord0, tau_coord1, tau_coord2]

private lemma signReflect_symm (ε δ : Bool) : (signReflect ε δ).symm = signReflect ε δ := by
  have h := signReflect_trans_self ε δ
  calc
    (signReflect ε δ).symm
      = (Diffeomorph.refl (𝓡 2) S2 ∞).trans (signReflect ε δ).symm := by simp
    _ = ((signReflect ε δ).trans (signReflect ε δ)).trans (signReflect ε δ).symm := by rw [h]
    _ = signReflect ε δ := Diffeomorph.ext fun p => by simp

private lemma signReflect_conj_rot (ε δ : Bool) (θ : ℝ) :
    (signReflect ε δ).symm.trans ((rot θ).trans (signReflect ε δ)) =
      rot (if ε then -θ else θ) := by
  rw [signReflect_symm]
  cases ε <;> cases δ <;> refine Diffeomorph.ext fun p => ?_ <;> apply S2_ext <;>
    simp [signReflect, rot_coord0, rot_coord1, rot_coord2,
      sigma_coord0, sigma_coord1, sigma_coord2, tau_coord0, tau_coord1, tau_coord2,
      Real.cos_neg, Real.sin_neg] <;> ring

private lemma signReflect_northPole (ε δ : Bool) :
    signReflect ε δ northPole = if δ then southPole else northPole := by
  cases ε <;> cases δ <;> apply S2_ext <;>
    simp [signReflect, northPole, southPole, mkR3_zero, mkR3_one, mkR3_two,
      sigma_coord0, sigma_coord1, sigma_coord2, tau_coord0, tau_coord1, tau_coord2]

private lemma signReflect_southPole (ε δ : Bool) :
    signReflect ε δ southPole = if δ then northPole else southPole := by
  cases ε <;> cases δ <;> apply S2_ext <;>
    simp [signReflect, northPole, southPole, mkR3_zero, mkR3_one, mkR3_two,
      sigma_coord0, sigma_coord1, sigma_coord2, tau_coord0, tau_coord1, tau_coord2]

private lemma normalizesSO2_trans {f h : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hf : normalizesSO2 f) (hh : normalizesSO2 h) : normalizesSO2 (f.trans h) := by
  ext g
  constructor
  · rintro ⟨θ, rfl⟩
    have h1 : f.symm.trans ((rot θ).trans f) ∈ Set.range rot := by
      rw [← hf]; exact ⟨θ, rfl⟩
    rcases h1 with ⟨θ₁, hθ₁⟩
    have h2 : h.symm.trans ((rot θ₁).trans h) ∈ Set.range rot := by
      rw [← hh]; exact ⟨θ₁, rfl⟩
    rcases h2 with ⟨θ₂, hθ₂⟩
    refine ⟨θ₂, ?_⟩
    dsimp only
    rw [hθ₂, hθ₁]
    exact Diffeomorph.ext fun p => by simp
  · rintro ⟨θ₂, rfl⟩
    have h2 : rot θ₂ ∈ Set.range (fun θ => h.symm.trans ((rot θ).trans h)) := by
      rw [hh]; exact ⟨θ₂, rfl⟩
    rcases h2 with ⟨θ₁, hθ₁⟩
    have h1 : rot θ₁ ∈ Set.range (fun θ => f.symm.trans ((rot θ).trans f)) := by
      rw [hf]; exact ⟨θ₁, rfl⟩
    rcases h1 with ⟨θ, hθ⟩
    refine ⟨θ, ?_⟩
    dsimp only
    rw [← hθ₁]
    dsimp only
    rw [← hθ]
    exact Diffeomorph.ext fun p => by simp

private lemma normalizesSO2_signReflect (ε δ : Bool) : normalizesSO2 (signReflect ε δ) := by
  ext g
  simp only [Set.mem_range, signReflect_conj_rot]
  constructor
  · rintro ⟨θ, rfl⟩; exact ⟨if ε then -θ else θ, rfl⟩
  · rintro ⟨θ, rfl⟩
    refine ⟨if ε then -θ else θ, ?_⟩
    cases ε <;> simp

private lemma normalizesSO2_of_comm {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hcomm : ∀ θ, g.trans (rot θ) = (rot θ).trans g) : normalizesSO2 g := by
  ext h
  simp only [Set.mem_range]
  constructor
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, Diffeomorph.ext fun p => ?_⟩
    have hc := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (g.symm p)) (hcomm θ)
    simpa using hc
  · rintro ⟨θ, rfl⟩
    refine ⟨θ, Diffeomorph.ext fun p => ?_⟩
    have hc := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (g.symm p)) (hcomm θ)
    simpa using hc.symm

private lemma comm_of_hasFormula {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2} {a b ψ : ℝ → ℝ}
    (hform : HasFormula g a b ψ) (θ : ℝ) :
    g.trans (rot θ) = (rot θ).trans g := by
  refine Diffeomorph.ext fun p => ?_
  rcases hform p with ⟨h0, h1, h2⟩
  rcases hform (rot θ p) with ⟨hr0, hr1, hr2⟩
  apply S2_ext
  · change (g p : R3) 0 * Real.cos θ - (g p : R3) 1 * Real.sin θ = (g (rot θ p) : R3) 0
    rw [h0, h1, hr0, rot_coord0, rot_coord1, rot_coord2]; ring
  · change (g p : R3) 0 * Real.sin θ + (g p : R3) 1 * Real.cos θ = (g (rot θ p) : R3) 1
    rw [h0, h1, hr1, rot_coord0, rot_coord1, rot_coord2]; ring
  · change (g p : R3) 2 = (g (rot θ p) : R3) 2
    rw [h2, hr2, rot_coord2]

/-! ### Section 2: Normalizer Reduction to Pole-Fixing Centralizer via Calculus ODE -/

private lemma contMDiff_mkR3 {M : Type*} [TopologicalSpace M]
    {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [ChartedSpace H M]
    {f₀ f₁ f₂ : M → ℝ}
    (h₀ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₀)
    (h₁ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₁)
    (h₂ : ContMDiff I 𝓘(ℝ, ℝ) ∞ f₂) :
    ContMDiff I 𝓘(ℝ, R3) ∞ (fun x => mkR3 (f₀ x) (f₁ x) (f₂ x)) := by
  have heq : (fun x => mkR3 (f₀ x) (f₁ x) (f₂ x)) =
      fun x => f₀ x • mkR3 1 0 0 + f₁ x • mkR3 0 1 0 + f₂ x • mkR3 0 0 1 :=
    funext fun x => mkR3_eq_linComb _ _ _
  rw [heq]
  exact ((h₀.smul contMDiff_const).add (h₁.smul contMDiff_const)).add (h₂.smul contMDiff_const)

private lemma contMDiff_rot_curve (q : S2) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun θ : ℝ => rot θ q) := by
  have := finrank_R3
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (fun θ : ℝ => (rot θ q : R3)) := by
    refine contMDiff_mkR3 ?_ ?_ contMDiff_const
    · exact ((contMDiff_const.mul Real.contDiff_cos.contMDiff).sub
        (contMDiff_const.mul Real.contDiff_sin.contMDiff))
    · exact ((contMDiff_const.mul Real.contDiff_sin.contMDiff).add
        (contMDiff_const.mul Real.contDiff_cos.contMDiff))
  exact hval.codRestrict_sphere (fun θ => (rot θ q).2)

private lemma complex_exp_mul_I_eq (α : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) = (Real.cos α : ℂ) + (Real.sin α : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

private lemma complex_exp_mul_I_eq_iff (α β : ℝ) :
    Complex.exp ((α : ℂ) * Complex.I) = Complex.exp ((β : ℂ) * Complex.I) ↔
      Real.cos α = Real.cos β ∧ Real.sin α = Real.sin β := by
  rw [complex_exp_mul_I_eq, complex_exp_mul_I_eq, Complex.ext_iff]
  simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]

private lemma normalizesSO2_reduce {f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2} (hf : normalizesSO2 f) :
    ∃ ε δ : Bool,
      let g := f.trans (signReflect ε δ)
      (∀ θ, g.trans (rot θ) = (rot θ).trans g) ∧
      g northPole = northPole ∧
      g southPole = southPole := by
  -- Step 1: f permutes {northPole, southPole}
  have hpi : f.symm.trans ((rot Real.pi).trans f) ∈ Set.range rot := by
    rw [← hf]; exact ⟨Real.pi, rfl⟩
  rcases hpi with ⟨α, hα⟩
  have hα_ne : rot α ≠ Diffeomorph.refl (𝓡 2) S2 ∞ := by
    intro h
    apply rot_pi_ne_refl
    rw [h] at hα
    refine Diffeomorph.ext fun p => ?_
    have hp := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => f.symm (φ (f p))) hα
    simpa using hp.symm
  have hfix_N : rot α (f northPole) = f northPole := by
    have h := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f northPole)) hα
    simpa [rot_northPole] using h
  have hfix_S : rot α (f southPole) = f southPole := by
    have h := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f southPole)) hα
    simpa [rot_southPole] using h
  have hfN := rot_fixed_point hα_ne hfix_N
  have hfS := rot_fixed_point hα_ne hfix_S
  let δ : Bool := decide (f northPole = southPole)
  let f₁ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 := f.trans (signReflect false δ)
  have hf₁N : f₁ northPole = northPole := by
    rcases hfN with h | h
    · have hδ : δ = false := by simp [δ, h, northPole_ne_southPole]
      simp [f₁, hδ, h, signReflect_northPole]
    · have hδ : δ = true := by simp [δ, h]
      simp [f₁, hδ, h, signReflect_southPole]
  have hf₁S : f₁ southPole = southPole := by
    rcases hfN with hN | hN <;> rcases hfS with hS | hS
    · exfalso; exact northPole_ne_southPole (f.injective (hN.trans hS.symm))
    · have hδ : δ = false := by simp [δ, hN, northPole_ne_southPole]
      simp [f₁, hδ, hS, signReflect_southPole]
    · have hδ : δ = true := by simp [δ, hN]
      simp [f₁, hδ, hS, signReflect_northPole]
    · exfalso; exact northPole_ne_southPole (f.injective (hN.trans hS.symm))
  have hf₁_norm : normalizesSO2 f₁ := normalizesSO2_trans hf (normalizesSO2_signReflect false δ)
  -- Step 2: Classify conjugation homomorphism via differentiable c : ℝ → ℂ
  let q₀ : S2 := f₁.symm equatorPt
  let c : ℝ → ℂ := fun θ => ((f₁ (rot θ q₀) : R3) 0 : ℂ) + ((f₁ (rot θ q₀) : R3) 1 : ℂ) * Complex.I
  have hc_conj : ∀ θ, ∃ β, f₁.symm.trans ((rot θ).trans f₁) = rot β ∧ c θ = Complex.exp (β * Complex.I) := by
    intro θ
    have hmem : f₁.symm.trans ((rot θ).trans f₁) ∈ Set.range rot := by
      rw [← hf₁_norm]; exact ⟨θ, rfl⟩
    rcases hmem with ⟨β, hβ⟩
    refine ⟨β, hβ.symm, ?_⟩
    have he := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ equatorPt) hβ.symm
    have h0 := congrArg (fun p : S2 => (p : R3) 0) he
    have h1 := congrArg (fun p : S2 => (p : R3) 1) he
    change (f₁ (rot θ q₀) : R3) 0 = 1 * Real.cos β - 0 * Real.sin β at h0
    change (f₁ (rot θ q₀) : R3) 1 = 1 * Real.sin β + 0 * Real.cos β at h1
    rw [complex_exp_mul_I_eq]
    simp only [c, h0, h1, one_mul, zero_mul, sub_zero, add_zero]
  have hc_add : ∀ θ₁ θ₂, c (θ₁ + θ₂) = c θ₁ * c θ₂ := by
    intro θ₁ θ₂
    rcases hc_conj θ₁ with ⟨β₁, hβ₁, hc₁⟩
    rcases hc_conj θ₂ with ⟨β₂, hβ₂, hc₂⟩
    rcases hc_conj (θ₁ + θ₂) with ⟨β₁₂, hβ₁₂, hc₁₂⟩
    have hrot : rot β₁₂ = rot (β₁ + β₂) := by
      rw [rot_add, ← hβ₁, ← hβ₂, ← hβ₁₂, rot_add]
      exact Diffeomorph.ext fun p => by simp
    rw [rot_eq_iff] at hrot
    rw [hc₁₂, hc₁, hc₂, ← Complex.exp_add]
    have harg : (β₁ : ℂ) * Complex.I + (β₂ : ℂ) * Complex.I = ((β₁ + β₂ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, complex_exp_mul_I_eq_iff]
    exact hrot
  have hc_zero : c 0 = 1 := by
    rcases hc_conj 0 with ⟨β, hβ, hc0⟩
    rw [rot_zero] at hβ
    have h1 : rot β = Diffeomorph.refl (𝓡 2) S2 ∞ := by
      rw [← hβ]; exact Diffeomorph.ext fun p => by simp
    rw [rot_eq_refl_iff] at h1
    rw [hc0, complex_exp_mul_I_eq, h1.1, h1.2]
    simp
  have hc_two_pi : c (2 * Real.pi) = 1 := by
    have : rot (2 * Real.pi) q₀ = rot 0 q₀ := by rw [rot_two_pi, rot_zero]
    simp only [c, this]
    exact hc_zero
  have hc_norm : ∀ θ, ‖c θ‖ = 1 := by
    intro θ
    rcases hc_conj θ with ⟨β, _, hcb⟩
    rw [hcb, Complex.norm_exp]
    simp
  have hc_eq_one_iff : ∀ θ, c θ = 1 ↔ rot θ = Diffeomorph.refl (𝓡 2) S2 ∞ := by
    intro θ
    rcases hc_conj θ with ⟨β, hβ, hcb⟩
    constructor
    · intro h1
      rw [hcb, show (1 : ℂ) = Complex.exp ((0 : ℝ) * Complex.I) by simp,
        complex_exp_mul_I_eq_iff, Real.cos_zero, Real.sin_zero] at h1
      have hrotβ : rot β = Diffeomorph.refl (𝓡 2) S2 ∞ := (rot_eq_refl_iff β).mpr h1
      rw [hrotβ] at hβ
      refine Diffeomorph.ext fun p => ?_
      have hp := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => f₁.symm (φ (f₁ p))) hβ
      simpa using hp
    · intro hθ
      rw [hθ] at hβ
      have hrotβ : rot β = Diffeomorph.refl (𝓡 2) S2 ∞ := by
        rw [← hβ]; exact Diffeomorph.ext fun p => by simp
      rw [rot_eq_refl_iff] at hrotβ
      rw [hcb, complex_exp_mul_I_eq, hrotβ.1, hrotβ.2]
      simp
  -- Smoothness & differentiability of c
  have hc_diff : Differentiable ℝ c := by
    have := finrank_R3
    have hcurve : ContDiff ℝ ∞ (fun θ : ℝ => (f₁ (rot θ q₀) : R3)) :=
      (contMDiff_coe_sphere.comp (f₁.contMDiff.comp (contMDiff_rot_curve q₀))).contDiff
    have h0 : Differentiable ℝ (fun θ : ℝ => (f₁ (rot θ q₀) : R3) 0) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hcurve).differentiable (by simp)
    have h1 : Differentiable ℝ (fun θ : ℝ => (f₁ (rot θ q₀) : R3) 1) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hcurve).differentiable (by simp)
    exact (Complex.ofRealCLM.differentiable.comp h0).add
      ((Complex.ofRealCLM.differentiable.comp h1).mul_const Complex.I)
  -- ODE: c t = exp (deriv c 0 * t)
  set w : ℂ := deriv c 0
  have hc_hasDeriv : ∀ t : ℝ, HasDerivAt c (c t * w) t := by
    intro t
    have hd0 : HasDerivAt c w 0 := (hc_diff 0).hasDerivAt
    have hd_shift : HasDerivAt (fun h : ℝ => c (t + h)) (c t * w) 0 := by
      have heq : (fun h : ℝ => c (t + h)) = fun h => c t * c h := funext fun h => hc_add t h
      rw [heq]
      exact hd0.const_mul (c t)
    have hsub : HasDerivAt (fun x : ℝ => x - t) 1 t := (hasDerivAt_id t).sub_const t
    have hd_shift' : HasDerivAt (fun h : ℝ => c (t + h)) (c t * w) (t - t) := by
      rwa [sub_self]
    have hcomp : HasDerivAt (fun x : ℝ => c (t + (x - t))) ((1 : ℝ) • (c t * w)) t :=
      hd_shift'.scomp (h := fun x : ℝ => x - t) t hsub
    simpa [add_sub_cancel] using hcomp
  have hc_exp : ∀ t : ℝ, c t = Complex.exp (w * t) := by
    let h : ℝ → ℂ := fun t => c t * Complex.exp (-(w * t))
    have hh_deriv : ∀ t : ℝ, HasDerivAt h 0 t := by
      intro t
      have hlin : HasDerivAt (fun x : ℝ => -(w * (x : ℂ))) (-w) t := by
        have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 t := Complex.ofRealCLM.hasDerivAt
        have h2 : HasDerivAt (fun x : ℝ => w * (x : ℂ)) (w * 1) t := h1.const_mul w
        rw [mul_one] at h2
        exact h2.neg
      have hexp : HasDerivAt (fun x : ℝ => Complex.exp (-(w * (x : ℂ))))
          (Complex.exp (-(w * (t : ℂ))) * (-w)) t :=
        (Complex.hasDerivAt_exp (-(w * (t : ℂ)))).comp t hlin
      have hprod := (hc_hasDeriv t).mul hexp
      rw [show c t * w * Complex.exp (-(w * (t : ℂ))) +
        c t * (Complex.exp (-(w * (t : ℂ))) * -w) = 0 by ring] at hprod
      exact hprod
    have hh_const : ∀ t : ℝ, h t = h 0 := fun t =>
      is_const_of_deriv_eq_zero (fun x => (hh_deriv x).differentiableAt)
        (fun x => (hh_deriv x).deriv) t 0
    intro t
    have ht := hh_const t
    simp only [h, hc_zero, Complex.ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, mul_one] at ht
    calc
      c t = c t * Complex.exp (-(w * t)) * Complex.exp (w * t) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = 1 * Complex.exp (w * t) := by rw [ht]
      _ = Complex.exp (w * t) := one_mul _
  -- Purely imaginary w = k * I with k ∈ ℤ and k = ±1
  have hw_re : w.re = 0 := by
    have h1 := hc_norm 1
    rw [hc_exp 1, Complex.ofReal_one, mul_one, Complex.norm_exp, ← Real.exp_zero] at h1
    exact Real.exp_injective h1
  have hw_eq : w = (w.im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [hw_re]
  have hk_int : ∃ m : ℤ, w.im = m := by
    have h2pi := hc_two_pi
    rw [hc_exp (2 * Real.pi), hw_eq, Complex.exp_eq_one_iff] at h2pi
    rcases h2pi with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hm' : ((w.im * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [Complex.ofReal_mul, Complex.ofReal_ofNat] at hm
      push_cast
      linear_combination hm
    have him := congrArg Complex.im hm'
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero] at him
    have hpi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    exact mul_right_cancel₀ hpi_ne him
  rcases hk_int with ⟨m, hm⟩
  have hm_pm : m = 1 ∨ m = -1 := by
    by_cases hm0 : m = 0
    · exfalso
      apply rot_pi_ne_refl
      rw [← hc_eq_one_iff, hc_exp Real.pi, hw_eq, hm, hm0]
      simp
    · by_contra hnot
      push Not at hnot
      have hm_abs : (2 : ℝ) ≤ |(m : ℝ)| := by
        have habs_int : (2 : ℤ) ≤ |m| := by
          rcases le_or_gt 0 m with h | h
          · rw [abs_of_nonneg h]; omega
          · rw [abs_of_neg h]; omega
        exact_mod_cast habs_int
      let t₀ : ℝ := 2 * Real.pi / (m : ℝ)
      have hm_ne : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm0
      have hct₀ : c t₀ = 1 := by
        rw [hc_exp t₀, hw_eq, hm, Complex.ofReal_intCast]
        have harg : (m : ℂ) * Complex.I * (t₀ : ℂ) = 2 * (Real.pi : ℂ) * Complex.I := by
          simp only [t₀, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
            Complex.ofReal_intCast]
          have hmC : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm0
          field_simp [hmC]
        rw [harg, Complex.exp_two_pi_mul_I]
      have hrot_t₀ := (hc_eq_one_iff t₀).mp hct₀
      rw [rot_eq_refl_iff] at hrot_t₀
      have ht₀_abs_pos : 0 < |t₀| := by
        simp only [t₀, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
        positivity
      have ht₀_abs_le : |t₀| ≤ Real.pi := by
        simp only [t₀, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos Real.pi_pos]
        rw [div_le_iff₀ (abs_pos.mpr hm_ne)]
        nlinarith [Real.pi_pos]
      have hcos_lt : Real.cos |t₀| < Real.cos 0 :=
        Real.strictAntiOn_cos ⟨le_refl 0, Real.pi_pos.le⟩ ⟨ht₀_abs_pos.le, ht₀_abs_le⟩ ht₀_abs_pos
      rw [Real.cos_abs, Real.cos_zero] at hcos_lt
      linarith [hrot_t₀.1]
  -- Step 3: Set ε and conclude g commutes with rot and fixes N, S
  let ε : Bool := decide (m = -1)
  have hsplit : f.trans (signReflect ε δ) = f₁.trans (signReflect ε false) := by
    dsimp only [f₁]
    generalize δ = d
    cases ε <;> cases d <;> refine Diffeomorph.ext fun p => ?_ <;> apply S2_ext <;>
      simp [signReflect, sigma_coord0, sigma_coord1, sigma_coord2,
        tau_coord0, tau_coord1, tau_coord2]
  refine ⟨ε, δ, ?_, ?_, ?_⟩
  · intro θ
    rcases hc_conj θ with ⟨β, hβ, hcb⟩
    have hce : c θ = Complex.exp (((if ε then -θ else θ) : ℝ) * Complex.I) := by
      rw [hc_exp θ, hw_eq, hm]
      rcases hm_pm with rfl | rfl
      · simp [ε]; ring_nf
      · simp [ε]; ring_nf
    rw [hce, complex_exp_mul_I_eq_iff] at hcb
    have hrot_eq : rot β = rot (if ε then -θ else θ) :=
      (rot_eq_iff _ _).mpr ⟨hcb.1.symm, hcb.2.symm⟩
    rw [hrot_eq] at hβ
    rw [hsplit]
    have hconj : (signReflect ε false).symm.trans ((rot (if ε then -θ else θ)).trans (signReflect ε false)) =
        rot θ := by
      rw [signReflect_conj_rot]
      cases ε <;> simp
    refine Diffeomorph.ext fun p => ?_
    have h1 := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => signReflect ε false (φ (f₁ p))) hβ
    have h2 := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (signReflect ε false (f₁ p))) hconj
    rw [signReflect_symm] at h2
    have h3 : signReflect ε false (signReflect ε false (f₁ p)) = f₁ p := by
      have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f₁ p)) (signReflect_trans_self ε false)
      simpa using hs
    simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.symm_apply_apply] at h1 h2
    rw [h3] at h2
    exact h2.symm.trans h1.symm
  · rw [hsplit]; simp [hf₁N, signReflect_northPole]
  · rw [hsplit]; simp [hf₁S, signReflect_southPole]

/-! ### Section 3: Analytic Engines (Whitney Even-Function Lemma & Smooth Inverse) -/

private lemma hasDerivAt_integral_pow_mul {δ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (Ioo (-δ) δ)) (k : ℕ) {x₀ : ℝ} (hx₀ : x₀ ∈ Ioo (-δ) δ) :
    HasDerivAt (fun x => ∫ s in (0 : ℝ)..1, s ^ k * H (s * x))
      (∫ s in (0 : ℝ)..1, s ^ (k + 1) * deriv H (s * x₀)) x₀ := by
  have hopen : IsOpen (Ioo (-δ) δ) := isOpen_Ioo
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen x₀ hx₀
  set ε := r / 2 with hε_def
  have hε : 0 < ε := half_pos hr_pos
  have hball_sub : Icc (x₀ - ε) (x₀ + ε) ⊆ Ioo (-δ) δ := by
    intro x hx
    apply hr_sub
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2, hε_def]
  have hmul_mem : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε), ∀ s ∈ Icc (0 : ℝ) 1, s * x ∈ Ioo (-δ) δ := by
    intro x hx s hs
    have hx' := hball_sub hx
    have hδ : 0 < δ := by linarith [hx'.1, hx'.2]
    constructor <;> nlinarith [hx'.1, hx'.2, hs.1, hs.2, hδ]
  have hH_cont : ContinuousOn H (Ioo (-δ) δ) := hH.continuousOn
  have hH'_cont : ContinuousOn (deriv H) (Ioo (-δ) δ) := by
    have h1 : ContDiffOn ℝ ∞ (derivWithin H (Ioo (-δ) δ)) (Ioo (-δ) δ) :=
      hH.derivWithin hopen.uniqueDiffOn (by simp)
    exact h1.continuousOn.congr fun x hx => (derivWithin_of_isOpen hopen hx).symm
  have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => p.2 ^ (k + 1) * deriv H (p.2 * p.1))
      (Icc (x₀ - ε) (x₀ + ε) ×ˢ Icc (0 : ℝ) 1) := by
    refine (continuous_snd.pow (k + 1)).continuousOn.mul ?_
    exact hH'_cont.comp (continuous_snd.mul continuous_fst).continuousOn
      fun p hp => hmul_mem p.1 hp.1 p.2 hp.2
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcont_prod
  have hnhds : Icc (x₀ - ε) (x₀ + ε) ∈ 𝓝 x₀ :=
    Icc_mem_nhds (by linarith) (by linarith)
  have hF_cont : ∀ x ∈ Icc (x₀ - ε) (x₀ + ε),
      ContinuousOn (fun s => s ^ k * H (s * x)) (Icc (0 : ℝ) 1) := fun x hx =>
    (continuous_pow k).continuousOn.mul
      (hH_cont.comp (continuous_id.mul continuous_const).continuousOn fun s hs => hmul_mem x hx s hs)
  have hF'_cont : ContinuousOn (fun s => s ^ (k + 1) * deriv H (s * x₀)) (Icc (0 : ℝ) 1) :=
    (continuous_pow (k + 1)).continuousOn.mul
      (hH'_cont.comp (continuous_id.mul continuous_const).continuousOn fun s hs =>
        hmul_mem x₀ ⟨by linarith, by linarith⟩ s hs)
  have huIoc_sub : uIoc (0 : ℝ) 1 ⊆ Icc 0 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hres := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := MeasureTheory.volume)
    (bound := fun _ => M)
    (F := fun x s => s ^ k * H (s * x))
    (F' := fun x s => s ^ (k + 1) * deriv H (s * x))
    hnhds
    (Filter.Eventually.mono hnhds fun x hx =>
      ((hF_cont x hx).mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont x₀ ⟨by linarith, by linarith⟩).intervalIntegrable_of_Icc zero_le_one)
    ((hF'_cont.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs x hx => hM (x, s) ⟨hx, huIoc_sub hs⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs x hx => by
      have hxs : s * x ∈ Ioo (-δ) δ := hmul_mem x hx s (huIoc_sub hs)
      have hHd : HasDerivAt H (deriv H (s * x)) (s * x) :=
        ((hH.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hxs)).hasDerivAt
      have hlin : HasDerivAt (fun x => s * x) s x := by
        simpa using (hasDerivAt_id x).const_mul s
      have hcomp := (hHd.comp x hlin).const_mul (s ^ k)
      rw [show s ^ (k + 1) * deriv H (s * x) = s ^ k * (deriv H (s * x) * s) by ring]
      exact hcomp)
  exact hres.2

private lemma contDiffOn_integral_pow_mul_nat {δ : ℝ} (n : ℕ) :
    ∀ (k : ℕ) (H : ℝ → ℝ), ContDiffOn ℝ ∞ H (Ioo (-δ) δ) →
      ContDiffOn ℝ n (fun x => ∫ s in (0 : ℝ)..1, s ^ k * H (s * x)) (Ioo (-δ) δ) := by
  induction n with
  | zero =>
    intro k H hH
    rw [Nat.cast_zero, contDiffOn_zero]
    exact fun x hx => (hasDerivAt_integral_pow_mul hH k hx).continuousAt.continuousWithinAt
  | succ n ih =>
    intro k H hH
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin isOpen_Ioo.uniqueDiffOn]
    refine ⟨fun x hx => (hasDerivAt_integral_pow_mul hH k hx).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    have hH' : ContDiffOn ℝ ∞ (deriv H) (Ioo (-δ) δ) := by
      have h1 : ContDiffOn ℝ ∞ (derivWithin H (Ioo (-δ) δ)) (Ioo (-δ) δ) :=
        hH.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)
      exact h1.congr fun x hx => (derivWithin_of_isOpen isOpen_Ioo hx).symm
    refine (ih (k + 1) (deriv H) hH').congr fun x hx => ?_
    rw [derivWithin_of_isOpen isOpen_Ioo hx]
    exact (hasDerivAt_integral_pow_mul hH k hx).deriv

private lemma contDiffOn_integral_mul {δ : ℝ} {H : ℝ → ℝ}
    (hH : ContDiffOn ℝ ∞ H (Ioo (-δ) δ)) :
    ContDiffOn ℝ ∞ (fun x => ∫ s in (0 : ℝ)..1, H (s * x)) (Ioo (-δ) δ) := by
  rw [contDiffOn_infty]
  intro n
  simpa using contDiffOn_integral_pow_mul_nat n 0 H hH

private lemma deriv_even_odd {δ : ℝ} {F : ℝ → ℝ} (hF : ContDiffOn ℝ ∞ F (Ioo (-δ) δ))
    (heven : ∀ x ∈ Ioo (-δ) δ, F (-x) = F x) :
    ∀ x ∈ Ioo (-δ) δ, deriv F (-x) = -deriv F x := by
  intro x hx
  have hneg : -x ∈ Ioo (-δ) δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd : HasDerivAt F (deriv F (-x)) (-x) :=
    ((hF.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hneg)).hasDerivAt
  have hcomp : HasDerivAt (fun t => F (-t)) (-deriv F (-x)) x := by
    simpa [Function.comp_def] using hd.comp x (hasDerivAt_neg x)
  have heq : (fun t => F (-t)) =ᶠ[𝓝 x] F :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) heven
  have hFdx : HasDerivAt F (-deriv F (-x)) x := hcomp.congr_of_eventuallyEq heq.symm
  linarith [hFdx.deriv]

private lemma deriv_odd_even {δ : ℝ} {G : ℝ → ℝ} (hG : ContDiffOn ℝ ∞ G (Ioo (-δ) δ))
    (hodd : ∀ x ∈ Ioo (-δ) δ, G (-x) = -G x) :
    ∀ x ∈ Ioo (-δ) δ, deriv G (-x) = deriv G x := by
  intro x hx
  have hneg : -x ∈ Ioo (-δ) δ := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hd : HasDerivAt G (deriv G (-x)) (-x) :=
    ((hG.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hneg)).hasDerivAt
  have hcomp : HasDerivAt (fun t => G (-t)) (-deriv G (-x)) x := by
    simpa [Function.comp_def] using hd.comp x (hasDerivAt_neg x)
  have heq : (fun t => G (-t)) =ᶠ[𝓝 x] (fun t => -G t) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) hodd
  have hGdx : HasDerivAt (fun t => -G t) (-deriv G (-x)) x := hcomp.congr_of_eventuallyEq heq.symm
  have hGdx2 : HasDerivAt (fun t => -G t) (-deriv G x) x :=
    (((hG.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hx)).hasDerivAt).neg
  linarith [hGdx.unique hGdx2]

private lemma contDiffOn_comp_sqrt_of_even_nat {δ : ℝ} (hδ : 0 < δ) (n : ℕ) :
    ∀ (F : ℝ → ℝ), ContDiffOn ℝ ∞ F (Ioo (-δ) δ) →
      (∀ x ∈ Ioo (-δ) δ, F (-x) = F x) →
      ContDiffOn ℝ n (fun t => F (Real.sqrt t)) (Ico 0 (δ ^ 2)) := by
  induction n with
  | zero =>
    intro F hF _
    rw [Nat.cast_zero, contDiffOn_zero]
    refine hF.continuousOn.comp Real.continuous_sqrt.continuousOn fun t ht => ?_
    have hsq : Real.sqrt t < δ := by
      rw [Real.sqrt_lt' hδ]; exact ht.2
    exact ⟨by linarith [Real.sqrt_nonneg t], hsq⟩
  | succ n ih =>
    intro F hF heven
    have huniq : UniqueDiffOn ℝ (Ico 0 (δ ^ 2)) := uniqueDiffOn_Ico (0 : ℝ) (δ ^ 2)
    rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin huniq]
    have hF' : ContDiffOn ℝ ∞ (deriv F) (Ioo (-δ) δ) :=
      (hF.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)).congr fun x hx =>
        (derivWithin_of_isOpen isOpen_Ioo hx).symm
    have hF'' : ContDiffOn ℝ ∞ (deriv (deriv F)) (Ioo (-δ) δ) :=
      (hF'.derivWithin isOpen_Ioo.uniqueDiffOn (by simp)).congr fun x hx =>
        (derivWithin_of_isOpen isOpen_Ioo hx).symm
    let F₁ : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..1, deriv (deriv F) (s * x)
    have hF₁_smooth : ContDiffOn ℝ ∞ F₁ (Ioo (-δ) δ) := contDiffOn_integral_mul hF''
    have hF₁_even : ∀ x ∈ Ioo (-δ) δ, F₁ (-x) = F₁ x := by
      intro x hx
      dsimp [F₁]
      refine intervalIntegral.integral_congr fun s hs => ?_
      rw [uIcc_of_le zero_le_one] at hs
      have hsx : s * x ∈ Ioo (-δ) δ := ⟨by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ],
        by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ]⟩
      have hodd := deriv_even_odd hF heven
      have heven'' := deriv_odd_even hF' hodd
      rw [show s * -x = -(s * x) by ring]
      exact heven'' (s * x) hsx
    have hF₁_mul : ∀ x ∈ Ioo (-δ) δ, x * F₁ x = deriv F x := by
      intro x hx
      have h0 : deriv F 0 = 0 := by
        have := deriv_even_odd hF heven 0 ⟨by linarith, hδ⟩
        simp at this; linarith
      have hint : ∫ s in (0 : ℝ)..1, x * deriv (deriv F) (s * x) =
          deriv F (1 * x) - deriv F (0 * x) := by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ => deriv F (s * x)) (fun s hs => ?_) ?_
        · rw [uIcc_of_le zero_le_one] at hs
          have hsx : s * x ∈ Ioo (-δ) δ := ⟨by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ],
            by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ]⟩
          have hd := ((hF'.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hsx)).hasDerivAt
          have hlin : HasDerivAt (fun s => s * x) x s := by simpa using (hasDerivAt_id s).mul_const x
          simpa [Function.comp_def, mul_comm] using hd.comp s hlin
        · refine (continuousOn_const.mul (hF''.continuousOn.comp
            (continuous_id.mul continuous_const).continuousOn fun s hs => ?_)).intervalIntegrable_of_Icc zero_le_one
          change s * x ∈ Ioo (-δ) δ
          exact ⟨by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ], by nlinarith [hx.1, hx.2, hs.1, hs.2, hδ]⟩
      rw [intervalIntegral.integral_const_mul] at hint
      simpa [F₁, h0] using hint
    have hderiv : ∀ t ∈ Ico 0 (δ ^ 2),
        HasDerivWithinAt (fun t => F (Real.sqrt t)) (F₁ (Real.sqrt t) / 2) (Ico 0 (δ ^ 2)) t := by
      intro t ht
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · rw [hasDerivWithinAt_iff_tendsto_slope]
        have hF₁_cont0 : ContinuousAt F₁ 0 :=
          hF₁_smooth.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, hδ⟩)
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rw [Metric.continuousAt_iff] at hF₁_cont0
        obtain ⟨η, hη_pos, hη⟩ := hF₁_cont0 (2 * ε) (by linarith)
        refine ⟨min (η ^ 2) (δ ^ 2), lt_min (sq_pos_of_pos hη_pos) (sq_pos_of_pos hδ), fun u hu hdist => ?_⟩
        have hu_pos : 0 < u := lt_of_le_of_ne hu.1.1 (Ne.symm hu.2)
        have hu_lt_δ : u < δ ^ 2 := hu.1.2
        have hru_pos : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu_pos
        have hru_lt_δ : Real.sqrt u < δ := (Real.sqrt_lt' hδ).mpr hu_lt_δ
        have hsub : Icc 0 (Real.sqrt u) ⊆ Ioo (-δ) δ := fun x hx =>
          ⟨by linarith [hx.1], by linarith [hx.2]⟩
        obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope F (deriv F) hru_pos
          (hF.continuousOn.mono hsub)
          (fun x hx => ((hF.differentiableOn (by simp)).differentiableAt
            (isOpen_Ioo.mem_nhds (hsub (Ioo_subset_Icc_self hx)))).hasDerivAt)
          (fun x => x ^ 2) (fun x => 2 * x)
          (continuous_pow 2).continuousOn
          (fun x _ => by simpa using hasDerivAt_pow 2 x)
        have hc_mem : c ∈ Ioo (-δ) δ := hsub (Ioo_subset_Icc_self hc)
        have hmul_c := hF₁_mul c hc_mem
        rw [Real.sq_sqrt hu_pos.le, zero_pow two_ne_zero, sub_zero, ← hmul_c] at hcmvt
        have hslope : slope (fun t => F (Real.sqrt t)) 0 u = F₁ c / 2 := by
          rw [slope_def_field, Real.sqrt_zero, sub_zero]
          have hc0 : c ≠ 0 := hc.1.ne'
          have hu0 : u ≠ 0 := hu_pos.ne'
          have hkey : (F (Real.sqrt u) - F 0) * 2 = u * F₁ c :=
            mul_right_cancel₀ hc0 (by linear_combination -hcmvt)
          field_simp
          linarith
        rw [hslope, Real.sqrt_zero, Real.dist_eq]
        have hdist_u : u < η ^ 2 := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hu_pos] at hdist
          exact lt_of_lt_of_le hdist (min_le_left _ _)
        have hc_lt_η : c < η := lt_trans hc.2 ((Real.sqrt_lt' hη_pos).mpr hdist_u)
        have hc_dist : dist c 0 < η := by
          rw [Real.dist_eq, sub_zero, abs_of_pos hc.1]; exact hc_lt_η
        have hF₁c := hη hc_dist
        rw [Real.dist_eq] at hF₁c
        have : |F₁ c / 2 - F₁ 0 / 2| = |F₁ c - F₁ 0| / 2 := by
          rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      · have hrt_mem : Real.sqrt t ∈ Ioo (-δ) δ :=
          ⟨by linarith [Real.sqrt_nonneg t], (Real.sqrt_lt' hδ).mpr ht.2⟩
        have hFd : HasDerivAt F (deriv F (Real.sqrt t)) (Real.sqrt t) :=
          ((hF.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hrt_mem)).hasDerivAt
        have hsqd : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
          simpa using Real.hasDerivAt_sqrt ht_pos.ne'
        have hcomp := hFd.comp t hsqd
        have hrt0 : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
        have heq : deriv F (Real.sqrt t) * (1 / (2 * Real.sqrt t)) = F₁ (Real.sqrt t) / 2 := by
          rw [← hF₁_mul (Real.sqrt t) hrt_mem]
          field_simp
        rw [heq] at hcomp
        exact hcomp.hasDerivWithinAt
    refine ⟨fun t ht => (hderiv t ht).differentiableWithinAt, by simp, ?_⟩
    refine ((ih F₁ hF₁_smooth hF₁_even).div_const 2).congr fun t ht => ?_
    exact (hderiv t ht).derivWithin (huniq t ht)

private lemma contDiffOn_comp_sqrt_of_even {δ : ℝ} (hδ : 0 < δ) {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ ∞ F (Ioo (-δ) δ)) (heven : ∀ x ∈ Ioo (-δ) δ, F (-x) = F x) :
    ContDiffOn ℝ ∞ (fun t => F (Real.sqrt t)) (Ico 0 (δ ^ 2)) := by
  rw [contDiffOn_infty]
  intro n
  exact contDiffOn_comp_sqrt_of_even_nat hδ n F hF heven

private lemma contDiffOn_Icc_of_cover {f : ℝ → ℝ}
    (hL : ContDiffOn ℝ ∞ f (Ico (-1) 0))
    (hM : ContDiffOn ℝ ∞ f (Ioo (-1) 1))
    (hR : ContDiffOn ℝ ∞ f (Ioc 0 1)) :
    ContDiffOn ℝ ∞ f (Icc (-1) 1) := by
  intro z hz
  by_cases h1 : z < 0
  · exact (hL z ⟨hz.1, h1⟩).mono_of_mem_nhdsWithin
      (mem_nhdsWithin.mpr ⟨Iio 0, isOpen_Iio, h1, fun x hx => ⟨hx.2.1, hx.1⟩⟩)
  · by_cases h2 : 0 < z
    · exact (hR z ⟨h2, hz.2⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioi 0, isOpen_Ioi, h2, fun x hx => ⟨hx.1, hx.2.2⟩⟩)
    · have hz0 : z = 0 := by linarith
      exact (hM z ⟨by linarith, by linarith⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin.mpr ⟨Ioo (-1) 1, isOpen_Ioo, ⟨by linarith, by linarith⟩, fun x hx => hx.1⟩)

private lemma strictMonoOn_Icc_of_continuousOn_injOn {f : ℝ → ℝ}
    (hcont : ContinuousOn f (Icc (-1) 1))
    (hinj : InjOn f (Icc (-1) 1))
    (hEnd : f (-1) < f 1) :
    StrictMonoOn f (Icc (-1) 1) := by
  intro x hx y hy hxy
  by_contra hle
  push Not at hle
  have hlt : f y < f x := lt_of_le_of_ne hle fun heq => hxy.ne' (hinj hy hx heq)
  by_cases hcmp : f (-1) < f y
  · have hmem : f y ∈ Icc (f (-1)) (f x) := ⟨hcmp.le, hlt.le⟩
    have hsub : Icc (-1) x ⊆ Icc (-1) 1 := Icc_subset_Icc_right hx.2
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hx.1 (hcont.mono hsub) hmem
    have hcy : c ≠ y := by linarith [hc.2]
    exact hcy (hinj (hsub hc) hy hfc)
  · push Not at hcmp
    have hy_ne : y ≠ -1 := by linarith [hx.1]
    have hylt : f y < f (-1) := lt_of_le_of_ne hcmp fun heq => hy_ne (hinj hy ⟨le_refl _, by norm_num⟩ heq)
    have hmem : f (-1) ∈ Icc (f y) (f 1) := ⟨hylt.le, hEnd.le⟩
    have hsub : Icc y 1 ⊆ Icc (-1) 1 := Icc_subset_Icc_left hy.1
    obtain ⟨c, hc, hfc⟩ := intermediate_value_Icc hy.2 (hcont.mono hsub) hmem
    have hc_ne : c ≠ -1 := by linarith [hc.1, hx.1]
    exact hc_ne (hinj (hsub hc) ⟨le_refl _, by norm_num⟩ hfc)

private lemma smooth_inverse_Icc {ψ : ℝ → ℝ}
    (hψ : ContDiffOn ℝ ∞ ψ (Icc (-1) 1))
    (hneg : ψ (-1) = -1) (hpos : ψ 1 = 1)
    (hderiv : ∀ z ∈ Icc (-1) 1, 0 < derivWithin ψ (Icc (-1) 1) z) :
    ∃ φ : ℝ → ℝ,
      ContDiffOn ℝ ∞ φ (Icc (-1) 1) ∧
      (∀ z ∈ Icc (-1) 1, φ (ψ z) = z) ∧
      (∀ w ∈ Icc (-1) 1, ψ (φ w) = w) ∧
      (∀ w ∈ Icc (-1) 1, φ w ∈ Icc (-1) 1) := by
  have huniq : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  have hmono : StrictMonoOn ψ (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hψ.continuousOn ?_
    rw [interior_Icc]
    intro z hz
    have hdw := hderiv z (Ioo_subset_Icc_self hz)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] at hdw
  have hmaps : MapsTo ψ (Icc (-1) 1) (Icc (-1) 1) := by
    intro z hz
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hz.1 with rfl | hlt
      · rw [hneg]
      · rw [← hneg]; exact (hmono ⟨le_refl _, by norm_num⟩ hz hlt).le
    · rcases eq_or_lt_of_le hz.2 with rfl | hlt
      · rw [hpos]
      · rw [← hpos]; exact (hmono hz ⟨by norm_num, le_refl _⟩ hlt).le
  have hsurj : SurjOn ψ (Icc (-1) 1) (Icc (-1) 1) := by
    intro w hw
    have hw' : w ∈ Icc (ψ (-1)) (ψ 1) := by rw [hneg, hpos]; exact hw
    exact intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1) hψ.continuousOn hw'
  let e : ↥(Icc (-1 : ℝ) 1) ≃ ↥(Icc (-1 : ℝ) 1) :=
    Equiv.ofBijective (fun z => ⟨ψ z.1, hmaps z.2⟩)
      ⟨fun z₁ z₂ h => Subtype.ext (hmono.injOn z₁.2 z₂.2 (congrArg Subtype.val h)),
       fun w => by rcases hsurj w.2 with ⟨z, hz, hzw⟩; exact ⟨⟨z, hz⟩, Subtype.ext hzw⟩⟩
  have he_cont : Continuous e :=
    (hψ.continuousOn.comp_continuous continuous_subtype_val fun z => z.2).subtype_mk _
  let he_homeo : ↥(Icc (-1 : ℝ) 1) ≃ₜ ↥(Icc (-1 : ℝ) 1) := he_cont.homeoOfEquivCompactToT2
  let φ : ℝ → ℝ := fun w => if hw : w ∈ Icc (-1 : ℝ) 1 then (he_homeo.symm ⟨w, hw⟩).1 else 0
  have hφ_mem : ∀ w ∈ Icc (-1) 1, φ w ∈ Icc (-1) 1 := fun w hw => by
    simp only [φ, dif_pos hw]; exact (he_homeo.symm ⟨w, hw⟩).2
  have hφ_right : ∀ w ∈ Icc (-1) 1, ψ (φ w) = w := fun w hw => by
    simp only [φ, dif_pos hw]
    exact congrArg Subtype.val (he_homeo.apply_symm_apply ⟨w, hw⟩)
  have hφ_left : ∀ z ∈ Icc (-1) 1, φ (ψ z) = z := fun z hz => by
    have h := hmaps hz
    simp only [φ, dif_pos h]
    exact congrArg Subtype.val (he_homeo.symm_apply_apply ⟨z, hz⟩)
  have hφ_cont : ContinuousOn φ (Icc (-1) 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hEq : (Icc (-1 : ℝ) 1).domRestrict φ = Subtype.val ∘ he_homeo.symm := by
      ext ⟨w, hw⟩
      change (if h : w ∈ Icc (-1 : ℝ) 1 then (he_homeo.symm ⟨w, h⟩).1 else 0) = (he_homeo.symm ⟨w, hw⟩).1
      rw [dif_pos hw]
    rw [hEq]
    exact continuous_subtype_val.comp he_homeo.symm.continuous
  have hφ_deriv : ∀ w ∈ Icc (-1) 1,
      HasDerivWithinAt φ ((derivWithin ψ (Icc (-1) 1) (φ w))⁻¹) (Icc (-1) 1) w := by
    intro w hw
    rw [hasDerivWithinAt_iff_tendsto_slope]
    have hψd : HasDerivWithinAt ψ (derivWithin ψ (Icc (-1) 1) (φ w)) (Icc (-1) 1) (φ w) :=
      (hψ.differentiableOn (by simp) (φ w) (hφ_mem w hw)).hasDerivWithinAt
    rw [hasDerivWithinAt_iff_tendsto_slope] at hψd
    have hinv_tendsto : Tendsto (fun z => (slope ψ (φ w) z)⁻¹)
        (𝓝[Icc (-1) 1 \ {φ w}] (φ w)) (𝓝 (derivWithin ψ (Icc (-1) 1) (φ w))⁻¹) :=
      hψd.inv₀ (hderiv (φ w) (hφ_mem w hw)).ne'
    have hφ_tendsto : Tendsto φ (𝓝[Icc (-1) 1 \ {w}] w) (𝓝[Icc (-1) 1 \ {φ w}] (φ w)) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨(hφ_cont w hw).mono sdiff_subset, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with u hu
      refine ⟨hφ_mem u hu.1, fun heq => hu.2 ?_⟩
      simp only [mem_singleton_iff] at heq ⊢
      exact (hφ_right u hu.1).symm.trans (by rw [heq]; exact hφ_right w hw)
    have hcomp := hinv_tendsto.comp hφ_tendsto
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    simp only [Function.comp_def, slope_def_field, hφ_right u hu.1, hφ_right w hw, inv_div]
  have hψ'_smooth : ContDiffOn ℝ ∞ (derivWithin ψ (Icc (-1) 1)) (Icc (-1) 1) :=
    hψ.derivWithin huniq (by simp)
  have hφ_nat : ∀ n : ℕ, ContDiffOn ℝ n φ (Icc (-1) 1) := by
    intro n
    induction n with
    | zero => rw [Nat.cast_zero, contDiffOn_zero]; exact hφ_cont
    | succ n ih =>
      rw [Nat.cast_succ, contDiffOn_succ_iff_derivWithin huniq]
      refine ⟨fun w hw => (hφ_deriv w hw).differentiableWithinAt, by simp, ?_⟩
      have hle : (n : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr le_top
      have hcomp : ContDiffOn ℝ n (fun w => (derivWithin ψ (Icc (-1) 1) (φ w))⁻¹) (Icc (-1) 1) :=
        ((hψ'_smooth.of_le hle).comp ih hφ_mem).inv
          fun w hw => (hderiv (φ w) (hφ_mem w hw)).ne'
      exact hcomp.congr fun w hw => (hφ_deriv w hw).derivWithin (huniq w hw)
  exact ⟨φ, contDiffOn_infty.mpr hφ_nat, hφ_left, hφ_right, hφ_mem⟩

/-! ### Section 4: Pole-Fixing Centralizer `g` Yields `IsPoleFixingData` and `HasFormula` -/

private noncomputable def etaN (t : ℝ) : S2 :=
  ⟨mkR3 (Real.sin t) 0 (Real.cos t), (mem_S2_iff _).mpr (by
    change Real.sin t ^ 2 + 0 ^ 2 + Real.cos t ^ 2 = 1
    linear_combination Real.sin_sq_add_cos_sq t)⟩

private noncomputable def etaS (t : ℝ) : S2 :=
  ⟨mkR3 (Real.sin t) 0 (-Real.cos t), (mem_S2_iff _).mpr (by
    change Real.sin t ^ 2 + 0 ^ 2 + (-Real.cos t) ^ 2 = 1
    linear_combination Real.sin_sq_add_cos_sq t)⟩

private lemma contMDiff_etaN : ContMDiff 𝓘(ℝ, ℝ) (𝓡 2) ∞ etaN := by
  have := finrank_R3
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, R3) ∞ (fun t : ℝ => (etaN t : R3)) :=
    contMDiff_mkR3 Real.contDiff_sin.contMDiff contMDiff_const Real.contDiff_cos.contMDiff
  exact hval.codRestrict_sphere (fun t => (etaN t).2)

private lemma etaN_neg (t : ℝ) : etaN (-t) = rot Real.pi (etaN t) := by
  apply S2_ext
  · change Real.sin (-t) = Real.sin t * Real.cos Real.pi - 0 * Real.sin Real.pi
    rw [Real.sin_neg, Real.cos_pi]; ring
  · change (0 : ℝ) = Real.sin t * Real.sin Real.pi + 0 * Real.cos Real.pi
    rw [Real.sin_pi]; ring
  · change Real.cos (-t) = Real.cos t
    exact Real.cos_neg t

private lemma etaN_zero : etaN 0 = northPole := by
  apply S2_ext <;> simp [etaN, northPole, mkR3_zero, mkR3_one, mkR3_two]

private lemma etaN_pi : etaN Real.pi = southPole := by
  apply S2_ext <;> simp [etaN, southPole, mkR3_zero, mkR3_one, mkR3_two]

private lemma tau_etaN (t : ℝ) : tau (etaN t) = etaS t := by
  apply S2_ext <;> rfl

private lemma etaN_pi_sub (t : ℝ) : etaN (Real.pi - t) = etaS t := by
  apply S2_ext
  · change Real.sin (Real.pi - t) = Real.sin t; exact Real.sin_pi_sub t
  · rfl
  · change Real.cos (Real.pi - t) = -Real.cos t; exact Real.cos_pi_sub t

private noncomputable def extractedA (g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (z : ℝ) : ℝ :=
  if z = 1 then deriv (fun t => (g (etaN t) : R3) 0) 0
  else if z = -1 then deriv (fun t => (g (etaS t) : R3) 0) 0
  else (g (etaN (Real.arccos z)) : R3) 0 / Real.sqrt (1 - z ^ 2)

private noncomputable def extractedB (g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (z : ℝ) : ℝ :=
  if z = 1 then deriv (fun t => (g (etaN t) : R3) 1) 0
  else if z = -1 then deriv (fun t => (g (etaS t) : R3) 1) 0
  else (g (etaN (Real.arccos z)) : R3) 1 / Real.sqrt (1 - z ^ 2)

private noncomputable def extractedPsi (g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (z : ℝ) : ℝ :=
  (g (etaN (Real.arccos z)) : R3) 2

private lemma poleFixing_hasFormula {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hcomm : ∀ θ, g.trans (rot θ) = (rot θ).trans g)
    (hN : g northPole = northPole) (hS : g southPole = southPole) :
    HasFormula g (extractedA g) (extractedB g) (extractedPsi g) := by
  intro p
  set x : ℝ := (p : R3) 0
  set y : ℝ := (p : R3) 1
  set z : ℝ := (p : R3) 2
  have hz_mem : z ∈ Icc (-1 : ℝ) 1 := S2_z_mem p
  by_cases hz1 : z = 1
  · have hpN : p = northPole := eq_northPole_of_z_eq_one hz1
    dsimp only [x, y, z]
    rw [hpN, hN]
    refine ⟨?_, ?_, ?_⟩
    · change (0 : ℝ) = extractedA g 1 * 0 - extractedB g 1 * 0; ring
    · change (0 : ℝ) = extractedB g 1 * 0 + extractedA g 1 * 0; ring
    · change (1 : ℝ) = (g (etaN (Real.arccos 1)) : R3) 2
      rw [Real.arccos_one, etaN_zero, hN]; rfl
  · by_cases hzm1 : z = -1
    · have hpS : p = southPole := eq_southPole_of_z_eq_neg_one hzm1
      dsimp only [x, y, z]
      rw [hpS, hS]
      refine ⟨?_, ?_, ?_⟩
      · change (0 : ℝ) = extractedA g (-1) * 0 - extractedB g (-1) * 0; ring
      · change (0 : ℝ) = extractedB g (-1) * 0 + extractedA g (-1) * 0; ring
      · change (-1 : ℝ) = (g (etaN (Real.arccos (-1))) : R3) 2
        rw [Real.arccos_neg_one, etaN_pi, hS]; rfl
    · have hz_lt1 : z < 1 := lt_of_le_of_ne hz_mem.2 hz1
      have hz_gt : -1 < z := lt_of_le_of_ne hz_mem.1 (Ne.symm hzm1)
      set r : ℝ := Real.sqrt (1 - z ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr (by nlinarith)
      have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
        rw [Real.sq_sqrt (by nlinarith : 0 ≤ 1 - z ^ 2)]
        linarith [S2_norm_sq p]
      let w : ℂ := ⟨x / r, y / r⟩
      have hw_norm : ‖w‖ = 1 := by
        rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]
        dsimp [w]
        have hr0 : r ≠ 0 := hr_pos.ne'
        field_simp
        linarith
      let θ : ℝ := Complex.arg w
      have hcos : Real.cos θ = x / r := by
        have := Complex.cos_arg (show w ≠ 0 by intro h0; rw [h0, norm_zero] at hw_norm; norm_num at hw_norm)
        rw [hw_norm, div_one] at this; exact this
      have hsin : Real.sin θ = y / r := by
        have := Complex.sin_arg w
        rw [hw_norm, div_one] at this; exact this
      have hr0 : r ≠ 0 := hr_pos.ne'
      have hp_eq : rot θ (etaN (Real.arccos z)) = p := by
        apply S2_ext
        · change Real.sin (Real.arccos z) * Real.cos θ - 0 * Real.sin θ = x
          rw [Real.sin_arccos, hcos]
          have hmul : r * (x / r) = x := mul_div_cancel₀ x hr0
          change r * (x / r) - 0 * Real.sin θ = x
          linarith
        · change Real.sin (Real.arccos z) * Real.sin θ + 0 * Real.cos θ = y
          rw [Real.sin_arccos, hsin]
          have hmul : r * (y / r) = y := mul_div_cancel₀ y hr0
          change r * (y / r) + 0 * Real.cos θ = y
          linarith
        · change Real.cos (Real.arccos z) = z
          exact Real.cos_arccos hz_mem.1 hz_mem.2
      have hgp : g p = rot θ (g (etaN (Real.arccos z))) := by
        rw [← hp_eq]
        exact (congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (etaN (Real.arccos z))) (hcomm θ)).symm
      refine ⟨?_, ?_, ?_⟩
      · rw [hgp, rot_coord0, hcos, hsin]
        simp only [extractedA, extractedB, if_neg hz1, if_neg hzm1]
        change (g (etaN (Real.arccos z)) : R3) 0 * (x / r) -
          (g (etaN (Real.arccos z)) : R3) 1 * (y / r) =
          (g (etaN (Real.arccos z)) : R3) 0 / r * x -
          (g (etaN (Real.arccos z)) : R3) 1 / r * y
        ring
      · rw [hgp, rot_coord1, hcos, hsin]
        simp only [extractedA, extractedB, if_neg hz1, if_neg hzm1]
        change (g (etaN (Real.arccos z)) : R3) 0 * (y / r) +
          (g (etaN (Real.arccos z)) : R3) 1 * (x / r) =
          (g (etaN (Real.arccos z)) : R3) 1 / r * x +
          (g (etaN (Real.arccos z)) : R3) 0 / r * y
        ring
      · rw [hgp, rot_coord2]; rfl

private lemma contDiff_deriv_infty {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F) :
    ContDiff ℝ ∞ (deriv F) := by
  rw [← contDiffOn_univ, ← derivWithin_univ]
  exact hF.contDiffOn.derivWithin isOpen_univ.uniqueDiffOn (by simp)

private lemma poleFixing_contDiffOn_Ioc {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hcomm : ∀ θ, g.trans (rot θ) = (rot θ).trans g) :
    ContDiffOn ℝ ∞ (extractedA g) (Ioc 0 1) ∧
    ContDiffOn ℝ ∞ (extractedB g) (Ioc 0 1) ∧
    ContDiffOn ℝ ∞ (extractedPsi g) (Ioc 0 1) := by
  have := finrank_R3
  have hg_eta : ContDiff ℝ ∞ (fun t : ℝ => (g (etaN t) : R3)) :=
    (contMDiff_coe_sphere.comp (g.contMDiff.comp contMDiff_etaN)).contDiff
  let X : ℝ → ℝ := fun t => (g (etaN t) : R3) 0
  let Y : ℝ → ℝ := fun t => (g (etaN t) : R3) 1
  let Z : ℝ → ℝ := fun t => (g (etaN t) : R3) 2
  have hX_smooth : ContDiff ℝ ∞ X := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hg_eta
  have hY_smooth : ContDiff ℝ ∞ Y := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hg_eta
  have hZ_smooth : ContDiff ℝ ∞ Z := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hg_eta
  have hg_neg : ∀ t : ℝ, g (etaN (-t)) = rot Real.pi (g (etaN t)) := fun t => by
    rw [etaN_neg]
    exact (congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (etaN t)) (hcomm Real.pi)).symm
  have hX_odd : ∀ t, X (-t) = -X t := fun t => by
    have h := congrArg (fun p : S2 => (p : R3) 0) (hg_neg t)
    simpa [X, rot_coord0, Real.cos_pi, Real.sin_pi] using h
  have hY_odd : ∀ t, Y (-t) = -Y t := fun t => by
    have h := congrArg (fun p : S2 => (p : R3) 1) (hg_neg t)
    simpa [Y, rot_coord1, Real.cos_pi, Real.sin_pi] using h
  have hZ_even : ∀ t, Z (-t) = Z t := fun t => by
    have h := congrArg (fun p : S2 => (p : R3) 2) (hg_neg t)
    simpa [Z, rot_coord2] using h
  -- Define smooth even quotient functions A_N, B_N on Ioo (-π/2) (π/2)
  let den : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, Real.cos (s * t)
  let numA : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, deriv X (s * t)
  let numB : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..1, deriv Y (s * t)
  have hden_smooth : ContDiffOn ℝ ∞ den (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    contDiffOn_integral_mul Real.contDiff_cos.contDiffOn
  have hnumA_smooth : ContDiffOn ℝ ∞ numA (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    contDiffOn_integral_mul (contDiff_deriv_infty hX_smooth).contDiffOn
  have hnumB_smooth : ContDiffOn ℝ ∞ numB (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    contDiffOn_integral_mul (contDiff_deriv_infty hY_smooth).contDiffOn
  have hden_mul : ∀ t : ℝ, t * den t = Real.sin t := by
    intro t
    have hint : ∫ s in (0 : ℝ)..1, t * Real.cos (s * t) = Real.sin (1 * t) - Real.sin (0 * t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Real.sin (s * t)) (fun s _ => ?_) ?_
      · have hlin : HasDerivAt (fun s : ℝ => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
        simpa [Function.comp_def, mul_comm] using (Real.hasDerivAt_sin (s * t)).comp s hlin
      · exact (continuous_const.mul (Real.continuous_cos.comp (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at hint
    simp [den] at hint ⊢
  have hden_ne : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), den t ≠ 0 := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [den]
    · intro h0
      have hsin : Real.sin t = 0 := by rw [← hden_mul t, h0, mul_zero]
      rcases lt_or_gt_of_ne ht0 with hneg | hpos
      · have : Real.sin (-t) > 0 := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ht.1, Real.pi_pos])
        rw [Real.sin_neg, hsin] at this; linarith
      · have : Real.sin t > 0 := Real.sin_pos_of_pos_of_lt_pi hpos (by linarith [ht.2, Real.pi_pos])
        linarith
  have hnumA_mul : ∀ t : ℝ, t * numA t = X t := by
    intro t
    have hX0 : X 0 = 0 := by have := hX_odd 0; simp at this; linarith
    have hint : ∫ s in (0 : ℝ)..1, t * deriv X (s * t) = X (1 * t) - X (0 * t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => X (s * t)) (fun s _ => ?_) ?_
      · have hlin : HasDerivAt (fun s : ℝ => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
        simpa [Function.comp_def, mul_comm] using ((hX_smooth.differentiable (by simp)) (s * t)).hasDerivAt.comp s hlin
      · exact (continuous_const.mul ((contDiff_deriv_infty hX_smooth).continuous.comp
          (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at hint
    simpa [numA, hX0] using hint
  have hnumB_mul : ∀ t : ℝ, t * numB t = Y t := by
    intro t
    have hY0 : Y 0 = 0 := by have := hY_odd 0; simp at this; linarith
    have hint : ∫ s in (0 : ℝ)..1, t * deriv Y (s * t) = Y (1 * t) - Y (0 * t) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun s : ℝ => Y (s * t)) (fun s _ => ?_) ?_
      · have hlin : HasDerivAt (fun s : ℝ => s * t) t s := by simpa using (hasDerivAt_id s).mul_const t
        simpa [Function.comp_def, mul_comm] using ((hY_smooth.differentiable (by simp)) (s * t)).hasDerivAt.comp s hlin
      · exact (continuous_const.mul ((contDiff_deriv_infty hY_smooth).continuous.comp
          (continuous_id.mul continuous_const))).intervalIntegrable _ _
    rw [intervalIntegral.integral_const_mul] at hint
    simpa [numB, hY0] using hint
  let AN : ℝ → ℝ := fun t => numA t / den t
  let BN : ℝ → ℝ := fun t => numB t / den t
  have hAN_smooth : ContDiffOn ℝ ∞ AN (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hnumA_smooth.div hden_smooth hden_ne
  have hBN_smooth : ContDiffOn ℝ ∞ BN (Ioo (-(Real.pi / 2)) (Real.pi / 2)) :=
    hnumB_smooth.div hden_smooth hden_ne
  have hAN_even : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), AN (-t) = AN t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have h1 : AN t = X t / Real.sin t := by
        dsimp [AN]; rw [← hnumA_mul t, ← hden_mul t]; exact (mul_div_mul_left _ _ ht0).symm
      have h2 : AN (-t) = X (-t) / Real.sin (-t) := by
        dsimp [AN]; rw [← hnumA_mul (-t), ← hden_mul (-t)]; exact (mul_div_mul_left _ _ (neg_ne_zero.mpr ht0)).symm
      rw [h1, h2, hX_odd, Real.sin_neg, neg_div_neg_eq]
  have hBN_even : ∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), BN (-t) = BN t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp
    · have h1 : BN t = Y t / Real.sin t := by
        dsimp [BN]; rw [← hnumB_mul t, ← hden_mul t]; exact (mul_div_mul_left _ _ ht0).symm
      have h2 : BN (-t) = Y (-t) / Real.sin (-t) := by
        dsimp [BN]; rw [← hnumB_mul (-t), ← hden_mul (-t)]; exact (mul_div_mul_left _ _ (neg_ne_zero.mpr ht0)).symm
      rw [h1, h2, hY_odd, Real.sin_neg, neg_div_neg_eq]
  -- Pull back along t = 2 * arcsin u for u ∈ Ioo (-δ) δ with δ = 1 / √2
  set δ : ℝ := 1 / Real.sqrt 2
  have hδ : 0 < δ := by positivity
  have hδ_sq : δ ^ 2 = 1 / 2 := by
    simp only [δ, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hδ_lt_one : δ < 1 := by
    have : (1 : ℝ) < Real.sqrt 2 := by
      rw [Real.lt_sqrt zero_le_one]; norm_num
    exact (div_lt_one (by positivity)).mpr this
  have harcsin_maps : MapsTo (fun u : ℝ => 2 * Real.arcsin u) (Ioo (-δ) δ)
      (Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
    intro u hu
    have hsin4 : Real.sin (Real.pi / 4) = δ := by
      rw [Real.sin_pi_div_four, show δ = 1 / Real.sqrt 2 from rfl]
      have h2 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      exact Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have harcsin_pos : Real.arcsin δ = Real.pi / 4 := by
      rw [← hsin4, Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
    have harcsin_neg : Real.arcsin (-δ) = -(Real.pi / 4) := by
      rw [Real.arcsin_neg, harcsin_pos]
    have hlt1 : Real.arcsin u < Real.pi / 4 := by
      rw [← harcsin_pos]
      exact Real.strictMonoOn_arcsin ⟨by linarith [hu.1], by linarith [hu.2]⟩
        ⟨by linarith, hδ_lt_one.le⟩ hu.2
    have hgt1 : -(Real.pi / 4) < Real.arcsin u := by
      rw [← harcsin_neg]
      exact Real.strictMonoOn_arcsin ⟨by linarith, by linarith⟩
        ⟨by linarith [hu.1], by linarith [hu.2]⟩ hu.1
    constructor <;> linarith
  have harcsin_smooth : ContDiffOn ℝ ∞ (fun u : ℝ => 2 * Real.arcsin u) (Ioo (-δ) δ) :=
    contDiffOn_const.mul (Real.contDiffOn_arcsin.mono fun u hu hmem => by
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> linarith [hu.1, hu.2])
  have hcomp_Ioc : ∀ {K : ℝ → ℝ}, ContDiffOn ℝ ∞ K (Ioo (-(Real.pi / 2)) (Real.pi / 2)) →
      (∀ t ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2), K (-t) = K t) →
      ContDiffOn ℝ ∞ (fun z => K (2 * Real.arcsin (Real.sqrt ((1 - z) / 2)))) (Ioc 0 1) := by
    intro K hK hKeven
    have hF_smooth : ContDiffOn ℝ ∞ (fun u => K (2 * Real.arcsin u)) (Ioo (-δ) δ) :=
      hK.comp harcsin_smooth harcsin_maps
    have hF_even : ∀ u ∈ Ioo (-δ) δ, K (2 * Real.arcsin (-u)) = K (2 * Real.arcsin u) := by
      intro u hu
      rw [Real.arcsin_neg, show 2 * -Real.arcsin u = -(2 * Real.arcsin u) by ring]
      exact hKeven _ (harcsin_maps hu)
    have hW := contDiffOn_comp_sqrt_of_even hδ hF_smooth hF_even
    rw [hδ_sq] at hW
    have haff : ContDiffOn ℝ ∞ (fun z : ℝ => (1 - z) / 2) (Ioc 0 1) :=
      ((contDiff_const.sub contDiff_id).div_const 2).contDiffOn
    exact hW.comp haff fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
  have h2arcsin_eq : ∀ z ∈ Ioc (0 : ℝ) 1, 2 * Real.arcsin (Real.sqrt ((1 - z) / 2)) = Real.arccos z := by
    intro z hz
    set u := Real.sqrt ((1 - z) / 2)
    have hu_sq : u ^ 2 = (1 - z) / 2 := Real.sq_sqrt (by linarith [hz.2])
    have hu_lt : u < δ := by
      rw [show δ = Real.sqrt (1 / 2) by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]]
      exact Real.sqrt_lt_sqrt (by linarith [hz.2]) (by linarith [hz.1])
    have hu_mem : u ∈ Ioo (-δ) δ := ⟨by linarith [Real.sqrt_nonneg ((1 - z) / 2)], hu_lt⟩
    have h2a_mem := harcsin_maps hu_mem
    have h2a_nn : 0 ≤ 2 * Real.arcsin u :=
      mul_nonneg zero_le_two (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _))
    have hcos_eq : Real.cos (2 * Real.arcsin u) = z := by
      rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt (by nlinarith [hu_sq, hz.1, hz.2]), hu_sq]
      ring
    rw [← hcos_eq, Real.arccos_cos h2a_nn (by linarith [h2a_mem.2, Real.pi_pos])]
  refine ⟨?_, ?_, ?_⟩
  · refine (hcomp_Ioc hAN_smooth hAN_even).congr fun z hz => ?_
    rw [h2arcsin_eq z hz]
    by_cases hz1 : z = 1
    · subst hz1
      simp only [extractedA, ↓reduceIte, Real.arccos_one, AN, numA, den, mul_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.cos_zero, div_one]
      rfl
    · have hzm1 : z ≠ -1 := by linarith [hz.1]
      simp only [extractedA, if_neg hz1, if_neg hzm1]
      have ht0 : Real.arccos z ≠ 0 := by
        intro h0
        have := congrArg Real.cos h0
        rw [Real.cos_arccos (by linarith [hz.1]) hz.2, Real.cos_zero] at this
        exact hz1 this
      change X (Real.arccos z) / Real.sqrt (1 - z ^ 2) = numA (Real.arccos z) / den (Real.arccos z)
      rw [← Real.sin_arccos z, ← hnumA_mul (Real.arccos z), ← hden_mul (Real.arccos z)]
      exact mul_div_mul_left _ _ ht0
  · refine (hcomp_Ioc hBN_smooth hBN_even).congr fun z hz => ?_
    rw [h2arcsin_eq z hz]
    by_cases hz1 : z = 1
    · subst hz1
      simp only [extractedB, ↓reduceIte, Real.arccos_one, BN, numB, den, mul_zero,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul, Real.cos_zero, div_one]
      rfl
    · have hzm1 : z ≠ -1 := by linarith [hz.1]
      simp only [extractedB, if_neg hz1, if_neg hzm1]
      have ht0 : Real.arccos z ≠ 0 := by
        intro h0
        have := congrArg Real.cos h0
        rw [Real.cos_arccos (by linarith [hz.1]) hz.2, Real.cos_zero] at this
        exact hz1 this
      change Y (Real.arccos z) / Real.sqrt (1 - z ^ 2) = numB (Real.arccos z) / den (Real.arccos z)
      rw [← Real.sin_arccos z, ← hnumB_mul (Real.arccos z), ← hden_mul (Real.arccos z)]
      exact mul_div_mul_left _ _ ht0
  · refine (hcomp_Ioc hZ_smooth.contDiffOn fun t _ => hZ_even t).congr fun z hz => ?_
    rw [h2arcsin_eq z hz]
    rfl

private lemma poleFixing_contDiffOn_Icc {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hcomm : ∀ θ, g.trans (rot θ) = (rot θ).trans g) :
    ContDiffOn ℝ ∞ (extractedA g) (Icc (-1) 1) ∧
    ContDiffOn ℝ ∞ (extractedB g) (Icc (-1) 1) ∧
    ContDiffOn ℝ ∞ (extractedPsi g) (Icc (-1) 1) := by
  have := finrank_R3
  -- Right half Ioc 0 1 directly
  obtain ⟨hAR, hBR, hPsiR⟩ := poleFixing_contDiffOn_Ioc hcomm
  -- Left half Ico (-1) 0 via g' = tau ∘ g ∘ tau
  let g' : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 := tau.trans (g.trans tau)
  have hcomm' : ∀ θ, g'.trans (rot θ) = (rot θ).trans g' := by
    intro θ
    refine Diffeomorph.ext fun p => ?_
    have htau_rot : ∀ q, tau (rot θ q) = rot θ (tau q) := fun q => by
      apply S2_ext <;> simp [tau_coord0, tau_coord1, tau_coord2, rot_coord0, rot_coord1, rot_coord2]
    have hgc := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (tau p)) (hcomm θ)
    simp only [Diffeomorph.coe_trans, Function.comp_apply] at hgc
    change rot θ (tau (g (tau p))) = tau (g (tau (rot θ p)))
    rw [htau_rot, ← htau_rot, hgc]
  obtain ⟨hAR', hBR', hPsiR'⟩ := poleFixing_contDiffOn_Ioc hcomm'
  have hAL : ContDiffOn ℝ ∞ (extractedA g) (Ico (-1) 0) := by
    have hneg : ContDiffOn ℝ ∞ (fun z => extractedA g' (-z)) (Ico (-1) 0) :=
      hAR'.comp contDiff_neg.contDiffOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    refine hneg.congr fun z hz => ?_
    by_cases hzm1 : z = -1
    · subst hzm1
      have hfn : (fun t => (g' (etaN t) : R3) 0) = fun t => (g (etaS t) : R3) 0 := by
        ext t; change (tau (g (tau (etaN t))) : R3) 0 = (g (etaS t) : R3) 0
        rw [tau_etaN, tau_coord0]
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [extractedA, if_neg hne1, neg_neg, ↓reduceIte, hfn]
    · have hz1 : z ≠ 1 := by linarith [hz.2]
      have hnz1 : -z ≠ 1 := by intro h; apply hzm1; linarith
      have hnzm1 : -z ≠ -1 := by linarith [hz.2]
      simp only [extractedA, if_neg hz1, if_neg hzm1, if_neg hnz1, if_neg hnzm1]
      have harc : Real.arccos z = Real.pi - Real.arccos (-z) := by
        have h := Real.arccos_neg (-z)
        rw [neg_neg] at h; exact h
      rw [harc, etaN_pi_sub, neg_sq]
      change (g (etaS (Real.arccos (-z))) : R3) 0 / Real.sqrt (1 - z ^ 2) =
        (tau (g (tau (etaN (Real.arccos (-z))))) : R3) 0 / Real.sqrt (1 - z ^ 2)
      rw [tau_etaN, tau_coord0]
  have hBL : ContDiffOn ℝ ∞ (extractedB g) (Ico (-1) 0) := by
    have hneg : ContDiffOn ℝ ∞ (fun z => extractedB g' (-z)) (Ico (-1) 0) :=
      hBR'.comp contDiff_neg.contDiffOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩
    refine hneg.congr fun z hz => ?_
    by_cases hzm1 : z = -1
    · subst hzm1
      have hfn : (fun t => (g' (etaN t) : R3) 1) = fun t => (g (etaS t) : R3) 1 := by
        ext t; change (tau (g (tau (etaN t))) : R3) 1 = (g (etaS t) : R3) 1
        rw [tau_etaN, tau_coord1]
      have hne1 : (-1 : ℝ) ≠ 1 := by norm_num
      simp only [extractedB, if_neg hne1, neg_neg, ↓reduceIte, hfn]
    · have hz1 : z ≠ 1 := by linarith [hz.2]
      have hnz1 : -z ≠ 1 := by intro h; apply hzm1; linarith
      have hnzm1 : -z ≠ -1 := by linarith [hz.2]
      simp only [extractedB, if_neg hz1, if_neg hzm1, if_neg hnz1, if_neg hnzm1]
      have harc : Real.arccos z = Real.pi - Real.arccos (-z) := by
        have h := Real.arccos_neg (-z)
        rw [neg_neg] at h; exact h
      rw [harc, etaN_pi_sub, neg_sq]
      change (g (etaS (Real.arccos (-z))) : R3) 1 / Real.sqrt (1 - z ^ 2) =
        (tau (g (tau (etaN (Real.arccos (-z))))) : R3) 1 / Real.sqrt (1 - z ^ 2)
      rw [tau_etaN, tau_coord1]
  have hPsiL : ContDiffOn ℝ ∞ (extractedPsi g) (Ico (-1) 0) := by
    have hneg : ContDiffOn ℝ ∞ (fun z => -extractedPsi g' (-z)) (Ico (-1) 0) :=
      (hPsiR'.comp contDiff_neg.contDiffOn fun z hz => ⟨by linarith [hz.2], by linarith [hz.1]⟩).neg
    refine hneg.congr fun z hz => ?_
    have harc : Real.arccos z = Real.pi - Real.arccos (-z) := by
      have h := Real.arccos_neg (-z)
      rw [neg_neg] at h; exact h
    simp only [extractedPsi]
    rw [harc, etaN_pi_sub]
    change (g (etaS (Real.arccos (-z))) : R3) 2 = -(tau (g (tau (etaN (Real.arccos (-z))))) : R3) 2
    rw [tau_etaN, tau_coord2, neg_neg]
  -- Middle Ioo (-1) 1 via arccos
  have harccos_smooth : ContDiffOn ℝ ∞ Real.arccos (Ioo (-1) 1) := by
    have heq : Real.arccos = fun z => Real.pi / 2 - Real.arcsin z := rfl
    rw [heq]
    exact contDiffOn_const.sub (Real.contDiffOn_arcsin.mono fun z hz hmem => by
      simp only [mem_insert_iff, mem_singleton_iff] at hmem
      rcases hmem with rfl | rfl <;> linarith [hz.1, hz.2])
  have hg_arc : ContDiffOn ℝ ∞ (fun z => (g (etaN (Real.arccos z)) : R3)) (Ioo (-1) 1) :=
    ((contMDiff_coe_sphere.comp (g.contMDiff.comp contMDiff_etaN)).contDiff.contDiffOn.comp
      harccos_smooth (mapsTo_univ _ _))
  have hsin_arc_smooth : ContDiffOn ℝ ∞ (fun z => Real.sin (Real.arccos z)) (Ioo (-1) 1) :=
    Real.contDiff_sin.contDiffOn.comp harccos_smooth (mapsTo_univ _ _)
  have hsin_arc_ne : ∀ z ∈ Ioo (-1 : ℝ) 1, Real.sin (Real.arccos z) ≠ 0 := by
    intro z hz
    rw [Real.sin_arccos]
    exact (Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])).ne'
  have hAM : ContDiffOn ℝ ∞ (extractedA g) (Ioo (-1) 1) := by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp_contDiffOn hg_arc).div
      hsin_arc_smooth hsin_arc_ne).congr fun z hz => ?_
    simp [extractedA, hz.2.ne, hz.1.ne', Real.sin_arccos]
  have hBM : ContDiffOn ℝ ∞ (extractedB g) (Ioo (-1) 1) := by
    refine (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp_contDiffOn hg_arc).div
      hsin_arc_smooth hsin_arc_ne).congr fun z hz => ?_
    simp [extractedB, hz.2.ne, hz.1.ne', Real.sin_arccos]
  have hPsiM : ContDiffOn ℝ ∞ (extractedPsi g) (Ioo (-1) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp_contDiffOn hg_arc
  exact ⟨contDiffOn_Icc_of_cover hAL hAM hAR,
         contDiffOn_Icc_of_cover hBL hBM hBR,
         contDiffOn_Icc_of_cover hPsiL hPsiM hPsiR⟩

private lemma poleFixing_isData {g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    (hcomm : ∀ θ, g.trans (rot θ) = (rot θ).trans g)
    (hN : g northPole = northPole) (hS : g southPole = southPole) :
    IsPoleFixingData (extractedA g) (extractedB g) (extractedPsi g) := by
  obtain ⟨hA, hB, hPsi⟩ := poleFixing_contDiffOn_Icc hcomm
  have hPsi_neg : extractedPsi g (-1) = -1 := by
    rw [extractedPsi, Real.arccos_neg_one, etaN_pi, hS]; rfl
  have hPsi_pos : extractedPsi g 1 = 1 := by
    rw [extractedPsi, Real.arccos_one, etaN_zero, hN]; rfl
  -- Apply same extraction to g.symm to get inverse psi
  have hcomm_symm : ∀ θ, g.symm.trans (rot θ) = (rot θ).trans g.symm := by
    intro θ
    refine Diffeomorph.ext fun p => ?_
    have h := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => g.symm (φ (g.symm p))) (hcomm θ)
    simpa using h.symm
  have hN_symm : g.symm northPole = northPole := by
    conv_lhs => rw [← hN]
    exact g.symm_apply_apply northPole
  have hS_symm : g.symm southPole = southPole := by
    conv_lhs => rw [← hS]
    exact g.symm_apply_apply southPole
  obtain ⟨_, _, hPsi_inv⟩ := poleFixing_contDiffOn_Icc hcomm_symm
  have hform := poleFixing_hasFormula hcomm hN hS
  have hform_symm := poleFixing_hasFormula hcomm_symm hN_symm hS_symm
  have hcomp_id : ∀ z ∈ Icc (-1 : ℝ) 1, extractedPsi g.symm (extractedPsi g z) = z := by
    intro z hz
    have h1 := (hform (etaN (Real.arccos z))).2.2
    have h2 := (hform_symm (g (etaN (Real.arccos z)))).2.2
    have hz_eq : (etaN (Real.arccos z) : R3) 2 = z := Real.cos_arccos hz.1 hz.2
    rw [hz_eq] at h1
    rw [g.symm_apply_apply, hz_eq, h1] at h2
    exact h2.symm
  have hPsi_inj : InjOn (extractedPsi g) (Icc (-1) 1) := by
    intro z₁ hz₁ z₂ hz₂ heq
    rw [← hcomp_id z₁ hz₁, ← hcomp_id z₂ hz₂, heq]
  have hPsi_mono : StrictMonoOn (extractedPsi g) (Icc (-1) 1) :=
    strictMonoOn_Icc_of_continuousOn_injOn hPsi.continuousOn hPsi_inj (by rw [hPsi_neg, hPsi_pos]; norm_num)
  have hPsi_maps : MapsTo (extractedPsi g) (Icc (-1) 1) (Icc (-1) 1) := by
    intro z _
    exact S2_z_mem (g (etaN (Real.arccos z)))
  have hPsi_deriv_pos : ∀ z ∈ Icc (-1 : ℝ) 1, 0 < derivWithin (extractedPsi g) (Icc (-1) 1) z := by
    intro z hz
    have huniq : UniqueDiffOn ℝ (Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
    have hd : HasDerivWithinAt (extractedPsi g) (derivWithin (extractedPsi g) (Icc (-1) 1) z) (Icc (-1) 1) z :=
      (hPsi.differentiableOn (by simp) z hz).hasDerivWithinAt
    have hd_inv : HasDerivWithinAt (extractedPsi g.symm)
        (derivWithin (extractedPsi g.symm) (Icc (-1) 1) (extractedPsi g z)) (Icc (-1) 1) (extractedPsi g z) :=
      (hPsi_inv.differentiableOn (by simp) (extractedPsi g z) (hPsi_maps hz)).hasDerivWithinAt
    have hcomp_d : HasDerivWithinAt (extractedPsi g.symm ∘ extractedPsi g)
        (derivWithin (extractedPsi g.symm) (Icc (-1) 1) (extractedPsi g z) *
          derivWithin (extractedPsi g) (Icc (-1) 1) z) (Icc (-1) 1) z :=
      hd_inv.comp z hd hPsi_maps
    have hid_d : HasDerivWithinAt id
        (derivWithin (extractedPsi g.symm) (Icc (-1) 1) (extractedPsi g z) *
          derivWithin (extractedPsi g) (Icc (-1) 1) z) (Icc (-1) 1) z :=
      hcomp_d.congr (fun u hu => (hcomp_id u hu).symm) (hcomp_id z hz).symm
    have hprod_one : derivWithin (extractedPsi g.symm) (Icc (-1) 1) (extractedPsi g z) *
        derivWithin (extractedPsi g) (Icc (-1) 1) z = 1 :=
      (hid_d.derivWithin (huniq z hz)).symm.trans ((hasDerivWithinAt_id z (Icc (-1) 1)).derivWithin (huniq z hz))
    have hne0 : derivWithin (extractedPsi g) (Icc (-1) 1) z ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hprod_one; norm_num at hprod_one
    have hge0 : 0 ≤ derivWithin (extractedPsi g) (Icc (-1) 1) z := by
      have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd
      have hnebot : (𝓝[Icc (-1 : ℝ) 1 \ {z}] z).NeBot := by
        rw [nhdsWithin_neBot]
        intro s hs
        obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
        by_cases hlt : z < 1
        · have hmin_pos : 0 < min (r / 2) ((1 - z) / 2) :=
            lt_min (half_pos hr_pos) (half_pos (by linarith))
          refine ⟨z + min (r / 2) ((1 - z) / 2), hr_sub ?_, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hmin_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · exact ⟨by linarith [hz.1], by linarith [min_le_right (r / 2) ((1 - z) / 2)]⟩
          · simp [hmin_pos.ne']
        · have hz1 : z = 1 := le_antisymm hz.2 (not_lt.mp hlt)
          subst hz1
          have hmin_pos : 0 < min (r / 2) 1 := lt_min (half_pos hr_pos) zero_lt_one
          refine ⟨1 - min (r / 2) 1, hr_sub ?_, ?_, ?_⟩
          · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hmin_pos]
            exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
          · exact ⟨by linarith [min_le_right (r / 2) (1 : ℝ)], by linarith⟩
          · simp [hmin_pos.ne']
      refine ge_of_tendsto hslope ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      rw [slope_def_field]
      rcases lt_or_gt_of_ne hu.2 with hlt | hgt
      · exact div_nonneg_of_nonpos (sub_nonpos.mpr (hPsi_mono hu.1 hz hlt).le) (sub_nonpos.mpr hlt.le)
      · exact div_nonneg (sub_nonneg.mpr (hPsi_mono hz hu.1 hgt).le) (sub_nonneg.mpr hgt.le)
    exact lt_of_le_of_ne hge0 hne0.symm
  have hsq_eq : ∀ z ∈ Icc (-1 : ℝ) 1,
      (extractedA g z ^ 2 + extractedB g z ^ 2) * (1 - z ^ 2) = 1 - extractedPsi g z ^ 2 := by
    intro z hz
    by_cases hz1 : z = 1
    · subst hz1; rw [hPsi_pos]; ring
    · by_cases hzm1 : z = -1
      · subst hzm1; rw [hPsi_neg]; ring
      · have hpos : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2, lt_of_le_of_ne hz.2 hz1, lt_of_le_of_ne hz.1 (Ne.symm hzm1)]
        simp only [extractedA, extractedB, extractedPsi, if_neg hz1, if_neg hzm1]
        have hsn := S2_norm_sq (g (etaN (Real.arccos z)))
        have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt hpos.le
        have hne : 1 - z ^ 2 ≠ 0 := hpos.ne'
        rw [div_pow, div_pow, hsq]
        field_simp
        linarith
  exact ⟨hA, hB, hPsi, hPsi_neg, hPsi_pos, hPsi_deriv_pos, hsq_eq⟩

/-! ### Section 5: Converse Construction (Part 2) and Uniqueness (Part 1, 2, 3) -/

private lemma neBot_nhdsWithin_Ioo_one : (𝓝[Ioo (-1 : ℝ) 1] 1).NeBot := by
  rw [nhdsWithin_neBot]
  intro s hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hmin : 0 < min (r / 2) 1 := lt_min (half_pos hr_pos) zero_lt_one
  refine ⟨1 - min (r / 2) 1, hr_sub ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hmin]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact ⟨by linarith [min_le_right (r / 2) (1 : ℝ)], by linarith⟩

private lemma neBot_nhdsWithin_Ioo_neg_one : (𝓝[Ioo (-1 : ℝ) 1] (-1)).NeBot := by
  rw [nhdsWithin_neBot]
  intro s hs
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hs
  have hmin : 0 < min (r / 2) 1 := lt_min (half_pos hr_pos) zero_lt_one
  refine ⟨-1 + min (r / 2) 1, hr_sub ?_, ?_⟩
  · rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos hmin]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  · exact ⟨by linarith, by linarith [min_le_right (r / 2) (1 : ℝ)]⟩

private lemma ab_sq_pos_of_isPoleFixingData {a b ψ : ℝ → ℝ} (hdata : IsPoleFixingData a b ψ) :
    ∀ z ∈ Icc (-1 : ℝ) 1, 0 < a z ^ 2 + b z ^ 2 := by
  rcases hdata with ⟨hA, hB, hPsi, hneg, hpos, hderiv, hsq⟩
  have hmono : StrictMonoOn ψ (Icc (-1) 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc (-1) 1) hPsi.continuousOn ?_
    rw [interior_Icc]
    intro z hz
    have hdw := hderiv z (Ioo_subset_Icc_self hz)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hz.1 hz.2)] at hdw
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    have hlim_lhs : Tendsto (fun u => a u ^ 2 + b u ^ 2) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 (a 1 ^ 2 + b 1 ^ 2)) :=
      (((hA.continuousOn 1 hz).pow 2).add ((hB.continuousOn 1 hz).pow 2)).mono Ioo_subset_Icc_self
    have hψd : HasDerivWithinAt ψ (derivWithin ψ (Icc (-1) 1) 1) (Icc (-1) 1) 1 :=
      (hPsi.differentiableOn (by simp) 1 hz).hasDerivWithinAt
    have hslope : Tendsto (slope ψ 1) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 (derivWithin ψ (Icc (-1) 1) 1)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hψd).mono_left
        (nhdsWithin_mono 1 fun u hu => ⟨Ioo_subset_Icc_self hu, hu.2.ne⟩)
    have hfrac : Tendsto (fun u => (1 + ψ u) / (1 + u)) (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 ((1 + ψ 1) / (1 + 1))) :=
      (tendsto_const_nhds.add ((hPsi.continuousOn 1 hz).mono Ioo_subset_Icc_self)).div
        (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) (by norm_num)
    have hlim_rhs : Tendsto (fun u => slope ψ 1 u * ((1 + ψ u) / (1 + u))) (𝓝[Ioo (-1 : ℝ) 1] 1)
        (𝓝 (derivWithin ψ (Icc (-1) 1) 1)) := by
      have hm := hslope.mul hfrac
      rw [hpos] at hm
      simpa using hm
    have heq : (fun u => a u ^ 2 + b u ^ 2) =ᶠ[𝓝[Ioo (-1 : ℝ) 1] 1]
        (fun u => slope ψ 1 u * ((1 + ψ u) / (1 + u))) := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      have h1 : (a u ^ 2 + b u ^ 2) * (1 - u ^ 2) = 1 - ψ u ^ 2 := hsq u (Ioo_subset_Icc_self hu)
      rw [slope_def_field, hpos]
      have hu1 : u - 1 ≠ 0 := sub_ne_zero.mpr hu.2.ne
      have hu2 : 1 + u ≠ 0 := by linarith [hu.1]
      field_simp
      linear_combination -h1
    have := neBot_nhdsWithin_Ioo_one
    have hval := tendsto_nhds_unique (hlim_lhs.congr' heq) hlim_rhs
    rw [hval]
    exact hderiv 1 hz
  · by_cases hzm1 : z = -1
    · subst hzm1
      have hlim_lhs : Tendsto (fun u => a u ^ 2 + b u ^ 2) (𝓝[Ioo (-1 : ℝ) 1] (-1))
          (𝓝 (a (-1) ^ 2 + b (-1) ^ 2)) :=
        (((hA.continuousOn (-1) hz).pow 2).add ((hB.continuousOn (-1) hz).pow 2)).mono Ioo_subset_Icc_self
      have hψd : HasDerivWithinAt ψ (derivWithin ψ (Icc (-1) 1) (-1)) (Icc (-1) 1) (-1) :=
        (hPsi.differentiableOn (by simp) (-1) hz).hasDerivWithinAt
      have hslope : Tendsto (slope ψ (-1)) (𝓝[Ioo (-1 : ℝ) 1] (-1))
          (𝓝 (derivWithin ψ (Icc (-1) 1) (-1))) :=
        (hasDerivWithinAt_iff_tendsto_slope.mp hψd).mono_left
          (nhdsWithin_mono (-1) fun u hu => ⟨Ioo_subset_Icc_self hu, hu.1.ne'⟩)
      have hfrac : Tendsto (fun u => (1 - ψ u) / (1 - u)) (𝓝[Ioo (-1 : ℝ) 1] (-1))
          (𝓝 ((1 - ψ (-1)) / (1 - (-1)))) :=
        (tendsto_const_nhds.sub ((hPsi.continuousOn (-1) hz).mono Ioo_subset_Icc_self)).div
          (tendsto_const_nhds.sub (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id)) (by norm_num)
      have hlim_rhs : Tendsto (fun u => slope ψ (-1) u * ((1 - ψ u) / (1 - u))) (𝓝[Ioo (-1 : ℝ) 1] (-1))
          (𝓝 (derivWithin ψ (Icc (-1) 1) (-1))) := by
        have hm := hslope.mul hfrac
        rw [hneg] at hm
        simpa using hm
      have heq : (fun u => a u ^ 2 + b u ^ 2) =ᶠ[𝓝[Ioo (-1 : ℝ) 1] (-1)]
          (fun u => slope ψ (-1) u * ((1 - ψ u) / (1 - u))) := by
        filter_upwards [self_mem_nhdsWithin] with u hu
        have h1 : (a u ^ 2 + b u ^ 2) * (1 - u ^ 2) = 1 - ψ u ^ 2 := hsq u (Ioo_subset_Icc_self hu)
        rw [slope_def_field, hneg]
        have hu1 : u - -1 ≠ 0 := by linarith [hu.1]
        have hu2 : 1 - u ≠ 0 := by linarith [hu.2]
        field_simp
        linear_combination h1
      have := neBot_nhdsWithin_Ioo_neg_one
      have hval := tendsto_nhds_unique (hlim_lhs.congr' heq) hlim_rhs
      rw [hval]
      exact hderiv (-1) hz
    · have hz_lt : z < 1 := lt_of_le_of_ne hz.2 hz1
      have hz_gt : -1 < z := lt_of_le_of_ne hz.1 (Ne.symm hzm1)
      have hψ_lt : ψ z < 1 := by rw [← hpos]; exact hmono hz ⟨by norm_num, le_refl _⟩ hz_lt
      have hψ_gt : -1 < ψ z := by rw [← hneg]; exact hmono ⟨le_refl _, by norm_num⟩ hz hz_gt
      have h1 : 0 < 1 - z ^ 2 := by nlinarith
      have h2 : 0 < 1 - ψ z ^ 2 := by nlinarith
      have heq := hsq z hz
      nlinarith

private lemma contMDiff_of_formula_S2 {a b ψ : ℝ → ℝ}
    (hA : ContDiffOn ℝ ∞ a (Icc (-1) 1))
    (hB : ContDiffOn ℝ ∞ b (Icc (-1) 1))
    (hPsi : ContDiffOn ℝ ∞ ψ (Icc (-1) 1))
    (hsq : ∀ z ∈ Icc (-1 : ℝ) 1, (a z ^ 2 + b z ^ 2) * (1 - z ^ 2) = 1 - ψ z ^ 2) :
    let G : S2 → S2 := fun p =>
      ⟨mkR3 (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1)
            (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1)
            (ψ ((p : R3) 2)),
        (mem_S2_iff _).mpr (by
          change (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1) ^ 2 +
            (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1) ^ 2 +
            ψ ((p : R3) 2) ^ 2 = 1
          have h1 := hsq ((p : R3) 2) (S2_z_mem p)
          have h2 := S2_norm_sq p
          linear_combination h1 + (a ((p : R3) 2) ^ 2 + b ((p : R3) 2) ^ 2) * h2)⟩
    ContMDiff (𝓡 2) (𝓡 2) ∞ G := by
  have := finrank_R3
  have hx : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => (p : R3) 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hy : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => (p : R3) 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have hz : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => (p : R3) 2) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp contMDiff_coe_sphere
  have haz : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => a ((p : R3) 2)) :=
    hA.contMDiffOn.comp_contMDiff hz S2_z_mem
  have hbz : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => b ((p : R3) 2)) :=
    hB.contMDiffOn.comp_contMDiff hz S2_z_mem
  have hψz : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun p : S2 => ψ ((p : R3) 2)) :=
    hPsi.contMDiffOn.comp_contMDiff hz S2_z_mem
  have hval : ContMDiff (𝓡 2) 𝓘(ℝ, R3) ∞
      (fun p : S2 => mkR3 (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1)
                          (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1)
                          (ψ ((p : R3) 2))) :=
    contMDiff_mkR3 ((haz.mul hx).sub (hbz.mul hy)) ((hbz.mul hx).add (haz.mul hy)) hψz
  exact hval.codRestrict_sphere _

private lemma build_poleFixing_diffeo {a b ψ : ℝ → ℝ} (hdata : IsPoleFixingData a b ψ) :
    ∃ g : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2, HasFormula g a b ψ := by
  have hab_pos := ab_sq_pos_of_isPoleFixingData hdata
  rcases hdata with ⟨hA, hB, hPsi, hneg, hpos, hderiv, hsq⟩
  obtain ⟨φ, hφ_smooth, hφ_left, hφ_right, hφ_mem⟩ := smooth_inverse_Icc hPsi hneg hpos hderiv
  let a' : ℝ → ℝ := fun w => a (φ w) / (a (φ w) ^ 2 + b (φ w) ^ 2)
  let b' : ℝ → ℝ := fun w => -b (φ w) / (a (φ w) ^ 2 + b (φ w) ^ 2)
  have hden_ne : ∀ w ∈ Icc (-1 : ℝ) 1, a (φ w) ^ 2 + b (φ w) ^ 2 ≠ 0 :=
    fun w hw => (hab_pos (φ w) (hφ_mem w hw)).ne'
  have hA' : ContDiffOn ℝ ∞ a' (Icc (-1) 1) :=
    (hA.comp hφ_smooth hφ_mem).div (((hA.comp hφ_smooth hφ_mem).pow 2).add ((hB.comp hφ_smooth hφ_mem).pow 2)) hden_ne
  have hB' : ContDiffOn ℝ ∞ b' (Icc (-1) 1) :=
    (hB.comp hφ_smooth hφ_mem).neg.div (((hA.comp hφ_smooth hφ_mem).pow 2).add ((hB.comp hφ_smooth hφ_mem).pow 2)) hden_ne
  have hsq' : ∀ w ∈ Icc (-1 : ℝ) 1, (a' w ^ 2 + b' w ^ 2) * (1 - w ^ 2) = 1 - φ w ^ 2 := by
    intro w hw
    have h1 := hsq (φ w) (hφ_mem w hw)
    rw [hφ_right w hw] at h1
    have hd : a (φ w) ^ 2 + b (φ w) ^ 2 ≠ 0 := hden_ne w hw
    dsimp [a', b']
    field_simp
    linear_combination -h1
  let G : S2 → S2 := fun p =>
    ⟨mkR3 (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1)
          (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1)
          (ψ ((p : R3) 2)),
      (mem_S2_iff _).mpr (by
        change (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1) ^ 2 +
          (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1) ^ 2 +
          ψ ((p : R3) 2) ^ 2 = 1
        have h1 := hsq ((p : R3) 2) (S2_z_mem p)
        have h2 := S2_norm_sq p
        linear_combination h1 + (a ((p : R3) 2) ^ 2 + b ((p : R3) 2) ^ 2) * h2)⟩
  let Ginv : S2 → S2 := fun p =>
    ⟨mkR3 (a' ((p : R3) 2) * (p : R3) 0 - b' ((p : R3) 2) * (p : R3) 1)
          (b' ((p : R3) 2) * (p : R3) 0 + a' ((p : R3) 2) * (p : R3) 1)
          (φ ((p : R3) 2)),
      (mem_S2_iff _).mpr (by
        change (a' ((p : R3) 2) * (p : R3) 0 - b' ((p : R3) 2) * (p : R3) 1) ^ 2 +
          (b' ((p : R3) 2) * (p : R3) 0 + a' ((p : R3) 2) * (p : R3) 1) ^ 2 +
          φ ((p : R3) 2) ^ 2 = 1
        have h1 := hsq' ((p : R3) 2) (S2_z_mem p)
        have h2 := S2_norm_sq p
        linear_combination h1 + (a' ((p : R3) 2) ^ 2 + b' ((p : R3) 2) ^ 2) * h2)⟩
  refine ⟨{
    toFun := G
    invFun := Ginv
    left_inv := fun p => by
      have hz := S2_z_mem p
      have hφψ := hφ_left ((p : R3) 2) hz
      have hd : a ((p : R3) 2) ^ 2 + b ((p : R3) 2) ^ 2 ≠ 0 := (hab_pos _ hz).ne'
      apply S2_ext
      · change a' (ψ ((p : R3) 2)) * (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1) -
          b' (ψ ((p : R3) 2)) * (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1) = (p : R3) 0
        simp only [a', b', hφψ]
        field_simp
        ring
      · change b' (ψ ((p : R3) 2)) * (a ((p : R3) 2) * (p : R3) 0 - b ((p : R3) 2) * (p : R3) 1) +
          a' (ψ ((p : R3) 2)) * (b ((p : R3) 2) * (p : R3) 0 + a ((p : R3) 2) * (p : R3) 1) = (p : R3) 1
        simp only [a', b', hφψ]
        field_simp
        ring
      · change φ (ψ ((p : R3) 2)) = (p : R3) 2
        exact hφψ
    right_inv := fun p => by
      have hw := S2_z_mem p
      have hψφ := hφ_right ((p : R3) 2) hw
      have hd : a (φ ((p : R3) 2)) ^ 2 + b (φ ((p : R3) 2)) ^ 2 ≠ 0 := hden_ne _ hw
      apply S2_ext
      · change a (φ ((p : R3) 2)) * (a' ((p : R3) 2) * (p : R3) 0 - b' ((p : R3) 2) * (p : R3) 1) -
          b (φ ((p : R3) 2)) * (b' ((p : R3) 2) * (p : R3) 0 + a' ((p : R3) 2) * (p : R3) 1) = (p : R3) 0
        simp only [a', b']
        field_simp
        ring
      · change b (φ ((p : R3) 2)) * (a' ((p : R3) 2) * (p : R3) 0 - b' ((p : R3) 2) * (p : R3) 1) +
          a (φ ((p : R3) 2)) * (b' ((p : R3) 2) * (p : R3) 0 + a' ((p : R3) 2) * (p : R3) 1) = (p : R3) 1
        simp only [a', b']
        field_simp
        ring
      · change ψ (φ ((p : R3) 2)) = (p : R3) 2
        exact hψφ
    contMDiff_toFun := contMDiff_of_formula_S2 hA hB hPsi hsq
    contMDiff_invFun := contMDiff_of_formula_S2 hA' hB' hφ_smooth hsq'
  }, fun p => ⟨rfl, rfl, rfl⟩⟩

private lemma sign_unique {f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2}
    {s₁ s₂ : Bool × Bool} {a₁ b₁ ψ₁ a₂ b₂ ψ₂ : ℝ → ℝ}
    (hd₁ : IsPoleFixingData a₁ b₁ ψ₁) (hd₂ : IsPoleFixingData a₂ b₂ ψ₂)
    (hf₁ : HasFormula (f.trans (signReflect s₁.1 s₁.2)) a₁ b₁ ψ₁)
    (hf₂ : HasFormula (f.trans (signReflect s₂.1 s₂.2)) a₂ b₂ ψ₂) :
    s₁ = s₂ := by
  have hN₁ : (f.trans (signReflect s₁.1 s₁.2)) northPole = northPole := by
    apply eq_northPole_of_z_eq_one
    rw [(hf₁ northPole).2.2]
    exact hd₁.2.2.2.2.1
  have hN₂ : (f.trans (signReflect s₂.1 s₂.2)) northPole = northPole := by
    apply eq_northPole_of_z_eq_one
    rw [(hf₂ northPole).2.2]
    exact hd₂.2.2.2.2.1
  have hδ : s₁.2 = s₂.2 := by
    have h1 : f northPole = if s₁.2 then southPole else northPole := by
      have := congrArg (fun p => signReflect s₁.1 s₁.2 p) hN₁
      have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f northPole)) (signReflect_trans_self s₁.1 s₁.2)
      simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_refl, id_eq] at this hs
      rw [hs, signReflect_northPole] at this
      exact this
    have h2 : f northPole = if s₂.2 then southPole else northPole := by
      have := congrArg (fun p => signReflect s₂.1 s₂.2 p) hN₂
      have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f northPole)) (signReflect_trans_self s₂.1 s₂.2)
      simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_refl, id_eq] at this hs
      rw [hs, signReflect_northPole] at this
      exact this
    cases hs₁ : s₁.2 <;> cases hs₂ : s₂.2
    · rfl
    · rw [hs₁] at h1; rw [hs₂] at h2; exfalso; exact northPole_ne_southPole (h1.symm.trans h2)
    · rw [hs₁] at h1; rw [hs₂] at h2; exfalso; exact northPole_ne_southPole (h2.symm.trans h1)
    · rfl
  have hc₁ := comm_of_hasFormula hf₁ (Real.pi / 2)
  have hc₂ := comm_of_hasFormula hf₂ (Real.pi / 2)
  have hconj_eq : ∀ (s : Bool × Bool),
      (f.trans (signReflect s.1 s.2)).trans (rot (Real.pi / 2)) =
        (rot (Real.pi / 2)).trans (f.trans (signReflect s.1 s.2)) →
      f.symm.trans ((rot (Real.pi / 2)).trans f) = rot (if s.1 then -(Real.pi / 2) else Real.pi / 2) := by
    intro s hc
    have hr := signReflect_conj_rot s.1 s.2 (Real.pi / 2)
    rw [signReflect_symm] at hr
    refine Diffeomorph.ext fun p => ?_
    have h1 := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => signReflect s.1 s.2 (φ (f.symm p))) hc
    have h2 := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ p) hr
    have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f (rot (Real.pi / 2) (f.symm p)))) (signReflect_trans_self s.1 s.2)
    simp only [Diffeomorph.coe_trans, Function.comp_apply, Diffeomorph.coe_refl, id_eq,
      Diffeomorph.apply_symm_apply] at h1 h2 hs
    rw [hs] at h1
    exact h1.symm.trans h2
  have hrot_eq := (hconj_eq s₁ hc₁).symm.trans (hconj_eq s₂ hc₂)
  have hε : s₁.1 = s₂.1 := by
    cases hs₁ : s₁.1 <;> cases hs₂ : s₂.1
    · rfl
    · rw [hs₁, hs₂] at hrot_eq
      simp only [Bool.false_eq_true, ↓reduceIte, rot_eq_iff, Real.sin_neg, Real.sin_pi_div_two] at hrot_eq
      linarith [hrot_eq.2]
    · rw [hs₁, hs₂] at hrot_eq
      simp only [Bool.false_eq_true, ↓reduceIte, rot_eq_iff, Real.sin_neg, Real.sin_pi_div_two] at hrot_eq
      linarith [hrot_eq.2]
    · rfl
  exact Prod.ext hε hδ

private lemma eqOn_Icc_of_eqOn_Ioo {f₁ f₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn f₁ (Icc (-1) 1)) (hc₂ : ContinuousOn f₂ (Icc (-1) 1))
    (heq : EqOn f₁ f₂ (Ioo (-1) 1)) :
    EqOn f₁ f₂ (Icc (-1) 1) := by
  intro z hz
  by_cases hz1 : z = 1
  · subst hz1
    have := neBot_nhdsWithin_Ioo_one
    have ht1 : Tendsto f₁ (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 (f₁ 1)) := (hc₁ 1 hz).mono Ioo_subset_Icc_self
    have ht2 : Tendsto f₂ (𝓝[Ioo (-1 : ℝ) 1] 1) (𝓝 (f₂ 1)) := (hc₂ 1 hz).mono Ioo_subset_Icc_self
    exact tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => (heq hu).symm))
  · by_cases hzm1 : z = -1
    · subst hzm1
      have := neBot_nhdsWithin_Ioo_neg_one
      have ht1 : Tendsto f₁ (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 (f₁ (-1))) := (hc₁ (-1) hz).mono Ioo_subset_Icc_self
      have ht2 : Tendsto f₂ (𝓝[Ioo (-1 : ℝ) 1] (-1)) (𝓝 (f₂ (-1))) := (hc₂ (-1) hz).mono Ioo_subset_Icc_self
      exact tendsto_nhds_unique ht1 (ht2.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun u hu => (heq hu).symm))
    · exact heq ⟨lt_of_le_of_ne hz.1 (Ne.symm hzm1), lt_of_le_of_ne hz.2 hz1⟩

private lemma data_unique {a₁ b₁ ψ₁ a₂ b₂ ψ₂ : ℝ → ℝ} {g : S2 → S2}
    (hd₁ : IsPoleFixingData a₁ b₁ ψ₁) (hd₂ : IsPoleFixingData a₂ b₂ ψ₂)
    (hf₁ : HasFormula g a₁ b₁ ψ₁) (hf₂ : HasFormula g a₂ b₂ ψ₂) :
    ∀ z ∈ Icc (-1 : ℝ) 1, a₁ z = a₂ z ∧ b₁ z = b₂ z ∧ ψ₁ z = ψ₂ z := by
  have hψ_eq : ∀ z ∈ Icc (-1 : ℝ) 1, ψ₁ z = ψ₂ z := by
    intro z hz
    have h1 := (hf₁ (etaN (Real.arccos z))).2.2
    have h2 := (hf₂ (etaN (Real.arccos z))).2.2
    have hcos : (etaN (Real.arccos z) : R3) 2 = z := Real.cos_arccos hz.1 hz.2
    rw [hcos] at h1 h2
    exact h1.symm.trans h2
  have ha_Ioo : EqOn a₁ a₂ (Ioo (-1 : ℝ) 1) := by
    intro z hz
    have h1 := (hf₁ (etaN (Real.arccos z))).1
    have h2 := (hf₂ (etaN (Real.arccos z))).1
    have hcos : (etaN (Real.arccos z) : R3) 2 = z := Real.cos_arccos hz.1.le hz.2.le
    have hsin : (etaN (Real.arccos z) : R3) 0 = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
    have hy0 : (etaN (Real.arccos z) : R3) 1 = 0 := rfl
    rw [hcos, hsin, hy0, mul_zero, sub_zero] at h1 h2
    have hr : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])).ne'
    exact mul_right_cancel₀ hr (h1.symm.trans h2)
  have hb_Ioo : EqOn b₁ b₂ (Ioo (-1 : ℝ) 1) := by
    intro z hz
    have h1 := (hf₁ (etaN (Real.arccos z))).2.1
    have h2 := (hf₂ (etaN (Real.arccos z))).2.1
    have hcos : (etaN (Real.arccos z) : R3) 2 = z := Real.cos_arccos hz.1.le hz.2.le
    have hsin : (etaN (Real.arccos z) : R3) 0 = Real.sqrt (1 - z ^ 2) := Real.sin_arccos z
    have hy0 : (etaN (Real.arccos z) : R3) 1 = 0 := rfl
    rw [hcos, hsin, hy0, mul_zero, add_zero] at h1 h2
    have hr : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith [hz.1, hz.2])).ne'
    exact mul_right_cancel₀ hr (h1.symm.trans h2)
  have ha_Icc : EqOn a₁ a₂ (Icc (-1 : ℝ) 1) :=
    eqOn_Icc_of_eqOn_Ioo hd₁.1.continuousOn hd₂.1.continuousOn ha_Ioo
  have hb_Icc : EqOn b₁ b₂ (Icc (-1 : ℝ) 1) :=
    eqOn_Icc_of_eqOn_Ioo hd₁.2.1.continuousOn hd₂.2.1.continuousOn hb_Ioo
  intro z hz
  exact ⟨ha_Icc hz, hb_Icc hz, hψ_eq z hz⟩

end OMA_mo_72930_Proof

open OMA.S_mo_72930 OMA_mo_72930_Proof

theorem OMA.solution : type_of% @OMA.S_mo_72930.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Exact classification of normalizer elements
    intro f
    constructor
    · intro hf
      obtain ⟨ε, δ, hcomm, hN, hS⟩ := normalizesSO2_reduce hf
      refine ⟨(ε, δ), ⟨extractedA _, extractedB _, extractedPsi _,
        poleFixing_isData hcomm hN hS, poleFixing_hasFormula hcomm hN hS⟩, ?_⟩
      rintro s' ⟨a', b', ψ', hd', hf'⟩
      exact sign_unique hd' (poleFixing_isData hcomm hN hS) hf' (poleFixing_hasFormula hcomm hN hS)
    · rintro ⟨s, ⟨a, b, ψ, _, hform⟩, _⟩
      have hcomm := comm_of_hasFormula hform
      have hg_norm : normalizesSO2 (f.trans (signReflect s.1 s.2)) := normalizesSO2_of_comm hcomm
      have hf_eq : f = (f.trans (signReflect s.1 s.2)).trans (signReflect s.1 s.2) := by
        refine Diffeomorph.ext fun p => ?_
        have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f p)) (signReflect_trans_self s.1 s.2)
        simpa using hs.symm
      rw [hf_eq]
      exact normalizesSO2_trans hg_norm (normalizesSO2_signReflect s.1 s.2)
  · -- Part 2: Realizability and uniqueness of f for every admissible (ε, δ, a, b, ψ)
    intro ε δ a b ψ hdata
    obtain ⟨g, hform⟩ := build_poleFixing_diffeo hdata
    let f : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 := g.trans (signReflect ε δ)
    have hfg : f.trans (signReflect ε δ) = g := by
      refine Diffeomorph.ext fun p => ?_
      have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (g p)) (signReflect_trans_self ε δ)
      simpa [f] using hs
    have hf_norm : normalizesSO2 f :=
      normalizesSO2_trans (normalizesSO2_of_comm (comm_of_hasFormula hform))
        (normalizesSO2_signReflect ε δ)
    refine ⟨f, ⟨hf_norm, by rwa [hfg]⟩, ?_⟩
    rintro f' ⟨_, hform'⟩
    have hg_eq : f'.trans (signReflect ε δ) = g := by
      refine Diffeomorph.ext fun p => ?_
      rcases hform p with ⟨h0, h1, h2⟩
      rcases hform' p with ⟨h0', h1', h2'⟩
      exact S2_ext (h0'.trans h0.symm) (h1'.trans h1.symm) (h2'.trans h2.symm)
    calc
      f' = (f'.trans (signReflect ε δ)).trans (signReflect ε δ) := by
        refine Diffeomorph.ext fun p => ?_
        have hs := congrArg (fun φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 => φ (f' p)) (signReflect_trans_self ε δ)
        simpa using hs.symm
      _ = g.trans (signReflect ε δ) := by rw [hg_eq]
      _ = f := rfl
  · -- Part 3: Uniqueness of (a, b, ψ) on [-1, 1]
    intro a₁ b₁ ψ₁ a₂ b₂ ψ₂ g hd₁ hd₂ hf₁ hf₂
    exact data_unique hd₁ hd₂ hf₁ hf₂
