import OMAStatements.S_mo_178397

namespace OMA.P_mo_178397

open OMA.S_mo_178397

noncomputable section

private lemma htop_eq : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 = ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp

private lemma contDiff_dirDeriv (X Y : VF) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => fderiv ℝ Y.1 p (X.1 p)) := by
  have hY : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) Y.1 := by simpa [htop_eq] using Y.2
  exact (hY.fderiv_right le_rfl).clm_apply X.2

private lemma vf_ext {X Y : VF} (h : ∀ p, X.1 p = Y.1 p) : X = Y :=
  Subtype.ext (funext h)

private lemma diff_vf (X : VF) (p : E) : DifferentiableAt ℝ X.1 p :=
  X.2.differentiable (by simp) p

private lemma diff_sf (f : SF) (p : E) : DifferentiableAt ℝ f.1 p :=
  f.2.differentiable (by simp) p

private lemma fderiv_coord0 (X : VF) (p v : E) :
    fderiv ℝ (fun q => X.1 q 0) p v = fderiv ℝ X.1 p v 0 := by
  let proj0 : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  have h : (fun q => X.1 q 0) = proj0 ∘ X.1 := rfl
  rw [h, fderiv_comp p proj0.differentiableAt (diff_vf X p), proj0.fderiv]
  rfl

private lemma lieBracket_coord0 (X Y : VF) (p : E) :
    (lieBracket X Y).1 p 0 =
      fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) - fderiv ℝ (fun q => X.1 q 0) p (Y.1 p) := by
  change (fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p)) 0 = _
  rw [PiLp.sub_apply, fderiv_coord0, fderiv_coord0]

private lemma contDiff_coord0 (X : VF) :
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun p => X.1 p 0) := by
  let proj0 : E →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  exact proj0.contDiff.comp X.2

/-- Flat Levi-Civita connection `∇_X Y = D_X Y` on `E = ℝ²`. -/
private def lcConn : AffineConnection where
  cov X Y := ⟨fun p => fderiv ℝ Y.1 p (X.1 p), contDiff_dirDeriv X Y⟩
  add_left X₁ X₂ Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (X₁.1 p + X₂.1 p) = fderiv ℝ Y.1 p (X₁.1 p) + fderiv ℝ Y.1 p (X₂.1 p)
    exact (fderiv ℝ Y.1 p).map_add _ _
  fSmul_left f X Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (f.1 p • X.1 p) = f.1 p • fderiv ℝ Y.1 p (X.1 p)
    exact (fderiv ℝ Y.1 p).map_smul _ _
  add_right X Y₁ Y₂ := vf_ext fun p => by
    change fderiv ℝ (Y₁.1 + Y₂.1) p (X.1 p) = fderiv ℝ Y₁.1 p (X.1 p) + fderiv ℝ Y₂.1 p (X.1 p)
    rw [fderiv_add (diff_vf Y₁ p) (diff_vf Y₂ p)]
    rfl
  smul_right c X Y := vf_ext fun p => by
    change fderiv ℝ (c • Y.1) p (X.1 p) = c • fderiv ℝ Y.1 p (X.1 p)
    rw [fderiv_const_smul (diff_vf Y p)]
    rfl
  leibniz f X Y p := by
    change fderiv ℝ (fun q => f.1 q • Y.1 q) p (X.1 p) =
      fderiv ℝ f.1 p (X.1 p) • Y.1 p + f.1 p • fderiv ℝ Y.1 p (X.1 p)
    have h : fderiv ℝ (fun q => f.1 q • Y.1 q) p = _ :=
      ((diff_sf f p).hasFDerivAt.smul (diff_vf Y p).hasFDerivAt).fderiv
    exact (congrArg (fun L : E →L[ℝ] E => L (X.1 p)) h).trans (add_comm _ _)

private lemma lcConn_metric : IsMetricCompatible lcConn := by
  intro X Y Z p
  have h : fderiv ℝ (fun q => inner ℝ (Y.1 q) (Z.1 q)) p = _ :=
    ((diff_vf Y p).hasFDerivAt.inner ℝ (diff_vf Z p).hasFDerivAt).fderiv
  change fderiv ℝ (fun q => inner ℝ (Y.1 q) (Z.1 q)) p (X.1 p) =
    inner ℝ (fderiv ℝ Y.1 p (X.1 p)) (Z.1 p) + inner ℝ (Y.1 p) (fderiv ℝ Z.1 p (X.1 p))
  exact (congrArg (fun L : E →L[ℝ] ℝ => L (X.1 p)) h).trans (add_comm _ _)

private lemma lcConn_torsionFree : IsTorsionFree lcConn := by
  intro X Y
  exact vf_ext fun p => rfl

private lemma dirDeriv_snd_symm (X Y Z : VF) (p : E) :
    (lcConn.cov X (lcConn.cov Y Z)).1 p - (lcConn.cov Y (lcConn.cov X Z)).1 p =
      (lcConn.cov (lieBracket X Y) Z).1 p := by
  have hZ : ContDiffAt ℝ 2 Z.1 p :=
    (Z.2.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsymm := hZ.isSymmSndFDerivAt (by simp)
  have hderiv : ∀ A B : VF,
      fderiv ℝ (fun q => fderiv ℝ Z.1 q (B.1 q)) p (A.1 p) =
        fderiv ℝ (fderiv ℝ Z.1) p (A.1 p) (B.1 p) +
          fderiv ℝ Z.1 p (fderiv ℝ B.1 p (A.1 p)) := by
    intro A B
    have hZ' : ContDiff ℝ (((⊤ : ℕ∞) : WithTop ℕ∞) + 1) Z.1 := by simpa [htop_eq] using Z.2
    have hZ2 : DifferentiableAt ℝ (fderiv ℝ Z.1) p :=
      (hZ'.fderiv_right le_rfl).differentiable (by simp) p
    have hd := (hZ2.hasFDerivAt.clm_apply (diff_vf B p).hasFDerivAt).fderiv
    rw [hd]
    exact add_comm _ _
  change fderiv ℝ (fun q => fderiv ℝ Z.1 q (Y.1 q)) p (X.1 p) -
      fderiv ℝ (fun q => fderiv ℝ Z.1 q (X.1 q)) p (Y.1 p) =
    fderiv ℝ Z.1 p (fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p))
  rw [hderiv X Y, hderiv Y X, (fderiv ℝ Z.1 p).map_sub, hsymm.eq (X.1 p) (Y.1 p)]
  abel

private lemma lcConn_curv_zero (X Y Z : VF) :
    lcConn.cov X (lcConn.cov Y Z) - lcConn.cov Y (lcConn.cov X Z) -
      lcConn.cov (lieBracket X Y) Z = 0 :=
  vf_ext fun p => by
    change (lcConn.cov X (lcConn.cov Y Z)).1 p - (lcConn.cov Y (lcConn.cov X Z)).1 p -
      (lcConn.cov (lieBracket X Y) Z).1 p = 0
    rw [dirDeriv_snd_symm, sub_self]

/-- Standard 90-degree rotation `J(x₀, x₁) = (-x₁, x₀)` in `so(2)`. -/
private def rotLin : E →ₗ[ℝ] E where
  toFun u := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![-(u 1), u 0]
  map_add' u v := by
    ext i
    fin_cases i <;> simp [PiLp.add_apply, add_comm]
  map_smul' c u := by
    ext i
    fin_cases i <;> simp [PiLp.smul_apply]

private def rotCLM : E →L[ℝ] E := rotLin.toContinuousLinearMap

private lemma rotCLM_skew (u v : E) : inner ℝ (rotCLM u) v + inner ℝ u (rotCLM v) = 0 := by
  simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial]
  have h0 : (rotCLM u) 0 = -(u 1) := rfl
  have h1 : (rotCLM u) 1 = u 0 := rfl
  have k0 : (rotCLM v) 0 = -(v 1) := rfl
  have k1 : (rotCLM v) 1 = v 0 := rfl
  rw [h0, h1, k0, k1]
  ring

private def e0 : E := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]

private lemma e0_zero : e0 0 = 1 := rfl

private lemma rotCLM_e0_one : (rotCLM e0) 1 = 1 := rfl

private lemma rotCLM_comp_fderiv (Y : VF) (p v : E) :
    fderiv ℝ (fun q => rotCLM (Y.1 q)) p v = rotCLM (fderiv ℝ Y.1 p v) := by
  have h : (fun q => rotCLM (Y.1 q)) = rotCLM ∘ Y.1 := rfl
  rw [h, fderiv_comp p rotCLM.differentiableAt (diff_vf Y p), rotCLM.fderiv]
  rfl

/-- Part 1: metric-compatible connection `∇'_X Y = D_X Y + X₀ • J(Y)`. -/
private def metricAltConn : AffineConnection where
  cov X Y :=
    ⟨fun p => fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y.1 p),
      (contDiff_dirDeriv X Y).add ((contDiff_coord0 X).smul (rotCLM.contDiff.comp Y.2))⟩
  add_left X₁ X₂ Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (X₁.1 p + X₂.1 p) + (X₁.1 p 0 + X₂.1 p 0) • rotCLM (Y.1 p) =
      (fderiv ℝ Y.1 p (X₁.1 p) + (X₁.1 p 0) • rotCLM (Y.1 p)) +
        (fderiv ℝ Y.1 p (X₂.1 p) + (X₂.1 p 0) • rotCLM (Y.1 p))
    rw [(fderiv ℝ Y.1 p).map_add, add_smul]
    abel
  fSmul_left f X Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (f.1 p • X.1 p) + (f.1 p * X.1 p 0) • rotCLM (Y.1 p) =
      f.1 p • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y.1 p))
    rw [(fderiv ℝ Y.1 p).map_smul, smul_add, mul_smul]
  add_right X Y₁ Y₂ := vf_ext fun p => by
    change fderiv ℝ (Y₁.1 + Y₂.1) p (X.1 p) + (X.1 p 0) • rotCLM (Y₁.1 p + Y₂.1 p) =
      (fderiv ℝ Y₁.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y₁.1 p)) +
        (fderiv ℝ Y₂.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y₂.1 p))
    rw [fderiv_add (diff_vf Y₁ p) (diff_vf Y₂ p), rotCLM.map_add, smul_add]
    change fderiv ℝ Y₁.1 p (X.1 p) + fderiv ℝ Y₂.1 p (X.1 p) + _ = _
    abel
  smul_right c X Y := vf_ext fun p => by
    change fderiv ℝ (c • Y.1) p (X.1 p) + (X.1 p 0) • rotCLM (c • Y.1 p) =
      c • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y.1 p))
    rw [fderiv_const_smul (diff_vf Y p), rotCLM.map_smul, smul_add, smul_comm]
    rfl
  leibniz f X Y p := by
    change fderiv ℝ (fun q => f.1 q • Y.1 q) p (X.1 p) + (X.1 p 0) • rotCLM (f.1 p • Y.1 p) =
      fderiv ℝ f.1 p (X.1 p) • Y.1 p +
        f.1 p • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y.1 p))
    have h := (lcConn.leibniz f X Y p)
    change fderiv ℝ (fun q => f.1 q • Y.1 q) p (X.1 p) =
      fderiv ℝ f.1 p (X.1 p) • Y.1 p + f.1 p • fderiv ℝ Y.1 p (X.1 p) at h
    rw [h, rotCLM.map_smul, smul_add, smul_comm (X.1 p 0) (f.1 p)]
    abel

private lemma metricAltConn_metric : IsMetricCompatible metricAltConn := by
  intro X Y Z p
  have hlc := lcConn_metric X Y Z p
  change fderiv ℝ (fun q => inner ℝ (Y.1 q) (Z.1 q)) p (X.1 p) =
    inner ℝ (fderiv ℝ Y.1 p (X.1 p)) (Z.1 p) + inner ℝ (Y.1 p) (fderiv ℝ Z.1 p (X.1 p)) at hlc
  change fderiv ℝ (fun q => inner ℝ (Y.1 q) (Z.1 q)) p (X.1 p) =
    inner ℝ (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0) • rotCLM (Y.1 p)) (Z.1 p) +
      inner ℝ (Y.1 p) (fderiv ℝ Z.1 p (X.1 p) + (X.1 p 0) • rotCLM (Z.1 p))
  rw [hlc, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  have hsk := rotCLM_skew (Y.1 p) (Z.1 p)
  have hz : X.1 p 0 * inner ℝ (rotCLM (Y.1 p)) (Z.1 p) +
      X.1 p 0 * inner ℝ (Y.1 p) (rotCLM (Z.1 p)) = 0 := by
    rw [← mul_add, hsk, mul_zero]
  linarith

private lemma metricAltConn_ne : lcConn ≠ metricAltConn := by
  intro h
  let Xc : VF := ⟨fun _ => e0, contDiff_const⟩
  have h0 : (lcConn.cov Xc Xc).1 0 1 = (metricAltConn.cov Xc Xc).1 0 1 := by
    rw [h]
  have h1 : (lcConn.cov Xc Xc).1 0 1 = 0 := by
    change (fderiv ℝ (fun _ : E => e0) 0 e0) 1 = 0
    have hfz : fderiv ℝ (fun _ : E => e0) 0 = 0 := (hasFDerivAt_const e0 (0 : E)).fderiv
    rw [hfz]
    rfl
  have h2 : (metricAltConn.cov Xc Xc).1 0 1 = 1 := by
    change (fderiv ℝ (fun _ : E => e0) 0 e0 + e0 0 • rotCLM e0) 1 = 1
    have hfz : fderiv ℝ (fun _ : E => e0) 0 = 0 := (hasFDerivAt_const e0 (0 : E)).fderiv
    rw [hfz]
    change ((0 : E) + e0 0 • rotCLM e0) 1 = 1
    rw [zero_add, PiLp.smul_apply, smul_eq_mul, e0_zero, one_mul, rotCLM_e0_one]
  linarith

private lemma metricAltConn_sameCurv : SameCurvature lcConn metricAltConn := by
  intro X Y Z
  rw [lcConn_curv_zero]
  refine vf_ext fun p => ?_
  symm
  have hterm : ∀ A B C : VF,
      (metricAltConn.cov A (metricAltConn.cov B C)).1 p =
        (lcConn.cov A (lcConn.cov B C)).1 p +
          fderiv ℝ (fun q => B.1 q 0) p (A.1 p) • rotCLM (C.1 p) +
          (B.1 p 0) • rotCLM (fderiv ℝ C.1 p (A.1 p)) +
          (A.1 p 0) • rotCLM (fderiv ℝ C.1 p (B.1 p)) +
          (A.1 p 0 * B.1 p 0) • rotCLM (rotCLM (C.1 p)) := by
    intro A B C
    have hsm : fderiv ℝ (fun q => (B.1 q 0) • rotCLM (C.1 q)) p (A.1 p) =
        fderiv ℝ (fun q => B.1 q 0) p (A.1 p) • rotCLM (C.1 p) +
          (B.1 p 0) • rotCLM (fderiv ℝ C.1 p (A.1 p)) := by
      have hd : fderiv ℝ (fun q => (B.1 q 0) • rotCLM (C.1 q)) p = _ :=
        (((contDiff_coord0 B).differentiable (by simp) p).hasFDerivAt.smul
          ((rotCLM.contDiff.comp C.2).differentiable (by simp) p).hasFDerivAt).fderiv
      have hda := congrArg (fun L : E →L[ℝ] E => L (A.1 p)) hd
      change fderiv ℝ (fun q => (B.1 q 0) • rotCLM (C.1 q)) p (A.1 p) =
        B.1 p 0 • fderiv ℝ (fun q => rotCLM (C.1 q)) p (A.1 p) +
          fderiv ℝ (fun q => B.1 q 0) p (A.1 p) • rotCLM (C.1 p) at hda
      rw [hda, rotCLM_comp_fderiv, add_comm]
    have hlin : fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0) • rotCLM (C.1 q)) p (A.1 p) =
        (lcConn.cov A (lcConn.cov B C)).1 p +
          fderiv ℝ (fun q => (B.1 q 0) • rotCLM (C.1 q)) p (A.1 p) := by
      have hd : fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0) • rotCLM (C.1 q)) p = _ :=
        fderiv_add (contDiff_dirDeriv B C |>.differentiable (by simp) p)
          (((contDiff_coord0 B).smul (rotCLM.contDiff.comp C.2)).differentiable (by simp) p)
      rw [hd]
      rfl
    change fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0) • rotCLM (C.1 q)) p (A.1 p) +
        (A.1 p 0) • rotCLM (fderiv ℝ C.1 p (B.1 p) + (B.1 p 0) • rotCLM (C.1 p)) = _
    rw [hlin, hsm, rotCLM.map_add, rotCLM.map_smul, smul_add, mul_smul]
    abel
  change (metricAltConn.cov X (metricAltConn.cov Y Z)).1 p -
      (metricAltConn.cov Y (metricAltConn.cov X Z)).1 p -
      (metricAltConn.cov (lieBracket X Y) Z).1 p = 0
  rw [hterm X Y Z, hterm Y X Z]
  have hbr : (metricAltConn.cov (lieBracket X Y) Z).1 p =
      (lcConn.cov (lieBracket X Y) Z).1 p +
        (fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) -
          fderiv ℝ (fun q => X.1 q 0) p (Y.1 p)) • rotCLM (Z.1 p) := by
    change fderiv ℝ Z.1 p ((lieBracket X Y).1 p) + (lieBracket X Y).1 p 0 • rotCLM (Z.1 p) = _
    rw [lieBracket_coord0]
    rfl
  rw [hbr, mul_comm (Y.1 p 0) (X.1 p 0), sub_smul]
  have hcurv : (lcConn.cov X (lcConn.cov Y Z)).1 p =
      (lcConn.cov (lieBracket X Y) Z).1 p + (lcConn.cov Y (lcConn.cov X Z)).1 p :=
    eq_add_of_sub_eq (dirDeriv_snd_symm X Y Z p)
  rw [hcurv]
  abel

/-- Part 2: torsion-free affine connection `∇''_X Y = D_X Y + (X₀ * Y₀) • e₀`. -/
private def torsionFreeAltConn : AffineConnection where
  cov X Y :=
    ⟨fun p => fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0 * Y.1 p 0) • e0,
      (contDiff_dirDeriv X Y).add
        (((contDiff_coord0 X).mul (contDiff_coord0 Y)).smul contDiff_const)⟩
  add_left X₁ X₂ Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (X₁.1 p + X₂.1 p) + ((X₁.1 p 0 + X₂.1 p 0) * Y.1 p 0) • e0 =
      (fderiv ℝ Y.1 p (X₁.1 p) + (X₁.1 p 0 * Y.1 p 0) • e0) +
        (fderiv ℝ Y.1 p (X₂.1 p) + (X₂.1 p 0 * Y.1 p 0) • e0)
    rw [(fderiv ℝ Y.1 p).map_add, add_mul, add_smul]
    abel
  fSmul_left f X Y := vf_ext fun p => by
    change fderiv ℝ Y.1 p (f.1 p • X.1 p) + ((f.1 p * X.1 p 0) * Y.1 p 0) • e0 =
      f.1 p • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0 * Y.1 p 0) • e0)
    rw [(fderiv ℝ Y.1 p).map_smul, smul_add, mul_assoc, mul_smul]
  add_right X Y₁ Y₂ := vf_ext fun p => by
    change fderiv ℝ (Y₁.1 + Y₂.1) p (X.1 p) + (X.1 p 0 * (Y₁.1 p 0 + Y₂.1 p 0)) • e0 =
      (fderiv ℝ Y₁.1 p (X.1 p) + (X.1 p 0 * Y₁.1 p 0) • e0) +
        (fderiv ℝ Y₂.1 p (X.1 p) + (X.1 p 0 * Y₂.1 p 0) • e0)
    rw [fderiv_add (diff_vf Y₁ p) (diff_vf Y₂ p), mul_add, add_smul]
    change fderiv ℝ Y₁.1 p (X.1 p) + fderiv ℝ Y₂.1 p (X.1 p) + _ = _
    abel
  smul_right c X Y := vf_ext fun p => by
    change fderiv ℝ (c • Y.1) p (X.1 p) + (X.1 p 0 * (c * Y.1 p 0)) • e0 =
      c • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0 * Y.1 p 0) • e0)
    rw [fderiv_const_smul (diff_vf Y p), smul_add, mul_left_comm, mul_smul]
    rfl
  leibniz f X Y p := by
    change fderiv ℝ (fun q => f.1 q • Y.1 q) p (X.1 p) +
        (X.1 p 0 * (f.1 p * Y.1 p 0)) • e0 =
      fderiv ℝ f.1 p (X.1 p) • Y.1 p +
        f.1 p • (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0 * Y.1 p 0) • e0)
    have h := lcConn.leibniz f X Y p
    change fderiv ℝ (fun q => f.1 q • Y.1 q) p (X.1 p) =
      fderiv ℝ f.1 p (X.1 p) • Y.1 p + f.1 p • fderiv ℝ Y.1 p (X.1 p) at h
    rw [h, smul_add, mul_left_comm (X.1 p 0) (f.1 p), mul_smul]
    abel

private lemma torsionFreeAltConn_tf : IsTorsionFree torsionFreeAltConn := by
  intro X Y
  refine vf_ext fun p => ?_
  change (fderiv ℝ Y.1 p (X.1 p) + (X.1 p 0 * Y.1 p 0) • e0) -
      (fderiv ℝ X.1 p (Y.1 p) + (Y.1 p 0 * X.1 p 0) • e0) =
    fderiv ℝ Y.1 p (X.1 p) - fderiv ℝ X.1 p (Y.1 p)
  rw [mul_comm (Y.1 p 0) (X.1 p 0)]
  abel

private lemma torsionFreeAltConn_ne : lcConn ≠ torsionFreeAltConn := by
  intro h
  let Xc : VF := ⟨fun _ => e0, contDiff_const⟩
  have h0 : (lcConn.cov Xc Xc).1 0 0 = (torsionFreeAltConn.cov Xc Xc).1 0 0 := by
    rw [h]
  have h1 : (lcConn.cov Xc Xc).1 0 0 = 0 := by
    change (fderiv ℝ (fun _ : E => e0) 0 e0) 0 = 0
    have hfz : fderiv ℝ (fun _ : E => e0) 0 = 0 := (hasFDerivAt_const e0 (0 : E)).fderiv
    rw [hfz]
    rfl
  have h2 : (torsionFreeAltConn.cov Xc Xc).1 0 0 = 1 := by
    change (fderiv ℝ (fun _ : E => e0) 0 e0 + (e0 0 * e0 0) • e0) 0 = 1
    have hfz : fderiv ℝ (fun _ : E => e0) 0 = 0 := (hasFDerivAt_const e0 (0 : E)).fderiv
    rw [hfz]
    change ((0 : E) + (e0 0 * e0 0) • e0) 0 = 1
    rw [zero_add, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one, mul_one]
  linarith

private lemma torsionFreeAltConn_sameCurv : SameCurvature lcConn torsionFreeAltConn := by
  intro X Y Z
  rw [lcConn_curv_zero]
  refine vf_ext fun p => ?_
  symm
  have hterm : ∀ A B C : VF,
      (torsionFreeAltConn.cov A (torsionFreeAltConn.cov B C)).1 p =
        (lcConn.cov A (lcConn.cov B C)).1 p +
          (fderiv ℝ (fun q => B.1 q 0) p (A.1 p) * C.1 p 0 +
            B.1 p 0 * fderiv ℝ (fun q => C.1 q 0) p (A.1 p) +
            A.1 p 0 * fderiv ℝ (fun q => C.1 q 0) p (B.1 p) +
            A.1 p 0 * B.1 p 0 * C.1 p 0) • e0 := by
    intro A B C
    have hmul : fderiv ℝ (fun q => B.1 q 0 * C.1 q 0) p (A.1 p) =
        fderiv ℝ (fun q => B.1 q 0) p (A.1 p) * C.1 p 0 +
          B.1 p 0 * fderiv ℝ (fun q => C.1 q 0) p (A.1 p) := by
      have hd : fderiv ℝ (fun q => B.1 q 0 * C.1 q 0) p = _ :=
        (((contDiff_coord0 B).differentiable (by simp) p).hasFDerivAt.mul
          ((contDiff_coord0 C).differentiable (by simp) p).hasFDerivAt).fderiv
      have hda := congrArg (fun L : E →L[ℝ] ℝ => L (A.1 p)) hd
      change fderiv ℝ (fun q => B.1 q 0 * C.1 q 0) p (A.1 p) =
        B.1 p 0 * fderiv ℝ (fun q => C.1 q 0) p (A.1 p) +
          C.1 p 0 * fderiv ℝ (fun q => B.1 q 0) p (A.1 p) at hda
      rw [hda]
      ring
    have hsm : fderiv ℝ (fun q => (B.1 q 0 * C.1 q 0) • e0) p (A.1 p) =
        (fderiv ℝ (fun q => B.1 q 0) p (A.1 p) * C.1 p 0 +
          B.1 p 0 * fderiv ℝ (fun q => C.1 q 0) p (A.1 p)) • e0 := by
      have hd : fderiv ℝ (fun q => (B.1 q 0 * C.1 q 0) • e0) p = _ :=
        ((((contDiff_coord0 B).mul (contDiff_coord0 C)).differentiable (by simp) p).hasFDerivAt.smul
          (hasFDerivAt_const e0 p)).fderiv
      have hda := congrArg (fun L : E →L[ℝ] E => L (A.1 p)) hd
      change fderiv ℝ (fun q => (B.1 q 0 * C.1 q 0) • e0) p (A.1 p) =
        (B.1 p 0 * C.1 p 0) • (0 : E) +
          fderiv ℝ (fun q => B.1 q 0 * C.1 q 0) p (A.1 p) • e0 at hda
      rw [hda, smul_zero, zero_add, hmul]
    have hlin : fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0 * C.1 q 0) • e0) p (A.1 p) =
        (lcConn.cov A (lcConn.cov B C)).1 p +
          fderiv ℝ (fun q => (B.1 q 0 * C.1 q 0) • e0) p (A.1 p) := by
      have hd : fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0 * C.1 q 0) • e0) p = _ :=
        fderiv_add (contDiff_dirDeriv B C |>.differentiable (by simp) p)
          ((((contDiff_coord0 B).mul (contDiff_coord0 C)).smul contDiff_const).differentiable
            (by simp) p)
      rw [hd]
      rfl
    have h0 : (fderiv ℝ C.1 p (B.1 p) + (B.1 p 0 * C.1 p 0) • e0) 0 =
        fderiv ℝ (fun q => C.1 q 0) p (B.1 p) + B.1 p 0 * C.1 p 0 := by
      rw [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e0_zero, mul_one, fderiv_coord0]
    change fderiv ℝ (fun q => fderiv ℝ C.1 q (B.1 q) + (B.1 q 0 * C.1 q 0) • e0) p (A.1 p) +
        (A.1 p 0 * (fderiv ℝ C.1 p (B.1 p) + (B.1 p 0 * C.1 p 0) • e0) 0) • e0 = _
    rw [hlin, hsm, h0, mul_add, add_assoc, ← add_smul]
    congr 1
    congr 1
    ring
  change (torsionFreeAltConn.cov X (torsionFreeAltConn.cov Y Z)).1 p -
      (torsionFreeAltConn.cov Y (torsionFreeAltConn.cov X Z)).1 p -
      (torsionFreeAltConn.cov (lieBracket X Y) Z).1 p = 0
  rw [hterm X Y Z, hterm Y X Z]
  have hbr : (torsionFreeAltConn.cov (lieBracket X Y) Z).1 p =
      (lcConn.cov (lieBracket X Y) Z).1 p +
        ((fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) -
          fderiv ℝ (fun q => X.1 q 0) p (Y.1 p)) * Z.1 p 0) • e0 := by
    change fderiv ℝ Z.1 p ((lieBracket X Y).1 p) + ((lieBracket X Y).1 p 0 * Z.1 p 0) • e0 = _
    rw [lieBracket_coord0]
    rfl
  rw [hbr]
  have hcurv := dirDeriv_snd_symm X Y Z p
  have hs0 : (fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) * Z.1 p 0 +
        Y.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (X.1 p) +
        X.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (Y.1 p) +
        X.1 p 0 * Y.1 p 0 * Z.1 p 0) -
      (fderiv ℝ (fun q => X.1 q 0) p (Y.1 p) * Z.1 p 0 +
        X.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (Y.1 p) +
        Y.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (X.1 p) +
        Y.1 p 0 * X.1 p 0 * Z.1 p 0) -
      (fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) - fderiv ℝ (fun q => X.1 q 0) p (Y.1 p)) *
        Z.1 p 0 = 0 := by ring
  calc
    (lcConn.cov X (lcConn.cov Y Z)).1 p + _ - ((lcConn.cov Y (lcConn.cov X Z)).1 p + _) -
        ((lcConn.cov (lieBracket X Y) Z).1 p + _)
      = ((lcConn.cov X (lcConn.cov Y Z)).1 p - (lcConn.cov Y (lcConn.cov X Z)).1 p -
          (lcConn.cov (lieBracket X Y) Z).1 p) +
          ((fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) * Z.1 p 0 +
              Y.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (X.1 p) +
              X.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (Y.1 p) +
              X.1 p 0 * Y.1 p 0 * Z.1 p 0) -
            (fderiv ℝ (fun q => X.1 q 0) p (Y.1 p) * Z.1 p 0 +
              X.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (Y.1 p) +
              Y.1 p 0 * fderiv ℝ (fun q => Z.1 q 0) p (X.1 p) +
              Y.1 p 0 * X.1 p 0 * Z.1 p 0) -
            (fderiv ℝ (fun q => Y.1 q 0) p (X.1 p) - fderiv ℝ (fun q => X.1 q 0) p (Y.1 p)) *
              Z.1 p 0) • e0 := by
          simp only [sub_smul, add_smul]
          abel
    _ = 0 := by
          rw [hcurv, sub_self, hs0, zero_smul, add_zero]

end

end OMA.P_mo_178397

theorem OMA.solution : type_of% @OMA.S_mo_178397.main :=
  ⟨⟨OMA.P_mo_178397.lcConn, OMA.P_mo_178397.metricAltConn,
    OMA.P_mo_178397.lcConn_metric, OMA.P_mo_178397.lcConn_torsionFree,
    OMA.P_mo_178397.metricAltConn_metric, OMA.P_mo_178397.metricAltConn_ne,
    OMA.P_mo_178397.metricAltConn_sameCurv⟩,
   ⟨OMA.P_mo_178397.lcConn, OMA.P_mo_178397.torsionFreeAltConn,
    OMA.P_mo_178397.lcConn_metric, OMA.P_mo_178397.lcConn_torsionFree,
    OMA.P_mo_178397.torsionFreeAltConn_tf, OMA.P_mo_178397.torsionFreeAltConn_ne,
    OMA.P_mo_178397.torsionFreeAltConn_sameCurv⟩⟩
