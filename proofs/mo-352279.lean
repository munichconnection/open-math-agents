import OMAStatements.S_mo_352279

/-!
Proof of MathOverflow 352279: explicit 2×2 completely positive, unital, irreducible, primitive
map `E` mapping a Hermitian unitary `U` to a Hermitian unitary `E U` not proportional to `1`.
-/

namespace OMA.P_mo_352279

noncomputable section

open OMA.S_mo_352279
open scoped ComplexOrder Matrix

private abbrev M2 : Type := Matrix (Fin 2) (Fin 2) ℂ

private def cInvSqrt2 : ℂ := ((Real.sqrt 2 : ℂ)⁻¹)

private lemma cInvSqrt2_conj : star cInvSqrt2 = cInvSqrt2 := by
  simp [cInvSqrt2]

private lemma cInvSqrt2_sq : cInvSqrt2 * cInvSqrt2 = (1 / 2 : ℂ) := by
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  calc cInvSqrt2 * cInvSqrt2
      = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ))⁻¹ := by
          simp [cInvSqrt2]
    _ = (2 : ℂ)⁻¹ := by rw [h2]
    _ = (1 / 2 : ℂ) := by ring

private def K₀ : M2 := cInvSqrt2 • !![(1 : ℂ), 1; 0, 0]

private def K₁ : M2 := cInvSqrt2 • !![(0 : ℂ), 0; 1, -1]

private def EMap : M2 →ₗ[ℂ] M2 where
  toFun A := K₀ᴴ * A * K₀ + K₁ᴴ * A * K₁
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c A := by simp [smul_add]

private def EStarMap : M2 →ₗ[ℂ] M2 where
  toFun B := K₀ * B * K₀ᴴ + K₁ * B * K₁ᴴ
  map_add' A B := by simp only [Matrix.mul_add, Matrix.add_mul]; abel
  map_smul' c A := by simp [smul_add]

private lemma EMap_entries (A : M2) :
    EMap A = (1 / 2 : ℂ) •
      !![A 0 0 + A 1 1, A 0 0 - A 1 1;
         A 0 0 - A 1 1, A 0 0 + A 1 1] := by
  ext i j
  change (K₀ᴴ * A * K₀ + K₁ᴴ * A * K₁) i j = _
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, K₀, K₁, Fin.sum_univ_two, Fin.isValue]
  fin_cases i <;> fin_cases j <;> simp [cInvSqrt2_conj] <;>
    (ring_nf
     rw [show cInvSqrt2 ^ 2 = 1 / 2 from by rw [pow_two]; exact cInvSqrt2_sq]
     ring)

private lemma EStarMap_entries (B : M2) :
    EStarMap B = (1 / 2 : ℂ) •
      !![B 0 0 + B 0 1 + B 1 0 + B 1 1, 0;
         0, B 0 0 - B 0 1 - B 1 0 + B 1 1] := by
  ext i j
  change (K₀ * B * K₀ᴴ + K₁ * B * K₁ᴴ) i j = _
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.smul_apply, smul_eq_mul, K₀, K₁, Fin.sum_univ_two, Fin.isValue]
  fin_cases i <;> fin_cases j <;> simp [cInvSqrt2_conj] <;>
    (ring_nf
     rw [show cInvSqrt2 ^ 2 = 1 / 2 from by rw [pow_two]; exact cInvSqrt2_sq]
     ring)

private def blockDiag (k : ℕ) (K : M2) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℂ :=
  Matrix.of fun ia jb => if ia.1 = jb.1 then K ia.2 jb.2 else 0

private lemma EMap_cp : IsCompletelyPositive EMap := by
  intro k M hM
  let B₀ := blockDiag k K₀
  let B₁ := blockDiag k K₁
  have hterm : ∀ (K : M2) (i j : Fin k) (a b : Fin 2),
      ((blockDiag k K)ᴴ * M * (blockDiag k K)) (i, a) (j, b) =
        (Kᴴ * (Matrix.of fun r c => M (i, r) (j, c)) * K) a b := by
    intro K i j a b
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, blockDiag, Matrix.of_apply]
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte]
      refine Finset.sum_congr rfl fun r _ => ?_
      congr 1
      rw [Finset.sum_eq_single i]
      · simp
      · intro y _ hy; simp [hy]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    · intro x _ hx; simp [hx]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hEq : (Matrix.of fun (ia jb : Fin k × Fin 2) =>
      EMap (Matrix.of fun r c => M (ia.1, r) (jb.1, c)) ia.2 jb.2) =
      B₀ᴴ * M * B₀ + B₁ᴴ * M * B₁ := by
    ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.of_apply, EMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.add_apply]
    rw [← hterm K₀ i j a b, ← hterm K₁ i j a b]
  rw [hEq]
  exact (hM.conjTranspose_mul_mul_same B₀).add (hM.conjTranspose_mul_mul_same B₁)

private lemma EMap_unital : EMap 1 = 1 := by
  rw [EMap_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma EMap_dual (A B : M2) : (Aᴴ * EMap B).trace = ((EStarMap A)ᴴ * B).trace := by
  change (Aᴴ * (K₀ᴴ * B * K₀ + K₁ᴴ * B * K₁)).trace =
    ((K₀ * A * K₀ᴴ + K₁ * A * K₁ᴴ)ᴴ * B).trace
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.conjTranspose_add,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have hcyc : ∀ (K : M2), (Aᴴ * (Kᴴ * B * K)).trace = (K * Aᴴ * Kᴴ * B).trace := by
    intro K
    calc (Aᴴ * (Kᴴ * B * K)).trace
        = ((Aᴴ * Kᴴ) * B * K).trace := by simp only [Matrix.mul_assoc]
      _ = (K * (Aᴴ * Kᴴ) * B).trace := Matrix.trace_mul_cycle (Aᴴ * Kᴴ) B K
      _ = (K * Aᴴ * Kᴴ * B).trace := by simp only [Matrix.mul_assoc]
  rw [hcyc K₀, hcyc K₁]
  simp only [Matrix.mul_assoc]

private def ρMat : M2 := (1 / 2 : ℂ) • (1 : M2)

private lemma ρMat_props :
    EStarMap ρMat = ρMat ∧ ρMat.PosDef ∧ ρMat.trace = 1 ∧
      ∀ B, EStarMap B = B → ∃ c : ℂ, B = c • ρMat := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [EStarMap_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρMat] <;> ring
  · have hρ : ρMat = ((1 / 2 : ℝ) • (1 : M2)) := by
      ext i j
      simp [ρMat, Algebra.smul_def]
    rw [hρ]
    exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
  · simp [ρMat, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
  · intro B hB
    have hB' : B = EStarMap B := hB.symm
    rw [EStarMap_entries] at hB'
    have h01 : B 0 1 = 0 := by
      have := congrArg (fun M : M2 => M 0 1) hB'
      simpa using this
    have h10 : B 1 0 = 0 := by
      have := congrArg (fun M : M2 => M 1 0) hB'
      simpa using this
    have h00 : B 0 0 = (B 0 0 + B 1 1) / 2 := by
      have := congrArg (fun M : M2 => M 0 0) hB'
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, h01, h10, add_zero] at this
      linear_combination this
    have h11 : B 1 1 = B 0 0 := by linear_combination -2 * h00
    refine ⟨2 * B 0 0, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ρMat, h01, h10, h11] <;> ring

private lemma EMap_idem (A : M2) : EMap (EMap A) = ((A 0 0 + A 1 1) / 2) • (1 : M2) := by
  rw [EMap_entries A, LinearMap.map_smul, EMap_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

private lemma EMap_primitive :
    ∀ (μ : ℂ) (A : M2), A ≠ 0 → EMap A = μ • A → 1 ≤ ‖μ‖ → μ = 1 ∧ ∃ c : ℂ, A = c • 1 := by
  intro μ A hA hEA hμ
  have hμ0 : μ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hμ
    norm_num at hμ
  have hsq : (μ ^ 2) • A = ((A 0 0 + A 1 1) / 2) • (1 : M2) := by
    calc (μ ^ 2) • A
        = μ • (μ • A) := by rw [pow_two, mul_smul]
      _ = μ • EMap A := by rw [hEA]
      _ = EMap (μ • A) := (EMap.map_smul μ A).symm
      _ = EMap (EMap A) := by rw [hEA]
      _ = ((A 0 0 + A 1 1) / 2) • (1 : M2) := EMap_idem A
  let c : ℂ := ((A 0 0 + A 1 1) / 2) / μ ^ 2
  have hAc : A = c • (1 : M2) := by
    have hμ2 : μ ^ 2 ≠ 0 := pow_ne_zero 2 hμ0
    calc A = (μ ^ 2)⁻¹ • ((μ ^ 2) • A) := by rw [smul_smul, inv_mul_cancel₀ hμ2, one_smul]
      _ = (μ ^ 2)⁻¹ • (((A 0 0 + A 1 1) / 2) • (1 : M2)) := by rw [hsq]
      _ = c • (1 : M2) := by rw [smul_smul]; congr 1; simp [c]; ring
  have hc0 : c ≠ 0 := by
    intro hc
    apply hA
    rw [hAc, hc, zero_smul]
  have hμc : μ • (c • (1 : M2)) = c • (1 : M2) := by
    calc μ • (c • (1 : M2))
        = μ • A := by rw [hAc]
      _ = EMap A := hEA.symm
      _ = EMap (c • (1 : M2)) := by rw [hAc]
      _ = c • EMap 1 := EMap.map_smul c 1
      _ = c • (1 : M2) := by rw [EMap_unital]
  have h00 : μ * c = c := by
    have := congrArg (fun M : M2 => M 0 0) hμc
    simpa using this
  have hμ1 : μ = 1 := mul_right_cancel₀ hc0 (by simpa using h00)
  exact ⟨hμ1, c, hAc⟩

private def UMat : M2 := !![(1 : ℂ), 0; 0, -1]

private lemma UMat_props :
    UMatᴴ = UMat ∧ UMat * UMat = 1 ∧ (¬ ∃ c : ℂ, UMat = c • 1) ∧
      (EMap UMat)ᴴ = EMap UMat ∧ EMap UMat * EMap UMat = 1 ∧ ¬ ∃ c : ℂ, EMap UMat = c • 1 := by
  have hEU : EMap UMat = !![(0 : ℂ), 1; 1, 0] := by
    rw [EMap_entries]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [UMat] <;> ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [UMat]
  · ext i j; fin_cases i <;> fin_cases j <;> simp [UMat, Matrix.mul_apply, Fin.sum_univ_two]
  · rintro ⟨c, hc⟩
    have h00 := congrArg (fun M : M2 => M 0 0) hc
    have h11 := congrArg (fun M : M2 => M 1 1) hc
    simp [UMat] at h00 h11
    rw [← h00] at h11
    norm_num at h11
  · rw [hEU]; ext i j; fin_cases i <;> fin_cases j <;> simp
  · rw [hEU]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · rw [hEU]
    rintro ⟨c, hc⟩
    have h01 := congrArg (fun M : M2 => M 0 1) hc
    simp at h01

end

end OMA.P_mo_352279

open OMA.S_mo_352279 OMA.P_mo_352279 in
theorem OMA.solution : type_of% @OMA.S_mo_352279.main :=
  ⟨EMap, EStarMap, ρMat, UMat, EMap_cp, EMap_unital, EMap_dual, ρMat_props,
    EMap_primitive, UMat_props⟩
