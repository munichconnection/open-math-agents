import OMAStatements.S_mo_377254

-- Problem: When does a semisimple C-algebra come from a group?
-- Upstream: formal-conjectures statements/mo-377254.lean:0 (declaration OMA.S_mo_377254.main)
-- Credit: @nijv (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

open OMA.S_mo_377254
open scoped Matrix

private def blocksToFun {m : ℕ} (n : Fin m → ℕ) : Blocks n ≃ₗ[ℂ] (Entry n → ℂ) where
  toFun B c := B c.1 c.2.1 c.2.2
  invFun f i r s := f ⟨i, r, s⟩
  left_inv B := by
    ext i r s
    rfl
  right_inv f := by
    ext ⟨i, r, s⟩
    rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem OMA.solution : type_of% @OMA.S_mo_377254.main := by
  intro m n
  constructor
  · rintro ⟨G, hG, hFin, ⟨Φ⟩⟩
    classical
    let : Fintype G := Fintype.ofFinite G
    have hcard : Fintype.card (Entry n) = Fintype.card G := by
      let eLin : (G → ℂ) ≃ₗ[ℂ] (Entry n → ℂ) :=
        (Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm.trans
          ((MonoidAlgebra.coeffLinearEquiv ℂ (M := G) (S := ℂ)).symm.trans
            (Φ.toLinearEquiv.trans (blocksToFun n)))
      have hfr : Module.finrank ℂ (G → ℂ) = Module.finrank ℂ (Entry n → ℂ) := eLin.finrank_eq
      simpa [Module.finrank_pi] using hfr.symm
    let σ : Entry n ≃ G := Fintype.equivOfCardEq hcard
    let e : Entry n := σ.symm 1
    let t : Entry n → Entry n → Entry n := fun a b => σ.symm (σ a * σ b)
    refine ⟨e, t, ?_, ?_⟩
    · intro a
      refine ⟨σ.symm (σ a)⁻¹, ?_⟩
      simp [t, e]
    · let M : Matrix (Entry n) (Entry n) ℂ :=
        fun a c => blocksToFun n (Φ (MonoidAlgebra.single (σ a) 1)) c
      let ψ : (Entry n → ℂ) ≃ₗ[ℂ] (Entry n → ℂ) :=
        (LinearEquiv.funCongrLeft ℂ ℂ σ.symm).trans
          ((Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm.trans
            ((MonoidAlgebra.coeffLinearEquiv ℂ (M := G) (S := ℂ)).symm.trans
              (Φ.toLinearEquiv.trans (blocksToFun n))))
      have hψ : ∀ x : Entry n → ℂ, ψ x = Mᵀ.mulVec x := by
        intro x
        let f : MonoidAlgebra ℂ G :=
          (MonoidAlgebra.coeffLinearEquiv ℂ (M := G) (S := ℂ)).symm
            ((Finsupp.linearEquivFunOnFinite ℂ ℂ G).symm (x ∘ σ.symm))
        have hψx : ψ x = blocksToFun n (Φ f) := rfl
        have hΦf : Φ f = f.coeff.sum fun g r => r • Φ (MonoidAlgebra.single g 1) :=
          MonoidAlgebra.lift_unique Φ.toAlgHom f
        have hcoeff : ∀ g : G, f.coeff g = x (σ.symm g) := by
          intro g
          rfl
        ext c
        rw [hψx, hΦf, Finsupp.sum_fintype _ _ (fun _ => by simp)]
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
          Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [← Equiv.sum_comp σ]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hcoeff (σ a), Equiv.symm_apply_apply]
        ring
      let N : Matrix (Entry n) (Entry n) ℂ := fun a d => ψ.symm (Pi.single d 1) a
      have hMN : Mᵀ * N = 1 := by
        ext c d
        have h1 : (Mᵀ * N) c d = Mᵀ.mulVec (ψ.symm (Pi.single d 1)) c := by
          rw [Matrix.mul_apply]
          simp [Matrix.mulVec, dotProduct, N]
        rw [h1, ← hψ, ψ.apply_symm_apply, Matrix.one_apply]
        by_cases hcd : c = d
        · subst hcd
          simp
        · simp [hcd]
      have hdet : N.det * M.det = 1 := by
        rw [mul_comm, ← Matrix.det_transpose, ← Matrix.det_mul, hMN, Matrix.det_one]
      let val : Vars n → ℂ
        | none => N.det
        | some (a, c) => M a c
      let ev : MvPolynomial (Vars n) ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval (R := ℚ) val
      have hev_M : ev.mapMatrix (genericRows n) = M := by
        ext a c
        simp [genericRows, ev, val]
      have hvanish : ∀ p ∈ equations n e t, ev p = 0 := by
        intro p hp
        rcases hp with (hp | ⟨c, rfl⟩) | ⟨⟨a, b, c⟩, rfl⟩
        · rw [Set.mem_singleton_iff] at hp
          subst hp
          rw [map_sub, map_mul, map_one, AlgHom.map_det, hev_M]
          simp [ev, val, hdet]
        · dsimp only
          have h1 : MonoidAlgebra.single (σ e) (1 : ℂ) = 1 := by
            simp [e, MonoidAlgebra.one_def]
          have hΦ1 : Φ (MonoidAlgebra.single (σ e) 1) = 1 := by
            rw [h1, map_one]
          have hMec : M e c = if c.2.1 = c.2.2 then 1 else 0 := by
            change (Φ (MonoidAlgebra.single (σ e) 1)) c.1 c.2.1 c.2.2 = _
            rw [hΦ1]
            simp [Matrix.one_apply]
          split_ifs with h
          · simp [genericRows, ev, val, hMec, h]
          · simp [genericRows, ev, val, hMec, h]
        · dsimp only
          have hmul :
              MonoidAlgebra.single (σ (t a b)) (1 : ℂ) =
                MonoidAlgebra.single (σ a) 1 * MonoidAlgebra.single (σ b) 1 := by
            simp [t, MonoidAlgebra.single_mul_single]
          have hΦmul :
              Φ (MonoidAlgebra.single (σ (t a b)) 1) =
                Φ (MonoidAlgebra.single (σ a) 1) * Φ (MonoidAlgebra.single (σ b) 1) := by
            rw [hmul, map_mul]
          have hMmul :
              M (t a b) c = ∑ k : Fin (n c.1), M a ⟨c.1, c.2.1, k⟩ * M b ⟨c.1, k, c.2.2⟩ := by
            change (Φ (MonoidAlgebra.single (σ (t a b)) 1)) c.1 c.2.1 c.2.2 = _
            rw [hΦmul, Pi.mul_apply, Matrix.mul_apply]
            rfl
          simp [genericRows, ev, val, hMmul]
      have hle : Ideal.span (equations n e t) ≤ RingHom.ker ev.toRingHom :=
        Ideal.span_le.mpr fun p hp => by
          simpa [RingHom.mem_ker] using hvanish p hp
      intro htop
      have h1 : (1 : MvPolynomial (Vars n) ℚ) ∈ RingHom.ker ev.toRingHom := by
        apply hle
        rw [htop]
        trivial
      rw [RingHom.mem_ker] at h1
      simp at h1
  · rintro ⟨e, t, hinv, hproper⟩
    classical
    have hzero : (MvPolynomial.zeroLocus ℂ (Ideal.span (equations n e t))).Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      have hrad : (Ideal.span (equations n e t)).radical = ⊤ := by
        rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ), h,
          MvPolynomial.vanishingIdeal_empty]
      have h1 : (1 : MvPolynomial (Vars n) ℚ) ∈ (Ideal.span (equations n e t)).radical := by
        rw [hrad]
        trivial
      rcases h1 with ⟨k, hk⟩
      rw [one_pow] at hk
      exact hproper ((Ideal.eq_top_iff_one _).mpr hk)
    obtain ⟨val, hval⟩ := hzero
    let ev : MvPolynomial (Vars n) ℚ →ₐ[ℚ] ℂ := MvPolynomial.aeval (R := ℚ) val
    have hvanish : ∀ p ∈ equations n e t, ev p = 0 := fun p hp =>
      hval p (Ideal.subset_span hp)
    let M : Matrix (Entry n) (Entry n) ℂ := fun a c => val (some (a, c))
    have hev_M : ev.mapMatrix (genericRows n) = M := by
      ext a c
      simp [genericRows, ev, M]
    have hdet_eq : val none * M.det = 1 := by
      have hp : MvPolynomial.X none * (genericRows n).det - 1 ∈ equations n e t :=
        Or.inl (Or.inl (Set.mem_singleton _))
      have h0 := hvanish _ hp
      rw [map_sub, map_mul, map_one, AlgHom.map_det, hev_M] at h0
      simp only [ev, MvPolynomial.aeval_X] at h0
      exact sub_eq_zero.mp h0
    have hMT_unit : IsUnit Mᵀ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
      exact isUnit_iff_exists_inv'.mpr ⟨val none, hdet_eq⟩
    obtain ⟨u, hu⟩ := hMT_unit
    let N : Matrix (Entry n) (Entry n) ℂ := ↑u⁻¹
    have hNM : N * Mᵀ = 1 := by
      change (↑u⁻¹ : Matrix (Entry n) (Entry n) ℂ) * Mᵀ = 1
      rw [← hu]
      exact Units.inv_mul u
    have hMN : Mᵀ * N = 1 := by
      change Mᵀ * (↑u⁻¹ : Matrix (Entry n) (Entry n) ℂ) = 1
      rw [← hu]
      exact Units.mul_inv u
    let ρ_fun : Entry n → Blocks n := fun a i r s => M a ⟨i, r, s⟩
    have hρ_one : ρ_fun e = 1 := by
      ext i r s
      let c : Entry n := ⟨i, r, s⟩
      have hp :
          genericRows n e c - (if c.2.1 = c.2.2 then 1 else 0) ∈ equations n e t :=
        Or.inl (Or.inr ⟨c, rfl⟩)
      have h0 := hvanish _ hp
      have hMec : M e c = if r = s then 1 else 0 := by
        dsimp only [c] at h0
        split_ifs at h0 ⊢ with h
        · simp only [map_sub, map_one, genericRows, ev, MvPolynomial.aeval_X] at h0
          exact sub_eq_zero.mp h0
        · simp only [sub_zero, genericRows, ev, MvPolynomial.aeval_X] at h0
          exact h0
      change M e c = (1 : Blocks n) i r s
      rw [hMec]
      simp [Matrix.one_apply]
    have hρ_mul : ∀ a b : Entry n, ρ_fun (t a b) = ρ_fun a * ρ_fun b := by
      intro a b
      ext i r s
      let c : Entry n := ⟨i, r, s⟩
      have hp :
          genericRows n (t a b) c -
            ∑ k : Fin (n c.1),
              genericRows n a ⟨c.1, c.2.1, k⟩ * genericRows n b ⟨c.1, k, c.2.2⟩ ∈
            equations n e t :=
        Or.inr ⟨⟨a, b, c⟩, rfl⟩
      have h0 := hvanish _ hp
      simp only [map_sub, map_sum, map_mul, genericRows, ev, MvPolynomial.aeval_X] at h0
      have hMmul :
          M (t a b) c = ∑ k : Fin (n i), M a ⟨i, r, k⟩ * M b ⟨i, k, s⟩ :=
        sub_eq_zero.mp h0
      change M (t a b) c = (ρ_fun a i * ρ_fun b i) r s
      rw [hMmul, Matrix.mul_apply]
    have hρ_inj : Function.Injective ρ_fun := by
      intro a b hab
      have hcol :
          Mᵀ.mulVec (Pi.single a (1 : ℂ) : Entry n → ℂ) =
            Mᵀ.mulVec (Pi.single b (1 : ℂ) : Entry n → ℂ) := by
        ext c
        have hMab : M a c = M b c := by
          have := congr_fun (congr_fun (congr_fun hab c.1) c.2.1) c.2.2
          exact this
        simp [Matrix.mulVec, dotProduct, Pi.single_apply, hMab]
      have hvec : (Pi.single a (1 : ℂ) : Entry n → ℂ) = Pi.single b (1 : ℂ) := by
        have h1 := congr_arg N.mulVec hcol
        rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hNM, Matrix.one_mulVec, Matrix.one_mulVec]
          at h1
        exact h1
      have hval_a := congr_fun hvec a
      simp only [Pi.single_eq_same] at hval_a
      by_contra hne
      rw [Pi.single_eq_of_ne hne] at hval_a
      exact one_ne_zero hval_a
    let : Mul (Entry n) := ⟨t⟩
    let : One (Entry n) := ⟨e⟩
    let : Inv (Entry n) := ⟨fun a => (hinv a).choose⟩
    let : Group (Entry n) :=
      Group.ofLeftAxioms
        (fun a b c => by
          apply hρ_inj
          change ρ_fun (t (t a b) c) = ρ_fun (t a (t b c))
          rw [hρ_mul, hρ_mul, hρ_mul, hρ_mul, mul_assoc])
        (fun a => by
          apply hρ_inj
          change ρ_fun (t e a) = ρ_fun a
          rw [hρ_mul, hρ_one, one_mul])
        (fun a => (hinv a).choose_spec)
    let ρ : Entry n →* Blocks n :=
      { toFun := ρ_fun
        map_one' := hρ_one
        map_mul' := hρ_mul }
    let Φ : MonoidAlgebra ℂ (Entry n) →ₐ[ℂ] Blocks n :=
      MonoidAlgebra.lift ℂ (Blocks n) (Entry n) ρ
    have hΦ_mulVec : ∀ f : MonoidAlgebra ℂ (Entry n), blocksToFun n (Φ f) = Mᵀ.mulVec f.coeff := by
      intro f
      ext c
      rw [MonoidAlgebra.lift_apply, Finsupp.sum_fintype _ _ (fun _ => by simp)]
      simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      change f.coeff a * M a c = M a c * f.coeff a
      ring
    have hΦ_bij : Function.Bijective Φ := by
      constructor
      · intro f g hfg
        have hmv : Mᵀ.mulVec f.coeff = Mᵀ.mulVec g.coeff := by
          rw [← hΦ_mulVec, ← hΦ_mulVec, hfg]
        have hcf : (f.coeff : Entry n → ℂ) = g.coeff := by
          have := congr_arg N.mulVec hmv
          simpa [Matrix.mulVec_mulVec, hNM] using this
        apply (MonoidAlgebra.coeffEquiv (R := ℂ) (M := Entry n)).injective
        ext a
        exact congr_fun hcf a
      · intro B
        let v : Entry n → ℂ := N.mulVec (blocksToFun n B)
        let f : MonoidAlgebra ℂ (Entry n) :=
          (MonoidAlgebra.coeffLinearEquiv ℂ (M := Entry n) (S := ℂ)).symm
            ((Finsupp.linearEquivFunOnFinite ℂ ℂ (Entry n)).symm v)
        refine ⟨f, ?_⟩
        apply (blocksToFun n).injective
        rw [hΦ_mulVec]
        have hf : (f.coeff : Entry n → ℂ) = v := rfl
        rw [hf]
        simp [v, Matrix.mulVec_mulVec, hMN]
    exact ⟨Entry n, inferInstance, inferInstance, ⟨AlgEquiv.ofBijective Φ hΦ_bij⟩⟩
