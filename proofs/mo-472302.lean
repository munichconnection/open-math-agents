import OMAStatements.S_mo_472302

/-!
# Proof of mo-472302

We consider the one-parameter family `α(u) = exp u` and `β(u) = log 2 / u` for `u ∈ (0, 1)`.
For every `u > 0`, `α(u) ^ β(u) = exp (u * (log 2 / u)) = 2 ∈ ℚ`.

For any nonzero polynomial `P ∈ MvPolynomial (Fin 2) ℚ`, multiplying
`P(exp u, log 2 / u) = 0` by `u ^ P.totalDegree` yields a nontrivial exponential polynomial
`∑ r ∈ S, (Q r).eval u * exp (r * u) = 0` with `Q r ≠ 0` for all `r ∈ S`.
Repeated application of Rolle's theorem (shifting by an exponent and differentiating
`natDegree + 1` times) shows that every nontrivial exponential polynomial has only finitely many
real zeros. Since `MvPolynomial (Fin 2) ℚ` is countable whereas `(0, 1)` is uncountable, there
exists `u ∈ (0, 1)` such that `![exp u, log 2 / u]` is algebraically independent over `ℚ`, which
also forces both `exp u` and `log 2 / u` to be irrational.
-/

namespace OMA.S_mo_472302.Proof

open Polynomial

private lemma finite_zeros_of_finite_deriv_zeros {f : ℝ → ℝ} (hf : Differentiable ℝ f)
    (hfin : {u : ℝ | deriv f u = 0}.Finite) : {u : ℝ | f u = 0}.Finite := by
  by_contra hinf
  have hInf : {u : ℝ | f u = 0}.Infinite := hinf
  let T : Finset ℝ := hfin.toFinset
  rcases hInf.exists_subset_card_eq (T.card + 2) with ⟨A, hA_sub, hA_card⟩
  let a : Fin (T.card + 2) ↪o ℝ := A.orderEmbOfFin hA_card
  have hex : ∀ i : Fin (T.card + 1),
      ∃ c : ℝ, c ∈ Set.Ioo (a i.castSucc) (a i.succ) ∧ deriv f c = 0 := by
    intro i
    have hlt : a i.castSucc < a i.succ := a.strictMono Fin.castSucc_lt_succ
    have h0 : f (a i.castSucc) = 0 := hA_sub (Finset.orderEmbOfFin_mem A hA_card i.castSucc)
    have h1 : f (a i.succ) = 0 := hA_sub (Finset.orderEmbOfFin_mem A hA_card i.succ)
    exact exists_deriv_eq_zero hlt hf.continuous.continuousOn (h0.trans h1.symm)
  choose c hc_ioo hc_deriv using hex
  have hc_inj : Function.Injective c := by
    intro i j hij
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a i.succ ≤ a j.castSucc :=
        a.monotone (by exact Fin.succ_le_castSucc_iff.mpr hlt)
      have hlt_c : c i < c j := lt_trans (hc_ioo i).2 (lt_of_le_of_lt hle (hc_ioo j).1)
      exact ne_of_lt hlt_c hij
    · have hle : a j.succ ≤ a i.castSucc :=
        a.monotone (by exact Fin.succ_le_castSucc_iff.mpr hgt)
      have hlt_c : c j < c i := lt_trans (hc_ioo j).2 (lt_of_le_of_lt hle (hc_ioo i).1)
      exact ne_of_gt hlt_c hij
  let g : Fin (T.card + 1) → T := fun i => ⟨c i, hfin.mem_toFinset.mpr (hc_deriv i)⟩
  have hg_inj : Function.Injective g := fun i j h => hc_inj (congrArg Subtype.val h)
  have hle := Fintype.card_le_of_injective g hg_inj
  simp only [Fintype.card_fin, Fintype.card_coe] at hle
  omega

private lemma hasDerivAt_poly_mul_exp (R : Polynomial ℝ) (r u : ℝ) :
    HasDerivAt (fun x => R.eval x * Real.exp (r * x))
      ((R.derivative + C r * R).eval u * Real.exp (r * u)) u := by
  have hR : HasDerivAt (fun x => R.eval x) (R.derivative.eval u) u := R.hasDerivAt u
  have hE : HasDerivAt (fun x => Real.exp (r * x)) (Real.exp (r * u) * (r * 1)) u :=
    ((hasDerivAt_id u).const_mul r).exp
  have hmul := hR.mul hE
  have heq : R.derivative.eval u * Real.exp (r * u) + R.eval u * (Real.exp (r * u) * (r * 1)) =
      (R.derivative + C r * R).eval u * Real.exp (r * u) := by
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C]
    ring
  rwa [heq] at hmul

private lemma poly_deriv_add_C_mul_ne_zero {R : Polynomial ℝ} (hR : R ≠ 0)
    {r : ℝ} (hr : r ≠ 0) : R.derivative + C r * R ≠ 0 := by
  intro h0
  have hc := congrArg (fun p : Polynomial ℝ => p.coeff R.natDegree) h0
  simp only [Polynomial.coeff_add, Polynomial.coeff_derivative, Polynomial.coeff_C_mul,
    Polynomial.coeff_zero] at hc
  have hzero : R.coeff (R.natDegree + 1) = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_self R.natDegree)
  rw [hzero, zero_mul, zero_add] at hc
  have hlc : R.coeff R.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hR
  exact mul_ne_zero hr hlc hc

private lemma finite_zeros_exp_poly_aux {S : Finset ℝ} (h0S : (0 : ℝ) ∉ S)
    (hBase : ∀ Q : ℝ → Polynomial ℝ, (∀ r ∈ S, Q r ≠ 0) →
      {u : ℝ | ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) = 0}.Finite) :
    ∀ (d : ℕ) (P0 : Polynomial ℝ) (Q : ℝ → Polynomial ℝ),
      (P0 = 0 ∨ P0.natDegree < d) →
      (∀ r ∈ S, Q r ≠ 0) →
      {u : ℝ | P0.eval u + ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) = 0}.Finite := by
  intro d
  induction d with
  | zero =>
    intro P0 Q hP0 hQ
    have hP0_eq : P0 = 0 := hP0.resolve_right (Nat.not_lt_zero _)
    subst hP0_eq
    simpa using hBase Q hQ
  | succ k ih =>
    intro P0 Q hP0 hQ
    let f : ℝ → ℝ := fun u => P0.eval u + ∑ r ∈ S, (Q r).eval u * Real.exp (r * u)
    let Q' : ℝ → Polynomial ℝ := fun r => (Q r).derivative + C r * Q r
    have hderiv : ∀ u : ℝ, HasDerivAt f
        (P0.derivative.eval u + ∑ r ∈ S, (Q' r).eval u * Real.exp (r * u)) u := by
      intro u
      have h1 : HasDerivAt (fun x => P0.eval x) (P0.derivative.eval u) u := P0.hasDerivAt u
      have h2 : HasDerivAt (fun x => ∑ r ∈ S, (Q r).eval x * Real.exp (r * x))
          (∑ r ∈ S, (Q' r).eval u * Real.exp (r * u)) u := by
        have hs := HasDerivAt.sum (u := S) (fun r _ => hasDerivAt_poly_mul_exp (Q r) r u)
        have hfn : (∑ r ∈ S, fun x => (Q r).eval x * Real.exp (r * x)) =
            (fun x => ∑ r ∈ S, (Q r).eval x * Real.exp (r * x)) := by
          ext x
          simp
        rwa [hfn] at hs
      exact h1.add h2
    have hf_diff : Differentiable ℝ f := fun u => (hderiv u).differentiableAt
    have hQ' : ∀ r ∈ S, Q' r ≠ 0 := by
      intro r hr
      have hr0 : r ≠ 0 := fun h => h0S (h ▸ hr)
      exact poly_deriv_add_C_mul_ne_zero (hQ r hr) hr0
    have hP0' : P0.derivative = 0 ∨ P0.derivative.natDegree < k := by
      rcases hP0 with rfl | hlt
      · left; simp
      · by_cases hdeg0 : P0.natDegree = 0
        · left
          rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0, Polynomial.derivative_C]
        · right
          have hd := Polynomial.natDegree_derivative_lt hdeg0
          omega
    have hfin_deriv : {u : ℝ | deriv f u = 0}.Finite := by
      have heq : {u : ℝ | deriv f u = 0} =
          {u : ℝ | P0.derivative.eval u + ∑ r ∈ S, (Q' r).eval u * Real.exp (r * u) = 0} := by
        ext u
        simp only [Set.mem_ofPred_eq, (hderiv u).deriv]
      rw [heq]
      exact ih P0.derivative Q' hP0' hQ'
    exact finite_zeros_of_finite_deriv_zeros hf_diff hfin_deriv

private lemma finite_zeros_exp_poly :
    ∀ (m : ℕ) (S : Finset ℝ), S.card = m + 1 →
      ∀ Q : ℝ → Polynomial ℝ, (∀ r ∈ S, Q r ≠ 0) →
        {u : ℝ | ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) = 0}.Finite := by
  intro m
  induction m with
  | zero =>
    intro S hS Q hQ
    rcases Finset.card_eq_one.mp hS with ⟨r0, rfl⟩
    have hQr0 : Q r0 ≠ 0 := hQ r0 (Finset.mem_singleton_self r0)
    have hsub : {u : ℝ | ∑ r ∈ ({r0} : Finset ℝ), (Q r).eval u * Real.exp (r * u) = 0} ⊆
        ((Q r0).roots.toFinset : Set ℝ) := by
      intro u hu
      simp only [Set.mem_ofPred_eq, Finset.sum_singleton] at hu
      have heval : (Q r0).eval u = 0 :=
        (mul_eq_zero.mp hu).resolve_right (ne_of_gt (Real.exp_pos _))
      exact Finset.mem_coe.mpr (Multiset.mem_toFinset.mpr
        ((Polynomial.mem_roots hQr0).mpr heval))
    exact ((Q r0).roots.toFinset.finite_toSet).subset hsub
  | succ k ih =>
    intro S hS Q hQ
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    rcases hSne with ⟨r0, hr0⟩
    let S0 : Finset ℝ := S.erase r0
    let S' : Finset ℝ := S0.image (fun r => r - r0)
    have h0S' : (0 : ℝ) ∉ S' := by
      intro h0
      rcases Finset.mem_image.mp h0 with ⟨r, hr, hsub⟩
      have hrr0 : r = r0 := sub_eq_zero.mp hsub
      exact (Finset.mem_erase.mp hr).1 hrr0
    have hS'_card : S'.card = k + 1 := by
      have hinj : Set.InjOn (fun r : ℝ => r - r0) (S0 : Set ℝ) := fun a _ b _ h =>
        sub_left_injective h
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hr0, hS]
      omega
    let Q' : ℝ → Polynomial ℝ := fun r => Q (r + r0)
    have hQ' : ∀ r ∈ S', Q' r ≠ 0 := by
      intro r hr
      rcases Finset.mem_image.mp hr with ⟨s, hs, rfl⟩
      have hsS : s ∈ S := Finset.mem_of_mem_erase hs
      simpa [Q', sub_add_cancel] using hQ s hsS
    have heq : {u : ℝ | ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) = 0} =
        {u : ℝ | (Q r0).eval u + ∑ r ∈ S', (Q' r).eval u * Real.exp (r * u) = 0} := by
      ext u
      simp only [Set.mem_ofPred_eq]
      have hsum : ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) =
          ((Q r0).eval u + ∑ r ∈ S', (Q' r).eval u * Real.exp (r * u)) * Real.exp (r0 * u) := by
        rw [← Finset.add_sum_erase S (fun r => (Q r).eval u * Real.exp (r * u)) hr0, add_mul]
        congr 1
        rw [Finset.sum_mul]
        have hinj : ∀ a ∈ S0, ∀ b ∈ S0, a - r0 = b - r0 → a = b := fun a _ b _ h =>
          sub_left_injective h
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl (fun s _ => ?_)
        simp only [Q', sub_add_cancel]
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      rw [hsum]
      exact ⟨fun h => (mul_eq_zero.mp h).resolve_right (ne_of_gt (Real.exp_pos _)),
        fun h => by rw [h, zero_mul]⟩
    rw [heq]
    exact finite_zeros_exp_poly_aux h0S' (ih S' hS'_card)
      ((Q r0).natDegree + 1) (Q r0) Q' (Or.inr (Nat.lt_succ_self _)) hQ'

private lemma finite_zeros_mvpoly (P : MvPolynomial (Fin 2) ℚ) (hP : P ≠ 0) :
    {u : ℝ | 0 < u ∧ MvPolynomial.aeval ![Real.exp u, Real.log 2 / u] P = 0}.Finite := by
  let D : ℕ := P.totalDegree
  let pc : (Fin 2 →₀ ℕ) → ℝ := fun d => ((P.coeff d : ℚ) : ℝ)
  let S : Finset ℝ := P.support.image (fun d => (d 0 : ℝ))
  let Q : ℝ → Polynomial ℝ := fun r =>
    ∑ d ∈ P.support.filter (fun d => (d 0 : ℝ) = r),
      C (pc d * (Real.log 2) ^ (d 1)) * X ^ (D - d 1)
  have hSne : S.Nonempty := (MvPolynomial.support_nonempty.mpr hP).image _
  have hQ_ne : ∀ r ∈ S, Q r ≠ 0 := by
    intro r hr
    rcases Finset.mem_image.mp hr with ⟨d0, hd0_supp, rfl⟩
    have hd0_le : d0 1 ≤ D := by
      have h1 : d0 1 ≤ d0.sum (fun _ k => k) := by
        rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
        omega
      exact le_trans h1 (MvPolynomial.le_totalDegree hd0_supp)
    intro hQ0
    have hc := congrArg (fun p : Polynomial ℝ => p.coeff (D - d0 1)) hQ0
    rw [Polynomial.coeff_zero] at hc
    simp only [Q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow] at hc
    have hsingle :
        ∑ d ∈ P.support.filter (fun d => (d 0 : ℝ) = (d0 0 : ℝ)),
          (if D - d0 1 = D - d 1 then pc d * (Real.log 2) ^ (d 1) else 0) =
          pc d0 * (Real.log 2) ^ (d0 1) := by
      rw [Finset.sum_eq_single d0]
      · simp
      · intro d hd hne
        have hd_supp : d ∈ P.support := (Finset.mem_filter.mp hd).1
        have hd_0 : d 0 = d0 0 := Nat.cast_injective (Finset.mem_filter.mp hd).2
        have hd_le : d 1 ≤ D := by
          have h1 : d 1 ≤ d.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
            omega
          exact le_trans h1 (MvPolynomial.le_totalDegree hd_supp)
        have h1_ne : d 1 ≠ d0 1 := by
          intro h1_eq
          apply hne
          ext i
          fin_cases i
          · exact hd_0
          · exact h1_eq
        have hsub_ne : D - d0 1 ≠ D - d 1 := by omega
        simp [hsub_ne]
      · intro hnot
        exact False.elim (hnot (Finset.mem_filter.mpr ⟨hd0_supp, rfl⟩))
    rw [hsingle] at hc
    have hcoeff_ne : pc d0 ≠ 0 :=
      Rat.cast_ne_zero.mpr (MvPolynomial.mem_support_iff.mp hd0_supp)
    have hlog_ne : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    exact mul_ne_zero hcoeff_ne (pow_ne_zero _ hlog_ne) hc
  have hsub : {u : ℝ | 0 < u ∧ MvPolynomial.aeval ![Real.exp u, Real.log 2 / u] P = 0} ⊆
      {u : ℝ | ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) = 0} := by
    intro u ⟨hu_pos, haeval⟩
    simp only [Set.mem_ofPred_eq]
    have hu_ne : u ≠ 0 := ne_of_gt hu_pos
    have hexp_eq : u ^ D * MvPolynomial.aeval ![Real.exp u, Real.log 2 / u] P =
        ∑ r ∈ S, (Q r).eval u * Real.exp (r * u) := by
      rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq', Finset.mul_sum]
      have hterm : ∀ d ∈ P.support,
          u ^ D * (algebraMap ℚ ℝ (P.coeff d) * ∏ i : Fin 2, (![Real.exp u, Real.log 2 / u] i) ^ (d i)) =
            (pc d * (Real.log 2) ^ (d 1) * u ^ (D - d 1)) * Real.exp ((d 0 : ℝ) * u) := by
        intro d hd
        have hd_le : d 1 ≤ D := by
          have h1 : d 1 ≤ d.sum (fun _ k => k) := by
            rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two]
            omega
          exact le_trans h1 (MvPolynomial.le_totalDegree hd)
        rw [Fin.prod_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, eq_ratCast]
        have hpow_u : u ^ D * (Real.log 2 / u) ^ (d 1) = (Real.log 2) ^ (d 1) * u ^ (D - d 1) := by
          rw [div_pow, ← mul_div_assoc, div_eq_iff (pow_ne_zero _ hu_ne)]
          calc
            u ^ D * (Real.log 2) ^ (d 1) = (Real.log 2) ^ (d 1) * u ^ ((D - d 1) + d 1) := by
              rw [Nat.sub_add_cancel hd_le, mul_comm]
            _ = (Real.log 2) ^ (d 1) * u ^ (D - d 1) * u ^ (d 1) := by
              rw [pow_add, mul_assoc]
        have hexp_pow : (Real.exp u) ^ (d 0) = Real.exp ((d 0 : ℝ) * u) := by
          rw [← Real.exp_nat_mul]
        change u ^ D * (pc d * ((Real.exp u) ^ (d 0) * (Real.log 2 / u) ^ (d 1))) = _
        calc
          u ^ D * (pc d * ((Real.exp u) ^ (d 0) * (Real.log 2 / u) ^ (d 1)))
              = pc d * (u ^ D * (Real.log 2 / u) ^ (d 1)) * (Real.exp u) ^ (d 0) := by
                ring
          _ = (pc d * (Real.log 2) ^ (d 1) * u ^ (D - d 1)) *
                Real.exp ((d 0 : ℝ) * u) := by
                rw [hpow_u, hexp_pow]
                ring
      rw [Finset.sum_congr rfl hterm]
      have hfiber := Finset.sum_fiberwise_of_maps_to (s := P.support) (t := S)
        (g := fun d => (d 0 : ℝ))
        (f := fun d => (pc d * (Real.log 2) ^ (d 1) * u ^ (D - d 1)) *
          Real.exp ((d 0 : ℝ) * u))
        (fun d hd => Finset.mem_image_of_mem _ hd)
      rw [← hfiber]
      refine Finset.sum_congr rfl (fun r _ => ?_)
      simp only [Q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [(Finset.mem_filter.mp hd).2]
    rw [← hexp_eq, haeval, mul_zero]
  have hScard : S.card = (S.card - 1) + 1 := by
    have := Finset.card_pos.mpr hSne
    omega
  exact (finite_zeros_exp_poly (S.card - 1) S hScard Q hQ_ne).subset hsub

private lemma countable_mvpoly_fin2_rat : Countable (MvPolynomial (Fin 2) ℚ) := by
  let encode : MvPolynomial (Fin 2) ℚ → Finset ((ℕ × ℕ) × ℚ) := fun P =>
    P.support.image (fun d => ((d 0, d 1), P.coeff d))
  have hinj : Function.Injective encode := by
    intro P Q hPQ
    ext d
    by_cases hP0 : P.coeff d = 0
    · by_contra hne
      have hQ0 : Q.coeff d ≠ 0 := by
        rw [hP0] at hne
        exact Ne.symm hne
      have hmemQ : ((d 0, d 1), Q.coeff d) ∈ encode Q :=
        Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hQ0)
      rw [← hPQ] at hmemQ
      rcases Finset.mem_image.mp hmemQ with ⟨d', hd', hpair⟩
      have hd_eq : d' = d := by
        ext i
        fin_cases i
        · exact congrArg (fun p : (ℕ × ℕ) × ℚ => p.1.1) hpair
        · exact congrArg (fun p : (ℕ × ℕ) × ℚ => p.1.2) hpair
      have hcoeff : P.coeff d' = Q.coeff d := congrArg Prod.snd hpair
      rw [hd_eq, hP0] at hcoeff
      exact hQ0 hcoeff.symm
    · have hmemP : ((d 0, d 1), P.coeff d) ∈ encode P :=
        Finset.mem_image_of_mem _ (MvPolynomial.mem_support_iff.mpr hP0)
      rw [hPQ] at hmemP
      rcases Finset.mem_image.mp hmemP with ⟨d', _, hpair⟩
      have hd_eq : d' = d := by
        ext i
        fin_cases i
        · exact congrArg (fun p : (ℕ × ℕ) × ℚ => p.1.1) hpair
        · exact congrArg (fun p : (ℕ × ℕ) × ℚ => p.1.2) hpair
      have hcoeff : Q.coeff d' = P.coeff d := congrArg Prod.snd hpair
      rw [hd_eq] at hcoeff
      exact hcoeff.symm
  exact hinj.countable

private theorem mo_472302_main :
    ∃ alpha beta : ℝ,
      0 < alpha ∧ Irrational alpha ∧ Irrational beta ∧
      AlgebraicIndependent ℚ ![alpha, beta] ∧
      ∃ q : ℚ, alpha ^ beta = (q : ℝ) := by
  have : Countable (MvPolynomial (Fin 2) ℚ) := countable_mvpoly_fin2_rat
  let Bad : Set ℝ :=
    ⋃ P : {P : MvPolynomial (Fin 2) ℚ // P ≠ 0},
      {u : ℝ | 0 < u ∧ MvPolynomial.aeval ![Real.exp u, Real.log 2 / u] P.1 = 0}
  have hBad_cnt : Bad.Countable :=
    Set.countable_iUnion (fun P => (finite_zeros_mvpoly P.1 P.2).countable)
  have hIoo_uncnt : ¬ (Set.Ioo (0 : ℝ) 1).Countable := by
    intro hcnt
    have : Countable ↑(Set.Ioo (0 : ℝ) 1) := hcnt.to_subtype
    have hle : Cardinal.mk ↑(Set.Ioo (0 : ℝ) 1) ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
    rw [Cardinal.mk_Ioo_real (zero_lt_one : (0 : ℝ) < 1)] at hle
    exact not_le_of_gt Cardinal.aleph0_lt_continuum hle
  have hne : (Set.Ioo (0 : ℝ) 1 \ Bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hIoo_uncnt (hBad_cnt.mono hemp)
  rcases hne with ⟨u, hu_ioo, hu_not_bad⟩
  have hu_pos : 0 < u := hu_ioo.1
  let alpha : ℝ := Real.exp u
  let beta : ℝ := Real.log 2 / u
  have hind : AlgebraicIndependent ℚ ![alpha, beta] := by
    rw [algebraicIndependent_iff]
    intro P hP
    by_contra hPne
    apply hu_not_bad
    exact Set.mem_iUnion.mpr ⟨⟨P, hPne⟩, ⟨hu_pos, hP⟩⟩
  have hirr_alpha : Irrational alpha := by
    rintro ⟨q, hq⟩
    have h0 : MvPolynomial.aeval ![alpha, beta] (MvPolynomial.X (0 : Fin 2) - MvPolynomial.C q) = 0 := by
      simp [hq]
    have hP0 := (algebraicIndependent_iff.mp hind) _ h0
    have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ => P.coeff (Finsupp.single (0 : Fin 2) 1)) hP0
    have hne0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (0 : Fin 2) 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne0] at hc
  have hirr_beta : Irrational beta := by
    rintro ⟨q, hq⟩
    have h0 : MvPolynomial.aeval ![alpha, beta] (MvPolynomial.X (1 : Fin 2) - MvPolynomial.C q) = 0 := by
      simp [hq]
    have hP0 := (algebraicIndependent_iff.mp hind) _ h0
    have hc := congrArg (fun P : MvPolynomial (Fin 2) ℚ => P.coeff (Finsupp.single (1 : Fin 2) 1)) hP0
    have hne1 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single (1 : Fin 2) 1 :=
      (Finsupp.single_ne_zero.mpr one_ne_zero).symm
    simp [MvPolynomial.coeff_X, MvPolynomial.coeff_C, hne1] at hc
  refine ⟨alpha, beta, Real.exp_pos u, hirr_alpha, hirr_beta, hind, 2, ?_⟩
  rw [Real.rpow_def_of_pos (Real.exp_pos u), Real.log_exp]
  have hmul : u * (Real.log 2 / u) = Real.log 2 := mul_div_cancel₀ (Real.log 2) (ne_of_gt hu_pos)
  rw [hmul, Real.exp_log (by norm_num)]
  norm_num

end OMA.S_mo_472302.Proof

theorem OMA.solution : type_of% @OMA.S_mo_472302.main :=
  OMA.S_mo_472302.Proof.mo_472302_main
