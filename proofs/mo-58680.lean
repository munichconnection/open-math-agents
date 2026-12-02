import OMAStatements.S_mo_58680

/-!
# Proof of MO 58680: Counterexample via `C^k([0, 1], ℂ)` inside `C([0, 1], ℂ)`

We construct the family `B k` (`k : ℕ`) of dense Banach `*-`subalgebras of `C([0, 1], ℂ)` given by
`C^k([0, 1], ℂ)` equipped with the submultiplicative `*-`algebra norm
`‖f‖_k = ∑_{j=0}^k (1 / j!) * ‖f^{(j)}‖_{C([0, 1])}`.

1. Each `B k` is a Banach `*-`subalgebra of `C([0, 1], ℂ)` (submultiplicativity follows from
   Leibniz's rule `iteratedDerivWithin_mul`; star-isometry from `Complex.conjCLE`; completeness
   from uniform convergence of derivatives via FTC).
2. Each `B k` is stable under holomorphic functional calculus (`DifferentiableOn.contDiffOn`
   restricted from `ℂ` to `ℝ`, composed with `ContDiffOn ℝ k`).
3. Every complex polynomial belongs to `Asup B` (its derivatives vanish past its degree), so by
   Weierstrass approximation (`exists_polynomial_near_continuousMap`), `Asup B` and every `B k`
   are dense in `C([0, 1], ℂ)`.
4. The polynomial `a(x) = x² + 1/4` lies in `Asup B` and is invertible in `C([0, 1], ℂ)` with
   inverse `b(x) = (x² + 1/4)⁻¹`. By Leibniz's rule on `(x² + 1/4) * b(x) = 1` at `x = 0`,
   `b^{(2m)}(0) / (2m)! = (-1)^m * 4^{m+1}`, so `‖b‖_{2m} ≥ 4^{m+1}` is unbounded in `m`.
   Hence `b ∉ Asup B`, and `Asup B` is not stable under holomorphic functional calculus.
-/

namespace OMA.P_mo_58680

open Filter Topology OMA.S_mo_58680
open scoped Polynomial

private abbrev I : Set ℝ := Set.Icc (0 : ℝ) 1
private abbrev A := C(I, ℂ)

private lemma hI : UniqueDiffOn ℝ I := uniqueDiffOn_Icc zero_lt_one

/-- Canonical continuous extension of `f : C([0, 1], ℂ)` to `ℝ` via clamping to `[0, 1]`. -/
private noncomputable def ext01 (f : A) : ℝ → ℂ :=
  fun x => f (Set.projIcc (0 : ℝ) 1 zero_le_one x)

private lemma ext01_apply_of_mem (f : A) {x : ℝ} (hx : x ∈ I) : ext01 f x = f ⟨x, hx⟩ := by
  simp [ext01, Set.projIcc_of_mem zero_le_one hx]

private lemma ext01_continuous (f : A) : Continuous (ext01 f) :=
  f.continuous.comp continuous_projIcc

private lemma norm_star_A (f : A) : ‖star f‖ = ‖f‖ := by
  apply le_antisymm
  · rw [ContinuousMap.norm_le _ (norm_nonneg f)]
    intro x
    simpa [ContinuousMap.star_apply, Complex.norm_conj] using f.norm_coe_le_norm x
  · rw [ContinuousMap.norm_le _ (norm_nonneg (star f))]
    intro x
    have h := (star f).norm_coe_le_norm x
    simpa [ContinuousMap.star_apply, Complex.norm_conj] using h

private lemma iteratedDerivWithin_const_pos {j : ℕ} (hj : 0 < j) (c : ℂ) (x : ℝ) :
    iteratedDerivWithin j (fun _ : ℝ => c) I x = 0 := by
  cases j with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [iteratedDerivWithin_one]
      simp
    | succ m =>
      rw [iteratedDerivWithin_succ]
      have h0 : iteratedDerivWithin (m + 1) (fun _ : ℝ => c) I = fun _ => (0 : ℂ) := by
        ext y
        exact iteratedDerivWithin_const_pos (Nat.succ_pos m) c y
      rw [h0]
      simp

private lemma iteratedDeriv_const_pos {j : ℕ} (hj : 0 < j) (c : ℂ) (x : ℝ) :
    iteratedDeriv j (fun _ : ℝ => c) x = 0 := by
  cases j with
  | zero => omega
  | succ m =>
    cases m with
    | zero =>
      rw [iteratedDeriv_one]
      exact deriv_const x c
    | succ m =>
      rw [iteratedDeriv_succ]
      have h0 : iteratedDeriv (m + 1) (fun _ : ℝ => c) = fun _ => (0 : ℂ) := by
        ext y
        exact iteratedDeriv_const_pos (Nat.succ_pos m) c y
      rw [h0]
      exact deriv_const x (0 : ℂ)

/-! ### Section 1: `C^k([0, 1], ℂ)` as a `StarSubalgebra` and its Banach `*-`algebra norm -/

private lemma contDiffOn_conj {k : ℕ} {F : ℝ → ℂ} (hF : ContDiffOn ℝ k F I) :
    ContDiffOn ℝ k (fun x => star (F x)) I := by
  have h : (fun x => star (F x)) = Complex.conjCLE ∘ F := rfl
  rw [h]
  exact (Complex.conjCLE.contDiff.contDiffOn).comp hF (Set.mapsTo_univ _ _)

private lemma iteratedDerivWithin_conj {F : ℝ → ℂ} (k : ℕ) (hF : ContDiffOn ℝ k F I) :
    ∀ j : ℕ, j ≤ k → ∀ x ∈ I,
      iteratedDerivWithin j (fun t => star (F t)) I x = star (iteratedDerivWithin j F I x) := by
  intro j
  induction j with
  | zero =>
    intro _ x _
    simp [iteratedDerivWithin_zero]
  | succ j ih =>
    intro hjk x hx
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hj_lt : (j : WithTop ℕ∞) < (k : WithTop ℕ∞) := by
      exact_mod_cast (Nat.lt_of_succ_le hjk)
    have hdiff : DifferentiableWithinAt ℝ (iteratedDerivWithin j F I) I x :=
      hF.differentiableOn_iteratedDerivWithin hj_lt hI x hx
    have hcongr : Set.EqOn (iteratedDerivWithin j (fun t => star (F t)) I)
        (fun t => Complex.conjCLE (iteratedDerivWithin j F I t)) I :=
      fun t ht => ih (Nat.le_of_succ_le hjk) t ht
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hcomp : HasDerivWithinAt (Complex.conjCLE ∘ iteratedDerivWithin j F I)
        (Complex.conjCLE (derivWithin (iteratedDerivWithin j F I) I x)) I x :=
      Complex.conjCLE.hasFDerivAt.comp_hasDerivWithinAt x hdiff.hasDerivWithinAt
    exact hcomp.derivWithin (hI x hx)

private noncomputable def CkSubalg (k : ℕ) : StarSubalgebra ℂ A where
  carrier := {f : A | ContDiffOn ℝ k (ext01 f) I}
  mul_mem' := fun hf hg => hf.mul hg
  one_mem' := contDiffOn_const
  add_mem' := fun hf hg => hf.add hg
  zero_mem' := contDiffOn_const
  algebraMap_mem' := fun _ => contDiffOn_const
  star_mem' := fun hf => contDiffOn_conj hf

private lemma continuousOn_iteratedDerivWithin_of_mem {k j : ℕ} (hjk : j ≤ k)
    {f : A} (hf : f ∈ CkSubalg k) :
    ContinuousOn (iteratedDerivWithin j (ext01 f) I) I :=
  ((contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI).mp hf).1 j hjk

/-- The `j`-th derivative of `f ∈ C^k([0, 1], ℂ)` viewed as an element of `C([0, 1], ℂ)`. -/
private noncomputable def derivMap (k j : ℕ) (hjk : j ≤ k) (f : CkSubalg k) : A :=
  ⟨fun x : I => iteratedDerivWithin j (ext01 f.1) I x.1,
    (continuousOn_iteratedDerivWithin_of_mem hjk f.2).comp_continuous continuous_subtype_val
      (fun x => x.2)⟩

private lemma derivMap_zero (k : ℕ) (f : CkSubalg k) :
    derivMap k 0 (Nat.zero_le k) f = f.1 := by
  ext x
  simp [derivMap, iteratedDerivWithin_zero, ext01_apply_of_mem f.1 x.2]

private lemma derivMap_add (k j : ℕ) (hjk : j ≤ k) (f g : CkSubalg k) :
    derivMap k j hjk (f + g) = derivMap k j hjk f + derivMap k j hjk g := by
  ext x
  simp only [derivMap, ContinuousMap.coe_mk, ContinuousMap.add_apply]
  have hf : ContDiffWithinAt ℝ j (ext01 f.1) I x.1 :=
    (f.2.of_le (by exact_mod_cast hjk)) x.1 x.2
  have hg : ContDiffWithinAt ℝ j (ext01 g.1) I x.1 :=
    (g.2.of_le (by exact_mod_cast hjk)) x.1 x.2
  exact iteratedDerivWithin_add x.2 hI hf hg

private lemma derivMap_sub (k j : ℕ) (hjk : j ≤ k) (f g : CkSubalg k) :
    derivMap k j hjk (f - g) = derivMap k j hjk f - derivMap k j hjk g := by
  have h : f = (f - g) + g := by abel
  have hadd := derivMap_add k j hjk (f - g) g
  rw [← h] at hadd
  exact eq_sub_of_add_eq hadd.symm

private lemma derivMap_smul (k j : ℕ) (hjk : j ≤ k) (c : ℂ) (f : CkSubalg k) :
    derivMap k j hjk (c • f) = c • derivMap k j hjk f := by
  ext x
  simp only [derivMap, ContinuousMap.coe_mk, ContinuousMap.smul_apply, smul_eq_mul]
  have hf : ContDiffWithinAt ℝ j (ext01 f.1) I x.1 :=
    (f.2.of_le (by exact_mod_cast hjk)) x.1 x.2
  exact iteratedDerivWithin_const_mul x.2 hI c hf

private lemma derivMap_star (k j : ℕ) (hjk : j ≤ k) (f : CkSubalg k) :
    derivMap k j hjk (star f) = star (derivMap k j hjk f) := by
  ext x
  simp only [derivMap, ContinuousMap.coe_mk, ContinuousMap.star_apply]
  exact iteratedDerivWithin_conj k f.2 j hjk x.1 x.2

/-- The `C^k` Banach `*-`algebra norm: `∑_{j=0}^k (1 / j!) * ‖f^{(j)}‖_{C([0, 1])}`. -/
private noncomputable def ckNorm (k : ℕ) (f : CkSubalg k) : ℝ :=
  ∑ j ∈ Finset.attach (Finset.range (k + 1)),
    (1 / ((j.1.factorial : ℕ) : ℝ)) *
      ‖derivMap k j.1 (Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)) f‖

private lemma ckNorm_eq_sum (k : ℕ) (f : CkSubalg k) :
    ckNorm k f = ∑ j ∈ Finset.range (k + 1),
      if h : j ≤ k then (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j h f‖ else 0 := by
  unfold ckNorm
  rw [← Finset.sum_attach (Finset.range (k + 1))]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hjk : j.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
  rw [dif_pos hjk]

private lemma ckNorm_nonneg (k : ℕ) (f : CkSubalg k) : 0 ≤ ckNorm k f := by
  refine Finset.sum_nonneg fun j _ => mul_nonneg (by positivity) (norm_nonneg _)

private lemma ckNorm_ge_cstar (k : ℕ) (f : CkSubalg k) : ‖f.1‖ ≤ ckNorm k f := by
  rw [ckNorm_eq_sum]
  have hmem : 0 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
  have hle := Finset.single_le_sum
    (f := fun j => if h : j ≤ k then (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j h f‖ else 0)
    (fun j _ => by split_ifs <;> positivity) hmem
  simpa [derivMap_zero] using hle

private lemma term_le_ckNorm (k j : ℕ) (hjk : j ≤ k) (f : CkSubalg k) :
    (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j hjk f‖ ≤ ckNorm k f := by
  rw [ckNorm_eq_sum]
  have hmem : j ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hjk)
  have hle := Finset.single_le_sum
    (f := fun i => if h : i ≤ k then (1 / ((i.factorial : ℕ) : ℝ)) * ‖derivMap k i h f‖ else 0)
    (fun i _ => by split_ifs <;> positivity) hmem
  simpa [hjk] using hle

private lemma ckNorm_eq_zero (k : ℕ) (f : CkSubalg k) : ckNorm k f = 0 ↔ f = 0 := by
  constructor
  · intro h0
    have hle : ‖f.1‖ ≤ 0 := by linarith [ckNorm_ge_cstar k f]
    have h1 : f.1 = 0 := norm_le_zero_iff.mp hle
    exact Subtype.ext h1
  · rintro rfl
    rw [ckNorm_eq_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with h
    · have hzero : derivMap k j h 0 = 0 := by
        ext x
        change iteratedDerivWithin j (fun _ : ℝ => (0 : ℂ)) I x.1 = 0
        cases j with
        | zero => simp
        | succ m => exact iteratedDerivWithin_const_pos (Nat.succ_pos m) 0 x.1
      simp [hzero]
    · rfl

private lemma ckNorm_add_le (k : ℕ) (f g : CkSubalg k) :
    ckNorm k (f + g) ≤ ckNorm k f + ckNorm k g := by
  unfold ckNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← mul_add, derivMap_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (by positivity)

private lemma ckNorm_smul (k : ℕ) (c : ℂ) (f : CkSubalg k) :
    ckNorm k (c • f) = ‖c‖ * ckNorm k f := by
  unfold ckNorm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivMap_smul, norm_smul]
  ring

private lemma ckNorm_star (k : ℕ) (f : CkSubalg k) : ckNorm k (star f) = ckNorm k f := by
  unfold ckNorm
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [derivMap_star, norm_star_A]

private lemma ckNorm_one (k : ℕ) : ckNorm k 1 = 1 := by
  rw [ckNorm_eq_sum]
  rw [Finset.sum_eq_single 0]
  · simp [derivMap_zero]
  · intro j _ hj0
    split_ifs with h
    · have hzero : derivMap k j h 1 = 0 := by
        ext x
        change iteratedDerivWithin j (fun _ : ℝ => (1 : ℂ)) I x.1 = 0
        exact iteratedDerivWithin_const_pos (Nat.pos_of_ne_zero hj0) 1 x.1
      simp [hzero]
    · rfl
  · intro h0
    exact False.elim (h0 (Finset.mem_range.mpr (Nat.succ_pos k)))

private lemma ckNorm_mul_le (k : ℕ) (f g : CkSubalg k) :
    ckNorm k (f * g) ≤ ckNorm k f * ckNorm k g := by
  let a : ℕ → ℝ := fun i =>
    if h : i ≤ k then (1 / ((i.factorial : ℕ) : ℝ)) * ‖derivMap k i h f‖ else 0
  let b : ℕ → ℝ := fun i =>
    if h : i ≤ k then (1 / ((i.factorial : ℕ) : ℝ)) * ‖derivMap k i h g‖ else 0
  have ha_nonneg : ∀ i, 0 ≤ a i := fun i => by dsimp [a]; split_ifs <;> positivity
  have hb_nonneg : ∀ i, 0 ≤ b i := fun i => by dsimp [b]; split_ifs <;> positivity
  have hterm : ∀ j : ℕ, (hj : j ≤ k) →
      (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j hj (f * g)‖ ≤
      ∑ i ∈ Finset.range (j + 1), a i * b (j - i) := by
    intro j hj
    have hsum_nonneg : 0 ≤ ∑ i ∈ Finset.range (j + 1), a i * b (j - i) :=
      Finset.sum_nonneg fun i _ => mul_nonneg (ha_nonneg i) (hb_nonneg (j - i))
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    rw [one_div, inv_mul_le_iff₀ hfac_pos]
    rw [ContinuousMap.norm_le (derivMap k j hj (f * g)) (mul_nonneg hfac_pos.le hsum_nonneg)]
    intro x
    simp only [derivMap, ContinuousMap.coe_mk]
    have hf_cd : ContDiffWithinAt ℝ j (ext01 f.1) I x.1 :=
      (f.2.of_le (by exact_mod_cast hj)) x.1 x.2
    have hg_cd : ContDiffWithinAt ℝ j (ext01 g.1) I x.1 :=
      (g.2.of_le (by exact_mod_cast hj)) x.1 x.2
    have hleib := iteratedDerivWithin_mul x.2 hI hf_cd hg_cd
    change ‖iteratedDerivWithin j (ext01 f.1 * ext01 g.1) I x.1‖ ≤ _
    rw [hleib, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i hi => ?_)
    have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik : i ≤ k := hij.trans hj
    have hjik : j - i ≤ k := (Nat.sub_le j i).trans hj
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    have hchoose : ((j.choose i : ℕ) : ℝ) =
        (j.factorial : ℝ) / ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) := by
      have hnat := Nat.choose_mul_factorial_mul_factorial hij
      have hcast : ((j.choose i : ℕ) : ℝ) * ((i.factorial : ℝ) * ((j - i).factorial : ℝ)) =
          (j.factorial : ℝ) := by
        exact_mod_cast (by linarith : j.choose i * (i.factorial * (j - i).factorial) = j.factorial)
      have hden : (i.factorial : ℝ) * ((j - i).factorial : ℝ) ≠ 0 := by positivity
      exact eq_div_of_mul_eq hden hcast
    have h1 : ‖iteratedDerivWithin i (ext01 f.1) I x.1‖ ≤ ‖derivMap k i hik f‖ :=
      (derivMap k i hik f).norm_coe_le_norm x
    have h2 : ‖iteratedDerivWithin (j - i) (ext01 g.1) I x.1‖ ≤ ‖derivMap k (j - i) hjik g‖ :=
      (derivMap k (j - i) hjik g).norm_coe_le_norm x
    have hab : (j.factorial : ℝ) * (a i * b (j - i)) =
        ((j.choose i : ℕ) : ℝ) * ‖derivMap k i hik f‖ * ‖derivMap k (j - i) hjik g‖ := by
      simp only [a, b, dif_pos hik, dif_pos hjik, hchoose]
      ring
    rw [hab]
    have hprod : ‖iteratedDerivWithin i (ext01 f.1) I x.1‖ *
        ‖iteratedDerivWithin (j - i) (ext01 g.1) I x.1‖ ≤
        ‖derivMap k i hik f‖ * ‖derivMap k (j - i) hjik g‖ :=
      mul_le_mul h1 h2 (norm_nonneg _) (norm_nonneg _)
    calc ((j.choose i : ℕ) : ℝ) * ‖iteratedDerivWithin i (ext01 f.1) I x.1‖ *
            ‖iteratedDerivWithin (j - i) (ext01 g.1) I x.1‖
        = ((j.choose i : ℕ) : ℝ) * (‖iteratedDerivWithin i (ext01 f.1) I x.1‖ *
            ‖iteratedDerivWithin (j - i) (ext01 g.1) I x.1‖) := by ring
      _ ≤ ((j.choose i : ℕ) : ℝ) * (‖derivMap k i hik f‖ * ‖derivMap k (j - i) hjik g‖) :=
            mul_le_mul_of_nonneg_left hprod (by positivity)
      _ = ((j.choose i : ℕ) : ℝ) * ‖derivMap k i hik f‖ * ‖derivMap k (j - i) hjik g‖ := by ring
  rw [ckNorm_eq_sum, ckNorm_eq_sum, ckNorm_eq_sum]
  let S := (Finset.range (k + 1)).sigma (fun j => Finset.range (j + 1))
  let φ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun p => (p.2, p.1 - p.2)
  have hinj : Set.InjOn φ (S : Set (Σ _ : ℕ, ℕ)) := by
    intro p hp q hq heq
    simp only [S, Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
    have h2 : p.2 = q.2 := congrArg Prod.fst heq
    have hsub : p.1 - p.2 = q.1 - q.2 := congrArg Prod.snd heq
    have h1 : p.1 = q.1 := by omega
    cases p; cases q; simp_all
  have hsub : S.image φ ⊆ (Finset.range (k + 1)) ×ˢ (Finset.range (k + 1)) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    simp only [S, Finset.mem_sigma, Finset.mem_range] at hp
    simp only [φ, Finset.mem_product, Finset.mem_range]
    omega
  have himg : ∑ p ∈ S, a p.2 * b (p.1 - p.2) = ∑ q ∈ S.image φ, a q.1 * b q.2 := by
    symm
    exact Finset.sum_image (f := fun q : ℕ × ℕ => a q.1 * b q.2) hinj
  calc (∑ j ∈ Finset.range (k + 1),
          if h : j ≤ k then (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j h (f * g)‖ else 0)
      ≤ ∑ j ∈ Finset.range (k + 1), ∑ i ∈ Finset.range (j + 1), a i * b (j - i) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        rw [dif_pos hjk]
        exact hterm j hjk
    _ = ∑ p ∈ S, a p.2 * b (p.1 - p.2) :=
        (Finset.sum_sigma (Finset.range (k + 1)) (fun j => Finset.range (j + 1))
          (fun p => a p.2 * b (p.1 - p.2))).symm
    _ = ∑ q ∈ S.image φ, a q.1 * b q.2 := himg
    _ ≤ ∑ q ∈ (Finset.range (k + 1)) ×ˢ (Finset.range (k + 1)), a q.1 * b q.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun q _ _ =>
          mul_nonneg (ha_nonneg q.1) (hb_nonneg q.2)
    _ = (∑ i ∈ Finset.range (k + 1), a i) * (∑ m ∈ Finset.range (k + 1), b m) := by
        rw [Finset.sum_mul_sum, Finset.sum_product]

/-! ### Section 2: Completeness of `(CkSubalg k, ckNorm k)` -/

private lemma tendsto_eval_of_tendsto_A {u : ℕ → A} {l : A} (hu : Tendsto u atTop (nhds l)) (x : I) :
    Tendsto (fun n => u n x) atTop (nhds (l x)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero] at hu ⊢
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (u n - l).norm_coe_le_norm x) hu

private lemma ckNorm_complete (k : ℕ) (u : ℕ → CkSubalg k)
    (hu : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m : ℕ, N ≤ m → ∀ n : ℕ, N ≤ n → ckNorm k (u m - u n) < ε) :
    ∃ l : CkSubalg k, ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ckNorm k (u n - l) < ε := by
  have hcauchy : ∀ (j : ℕ) (hj : j ≤ k), CauchySeq (fun n => derivMap k j hj (u n)) := by
    intro j hj
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hfac_pos : (0 : ℝ) < (j.factorial : ℝ) := by positivity
    rcases hu (ε / (j.factorial : ℝ)) (div_pos hε hfac_pos) with ⟨N, hN⟩
    refine ⟨N, fun m hm n hn => ?_⟩
    rw [dist_eq_norm, ← derivMap_sub]
    have hle := term_le_ckNorm k j hj (u m - u n)
    have hlt := hN m hm n hn
    have h1 : (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j hj (u m - u n)‖ <
        ε / (j.factorial : ℝ) := lt_of_le_of_lt hle hlt
    rw [one_div, inv_mul_eq_div] at h1
    exact (div_lt_div_iff_of_pos_right hfac_pos).mp h1
  have hex : ∀ j : ℕ, ∃ g : A, ∀ (hj : j ≤ k),
      Tendsto (fun n => derivMap k j hj (u n)) atTop (nhds g) := by
    intro j
    by_cases hj : j ≤ k
    · obtain ⟨g, hg⟩ := cauchySeq_tendsto_of_complete (hcauchy j hj)
      exact ⟨g, fun _ => hg⟩
    · exact ⟨0, fun h => False.elim (hj h)⟩
  choose g hg using hex
  have hftc_limit : ∀ (j : ℕ), j < k → ∀ x ∈ I,
      ext01 (g j) x - ext01 (g j) 0 = ∫ t in (0 : ℝ)..x, ext01 (g (j + 1)) t := by
    intro j hjk x hx
    have hj : j ≤ k := hjk.le
    have hj1 : j + 1 ≤ k := hjk
    have hstep : ∀ n : ℕ, ext01 (derivMap k j hj (u n)) x - ext01 (derivMap k j hj (u n)) 0 =
        ∫ t in (0 : ℝ)..x, ext01 (derivMap k (j + 1) hj1 (u n)) t := by
      intro n
      have hcongr_j : ∀ t ∈ I, ext01 (derivMap k j hj (u n)) t =
          iteratedDerivWithin j (ext01 (u n).1) I t := fun t ht => by
        simp [ext01_apply_of_mem _ ht, derivMap]
      have hcongr_j1 : ∀ t ∈ I, ext01 (derivMap k (j + 1) hj1 (u n)) t =
          iteratedDerivWithin (j + 1) (ext01 (u n).1) I t := fun t ht => by
        simp [ext01_apply_of_mem _ ht, derivMap]
      have hcont : ContinuousOn (iteratedDerivWithin j (ext01 (u n).1) I) (Set.Icc (0 : ℝ) x) :=
        (continuousOn_iteratedDerivWithin_of_mem hj (u n).2).mono (Set.Icc_subset_Icc_right hx.2)
      have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) x,
          HasDerivAt (iteratedDerivWithin j (ext01 (u n).1) I)
            (iteratedDerivWithin (j + 1) (ext01 (u n).1) I t) t := by
        intro t ht
        have htI : t ∈ I := ⟨ht.1.le, ht.2.le.trans hx.2⟩
        have hlt : (j : WithTop ℕ∞) < (k : WithTop ℕ∞) := by exact_mod_cast hjk
        have hd := ((u n).2.differentiableOn_iteratedDerivWithin hlt hI t htI).hasDerivWithinAt
        rw [← iteratedDerivWithin_succ] at hd
        exact hd.hasDerivAt (Icc_mem_nhds ht.1 (lt_of_lt_of_le ht.2 hx.2))
      have hint : IntervalIntegrable (iteratedDerivWithin (j + 1) (ext01 (u n).1) I)
          MeasureTheory.volume (0 : ℝ) x := by
        refine ((continuousOn_iteratedDerivWithin_of_mem hj1 (u n).2).mono ?_).intervalIntegrable
        rw [Set.uIcc_of_le hx.1]
        exact Set.Icc_subset_Icc_right hx.2
      rw [hcongr_j x hx, hcongr_j 0 ⟨le_rfl, zero_le_one⟩]
      have heq_int : ∫ t in (0 : ℝ)..x, ext01 (derivMap k (j + 1) hj1 (u n)) t =
          ∫ t in (0 : ℝ)..x, iteratedDerivWithin (j + 1) (ext01 (u n).1) I t := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le hx.1] at ht
        exact hcongr_j1 t ⟨ht.1, ht.2.trans hx.2⟩
      rw [heq_int]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1 hcont hderiv hint).symm
    have hLHS : Tendsto (fun n => ext01 (derivMap k j hj (u n)) x - ext01 (derivMap k j hj (u n)) 0)
        atTop (nhds (ext01 (g j) x - ext01 (g j) 0)) := by
      have h1 := tendsto_eval_of_tendsto_A (hg j hj) ⟨x, hx⟩
      have h2 := tendsto_eval_of_tendsto_A (hg j hj) ⟨0, ⟨le_rfl, zero_le_one⟩⟩
      simpa only [ext01_apply_of_mem _ hx, ext01_apply_of_mem _ ⟨le_rfl, zero_le_one⟩] using h1.sub h2
    have hRHS : Tendsto (fun n => ∫ t in (0 : ℝ)..x, ext01 (derivMap k (j + 1) hj1 (u n)) t)
        atTop (nhds (∫ t in (0 : ℝ)..x, ext01 (g (j + 1)) t)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have hnorm : Tendsto (fun n => ‖derivMap k (j + 1) hj1 (u n) - g (j + 1)‖) atTop (nhds 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mp (hg (j + 1) hj1)
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) hnorm
      rw [← intervalIntegral.integral_sub
        ((ext01_continuous _).intervalIntegrable 0 x)
        ((ext01_continuous _).intervalIntegrable 0 x)]
      have hbd : ∀ t ∈ Set.uIoc (0 : ℝ) x,
          ‖ext01 (derivMap k (j + 1) hj1 (u n)) t - ext01 (g (j + 1)) t‖ ≤
          ‖derivMap k (j + 1) hj1 (u n) - g (j + 1)‖ := by
        intro t ht
        rw [Set.uIoc_of_le hx.1] at ht
        have htI : t ∈ I := ⟨ht.1.le, ht.2.trans hx.2⟩
        rw [ext01_apply_of_mem _ htI, ext01_apply_of_mem _ htI]
        exact (derivMap k (j + 1) hj1 (u n) - g (j + 1)).norm_coe_le_norm ⟨t, htI⟩
      have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hbd
      calc ‖∫ t in (0 : ℝ)..x, (ext01 (derivMap k (j + 1) hj1 (u n)) t - ext01 (g (j + 1)) t)‖
          ≤ ‖derivMap k (j + 1) hj1 (u n) - g (j + 1)‖ * |x - 0| := hint_le
        _ ≤ ‖derivMap k (j + 1) hj1 (u n) - g (j + 1)‖ * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            rw [sub_zero, abs_of_nonneg hx.1]
            exact hx.2
        _ = ‖derivMap k (j + 1) hj1 (u n) - g (j + 1)‖ := mul_one _
    exact tendsto_nhds_unique (hLHS.congr hstep) hRHS
  have hderiv_g : ∀ (j : ℕ), j < k → ∀ x ∈ I,
      HasDerivWithinAt (ext01 (g j)) (ext01 (g (j + 1)) x) I x := by
    intro j hjk x hx
    have hcont1 : Continuous (ext01 (g (j + 1))) := ext01_continuous (g (j + 1))
    have hFTC : HasDerivAt (fun y => ext01 (g j) 0 + ∫ t in (0 : ℝ)..y, ext01 (g (j + 1)) t)
        (ext01 (g (j + 1)) x) x := by
      simpa using
        (intervalIntegral.integral_hasDerivAt_right
          (hcont1.intervalIntegrable 0 x)
          (hcont1.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 x))
          hcont1.continuousAt).const_add (ext01 (g j) 0)
    refine hFTC.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · exact eq_add_of_sub_eq' (hftc_limit j hjk y hy)
    · exact eq_add_of_sub_eq' (hftc_limit j hjk x hx)
  have hiter_g : ∀ (j : ℕ), j ≤ k →
      Set.EqOn (iteratedDerivWithin j (ext01 (g 0)) I) (ext01 (g j)) I := by
    intro j
    induction j with
    | zero =>
      intro _ x _
      simp [iteratedDerivWithin_zero]
    | succ j ih =>
      intro hjk x hx
      rw [iteratedDerivWithin_succ]
      have hcongr := ih (Nat.le_of_succ_le hjk)
      rw [derivWithin_congr hcongr (hcongr hx)]
      exact (hderiv_g j hjk x hx).derivWithin (hI x hx)
  have hg0_mem : g 0 ∈ CkSubalg k := by
    change ContDiffOn ℝ k (ext01 (g 0)) I
    rw [contDiffOn_nat_iff_continuousOn_differentiableOn_deriv hI]
    constructor
    · intro j hj
      exact (ext01_continuous (g j)).continuousOn.congr (hiter_g j hj)
    · intro j hj x hx
      have hd := (hderiv_g j hj x hx).congr (hiter_g j hj.le) (hiter_g j hj.le hx)
      exact hd.differentiableWithinAt
  let l : CkSubalg k := ⟨g 0, hg0_mem⟩
  have hl_deriv : ∀ (j : ℕ) (hj : j ≤ k), derivMap k j hj l = g j := by
    intro j hj
    ext x
    simp only [derivMap, ContinuousMap.coe_mk, l]
    rw [hiter_g j hj x.2, ext01_apply_of_mem _ x.2]
  refine ⟨l, fun ε hε => ?_⟩
  have htend_norm : Tendsto (fun n => ckNorm k (u n - l)) atTop (nhds 0) := by
    have h0 : (0 : ℝ) = ∑ _j ∈ Finset.attach (Finset.range (k + 1)), (0 : ℝ) := by simp
    conv_rhs => rw [h0]
    unfold ckNorm
    refine tendsto_finsetSum _ fun j _ => ?_
    have hj : j.1 ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp j.2)
    have ht : Tendsto (fun n => ‖derivMap k j.1 hj (u n - l)‖) atTop (nhds 0) := by
      have heq : (fun n => ‖derivMap k j.1 hj (u n - l)‖) =
          fun n => ‖derivMap k j.1 hj (u n) - g j.1‖ := by
        ext n
        rw [derivMap_sub, hl_deriv j.1 hj]
      rw [heq]
      exact tendsto_iff_norm_sub_tendsto_zero.mp (hg j.1 hj)
    simpa using ht.const_mul (1 / ((j.1.factorial : ℕ) : ℝ))
  rcases Metric.tendsto_atTop.mp htend_norm ε hε with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hlt := hN n hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ckNorm_nonneg k _)] at hlt
  exact hlt

private noncomputable def ckBanach (k : ℕ) : BanachStarSubalgebra where
  subalg := CkSubalg k
  nrm := ckNorm k
  nrm_nonneg := ckNorm_nonneg k
  nrm_ge_cstar := ckNorm_ge_cstar k
  nrm_eq_zero := ckNorm_eq_zero k
  nrm_add_le := ckNorm_add_le k
  nrm_smul := ckNorm_smul k
  nrm_mul_le := ckNorm_mul_le k
  nrm_one := ckNorm_one k
  nrm_star := ckNorm_star k
  complete := ckNorm_complete k

/-! ### Section 3: Holomorphic stability of every `CkSubalg k` -/

private lemma holo_stable_ck (k : ℕ) :
    IsHolomorphicallyStable ((ckBanach k).subalg : Set A) := by
  intro f hf U h hU hdiff hrange
  have hcont_h : ContinuousOn h U := hdiff.continuousOn
  have hcont_comp : Continuous (fun x : I => h (f x)) :=
    hcont_h.comp_continuous f.continuous (fun x => hrange ⟨x, rfl⟩)
  let g : A := ⟨fun x => h (f x), hcont_comp⟩
  refine ⟨g, fun _ => rfl, ?_⟩
  change ContDiffOn ℝ k (ext01 g) I
  have hf_cd : ContDiffOn ℝ k (ext01 f) I := hf
  have hcd_C : ContDiffOn ℂ k h U := hdiff.contDiffOn hU
  have hcd_R : ContDiffOn ℝ k h U := hcd_C.restrict_scalars ℝ
  have hmaps : Set.MapsTo (ext01 f) I U := by
    intro x hx
    rw [ext01_apply_of_mem f hx]
    exact hrange ⟨⟨x, hx⟩, rfl⟩
  have heq : ext01 g = h ∘ ext01 f := rfl
  rw [heq]
  exact hcd_R.comp hf_cd hmaps

/-! ### Section 4: Density of `Asup ckBanach` (and every `CkSubalg k`) via complex polynomials -/

private def polyMap (p : ℂ[X]) : A :=
  ⟨fun x : I => p.eval (x.1 : ℂ),
    p.continuous.comp (Complex.continuous_ofReal.comp continuous_subtype_val)⟩

private lemma poly_contDiff (p : ℂ[X]) (k : ℕ) : ContDiff ℂ k (fun z : ℂ => p.eval z) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simpa [Polynomial.eval_add] using hp.add hq
  | monomial n c =>
    have heq : (fun z : ℂ => (Polynomial.monomial n c).eval z) = fun z => c * z ^ n := by
      ext z; simp [Polynomial.eval_monomial]
    rw [heq]
    exact contDiff_const.mul (contDiff_id.pow n)

private lemma polyMap_mem_ck (p : ℂ[X]) (k : ℕ) : polyMap p ∈ (ckBanach k).subalg := by
  change ContDiffOn ℝ k (ext01 (polyMap p)) I
  have hpoly_cd : ContDiffOn ℝ k (fun x : ℝ => p.eval (x : ℂ)) I :=
    (((poly_contDiff p k).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff).contDiffOn
  refine hpoly_cd.congr fun x hx => ?_
  simp [ext01_apply_of_mem _ hx, polyMap]

private lemma iteratedDerivWithin_poly_eq_zero (p : ℂ[X]) {j : ℕ} (hj : p.natDegree < j)
    {x : ℝ} (hx : x ∈ I) :
    iteratedDerivWithin j (ext01 (polyMap p)) I x = 0 := by
  have heqOn : Set.EqOn (ext01 (polyMap p)) (fun t : ℝ => p.eval (t : ℂ)) I :=
    fun t ht => by simp [ext01_apply_of_mem _ ht, polyMap]
  rw [iteratedDerivWithin_congr heqOn hx]
  have hiter : ∀ (q : ℂ[X]) (m : ℕ) (t : ℝ), t ∈ I →
      iteratedDerivWithin m (fun s : ℝ => q.eval (s : ℂ)) I t =
        (Polynomial.derivative^[m] q).eval (t : ℂ) := by
    intro q m
    induction m generalizing q with
    | zero =>
      intro t _
      simp [iteratedDerivWithin_zero]
    | succ m ih =>
      intro t ht
      rw [iteratedDerivWithin_succ]
      have hcongr : Set.EqOn (iteratedDerivWithin m (fun s : ℝ => q.eval (s : ℂ)) I)
          (fun s : ℝ => (Polynomial.derivative^[m] q).eval (s : ℂ)) I :=
        fun s hs => ih q s hs
      rw [derivWithin_congr hcongr (hcongr ht)]
      set r := Polynomial.derivative^[m] q
      have hderiv : HasDerivAt (fun s : ℝ => r.eval (s : ℂ)) ((Polynomial.derivative r).eval (t : ℂ)) t := by
        simpa using (r.hasDerivAt (t : ℂ)).comp_ofReal
      rw [hderiv.hasDerivWithinAt.derivWithin (hI t ht), Function.iterate_succ_apply']
  rw [hiter p j x hx, Polynomial.iterate_derivative_eq_zero hj, Polynomial.eval_zero]

private lemma polyMap_mem_Asup (p : ℂ[X]) : polyMap p ∈ Asup ckBanach := by
  refine ⟨fun k => polyMap_mem_ck p k, ?_⟩
  let d := p.natDegree
  have hmem_d : polyMap p ∈ CkSubalg d := polyMap_mem_ck p d
  refine ⟨ckNorm d ⟨polyMap p, hmem_d⟩, ?_⟩
  rintro _ ⟨k, rfl⟩
  have hmem_k : polyMap p ∈ CkSubalg k := polyMap_mem_ck p k
  change ckNorm k ⟨polyMap p, hmem_k⟩ ≤ ckNorm d ⟨polyMap p, hmem_d⟩
  rw [ckNorm_eq_sum, ckNorm_eq_sum]
  by_cases hkd : k ≤ d
  · have hrew : (∑ j ∈ Finset.range (k + 1),
        if h : j ≤ k then (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap k j h ⟨polyMap p, hmem_k⟩‖ else 0) =
        ∑ j ∈ Finset.range (k + 1),
        if h : j ≤ d then (1 / ((j.factorial : ℕ) : ℝ)) * ‖derivMap d j h ⟨polyMap p, hmem_d⟩‖ else 0 := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjd : j ≤ d := hjk.trans hkd
      rw [dif_pos hjk, dif_pos hjd]
      have hder_eq : derivMap k j hjk ⟨polyMap p, hmem_k⟩ = derivMap d j hjd ⟨polyMap p, hmem_d⟩ := by
        ext x; rfl
      rw [hder_eq]
    rw [hrew]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hkd))
      fun _ _ _ => by split_ifs <;> positivity
  · push Not at hkd
    have hsplit : Finset.range (k + 1) = Finset.range (d + 1) ∪ (Finset.range (k + 1) \ Finset.range (d + 1)) :=
      (Finset.union_sdiff_of_subset (Finset.range_mono (Nat.succ_le_succ hkd.le))).symm
    rw [hsplit, Finset.sum_union Finset.disjoint_sdiff]
    have htail : ∑ j ∈ Finset.range (k + 1) \ Finset.range (d + 1),
        (if h : j ≤ k then (1 / ((j.factorial : ℕ) : ℝ)) *
          ‖derivMap k j h ⟨polyMap p, hmem_k⟩‖ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hgt : d < j := by
        have hnot := (Finset.mem_sdiff.mp hj).2
        rw [Finset.mem_range] at hnot
        omega
      split_ifs with h
      · have hzero : derivMap k j h ⟨polyMap p, hmem_k⟩ = 0 := by
          ext x
          exact iteratedDerivWithin_poly_eq_zero p hgt x.2
        simp [hzero]
      · rfl
    rw [htail, add_zero]
    refine Finset.sum_le_sum fun j hj => ?_
    have hjd : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjk : j ≤ k := hjd.trans hkd.le
    rw [dif_pos hjk, dif_pos hjd]
    have hder_eq : derivMap k j hjk ⟨polyMap p, hmem_k⟩ =
        derivMap d j hjd ⟨polyMap p, hmem_d⟩ := by
      ext x; rfl
    rw [hder_eq]

private lemma dense_Asup : Dense (Asup ckBanach) := by
  rw [Metric.dense_iff]
  intro f ε hε
  let fRe : C(I, ℝ) := ⟨fun x => (f x).re, Complex.continuous_re.comp f.continuous⟩
  let fIm : C(I, ℝ) := ⟨fun x => (f x).im, Complex.continuous_im.comp f.continuous⟩
  obtain ⟨pRe, hpRe⟩ := exists_polynomial_near_continuousMap 0 1 fRe (ε / 2) (half_pos hε)
  obtain ⟨pIm, hpIm⟩ := exists_polynomial_near_continuousMap 0 1 fIm (ε / 2) (half_pos hε)
  let p : ℂ[X] := pRe.map (algebraMap ℝ ℂ) + Polynomial.C Complex.I * pIm.map (algebraMap ℝ ℂ)
  refine ⟨polyMap p, ?_, polyMap_mem_Asup p⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hle : ‖polyMap p - f‖ ≤ ‖pRe.toContinuousMapOn I - fRe‖ + ‖pIm.toContinuousMapOn I - fIm‖ := by
    rw [ContinuousMap.norm_le (polyMap p - f) (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    intro x
    have hval : (polyMap p - f) x =
        (((pRe.toContinuousMapOn I - fRe) x : ℝ) : ℂ) +
        Complex.I * (((pIm.toContinuousMapOn I - fIm) x : ℝ) : ℂ) := by
      have hRe : (pRe.map (algebraMap ℝ ℂ)).eval (x.1 : ℂ) = ((pRe.eval x.1 : ℝ) : ℂ) := by
        rw [Polynomial.eval_map]
        exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) x.1
      have hIm : (pIm.map (algebraMap ℝ ℂ)).eval (x.1 : ℂ) = ((pIm.eval x.1 : ℝ) : ℂ) := by
        rw [Polynomial.eval_map]
        exact Polynomial.eval₂_hom (algebraMap ℝ ℂ) x.1
      simp only [polyMap, p, ContinuousMap.sub_apply, ContinuousMap.coe_mk,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.toContinuousMapOn_apply, hRe, hIm]
      apply Complex.ext
      · simp [fRe, fIm]
      · simp [fRe, fIm]
    rw [hval]
    have h1 : ‖(((pRe.toContinuousMapOn I - fRe) x : ℝ) : ℂ)‖ ≤ ‖pRe.toContinuousMapOn I - fRe‖ := by
      rw [Complex.norm_real]
      exact (pRe.toContinuousMapOn I - fRe).norm_coe_le_norm x
    have h2 : ‖Complex.I * (((pIm.toContinuousMapOn I - fIm) x : ℝ) : ℂ)‖ ≤
        ‖pIm.toContinuousMapOn I - fIm‖ := by
      rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
      exact (pIm.toContinuousMapOn I - fIm).norm_coe_le_norm x
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  linarith

private lemma dense_ck (k : ℕ) : Dense ((ckBanach k).subalg : Set A) :=
  dense_Asup.mono fun _ ha => ha.1 k

/-! ### Section 5: Explicit counterexample `a(x) = x² + 1/4` and its inverse `b(x) = (x² + 1/4)⁻¹` -/

private noncomputable def aPoly : ℂ[X] := Polynomial.X ^ 2 + Polynomial.C (1 / 4 : ℂ)
private noncomputable def aElem : A := polyMap aPoly

private lemma aElem_apply (x : I) : aElem x = (x.1 : ℂ) ^ 2 + (1 / 4 : ℂ) := by
  simp [aElem, aPoly, polyMap]

private lemma aElem_ne_zero (x : ℝ) : (x : ℂ) ^ 2 + (1 / 4 : ℂ) ≠ 0 := by
  have hre : ((x : ℂ) ^ 2 + (1 / 4 : ℂ)).re = x ^ 2 + 1 / 4 := by
    simp [pow_two]
  intro h0
  have : x ^ 2 + 1 / 4 = 0 := by rw [← hre, h0]; simp
  nlinarith [sq_nonneg x]

private noncomputable def bFun (x : ℝ) : ℂ := ((x : ℂ) ^ 2 + (1 / 4 : ℂ))⁻¹

private noncomputable def bElem : A :=
  ⟨fun x : I => bFun x.1,
    ((Complex.continuous_ofReal.comp continuous_subtype_val).pow 2 |>.add continuous_const).inv₀
      (fun x => aElem_ne_zero x.1)⟩

private lemma aElem_mul_bElem : aElem * bElem = 1 := by
  ext x
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, aElem_apply, bElem, bFun,
    ContinuousMap.coe_mk]
  exact mul_inv_cancel₀ (aElem_ne_zero x.1)

private lemma bFun_contDiff (n : ℕ) : ContDiff ℝ n bFun := by
  have hden : ContDiff ℝ n (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) :=
    (Complex.ofRealCLM.contDiff.pow 2).add contDiff_const
  exact hden.inv (fun x => aElem_ne_zero x)

private lemma iteratedDerivWithin_eq_iteratedDeriv_of_contDiff {F : ℝ → ℂ} {n : ℕ}
    (hF : ContDiff ℝ n F) : ∀ j : ℕ, j ≤ n → ∀ x ∈ I,
      iteratedDerivWithin j F I x = iteratedDeriv j F x := by
  intro j
  induction j with
  | zero =>
    intro _ x _
    simp [iteratedDerivWithin_zero, iteratedDeriv_zero]
  | succ j ih =>
    intro hjn x hx
    rw [iteratedDerivWithin_succ, iteratedDeriv_succ]
    have hcongr : Set.EqOn (iteratedDerivWithin j F I) (iteratedDeriv j F) I :=
      fun t ht => ih (Nat.le_of_succ_le hjn) t ht
    rw [derivWithin_congr hcongr (hcongr hx)]
    have hj_lt : (j : WithTop ℕ∞) < (n : WithTop ℕ∞) := by exact_mod_cast (Nat.lt_of_succ_le hjn)
    have hdiff : DifferentiableAt ℝ (iteratedDeriv j F) x :=
      (hF.differentiable_iteratedDeriv j hj_lt) x
    exact hdiff.hasDerivAt.hasDerivWithinAt.derivWithin (hI x hx)

private lemma iteratedDeriv_quad (r : ℕ) :
    iteratedDeriv r (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) 0 =
      if r = 0 then (1 / 4 : ℂ) else if r = 2 then (2 : ℂ) else 0 := by
  have hpoly : (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) = fun x : ℝ => aPoly.eval (x : ℂ) := by
    ext x; simp [aPoly]
  have hiter : ∀ (q : ℂ[X]) (m : ℕ) (t : ℝ),
      iteratedDeriv m (fun s : ℝ => q.eval (s : ℂ)) t =
        (Polynomial.derivative^[m] q).eval (t : ℂ) := by
    intro q m
    induction m generalizing q with
    | zero => intro t; simp [iteratedDeriv_zero]
    | succ m ih =>
      intro t
      rw [iteratedDeriv_succ]
      have hcongr : iteratedDeriv m (fun s : ℝ => q.eval (s : ℂ)) =
          fun s : ℝ => (Polynomial.derivative^[m] q).eval (s : ℂ) := funext (ih q)
      rw [hcongr]
      set p := Polynomial.derivative^[m] q
      have hd : HasDerivAt (fun s : ℝ => p.eval (s : ℂ)) ((Polynomial.derivative p).eval (t : ℂ)) t := by
        simpa using (p.hasDerivAt (t : ℂ)).comp_ofReal
      rw [hd.deriv, Function.iterate_succ_apply']
  rw [hpoly, hiter aPoly r 0]
  match r with
  | 0 => simp [aPoly]
  | 1 => simp [aPoly]
  | 2 => simp [aPoly]; norm_num
  | r + 3 =>
    have hdeg : aPoly.natDegree < r + 3 := by
      have : aPoly.natDegree ≤ 2 := by
        calc aPoly.natDegree ≤ max (Polynomial.X ^ 2 : ℂ[X]).natDegree (Polynomial.C (1 / 4 : ℂ)).natDegree :=
              Polynomial.natDegree_add_le _ _
          _ ≤ 2 := by simp
      omega
    rw [Polynomial.iterate_derivative_eq_zero hdeg]
    simp

private lemma iteratedDeriv_bFun_even (m : ℕ) :
    iteratedDeriv (2 * m) bFun 0 / (((2 * m).factorial : ℕ) : ℂ) =
      (-1 : ℂ) ^ m * (4 : ℂ) ^ (m + 1) := by
  induction m with
  | zero =>
    simp [iteratedDeriv_zero, bFun]
  | succ m ih =>
    set n := 2 * (m + 1)
    have hn_ge2 : 2 ≤ n := by omega
    have hprod : ((fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) * bFun) = fun _ => (1 : ℂ) := by
      ext x
      exact mul_inv_cancel₀ (aElem_ne_zero x)
    have hzero : iteratedDeriv n ((fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) * bFun) 0 = 0 := by
      rw [hprod]
      exact iteratedDeriv_const_pos (by omega) (1 : ℂ) 0
    have hcd1 : ContDiffAt ℝ n (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) 0 :=
      ((Complex.ofRealCLM.contDiff.pow 2).add contDiff_const).contDiffAt
    have hcd2 : ContDiffAt ℝ n bFun 0 := (bFun_contDiff n).contDiffAt
    rw [iteratedDeriv_mul hcd1 hcd2] at hzero
    have hsum : ∑ i ∈ Finset.range (n + 1),
        (n.choose i : ℂ) * iteratedDeriv i (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) 0 *
          iteratedDeriv (n - i) bFun 0 =
        (1 / 4 : ℂ) * iteratedDeriv n bFun 0 +
          (n.choose 2 : ℂ) * 2 * iteratedDeriv (n - 2) bFun 0 := by
      have h0_mem : 0 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      have h2_mem : 2 ∈ Finset.range (n + 1) := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ h0_mem]
      have h2_mem' : 2 ∈ (Finset.range (n + 1)).erase 0 :=
        Finset.mem_erase.mpr ⟨by omega, h2_mem⟩
      rw [← Finset.add_sum_erase _ _ h2_mem']
      have hrest : ∑ i ∈ ((Finset.range (n + 1)).erase 0).erase 2,
          (n.choose i : ℂ) * iteratedDeriv i (fun x : ℝ => (x : ℂ) ^ 2 + (1 / 4 : ℂ)) 0 *
            iteratedDeriv (n - i) bFun 0 = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hi2 : i ≠ 2 := (Finset.mem_erase.mp hi).1
        have hi0 : i ≠ 0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
        rw [iteratedDeriv_quad i, if_neg hi0, if_neg hi2]
        ring
      rw [hrest, add_zero, iteratedDeriv_quad 0, iteratedDeriv_quad 2]
      simp [Nat.choose_zero_right]
    rw [hsum] at hzero
    have hsub : n - 2 = 2 * m := by omega
    rw [hsub] at hzero
    have hchoose2 : (n.choose 2 : ℂ) * 2 = ((n.factorial : ℕ) : ℂ) / (((2 * m).factorial : ℕ) : ℂ) := by
      have hnat : n.choose 2 * (2 : ℕ).factorial * (n - 2).factorial = n.factorial :=
        Nat.choose_mul_factorial_mul_factorial hn_ge2
      rw [hsub] at hnat
      have hcast : ((n.choose 2 : ℕ) : ℂ) * (2 * (((2 * m).factorial : ℕ) : ℂ)) =
          ((n.factorial : ℕ) : ℂ) := by
        have hnat' : n.choose 2 * (2 * (2 * m).factorial) = n.factorial := by
          have : (2 : ℕ).factorial = 2 := rfl
          rw [this] at hnat
          linarith
        exact_mod_cast hnat'
      have hden : (((2 * m).factorial : ℕ) : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.factorial_ne_zero (2 * m))
      apply eq_div_of_mul_eq hden
      linear_combination hcast
    have hfac_ne : ((n.factorial : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.factorial_ne_zero n)
    have hdiv : (1 / 4 : ℂ) * (iteratedDeriv n bFun 0 / ((n.factorial : ℕ) : ℂ)) +
        iteratedDeriv (2 * m) bFun 0 / (((2 * m).factorial : ℕ) : ℂ) = 0 := by
      have h1 : (1 / 4 : ℂ) * iteratedDeriv n bFun 0 +
          (((n.factorial : ℕ) : ℂ) / (((2 * m).factorial : ℕ) : ℂ)) *
            iteratedDeriv (2 * m) bFun 0 = 0 := by
        rw [← hchoose2]
        exact hzero
      have h2 := congrArg (fun z : ℂ => z / ((n.factorial : ℕ) : ℂ)) h1
      simp only [zero_div, add_div] at h2
      have h3 : ((n.factorial : ℕ) : ℂ) / (((2 * m).factorial : ℕ) : ℂ) *
          iteratedDeriv (2 * m) bFun 0 / ((n.factorial : ℕ) : ℂ) =
          iteratedDeriv (2 * m) bFun 0 / (((2 * m).factorial : ℕ) : ℂ) := by
        field_simp [hfac_ne]
      rw [h3, mul_div_assoc] at h2
      exact h2
    rw [ih] at hdiv
    have hsol : iteratedDeriv n bFun 0 / ((n.factorial : ℕ) : ℂ) =
        -(4 : ℂ) * ((-1 : ℂ) ^ m * (4 : ℂ) ^ (m + 1)) := by
      linear_combination 4 * hdiv
    rw [hsol, pow_succ, pow_succ]
    ring

private lemma bElem_not_mem_Asup : bElem ∉ Asup ckBanach := by
  rintro ⟨hmem, M, hM⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ, M < (4 : ℝ) ^ (m + 1) := by
    obtain ⟨m, hm⟩ := exists_nat_gt M
    refine ⟨m, lt_of_lt_of_le hm ?_⟩
    have h4 : (m : ℝ) ≤ (4 : ℝ) ^ (m + 1) := by
      exact_mod_cast (Nat.le_trans (Nat.le_succ m) (Nat.lt_pow_self (by norm_num : 1 < 4)).le)
    exact h4
  have hmem_m : bElem ∈ CkSubalg (2 * m) := hmem (2 * m)
  have hle_M : ckNorm (2 * m) ⟨bElem, hmem_m⟩ ≤ M := hM ⟨2 * m, rfl⟩
  have hterm := term_le_ckNorm (2 * m) (2 * m) le_rfl ⟨bElem, hmem_m⟩
  have hval_le : ‖iteratedDerivWithin (2 * m) (ext01 bElem) I 0‖ ≤
      ‖derivMap (2 * m) (2 * m) le_rfl ⟨bElem, hmem_m⟩‖ :=
    (derivMap (2 * m) (2 * m) le_rfl ⟨bElem, hmem_m⟩).norm_coe_le_norm
      ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  have hcongr : iteratedDerivWithin (2 * m) (ext01 bElem) I 0 =
      iteratedDeriv (2 * m) bFun 0 := by
    have heqOn : Set.EqOn (ext01 bElem) bFun I := fun t ht => by
      rw [ext01_apply_of_mem _ ht]
      rfl
    rw [iteratedDerivWithin_congr heqOn ⟨le_rfl, zero_le_one⟩]
    exact iteratedDerivWithin_eq_iteratedDeriv_of_contDiff (bFun_contDiff (2 * m)) (2 * m) le_rfl 0
      ⟨le_rfl, zero_le_one⟩
  have hnorm_val : (1 / (((2 * m).factorial : ℕ) : ℝ)) *
      ‖iteratedDerivWithin (2 * m) (ext01 bElem) I 0‖ = (4 : ℝ) ^ (m + 1) := by
    rw [hcongr]
    have hnorm := congrArg (fun z : ℂ => ‖z‖) (iteratedDeriv_bFun_even m)
    rw [norm_div, Complex.norm_natCast, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
      one_mul, norm_pow] at hnorm
    have h4 : ‖(4 : ℂ)‖ = (4 : ℝ) := by norm_num
    rw [h4] at hnorm
    rw [one_div, inv_mul_eq_div, hnorm]
  have hge : (4 : ℝ) ^ (m + 1) ≤ ckNorm (2 * m) ⟨bElem, hmem_m⟩ := by
    calc (4 : ℝ) ^ (m + 1)
        = (1 / (((2 * m).factorial : ℕ) : ℝ)) *
            ‖iteratedDerivWithin (2 * m) (ext01 bElem) I 0‖ := hnorm_val.symm
      _ ≤ (1 / (((2 * m).factorial : ℕ) : ℝ)) *
            ‖derivMap (2 * m) (2 * m) le_rfl ⟨bElem, hmem_m⟩‖ :=
          mul_le_mul_of_nonneg_left hval_le (by positivity)
      _ ≤ ckNorm (2 * m) ⟨bElem, hmem_m⟩ := hterm
  linarith

private lemma not_holo_stable_Asup : ¬ IsHolomorphicallyStable (Asup ckBanach) := by
  intro hstab
  have hopen : IsOpen ({(0 : ℂ)}ᶜ) := isClosed_singleton.isOpen_compl
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => z⁻¹) ({(0 : ℂ)}ᶜ) :=
    fun z hz => (differentiableAt_inv (Set.mem_compl_singleton_iff.mp hz)).differentiableWithinAt
  have hrange : Set.range aElem ⊆ ({(0 : ℂ)}ᶜ) := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_compl_singleton_iff, aElem_apply]
    exact aElem_ne_zero x.1
  rcases hstab aElem (polyMap_mem_Asup aPoly) ({(0 : ℂ)}ᶜ) (fun z => z⁻¹) hopen hdiff hrange with
    ⟨g, hg_eq, hg_mem⟩
  have hgb : g = bElem := by
    ext x
    rw [hg_eq x, aElem_apply]
    rfl
  exact bElem_not_mem_Asup (hgb ▸ hg_mem)

end OMA.P_mo_58680

theorem OMA.solution : type_of% @OMA.S_mo_58680.main :=
  ⟨OMA.P_mo_58680.ckBanach,
    OMA.P_mo_58680.dense_ck,
    OMA.P_mo_58680.holo_stable_ck,
    OMA.P_mo_58680.dense_Asup,
    OMA.P_mo_58680.not_holo_stable_Asup,
    ⟨OMA.P_mo_58680.aElem, OMA.P_mo_58680.polyMap_mem_Asup OMA.P_mo_58680.aPoly,
      OMA.P_mo_58680.bElem, OMA.P_mo_58680.aElem_mul_bElem, OMA.P_mo_58680.bElem_not_mem_Asup⟩⟩
