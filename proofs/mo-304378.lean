import OMAStatements.S_mo_304378
import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Complex.BigOperators

open Filter Set
open scoped BigOperators

namespace OMA.S_mo_304378

private noncomputable def primesAt (x : ℝ) : Finset ℕ := Nat.primesLE ⌊x⌋₊

private noncomputable def primeCount (x : ℝ) : ℝ := (primesAt x).card

private lemma mem_primesAt {x : ℝ} {p : ℕ} :
    p ∈ primesAt x ↔ (p : ℝ) ≤ x ∧ p.Prime := by
  rw [primesAt, Nat.mem_primesLE]
  exact ⟨fun ⟨h, hp⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mp h, hp⟩,
    fun ⟨h, hp⟩ => ⟨(Nat.le_floor_iff' hp.ne_zero).mpr h, hp⟩⟩

private lemma primesAt_mono : Monotone primesAt := by
  intro x y h p hp
  obtain ⟨hpx, hp⟩ := mem_primesAt.mp hp
  exact mem_primesAt.mpr ⟨hpx.trans h, hp⟩

private lemma primeCount_mono : Monotone primeCount :=
  fun _ _ h => Nat.cast_le.mpr (Finset.card_le_card (primesAt_mono h))

private lemma primeCount_eq (x : ℝ) : primeCount x = Nat.primeCounting ⌊x⌋₊ := by
  simp only [primeCount, primesAt, Nat.primesLE_card_eq_primeCounting]

private lemma primeCount_tendsto : Tendsto primeCount atTop atTop := by
  rw [show primeCount = (fun x : ℝ => (Nat.primeCounting ⌊x⌋₊ : ℝ)) from
    funext primeCount_eq]
  exact (tendsto_natCast_atTop_atTop (R := ℝ)).comp
    (Nat.tendsto_primeCounting.comp (tendsto_nat_floor_atTop (α := ℝ)))

private lemma norm_sum_le_count (x : ℝ) : ‖primeExponentialSum x‖ ≤ primeCount x :=
  calc
    _ ≤ ∑ p ∈ primesAt x, ‖Complex.exp ((↑(2 * Real.pi * x / (p : ℝ)) : ℂ) * Complex.I)‖ :=
      norm_sum_le _ _
    _ = primeCount x := by
      simp only [Complex.norm_exp_ofReal_mul_I, Finset.sum_const, nsmul_eq_mul, mul_one, primeCount]

private lemma hasDerivAt_cutoff {f g : ℝ → ℝ} {p : ℝ}
    (hd : ∀ t, HasDerivAt f (g t) t) (hf : f p = 0) (hg : g p = 0) (x : ℝ) :
    HasDerivAt (fun t => if p ≤ t then f t else 0) (if p ≤ x then g x else 0) x := by
  rcases lt_trichotomy x p with h | heq | h
  · rw [if_neg h.not_ge]
    apply (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds h] with t ht
    exact if_neg (not_le.mpr (mem_Iio.mp ht))
  · subst x
    rw [if_pos le_rfl, hg, ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := p)]
    apply HasDerivWithinAt.union
    · apply (hasDerivAt_const p (0 : ℝ)).hasDerivWithinAt.congr
      · intro t ht
        rcases (mem_Iic.mp ht).lt_or_eq with ht | rfl
        · exact if_neg ht.not_ge
        · simp [hf]
      · simp [hf]
    · apply ((hd p).congr_deriv hg).hasDerivWithinAt.congr
      · intro t ht
        exact if_pos (mem_Ici.mp ht)
      · simp
  · rw [if_pos h.le]
    apply (hd x).congr_of_eventuallyEq
    filter_upwards [Ioi_mem_nhds h] with t ht
    exact if_pos (mem_Ioi.mp ht).le

private noncomputable def periodScale (p : ℝ) : ℝ := p / (2 * Real.pi)

-- Both primitives vanish at the point where the prime first enters the sum.
private noncomputable def firstPrimitive (p t : ℝ) : ℝ :=
  if p ≤ t then periodScale p * (1 - Real.cos ((t - p) / periodScale p)) else 0

private noncomputable def secondPrimitive (p t : ℝ) : ℝ :=
  if p ≤ t then
    periodScale p * ((t - p) - periodScale p * Real.sin ((t - p) / periodScale p))
  else 0

private lemma scale_pos {p : ℝ} (hp : 0 < p) : 0 < periodScale p :=
  div_pos hp (by positivity)

private lemma deriv_firstPrimitive {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (firstPrimitive p)
      (if p ≤ x then Real.sin (2 * Real.pi * x / p) else 0) x := by
  have hscale := (scale_pos hp).ne'
  have harg (t : ℝ) : (t - p) / periodScale p = 2 * Real.pi * t / p - 2 * Real.pi := by
    unfold periodScale
    field_simp
  have hsin (t : ℝ) : Real.sin ((t - p) / periodScale p) =
      Real.sin (2 * Real.pi * t / p) := by rw [harg, Real.sin_sub_two_pi]
  have hderiv (t : ℝ) :
      HasDerivAt (fun y => periodScale p * (1 - Real.cos ((y - p) / periodScale p)))
        (Real.sin ((t - p) / periodScale p)) t := by
    have h := ((hasDerivAt_id' t).sub_const p).div_const (periodScale p)
    refine ((h.cos.const_sub 1).const_mul (periodScale p)).congr_deriv ?_
    field_simp [hscale]
  unfold firstPrimitive
  simpa only [hsin] using (hasDerivAt_cutoff (p := p) hderiv (by simp) (by simp) x)

private lemma deriv_secondPrimitive {p : ℝ} (hp : 0 < p) (x : ℝ) :
    HasDerivAt (secondPrimitive p) (firstPrimitive p x) x := by
  have hscale := (scale_pos hp).ne'
  unfold firstPrimitive secondPrimitive
  refine hasDerivAt_cutoff (p := p)
    (f := fun t => periodScale p * ((t - p) - periodScale p * Real.sin ((t - p) / periodScale p)))
    (g := fun t => periodScale p * (1 - Real.cos ((t - p) / periodScale p)))
    (fun t => ?_) (by simp) (by simp) x
  have h := ((hasDerivAt_id' t).sub_const p).div_const (periodScale p)
  refine ((((hasDerivAt_id' t).sub_const p).fun_sub (h.sin.const_mul (periodScale p))).const_mul
    (periodScale p)).congr_deriv ?_
  field_simp [hscale]

private lemma sin_le_argument {x : ℝ} (hx : 0 ≤ x) : Real.sin x ≤ x := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun y (_ : y ∈ Icc (0 : ℝ) x) => (Real.hasDerivAt_sin y).hasDerivWithinAt)
    (fun y _ => by simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one y) x
    (show x ∈ Icc 0 x from ⟨hx, le_rfl⟩)
  simp only [Real.sin_zero, sub_zero, one_mul, Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

private lemma secondPrimitive_nonneg {p t : ℝ} (hp : 0 < p) :
    0 ≤ secondPrimitive p t := by
  unfold secondPrimitive
  split_ifs with h
  · have ha := scale_pos hp
    have hsin := sin_le_argument (div_nonneg (sub_nonneg.mpr h) ha.le)
    have hle := (le_div_iff₀ ha).mp hsin
    exact mul_nonneg ha.le (sub_nonneg.mpr (by simpa only [mul_comm] using hle))
  · exact le_rfl

private lemma secondPrimitive_lower {p t : ℝ} (ht : 0 < t)
    (hlo : t / 4 < p) (hhi : p ≤ t / 2) :
    t ^ 2 / (16 * (2 * Real.pi)) ≤ secondPrimitive p t := by
  have hk : 0 < 2 * Real.pi := by positivity
  have hk2 : 2 ≤ 2 * Real.pi := by linarith [Real.one_le_pi_div_two]
  have hp : 0 < p := by linarith
  have ha := scale_pos hp
  have ha_lower : t / (4 * (2 * Real.pi)) ≤ periodScale p := by
    rw [periodScale, ← div_div]
    exact div_le_div_of_nonneg_right hlo.le hk.le
  have ha_upper : periodScale p ≤ t / 4 := by
    rw [periodScale, div_le_iff₀ hk]
    have := mul_le_mul_of_nonneg_left hk2 (show 0 ≤ t / 4 by positivity)
    linarith
  have hsin := mul_le_mul_of_nonneg_left
    (Real.sin_le_one ((t - p) / periodScale p)) ha.le
  have hterm : t / 4 ≤ (t - p) - periodScale p * Real.sin ((t - p) / periodScale p) := by
    linarith
  rw [secondPrimitive, if_pos (by linarith : p ≤ t)]
  calc
    _ = (t / (4 * (2 * Real.pi))) * (t / 4) := by ring
    _ ≤ _ := mul_le_mul ha_lower hterm (by positivity) ha.le

private noncomputable def dyadic (n : ℕ) : ℝ := 2 ^ n

private lemma dyadic_pos (n : ℕ) : 0 < dyadic n := by
  unfold dyadic
  positivity

private lemma dyadic_succ (n : ℕ) : dyadic (n + 1) = 2 * dyadic n := by
  simp [dyadic, pow_succ, mul_comm]

private lemma dyadic_tendsto : Tendsto dyadic atTop atTop :=
  tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)

private noncomputable def density (n : ℕ) : ℝ := primeCount (dyadic n) / dyadic n

private noncomputable def blockWeight (n : ℕ) : ℝ :=
  (primeCount (dyadic (n + 1)) - primeCount (dyadic n)) / dyadic n

private lemma density_nonneg (n : ℕ) : 0 ≤ density n := by
  unfold density primeCount dyadic
  positivity

private lemma density_le (n : ℕ) : density n ≤ 2 := by
  have hsub : primesAt (dyadic n) ⊆ Finset.range ((2 : ℕ) ^ n + 1) := by
    intro p hp
    apply Finset.mem_range.mpr
    have h : (p : ℝ) ≤ (2 : ℝ) ^ n := (mem_primesAt.mp hp).1
    exact Nat.lt_succ_of_le (by exact_mod_cast h)
  have hcard := Finset.card_le_card hsub
  simp only [Finset.card_range] at hcard
  have hcount : primeCount (dyadic n) ≤ dyadic n + 1 := by
    change ((primesAt (dyadic n)).card : ℝ) ≤ (2 : ℝ) ^ n + 1
    exact_mod_cast hcard
  have hone : 1 ≤ dyadic n := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
  unfold density
  exact (div_le_iff₀ (dyadic_pos n)).mpr (by linarith)

private lemma card_prime_difference {s t : ℝ} (h : s ≤ t) :
    ((primesAt t \ primesAt s).card : ℝ) = primeCount t - primeCount s := by
  have hcard : ((primesAt t \ primesAt s).card : ℝ) + primeCount s = primeCount t := by
    unfold primeCount
    exact_mod_cast Finset.card_sdiff_add_card_eq_card (primesAt_mono h)
  linarith

private lemma blockWeight_eq (n : ℕ) : blockWeight n = 2 * density (n + 1) - density n := by
  unfold blockWeight density
  rw [dyadic_succ n]
  field_simp [(dyadic_pos n).ne']

private lemma blockWeight_nonneg (n : ℕ) : 0 ≤ blockWeight n := by
  have h : dyadic n ≤ dyadic (n + 1) := by rw [dyadic_succ]; linarith [dyadic_pos n]
  exact div_nonneg (sub_nonneg.mpr (primeCount_mono h)) (dyadic_pos n).le

private lemma sum_range_shift (f : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f (i + 1) = (∑ i ∈ Finset.range n, f i) + f n - f 0 := by
  have h := (Finset.sum_range_succ f n).symm.trans (Finset.sum_range_succ' f n)
  linarith

private lemma reciprocal_sum_le_blocks (n : ℕ) :
    ∑ p ∈ primesAt (dyadic n), (1 : ℝ) / p ≤
      ∑ i ∈ Finset.range n, blockWeight i := by
  induction n with
  | zero =>
    have h : primesAt (dyadic 0) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro p hp
      obtain ⟨hle, hprime⟩ := mem_primesAt.mp hp
      have htwo : (2 : ℝ) ≤ p := by exact_mod_cast hprime.two_le
      have hone : (p : ℝ) ≤ 1 := by simpa only [dyadic, pow_zero] using hle
      linarith
    simp [h]
  | succ n ih =>
    have h : dyadic n ≤ dyadic (n + 1) := by rw [dyadic_succ]; linarith [dyadic_pos n]
    let block := primesAt (dyadic (n + 1)) \ primesAt (dyadic n)
    have hblock : ∑ p ∈ block, (1 : ℝ) / p ≤ blockWeight n := by
      calc
        _ ≤ ∑ _p ∈ block, (1 : ℝ) / dyadic n := by
          apply Finset.sum_le_sum
          intro p hp
          have hprime := (mem_primesAt.mp (Finset.mem_sdiff.mp hp).1).2
          have hp' : dyadic n ≤ (p : ℝ) := by
            by_contra! hp'
            exact (Finset.mem_sdiff.mp hp).2 (mem_primesAt.mpr ⟨hp'.le, hprime⟩)
          exact one_div_le_one_div_of_le (dyadic_pos n) hp'
        _ = _ := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one_div, card_prime_difference h]
          rfl
    rw [Finset.sum_range_succ, ← Finset.sum_sdiff (primesAt_mono h)]
    exact (add_le_add hblock ih).trans_eq (add_comm _ _)

-- If every sufficiently large dyadic block had a tiny relative count, the
-- normalized counts would have bounded partial sums. Euler's theorem forbids this.
private lemma frequently_prime_block :
    ∃ᶠ t : ℝ in atTop, primeCount t / 16 ≤
      ((primesAt (t / 2) \ primesAt (t / 4)).card : ℝ) := by
  change ¬ (∀ᶠ t : ℝ in atTop, ¬ primeCount t / 16 ≤
    ((primesAt (t / 2) \ primesAt (t / 4)).card : ℝ))
  intro hbad
  obtain ⟨N, hN⟩ := eventually_atTop.mp (dyadic_tendsto.eventually hbad)
  have hrec (n : ℕ) (hn : N ≤ n) : blockWeight n ≤ density (n + 2) / 4 := by
    have ht := lt_of_not_ge (hN (n + 2) (by omega))
    have hprev : dyadic (n + 2) / 2 = dyadic (n + 1) := by rw [dyadic_succ (n + 1)]; ring
    have hprev' : dyadic (n + 2) / 4 = dyadic n := by
      rw [show dyadic (n + 2) = 4 * dyadic n by rw [dyadic_succ (n + 1), dyadic_succ n]; ring]
      ring
    have h : dyadic n ≤ dyadic (n + 1) := by rw [dyadic_succ]; linarith [dyadic_pos n]
    rw [hprev, hprev', card_prime_difference h] at ht
    calc
      blockWeight n ≤ (primeCount (dyadic (n + 2)) / 16) / dyadic n :=
        div_le_div_of_nonneg_right ht.le (dyadic_pos n).le
      _ = density (n + 2) / 4 := by
        unfold density
        rw [dyadic_succ (n + 1), dyadic_succ n]
        ring
  let b (n : ℕ) := density (n + N)
  have hbpart (n : ℕ) : ∑ i ∈ Finset.range n, b i ≤ 8 := by
    have h (i : ℕ) : 2 * b (i + 1) - b i ≤ b (i + 2) / 4 := by
      change 2 * density (i + 1 + N) - density (i + N) ≤ density (i + 2 + N) / 4
      rw [show i + 1 + N = i + N + 1 by omega, show i + 2 + N = i + N + 2 by omega,
        ← blockWeight_eq]
      exact hrec _ (by omega)
    have hs := Finset.sum_le_sum (s := Finset.range n) fun i _ => h i
    have hdivsum : ∑ i ∈ Finset.range n, b (i + 2) / 4 =
        (∑ i ∈ Finset.range n, b (i + 2)) / 4 := by
      simp only [div_eq_mul_inv, Finset.sum_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hdivsum] at hs
    have hshift := sum_range_shift b n
    have hshift' := sum_range_shift (fun i => b (i + 1)) n
    change (∑ i ∈ Finset.range n, b (i + 1 + 1)) =
      (∑ i ∈ Finset.range n, b (i + 1)) + b (n + 1) - b (0 + 1) at hshift'
    have hb_nonneg (i : ℕ) : 0 ≤ b i := density_nonneg _
    have hb_le (i : ℕ) : b i ≤ 2 := density_le _
    linarith [hb_nonneg n, hb_nonneg 1, hb_le (n + 1), hb_le 0]
  have hb : Summable density :=
    (summable_nat_add_iff N).mp (summable_of_sum_range_le (fun _ => density_nonneg _) hbpart)
  have hbs : Summable (fun i : ℕ => 2 * density (i + 1)) :=
    ((summable_nat_add_iff 1).mpr hb).mul_left 2
  have hd : Summable blockWeight := hbs.of_nonneg_of_le blockWeight_nonneg fun i => by
    rw [blockWeight_eq]
    exact sub_le_self _ (density_nonneg i)
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := ∑' i, blockWeight i)
  · intro p
    exact indicator_nonneg (fun _ _ => by positivity) _
  · intro n
    obtain ⟨k, hk⟩ := ((tendsto_atTop.mp dyadic_tendsto) (n : ℝ)).exists
    have hsub : (Finset.range n).filter Nat.Prime ⊆ primesAt (dyadic k) := by
      intro p hp
      obtain ⟨hp', hprime⟩ := Finset.mem_filter.mp hp
      have hp'' : (p : ℝ) ≤ n := by exact_mod_cast (Finset.mem_range.mp hp').le
      exact mem_primesAt.mpr ⟨hp''.trans hk, hprime⟩
    simp only [indicator_apply, mem_ofPred_eq, ← Finset.sum_filter]
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => by positivity).trans
      ((reciprocal_sum_le_blocks k).trans (hd.sum_le_tsum _ fun i _ => blockWeight_nonneg i))

private noncomputable def primitiveBound : ℝ := 1 / (16 * (2 * Real.pi)) / 16

private lemma primitiveBound_pos : 0 < primitiveBound := by
  unfold primitiveBound
  positivity

private lemma secondPrimitive_sum_lower {t : ℝ} (ht : 0 < t)
    (hblock : primeCount t / 16 ≤ ((primesAt (t / 2) \ primesAt (t / 4)).card : ℝ)) :
    primitiveBound * (primeCount t * t ^ 2) ≤
      ∑ p ∈ primesAt t, secondPrimitive p t := by
  classical
  let block := primesAt (t / 2) \ primesAt (t / 4)
  have hsub : block ⊆ primesAt t := fun p hp =>
    primesAt_mono (show t / 2 ≤ t by linarith) (Finset.mem_sdiff.mp hp).1
  calc
    _ = (primeCount t / 16) * (t ^ 2 / (16 * (2 * Real.pi))) := by
      unfold primitiveBound
      ring
    _ ≤ (block.card : ℝ) * (t ^ 2 / (16 * (2 * Real.pi))) :=
      mul_le_mul_of_nonneg_right hblock (by positivity)
    _ = ∑ _p ∈ block, t ^ 2 / (16 * (2 * Real.pi)) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ block, secondPrimitive p t := by
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hhi, hprime⟩ := mem_primesAt.mp (Finset.mem_sdiff.mp hp).1
      have hlo : t / 4 < (p : ℝ) := by
        by_contra! h
        exact (Finset.mem_sdiff.mp hp).2 (mem_primesAt.mpr ⟨h, hprime⟩)
      exact secondPrimitive_lower ht hlo hhi
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      secondPrimitive_nonneg (by exact_mod_cast (mem_primesAt.mp hp).2.pos)

private lemma primeCount_pos {x : ℝ} (hx : 2 ≤ x) : 0 < primeCount x := by
  have h : 2 ∈ primesAt x := mem_primesAt.mpr ⟨by simpa using hx, Nat.prime_two⟩
  exact Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨2, h⟩)

private lemma deriv_sum_first {x t : ℝ} (hx : x ≤ t) :
    HasDerivAt (fun y => ∑ p ∈ primesAt t, firstPrimitive p y)
      (primeExponentialSum x).im x := by
  have hp (p : ℕ) (h : p ∈ primesAt t) : (0 : ℝ) < p := by
    exact_mod_cast (mem_primesAt.mp h).2.pos
  refine (HasDerivAt.fun_sum fun p h => deriv_firstPrimitive (hp p h) x).congr_deriv ?_
  have hsum := Finset.sum_subset (primesAt_mono hx)
    (f := fun p : ℕ => if (p : ℝ) ≤ x then Real.sin (2 * Real.pi * x / (p : ℝ)) else 0)
    (fun p h hh => if_neg fun hpx => hh (mem_primesAt.mpr ⟨hpx, (mem_primesAt.mp h).2⟩))
  rw [← hsum]
  simp only [primeExponentialSum, Complex.im_sum, Complex.exp_ofReal_mul_I_im]
  apply Finset.sum_congr rfl
  intro p h
  exact if_pos (mem_primesAt.mp h).1

private lemma norm_le_mul_of_deriv_bound {f g : ℝ → ℝ} {t b : ℝ}
    (hderiv : ∀ x ∈ Icc 0 t, HasDerivAt f (g x) x)
    (hbound : ∀ x ∈ Icc 0 t, ‖g x‖ ≤ b) (hf0 : f 0 = 0)
    {x : ℝ} (hx : x ∈ Icc 0 t) : ‖f x‖ ≤ b * x := by
  simpa only [hf0, sub_zero] using
    norm_image_sub_le_of_norm_deriv_le_segment'
      (fun y hy => (hderiv y hy).hasDerivWithinAt)
      (fun y hy => hbound y (Ico_subset_Icc_self hy)) x hx

private lemma cancellation_false : ¬ (type_of% @main) := by
  intro hcancel
  let ε := primitiveBound / 4
  have hε : 0 < ε := div_pos primitiveBound_pos (by norm_num)
  obtain ⟨a, ha⟩ := eventually_atTop.mp ((tendsto_order.mp hcancel).2 ε hε)
  let A := max a 2
  have hA : 2 ≤ A := le_max_right _ _
  obtain ⟨t, hblock, htA, htcount⟩ :=
    (frequently_prime_block.and_eventually ((eventually_ge_atTop A).and
      ((tendsto_atTop.mp primeCount_tendsto) (primeCount A / ε)))).exists
  have ht : 0 < t := by linarith
  have hn : 0 < primeCount t := primeCount_pos (hA.trans htA)
  have hcount : primeCount A ≤ ε * primeCount t := by
    simpa only [mul_comm] using (div_le_iff₀ hε).mp htcount
  have him_bound (y : ℝ) (hy : y ≤ t) : ‖(primeExponentialSum y).im‖ ≤
      2 * ε * primeCount t := by
    refine (Complex.abs_im_le_norm _).trans ?_
    by_cases hAy : A ≤ y
    · have hsmall := ha y ((le_max_left a 2).trans hAy)
      change ‖primeExponentialSum y‖ / primeCount y < ε at hsmall
      have hb := (div_lt_iff₀ (primeCount_pos (hA.trans hAy))).mp hsmall
      have hc := mul_le_mul_of_nonneg_left (primeCount_mono hy) hε.le
      linarith [mul_pos hε hn]
    · have hb := (norm_sum_le_count y).trans (primeCount_mono (le_of_not_ge hAy))
      linarith [mul_pos hε hn]
  let F (x : ℝ) := ∑ p ∈ primesAt t, firstPrimitive p x
  let G (x : ℝ) := ∑ p ∈ primesAt t, secondPrimitive p x
  have hp (p : ℕ) (h : p ∈ primesAt t) : (0 : ℝ) < p := by
    exact_mod_cast (mem_primesAt.mp h).2.pos
  have hF0 : F 0 = 0 := by
    apply Finset.sum_eq_zero
    intro p h
    exact if_neg (not_le.mpr (hp p h))
  have hG0 : G 0 = 0 := by
    apply Finset.sum_eq_zero
    intro p h
    exact if_neg (not_le.mpr (hp p h))
  have hFbound (x : ℝ) (hx : x ∈ Icc 0 t) : ‖F x‖ ≤ (2 * ε * primeCount t) * t :=
    (norm_le_mul_of_deriv_bound (fun _ hy => deriv_sum_first hy.2)
      (fun y hy => him_bound y hy.2) hF0 hx).trans
      (mul_le_mul_of_nonneg_left hx.2 (by positivity))
  have hGbound : ‖G t‖ ≤ (2 * ε * primeCount t) * t * t :=
    norm_le_mul_of_deriv_bound
      (fun x _ => HasDerivAt.fun_sum fun p h => deriv_secondPrimitive (hp p h) x)
      hFbound hG0 ⟨ht.le, le_rfl⟩
  have hupper : G t ≤ (2 * ε) * (primeCount t * t ^ 2) := by
    exact (le_abs_self _).trans (hGbound.trans_eq (by ring))
  have hlower : primitiveBound * (primeCount t * t ^ 2) ≤ G t :=
    secondPrimitive_sum_lower ht hblock
  have hbad := (mul_le_mul_iff_of_pos_right (show 0 < primeCount t * t ^ 2 by positivity)).mp
    (hlower.trans hupper)
  dsimp [ε] at hbad
  linarith [primitiveBound_pos]

end OMA.S_mo_304378

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_304378.main) :=
  OMA.S_mo_304378.cancellation_false
