import OMAStatements.S_mo_317052

/-!
# Worst-case projection of points on the unit sphere

Source: https://mathoverflow.net/questions/317052
The upper bound is the equal-width spherical plank theorem. See Oscar Ortega-Moreno,
`An Optimal Plank Theorem` (https://arxiv.org/abs/1906.04126). We maximize a product
of inner products and bound the distance to its nearest zero on a great circle.
Equally spaced points on an equator attain the bound.
-/

namespace MO317052Lower

open OMA.S_mo_317052
open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev U := Metric.sphere (0 : E) 1

private noncomputable def equator (t : ℝ) : E :=
  EuclideanSpace.single (0 : Fin 3) (-Real.sin t) +
    EuclideanSpace.single (1 : Fin 3) (Real.cos t)

private theorem equator_mem (t : ℝ) : equator t ∈ U := by
  rw [Metric.mem_sphere, dist_zero_right]
  have h : ‖equator t‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    simp [equator]
  nlinarith [norm_nonneg (equator t)]

private theorem inner_equator (t : ℝ) (v : E) :
    ⟪equator t, v⟫ = -Real.sin t * v 0 + Real.cos t * v 1 := by
  simp [equator, inner_add_left, EuclideanSpace.inner_single_left]

private theorem nearest (N : ℕ) (hN : 1 ≤ N) (t : ℝ) :
    ∃ i : Fin N, |Real.sin (t - i.val * Real.pi / N)| ≤ Real.sin (Real.pi / (2 * N)) := by
  have hR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hZ : (0 : ℤ) < N := by exact_mod_cast (show 0 < N by omega)
  have hπ := Real.pi_pos
  let m := round (t * N / Real.pi)
  let r := m % (N : ℤ)
  let k := m / (N : ℤ)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hZ)
  have hrN : r < (N : ℤ) := Int.emod_lt_of_pos _ hZ
  let i : Fin N := ⟨r.toNat, by omega⟩
  have hir : (i.val : ℤ) = r := Int.toNat_of_nonneg hr₀
  have hmk : (i.val : ℤ) + (N : ℤ) * k = m := by
    rw [hir]
    exact Int.emod_add_mul_ediv _ _
  have hmk' : (i.val : ℝ) + (N : ℝ) * (k : ℝ) = m := by exact_mod_cast hmk
  let d := t - (m : ℝ) * Real.pi / N
  have hd : |d| ≤ Real.pi / (2 * N) := by
    have hround := abs_sub_round (t * N / Real.pi)
    have he : d = (t * N / Real.pi - (m : ℝ)) * (Real.pi / N) := by
      dsimp [d]
      field_simp
    rw [he, abs_mul, abs_of_pos (div_pos hπ hR)]
    calc
      _ ≤ (1 / 2) * (Real.pi / N) := mul_le_mul_of_nonneg_right hround (by positivity)
      _ = _ := by ring
  have hper : t - (i.val : ℝ) * Real.pi / N = d + (k : ℝ) * Real.pi := by
    dsimp [d]
    rw [← hmk']
    field_simp
    ring
  have hα : Real.pi / (2 * N) ≤ Real.pi / 2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have hR₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [mul_nonneg hπ.le (sub_nonneg.mpr hR₁)]
  refine ⟨i, ?_⟩
  rw [hper, Real.sin_add, Real.sin_int_mul_pi, mul_zero, add_zero, abs_mul,
    Real.abs_cos_int_mul_pi, mul_one, Real.abs_sin_eq_sin_abs_of_abs_le_pi (by linarith)]
  exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [abs_nonneg d]) hα hd

private theorem at_direction (N : ℕ) (hN : 1 ≤ N) (n : U) :
    ∃ i : Fin N, Real.cos (Real.pi / (2 * N)) ≤
      projDist (equator (i.val * Real.pi / N)) n := by
  let z : ℂ := ⟨(n.val : E) 0, (n.val : E) 1⟩
  have hn : ‖(n.val : E)‖ = 1 := by simp
  have hr : ‖z‖ ≤ 1 := by
    have h := EuclideanSpace.real_norm_sq_eq n.val
    rw [hn, Fin.sum_univ_three] at h
    have hz := Complex.sq_norm z
    rw [Complex.normSq_apply] at hz
    change ‖z‖ ^ 2 = n.val 0 * n.val 0 + n.val 1 * n.val 1 at hz
    nlinarith [sq_nonneg (n.val 2), norm_nonneg z]
  obtain ⟨i, hi⟩ := nearest N hN z.arg
  let t : ℝ := i.val * Real.pi / N
  have hinner : ⟪equator t, n.val⟫ = ‖z‖ * Real.sin (z.arg - t) := by
    rw [inner_equator, Real.sin_sub, mul_sub]
    have hc : ‖z‖ * Real.cos z.arg = n.val 0 := Complex.norm_mul_cos_arg z
    have hs : ‖z‖ * Real.sin z.arg = n.val 1 := Complex.norm_mul_sin_arg z
    linear_combination Real.sin t * hc - Real.cos t * hs
  have habs : |⟪equator t, n.val⟫| ≤ Real.sin (Real.pi / (2 * N)) := by
    rw [hinner, abs_mul, abs_of_nonneg (norm_nonneg _)]
    calc
      _ ≤ 1 * |Real.sin (z.arg - t)| := mul_le_mul_of_nonneg_right hr (abs_nonneg _)
      _ ≤ _ := by simpa [t] using hi
  refine ⟨i, Real.le_sqrt_of_sq_le ?_⟩
  change Real.cos (Real.pi / (2 * N)) ^ 2 ≤ 1 - ⟪equator t, n.val⟫ ^ 2
  have hs := sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans habs) |>.mpr habs
  rw [sq_abs] at hs
  linarith [Real.sin_sq_add_cos_sq (Real.pi / (2 * N))]

/-- Equally spaced equatorial points attain at least the claimed projection radius. -/
theorem lower (N : ℕ) (hN : 1 ≤ N) : Real.cos (Real.pi / (2 * N)) ≤ B N := by
  let P (i : Fin N) : U := ⟨equator (i.val * Real.pi / N), equator_mem _⟩
  let i₀ : Fin N := ⟨0, by omega⟩
  let _ : Nonempty (Fin N) := ⟨i₀⟩
  let _ : Nonempty U := ⟨P i₀⟩
  have hle (p : Fin N → U) (n : U) (i : Fin N) : projDist (p i) n ≤ 1 := by
    apply Real.sqrt_le_one.mpr
    linarith [sq_nonneg ⟪(p i).val, n.val⟫]
  have hb (p : Fin N → U) (n : U) : BddAbove (Set.range fun i => projDist (p i) n) :=
    ⟨1, Set.forall_mem_range.mpr (hle p n)⟩
  have hb' (p : Fin N → U) : BddBelow (Set.range fun n : U => ⨆ i, projDist (p i) n) := by
    refine ⟨0, Set.forall_mem_range.mpr fun n => le_ciSup_of_le (hb p n) i₀ ?_⟩
    exact Real.sqrt_nonneg _
  have hmax : BddAbove (Set.range fun p : Fin N → U => ⨅ n : U, ⨆ i, projDist (p i) n) := by
    refine ⟨1, Set.forall_mem_range.mpr fun p => ciInf_le_of_le (hb' p) (P i₀) ?_⟩
    exact ciSup_le (hle p (P i₀))
  refine le_ciSup_of_le hmax P (le_ciInf fun n => ?_)
  obtain ⟨i, hi⟩ := at_direction N hN n
  exact le_ciSup_of_le (hb P n) i hi

end MO317052Lower

namespace MO317052Poly

open Polynomial

private noncomputable def cis (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * Complex.I)

private lemma cis_add (t s : ℝ) : cis (t+s) = cis t * cis s := by
  simp [cis, add_mul, Complex.exp_add]

private lemma cis_nat_mul (n : ℕ) (t : ℝ) : cis ((n:ℝ)*t) = cis t ^ n := by
  simp [cis, mul_assoc, Complex.exp_nat_mul]

private lemma cis_ne_zero (t : ℝ) : cis t ≠ 0 := Complex.exp_ne_zero _

private lemma cis_neg_mul (t : ℝ) : cis (-t) * cis t = 1 := by
  rw [← cis_add]
  simp [cis]

private lemma cis_formula (t : ℝ) :
    cis t = (Real.cos t : ℂ) + (Real.sin t : ℂ) * Complex.I := by
  rw [cis, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]

private lemma cis_pair (t : ℝ) : cis t + cis (-t) = 2 * (Real.cos t : ℂ) := by
  rw [cis_formula, cis_formula, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private lemma lin_pair (a b t : ℝ) :
    (((a : ℂ) - b * Complex.I) / 2) * cis t +
        (((a : ℂ) + b * Complex.I) / 2) * cis (-t) =
      ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) := by
  rw [cis_formula, cis_formula, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  apply Complex.ext <;>
    simp [Complex.mul_re, Complex.mul_im, div_eq_mul_inv] <;> ring

private noncomputable def linPoly (a b : ℝ) : ℂ[X] :=
  C (((a : ℂ) - b * Complex.I) / 2) * X^2 + C (((a : ℂ) + b * Complex.I) / 2)

private lemma lin_eval (a b t : ℝ) :
    (linPoly a b).eval (cis t) = cis t * ((a * Real.cos t + b * Real.sin t : ℝ) : ℂ) := by
  rw [← lin_pair]
  simp only [linPoly, eval_add, eval_mul, eval_C, eval_pow, eval_X]
  linear_combination -(((a:ℂ)+b*Complex.I)/2) * cis_neg_mul t

private lemma cos_scaled (n : ℕ) (t s : ℝ) :
    cis (-s)^n * cis t^(2*n) + cis s^n =
      2 * cis t^n * (Real.cos ((n:ℝ)*(t-s)) : ℂ) := by
  have h₁ : cis t * cis (t-s) = cis (-s) * cis t^2 := by
    rw [sub_eq_add_neg, cis_add]
    ring
  have h₂ : cis t * cis (-(t-s)) = cis s := by
    rw [← cis_add]
    congr 1
    ring
  calc
    _ = (cis t * cis (t-s))^n + (cis t * cis (-(t-s)))^n := by
      rw [h₁, h₂, mul_pow, pow_mul]
    _ = cis t^n * (cis ((n:ℝ)*(t-s)) + cis (-((n:ℝ)*(t-s)))) := by
      rw [← mul_neg, cis_nat_mul, cis_nat_mul, mul_add, mul_pow, mul_pow]
    _ = _ := by rw [cis_pair]; ring

private noncomputable def poly {n : ℕ} (a b : Fin n → ℝ) (c s : ℝ) : ℂ[X] :=
  ∏ i, linPoly (a i) (b i) -
    C ((c : ℂ)/2) * (C (cis (-s)^n) * X^(2*n) + C (cis s^n))

private lemma poly_eval {n : ℕ} (a b : Fin n → ℝ) (c s t : ℝ) :
    (poly a b c s).eval (cis t) =
      cis t^n * (((∏ i, (a i * Real.cos t + b i * Real.sin t)) -
        c * Real.cos ((n:ℝ)*(t-s)) : ℝ) : ℂ) := by
  classical
  simp only [poly, eval_sub, eval_prod, eval_mul, eval_add, eval_C, eval_pow, eval_X,
    lin_eval, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cos_scaled]
  push_cast
  ring

private lemma poly_degree {n : ℕ} (a b : Fin n → ℝ) (c s : ℝ) :
    (poly a b c s).natDegree ≤ 2*n := by
  classical
  unfold poly
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · apply (natDegree_prod_le _ _).trans
    calc
      _ ≤ ∑ _i : Fin n, 2 := by
        apply Finset.sum_le_sum
        intro i _
        unfold linPoly
        apply (natDegree_add_le _ _).trans
        apply max_le
        · exact natDegree_mul_le.trans (by simp)
        · simp
      _ = _ := by simp [Nat.mul_comm]
  · apply natDegree_mul_le.trans
    simp only [natDegree_C, zero_add]
    apply (natDegree_add_le _ _).trans
    apply max_le
    · exact natDegree_mul_le.trans (by simp)
    · simp

private lemma cis_inj_Ico (lo : ℝ) : Set.InjOn cis (Set.Ico lo (lo+2*Real.pi)) := by
  rintro x hx y hy he
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hi := congrArg Complex.im hk
  simp [Complex.mul_im, Complex.mul_re] at hi
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with hn | hz | hp
    · have h : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith [hx.1, hy.2, mul_le_mul_of_nonneg_right h Real.pi_pos.le]
    · exact hz
    · have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
      nlinarith [hy.1, hx.2, mul_le_mul_of_nonneg_right h Real.pi_pos.le]
  simpa [hk0] using hi

theorem eq_zero_of_many_roots {N : ℕ} (a b : Fin N → ℝ) (c s lo : ℝ)
    (x : Fin (2*N+1) → ℝ) (hx : Function.Injective x)
    (hmem : ∀ i, x i ∈ Set.Ico lo (lo+2*Real.pi))
    (hz : ∀ i, (∏ j, (a j*Real.cos (x i)+b j*Real.sin (x i))) -
      c*Real.cos ((N:ℝ)*(x i-s)) = 0) :
    ∀ t : ℝ, (∏ j, (a j*Real.cos t+b j*Real.sin t)) -
      c*Real.cos ((N:ℝ)*(t-s)) = 0 := by
  classical
  have hinj : Function.Injective (fun i => cis (x i)) := by
    intro i j h
    exact hx (cis_inj_Ico lo (hmem i) (hmem j) h)
  have heval : ∀ i, (poly a b c s).eval (cis (x i)) = 0 := by
    intro i
    rw [poly_eval, hz i]
    simp
  have hp : poly a b c s = 0 :=
    eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ hinj heval
      (by simpa using Nat.lt_succ_of_le (poly_degree a b c s))
  intro t
  have hv := poly_eval a b c s t
  rw [hp, eval_zero] at hv
  exact_mod_cast (mul_eq_zero.mp hv.symm).resolve_left (pow_ne_zero _ (cis_ne_zero t))

end MO317052Poly

namespace MO317052Oscillation

open Set Real

private noncomputable def node (s w d : ℝ) : ℕ → ℝ
  | 0 => s
  | 1 => 0
  | 2 => w
  | k + 3 => s + (k + 1 : ℝ) * d

private theorem alternating_zeros {m : ℕ} (u : ℝ → ℝ) (nodes : ℕ → ℝ)
    (continuous : Continuous u) (mono : StrictMono nodes)
    (sign : ∀ i : ℕ, (i % 2 = 0 → u (nodes i) < 0) ∧ (i % 2 = 1 → 0 < u (nodes i))) :
    ∃ r : Fin m → ℝ, Function.Injective r ∧
      (∀ j, r j ∈ Ioo (nodes j.val) (nodes (j.val + 1))) ∧ (∀ j, u (r j) = 0) := by
  have root (j : Fin m) : ∃ t, t ∈ Ioo (nodes j.val) (nodes (j.val + 1)) ∧ u t = 0 := by
    have order := (mono (Nat.lt_succ_self j.val)).le
    by_cases h : j.val % 2 = 0
    · exact intermediate_value_Ioo order continuous.continuousOn
        ⟨(sign _).1 h, (sign _).2 (by omega)⟩
    · exact intermediate_value_Ioo' order continuous.continuousOn
        ⟨(sign _).1 (by omega), (sign _).2 (by omega)⟩
  choose r hr hz using root
  have increasing : StrictMono r := by
    intro i j h
    exact (hr i).2.trans_le (le_trans (mono.monotone (Nat.succ_le_of_lt h)) (hr j).1.le)
  exact ⟨r, increasing.injective, hr, hz⟩

theorem first_zero_bound {N : ℕ} (hN : 0 < N) (f : ℝ → ℝ) (hf : Continuous f)
    (hzero : f 0 = 1) (hbound : ∀ t, |f t| ≤ 1)
    (rigid : ∀ (c s lo : ℝ) (x : Fin (2*N+1) → ℝ), Function.Injective x →
      (∀ i, x i ∈ Ico lo (lo+2*π)) →
      (∀ i, f (x i) - c * cos ((N : ℝ) * (x i-s)) = 0) →
      ∀ t, f t - c * cos ((N : ℝ) * (t-s)) = 0)
    {w : ℝ} (hw : 0 < w) (hfw : f w = 0) : π / (2 * N) ≤ w := by
  by_contra! hsmall
  let d : ℝ := π / N
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  have hd : 0 < d := div_pos pi_pos hn
  have period : (N : ℝ)*d = π := by dsimp [d]; field_simp
  have half : w < d/2 := by
    change w < (π / (N : ℝ)) / 2
    rw [← div_mul_eq_div_div, mul_comm (N : ℝ) 2]
    exact hsmall
  let s := (w-d/2)/2
  have hs : s < 0 := by dsimp [s]; linarith
  have hsw : w < s+d := by dsimp [s]; linarith
  have hx : 0 < (N : ℝ)*(0-s) := mul_pos hn (by linarith)
  have hy : 0 < (N : ℝ)*(w-s) := mul_pos hn (by linarith)
  have hy' : (N : ℝ)*(w-s) < π/2 := by
    have aux : w-s < d/2 := by dsimp [s]; linarith
    linarith [mul_lt_mul_of_pos_left aux hn]
  have hx' : (N : ℝ)*(0-s) < π/2 := by
    exact (mul_lt_mul_of_pos_left (by linarith : 0-s < w-s) hn).trans hy'
  let q := cos ((N : ℝ)*(0-s))
  have hq : q < 1 := by
    simpa [q] using cos_lt_cos_of_nonneg_of_le_pi_div_two (x := 0) (by norm_num) hx'.le hx
  let c := 2-q
  have hc : 1 < c := by dsimp [c]; linarith
  let u := fun t : ℝ => f t - c*cos ((N : ℝ)*(t-s))
  have continuity : Continuous u := by
    dsimp [u]; fun_prop
  have north : 0 < u 0 := by
    change 0 < f 0 - (2-q)*q
    rw [hzero]
    nlinarith [sq_pos_of_pos (sub_pos.mpr hq)]
  have west : u s < 0 := by
    dsimp [u]; simp only [sub_self, mul_zero, cos_zero, mul_one]
    linarith [(abs_le.mp (hbound s)).2]
  have east : u w < 0 := by
    dsimp [u]; rw [hfw]
    have pos := cos_pos_of_mem_Ioo (x := (N:ℝ)*(w-s)) ⟨by linarith [pi_pos], hy'⟩
    linarith [mul_pos (by linarith : 0 < c) pos]
  have inc : StrictMono (node s w d) := by
    apply strictMono_nat_of_lt_succ
    intro k
    rcases k with _|k
    · exact hs
    rcases k with _|k
    · exact hw
    rcases k with _|k
    · simpa [node] using hsw
    · simp [node, Nat.cast_add, Nat.cast_one]; linarith
  have sign : ∀ i : ℕ, (i % 2 = 0 → u (node s w d i) < 0) ∧
      (i % 2 = 1 → 0 < u (node s w d i)) := by
    intro i
    rcases i with _|i
    · simpa [node] using west
    rcases i with _|i
    · simpa [node] using north
    rcases i with _|k
    · simpa [node] using east
    · let j := k+1
      have arg : (N:ℝ)*(node s w d (k+3)-s) = (j:ℝ)*π := by
        simp only [node, add_sub_cancel_left, j, Nat.cast_add, Nat.cast_one]
        rw [← period]; ring
      have eq : u (node s w d (k+3)) = f (node s w d (k+3)) - c*((-1 : ℝ)^j) := by
        dsimp only [u]; rw [arg, cos_nat_mul_pi]
      have fb := abs_le.mp (hbound (node s w d (k+3)))
      constructor
      · intro hev
        have he : Even j := Nat.even_iff.mpr (by dsimp [j]; omega)
        rw [eq, he.neg_one_pow]; linarith
      · intro hod
        have ho : Odd j := Nat.odd_iff.mpr (by dsimp [j]; omega)
        rw [eq, ho.neg_one_pow]; linarith
  obtain ⟨r, hinj, hr, hroot⟩ := alternating_zeros (m := 2*N+1) u _ continuity inc sign
  have right : node s w d (2*N+2) = s+2*π := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    have ix : 2*(k+1)+2 = (2*k+1)+3 := by omega
    rw [ix]
    simp only [node, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    simp only [Nat.cast_succ] at period
    nlinarith only [period]
  have hm (j : Fin (2*N+1)) : r j ∈ Ico s (s+2*π) := by
    refine ⟨(inc.monotone (Nat.zero_le j.val)).trans (hr j).1.le, ?_⟩
    rw [← right]
    exact (hr j).2.trans_le (inc.monotone (by omega))
  exact (ne_of_lt west) (rigid c s s r hinj hm hroot s)

end MO317052Oscillation

namespace MO317052Maximum

open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev U := Metric.sphere (0 : E) 1

/-- A placement has a direction where the product of the inner products is nonzero
and attains its maximum absolute value. -/
theorem exists_maximum {N : ℕ} (hN : 0 < N) (p : Fin N → U) :
    ∃ n : U, (∏ i, ⟪(p i).val, n.val⟫) ≠ 0 ∧
      ∀ z : U, |∏ i, ⟪(p i).val, z.val⟫| ≤ |∏ i, ⟪(p i).val, n.val⟫| := by
  let f (i : Fin N) : Module.Dual ℝ E := (innerSL ℝ (p i).val).toLinearMap
  have hf (i : Fin N) : ∃ v, f i v ≠ 0 := by
    refine ⟨(p i).val, ?_⟩
    change ⟪(p i).val, (p i).val⟫ ≠ 0
    rw [real_inner_self_eq_norm_sq]
    simp
  obtain ⟨v, hv⟩ := Module.Dual.exists_forall_ne_zero_of_forall_exists f hf
  change ∀ i, ⟪(p i).val, v⟫ ≠ 0 at hv
  have hv₀ : v ≠ 0 := by
    intro he
    exact hv ⟨0,hN⟩ (by simp [he])
  let w : E := ‖v‖⁻¹ • v
  have hw : w ∈ U := by
    rw [Metric.mem_sphere, dist_zero_right, show w = ‖v‖⁻¹ • v from rfl, norm_smul]
    simp [norm_ne_zero_iff.mpr hv₀]
  have hnz : (∏ i, ⟪(p i).val, w⟫) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    rw [show w = ‖v‖⁻¹ • v from rfl, real_inner_smul_right]
    exact mul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr hv₀)) (hv i)
  let value (z : E) := |∏ i, ⟪(p i).val, z⟫|
  have hc : Continuous value := by dsimp [value]; fun_prop
  obtain ⟨n, hn, hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMaxOn ⟨w, hw⟩ hc.continuousOn
  refine ⟨⟨n, hn⟩, ?_, fun z => (isMaxOn_iff.mp hm) z.val z.property⟩
  exact abs_pos.mp ((abs_pos.mpr hnz).trans_le ((isMaxOn_iff.mp hm) w hw))

end MO317052Maximum

namespace MO317052Sphere

open Real
open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 3)

private lemma circle_unit (x v : E) (hxx : ⟪x,x⟫ = 1) (hvv : ⟪v,v⟫ = 1)
    (hxv : ⟪x,v⟫ = 0) (t : ℝ) : ‖cos t • x + sin t • v‖ = 1 := by
  have hvx : ⟪v,x⟫ = 0 := (real_inner_comm x v).trans hxv
  have h : ‖cos t • x + sin t • v‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hxx, hvv, hxv, hvx, mul_zero, mul_one, add_zero, zero_add]
    nlinarith only [sin_sq_add_cos_sq t]
  nlinarith [norm_nonneg (cos t • x + sin t • v)]

private lemma first_zero_on_circle {N : ℕ} (hN : 0 < N) (p : Fin N → E) (x v : E)
    (hxx : ⟪x,x⟫ = 1) (hvv : ⟪v,v⟫ = 1) (hxv : ⟪x,v⟫ = 0)
    (hne : (∏ j, ⟪p j,x⟫) ≠ 0)
    (hmax : ∀ y : E, ‖y‖ = 1 → |∏ j, ⟪p j,y⟫| ≤ |∏ j, ⟪p j,x⟫|)
    (w : ℝ) (hw : 0 < w) (i : Fin N) (hroot : ⟪p i,cos w • x + sin w • v⟫ = 0) :
    π / (2 * N) ≤ w := by
  classical
  let b (j : Fin N) := ⟪p j,v⟫ / ⟪p j,x⟫
  let f (t : ℝ) := ∏ j, (1 * cos t + b j * sin t)
  have hj (j : Fin N) : ⟪p j,x⟫ ≠ 0 := Finset.prod_ne_zero_iff.mp hne j (Finset.mem_univ _)
  have eval (t : ℝ) : f t = (∏ j, ⟪p j,cos t • x + sin t • v⟫) / (∏ j, ⟪p j,x⟫) := by
    rw [← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro j _
    dsimp only [b]
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
    field_simp [hj j]
  have hf : Continuous f := by
    apply continuous_finsetProd
    intro j _
    fun_prop
  have hf₀ : f 0 = 1 := by simp [f]
  have hf₁ (t : ℝ) : |f t| ≤ 1 := by
    rw [eval, abs_div, div_le_one (abs_pos.mpr hne)]
    exact hmax _ (circle_unit x v hxx hvv hxv t)
  have hfw : f w = 0 := by
    rw [eval, Finset.prod_eq_zero (Finset.mem_univ i) hroot, zero_div]
  apply MO317052Oscillation.first_zero_bound hN f hf hf₀ hf₁ ?_ hw hfw
  exact MO317052Poly.eq_zero_of_many_roots (fun _ => 1) b

/-- Every factor at a nonzero, globally maximal product is separated from its equator. -/
theorem maximizer_bound {N : ℕ} (hN : 0 < N) (p : Fin N → E) (x : E)
    (hp : ∀ i, ‖p i‖ = 1) (hx : ‖x‖ = 1) (hne : (∏ i, ⟪p i,x⟫) ≠ 0)
    (hmax : ∀ y : E, ‖y‖ = 1 → |∏ i, ⟪p i,y⟫| ≤ |∏ i, ⟪p i,x⟫|)
    (i : Fin N) : sin (π / (2 * N)) ≤ |⟪p i,x⟫| := by
  let s := |⟪p i,x⟫|
  have hs : 0 < s := abs_pos.mpr (Finset.prod_ne_zero_iff.mp hne i (Finset.mem_univ _))
  have hs₁ : s ≤ 1 := by simpa [s, hp, hx] using abs_real_inner_le_norm (p i) x
  rcases hs₁.eq_or_lt with he | hlt
  · exact (sin_le_one _).trans_eq he.symm
  obtain ⟨q, hqq, hqx, hq⟩ : ∃ q : E, ‖q‖ = 1 ∧ ⟪q,x⟫ = s ∧
      ∀ y : E, ⟪q,y⟫ = 0 → ⟪p i,y⟫ = 0 := by
    by_cases h : 0 ≤ ⟪p i,x⟫
    · exact ⟨p i, hp i, (abs_of_nonneg h).symm, fun _ e => e⟩
    · refine ⟨-(p i), by simp [hp], ?_, ?_⟩
      · simp [s, abs_of_neg (lt_of_not_ge h)]
      · intro y hy
        simpa using hy
  let w := arcsin s
  have hw : 0 < w := arcsin_pos.mpr hs
  have hsin : sin w = s := sin_arcsin (by linarith) hs₁
  have hc : 0 < cos w := by
    rw [show cos w = √(1 - s ^ 2) from cos_arcsin s]
    apply sqrt_pos.mpr
    nlinarith [mul_pos (sub_pos.mpr hlt) (by linarith : 0 < 1+s)]
  have hsc : s ^ 2 + cos w ^ 2 = 1 := by rw [← hsin]; exact sin_sq_add_cos_sq _
  have hxx : ⟪x,x⟫ = 1 := by simp [hx]
  have hqq' : ⟪q,q⟫ = 1 := by simp [hqq]
  have hxq : ⟪x,q⟫ = s := (real_inner_comm q x).trans hqx
  let v : E := (cos w)⁻¹ • (s • x - q)
  have hxv : ⟪x,v⟫ = 0 := by
    simp only [v, inner_sub_right, real_inner_smul_right, hxq, hxx, mul_one, sub_self, mul_zero]
  have hqv : ⟪q,v⟫ = -cos w := by
    simp only [v, inner_sub_right, real_inner_smul_right, hqx, hqq']
    field_simp
    nlinarith only [hsc]
  have hvv : ⟪v,v⟫ = 1 := by
    change ⟪(cos w)⁻¹ • (s • x - q), v⟫ = 1
    rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left, hxv, hqv]
    simp [hc.ne']
  have hroot : ⟪p i,cos w • x + sin w • v⟫ = 0 := by
    apply hq
    rw [inner_add_right, real_inner_smul_right, real_inner_smul_right, hqx, hqv, hsin]
    ring
  have hwlo := first_zero_on_circle hN p x v hxx hvv hxv hne hmax w hw i hroot
  have hlo : -(π / 2) ≤ π / (2 * N) := by
    have hπ := pi_pos
    have hα : 0 ≤ π / (2 * N) := by positivity
    linarith
  exact (sin_le_sin_of_le_of_le_pi_div_two hlo (arcsin_le_pi_div_two s) hwlo).trans_eq hsin

end MO317052Sphere

namespace MO317052Direction

open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev U := Metric.sphere (0 : E) 1

theorem exists_direction {N : ℕ} (hN : 0 < N) (p : Fin N → U) :
    ∃ x : U, ∀ i, Real.sin (Real.pi / (2 * N)) ≤ |⟪(p i).val, x.val⟫| := by
  obtain ⟨x, hn, hm⟩ := MO317052Maximum.exists_maximum hN p
  have unit (v : U) : ‖v.val‖ = 1 := by simp
  refine ⟨x, fun i => MO317052Sphere.maximizer_bound hN (fun j => (p j).val) x.val
    (fun j => unit (p j)) (unit x) hn ?_ i⟩
  intro y hy
  exact hm ⟨y, by simpa [Metric.mem_sphere] using hy⟩

end MO317052Direction

namespace MO317052Upper

open OMA.S_mo_317052
open scoped RealInnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 3)
private abbrev U := Metric.sphere (0 : E) 1

/-- A direction separated from every equatorial plane gives the claimed upper bound. -/
theorem upper (N : ℕ) (hN : 1 ≤ N)
    (direction : ∀ p : Fin N → U, ∃ x : U, ∀ i : Fin N,
      Real.sin (Real.pi / (2 * N)) ≤ |⟪(p i).val, x.val⟫|) :
    B N ≤ Real.cos (Real.pi / (2 * N)) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  let _ : Nonempty (Fin N) := ⟨i₀⟩
  let v : E := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  have hv : v ∈ U := by
    rw [Metric.mem_sphere, dist_zero_right]
    have hs : ‖v‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
      simp [v]
    nlinarith [norm_nonneg v]
  let _ : Nonempty U := ⟨⟨v, hv⟩⟩
  let θ := Real.pi / (2 * N)
  have hR : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have ht₀ : 0 ≤ θ := by dsimp [θ]; positivity
  have ht₂ : θ ≤ Real.pi / 2 := by
    apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    have hR₁ : 1 ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [mul_nonneg Real.pi_pos.le (sub_nonneg.mpr hR₁)]
  have hs : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi ht₀ (by linarith [Real.pi_pos])
  have hc : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ht₂⟩
  apply ciSup_le
  intro p
  have hb (n : U) : BddAbove (Set.range fun i => projDist (p i) n) := by
    refine ⟨1, Set.forall_mem_range.mpr fun i => Real.sqrt_le_one.mpr ?_⟩
    linarith [sq_nonneg ⟪(p i).val, n.val⟫]
  have hb' : BddBelow (Set.range fun n : U => ⨆ i, projDist (p i) n) := by
    refine ⟨0, Set.forall_mem_range.mpr fun n => le_ciSup_of_le (hb n) i₀ ?_⟩
    exact Real.sqrt_nonneg _
  obtain ⟨x, hx⟩ := direction p
  apply ciInf_le_of_le hb' x
  apply ciSup_le
  intro i
  apply (Real.sqrt_le_left hc).2
  have hi := (sq_le_sq₀ hs (abs_nonneg _)).mpr (hx i)
  rw [sq_abs] at hi
  linarith [Real.sin_sq_add_cos_sq θ]

end MO317052Upper

theorem OMA.solution : type_of% @OMA.S_mo_317052.main := by
  intro N hN
  exact le_antisymm (MO317052Upper.upper N hN (MO317052Direction.exists_direction hN))
    (MO317052Lower.lower N hN)
