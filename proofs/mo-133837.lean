import OMAStatements.S_mo_133837

/-!
# Explicit homeomorphism between C[0, 1] and C[0, 1] \ {0}

We formalize Bessaga's 1966 explicit homeomorphism between `C([0, 1], ℝ)` and
`C([0, 1], ℝ) \ {0}`:
1. Fix a dense sequence `r : ℕ → [0, 1]` and the weighted `ℓ¹` norm
   `N(a) = ∑' n, (1/10) * (1/2)^n * |a n|`, which makes `f ↦ (f (r n))` injective
   and `(1/5)`-Lipschitz from `C([0, 1], ℝ)` into bounded sequences.
2. The indicator sequence `u n = 1_{[1/2, 1]}(r n)` does not lie in the range of
   evaluation of continuous functions.
3. Construct continuous piecewise-linear ramps `g k` agreeing with `u` on the first
   `k + 2` points of `r`, and linearly interpolate them on dyadic intervals
   `[2^{-(k+1)}, 2^{-k}]` to obtain a continuous path `p : (0, ∞) → C([0, 1], ℝ)`
   (vanishing on `[1, ∞)`) whose evaluated path `q : ℝ → (ℕ → ℝ)` (extended by
   `q t = u` for `t ≤ 0`) is `(1/2)`-Lipschitz with respect to `N`.
4. Then `Φ(y) = y + p(N(ev y))` maps `C[0, 1] \ {0}` continuously onto `C[0, 1]`,
   and its continuous inverse `Ψ(z) = z - p(τ z)` is obtained via the Banach
   fixed-point theorem applied to the `(1/2)`-contraction `t ↦ N(ev z - q t)`.
-/

namespace OMA.Mo133837

private abbrev I := Set.Icc (0 : ℝ) 1
private abbrev X := C(I, ℝ)

private noncomputable def r : ℕ → I := TopologicalSpace.denseSeq I

private lemma r_dense : DenseRange r := TopologicalSpace.denseRange_denseSeq I

private noncomputable def u (n : ℕ) : ℝ :=
  if (1 / 2 : ℝ) ≤ (r n : ℝ) then 1 else 0

private noncomputable def ev (f : X) : ℕ → ℝ := fun n => f (r n)

private noncomputable def w (n : ℕ) : ℝ := (1 / 10 : ℝ) * (1 / 2 : ℝ) ^ n

private noncomputable def N (a : ℕ → ℝ) : ℝ := ∑' n : ℕ, w n * |a n|

private def Bdd (a : ℕ → ℝ) : Prop := ∃ M : ℝ, ∀ n, |a n| ≤ M

private lemma w_pos (n : ℕ) : 0 < w n := by
  unfold w; positivity

private lemma summable_w : Summable w := by
  unfold w
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _

private lemma tsum_w : ∑' n : ℕ, w n = 1 / 5 := by
  unfold w
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

private lemma summable_N {a : ℕ → ℝ} (ha : Bdd a) : Summable (fun n => w n * |a n|) := by
  rcases ha with ⟨M, hM⟩
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (w_pos n).le (abs_nonneg _))
    (fun n => mul_le_mul_of_nonneg_left (hM n) (w_pos n).le) (summable_w.mul_right M)

private lemma N_nonneg (a : ℕ → ℝ) : 0 ≤ N a :=
  tsum_nonneg (fun n => mul_nonneg (w_pos n).le (abs_nonneg _))

private lemma N_zero : N 0 = 0 := by
  simp [N]

private lemma N_le_of_bdd {a : ℕ → ℝ} {M : ℝ} (ha : ∀ n, |a n| ≤ M) :
    N a ≤ (1 / 5 : ℝ) * M := by
  calc N a = ∑' n, w n * |a n| := rfl
    _ ≤ ∑' n, w n * M :=
      (summable_N ⟨M, ha⟩).tsum_le_tsum (fun n => mul_le_mul_of_nonneg_left (ha n) (w_pos n).le)
        (summable_w.mul_right M)
    _ = (∑' n, w n) * M := tsum_mul_right
    _ = (1 / 5 : ℝ) * M := by rw [tsum_w]

private lemma eq_zero_of_N_eq_zero {a : ℕ → ℝ} (ha : Bdd a) (h0 : N a = 0) (n : ℕ) :
    a n = 0 := by
  have hle : w n * |a n| ≤ N a :=
    (summable_N ha).le_tsum n (fun j _ => mul_nonneg (w_pos j).le (abs_nonneg _))
  rw [h0] at hle
  have habs : |a n| ≤ 0 := nonpos_of_mul_nonpos_right hle (w_pos n)
  exact abs_eq_zero.mp (le_antisymm habs (abs_nonneg _))

private lemma N_sub_comm (a b : ℕ → ℝ) : N (a - b) = N (b - a) := by
  simp only [N, Pi.sub_apply, abs_sub_comm]

private lemma N_smul (c : ℝ) (a : ℕ → ℝ) : N (fun n => c * a n) = |c| * N a := by
  unfold N
  rw [← tsum_mul_left]
  refine tsum_congr (fun n => ?_)
  rw [abs_mul]; ring

private lemma N_sub_le {a b c : ℕ → ℝ} (hab : Bdd (a - b)) (hbc : Bdd (b - c)) :
    N (a - c) ≤ N (a - b) + N (b - c) := by
  have htri : ∀ n, w n * |a n - c n| ≤ w n * |a n - b n| + w n * |b n - c n| := fun n => by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_sub_le (a n) (b n) (c n)) (w_pos n).le
  have hsum : Summable (fun n => w n * |a n - b n| + w n * |b n - c n|) :=
    (summable_N hab).add (summable_N hbc)
  have hac : Bdd (a - c) := by
    rcases hab with ⟨M₁, hM₁⟩; rcases hbc with ⟨M₂, hM₂⟩
    exact ⟨M₁ + M₂, fun n => (abs_sub_le (a n) (b n) (c n)).trans (add_le_add (hM₁ n) (hM₂ n))⟩
  calc N (a - c) ≤ ∑' n, (w n * |a n - b n| + w n * |b n - c n|) :=
        (summable_N hac).tsum_le_tsum htri hsum
    _ = N (a - b) + N (b - c) := (summable_N hab).tsum_add (summable_N hbc)

private lemma bdd_sub {a b : ℕ → ℝ} (ha : Bdd a) (hb : Bdd b) : Bdd (a - b) := by
  rcases ha with ⟨M₁, hM₁⟩; rcases hb with ⟨M₂, hM₂⟩
  exact ⟨M₁ + M₂, fun n => (abs_sub (a n) (b n)).trans (add_le_add (hM₁ n) (hM₂ n))⟩

private lemma abs_N_sub_N_le {a b : ℕ → ℝ} (ha : Bdd a) (hb : Bdd b) :
    |N a - N b| ≤ N (a - b) := by
  have h1 : N a ≤ N (a - b) + N b := by
    simpa [sub_zero] using N_sub_le (a := a) (b := b) (c := 0) (bdd_sub ha hb) (by simpa using hb)
  have h2 : N b ≤ N (b - a) + N a := by
    simpa [sub_zero] using N_sub_le (a := b) (b := a) (c := 0) (bdd_sub hb ha) (by simpa using ha)
  rw [N_sub_comm b a] at h2
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma bdd_ev (f : X) : Bdd (ev f) :=
  ⟨‖f‖, fun n => by simpa [ev, Real.norm_eq_abs] using f.norm_coe_le_norm (r n)⟩

private lemma bdd_u : Bdd u :=
  ⟨1, fun n => by unfold u; split_ifs <;> norm_num⟩

private lemma N_ev_le (f : X) : N (ev f) ≤ (1 / 5 : ℝ) * ‖f‖ :=
  N_le_of_bdd (fun n => by simpa [ev, Real.norm_eq_abs] using f.norm_coe_le_norm (r n))

private lemma N_ev_pos {f : X} (hf : f ≠ 0) : 0 < N (ev f) := by
  refine lt_of_le_of_ne (N_nonneg _) (fun h0 => hf ?_)
  have hfn : ∀ n, f (r n) = 0 := fun n => eq_zero_of_N_eq_zero (bdd_ev f) h0.symm n
  have heq : (f : I → ℝ) = (0 : X) :=
    r_dense.equalizer f.continuous continuous_const (funext hfn)
  exact ContinuousMap.ext (congrFun heq)

private lemma ev_ne_u (f : X) : ev f ≠ u := by
  intro heq
  let half : I := ⟨1 / 2, by norm_num⟩
  rcases Metric.continuousAt_iff.mp f.continuous.continuousAt (1 / 2) (by norm_num) with
    ⟨δ, hδ, hcont⟩
  set ε : ℝ := min (δ / 2) (1 / 4)
  have hε : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
  have hε_lt_δ : ε < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hL_open : IsOpen (Subtype.val ⁻¹' Set.Ioo (1 / 2 - ε) (1 / 2) : Set I) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hL_ne : (Subtype.val ⁻¹' Set.Ioo (1 / 2 - ε) (1 / 2) : Set I).Nonempty :=
    ⟨⟨1 / 2 - ε / 2, by constructor <;> linarith⟩, by constructor <;> linarith⟩
  rcases r_dense.exists_mem_open hL_open hL_ne with ⟨n, hn1, hn2⟩
  have hdist_n : dist (r n) half < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    change -δ < (r n : ℝ) - 1 / 2 ∧ (r n : ℝ) - 1 / 2 < δ
    constructor <;> linarith
  have hfn : |f (r n) - f half| < 1 / 2 := by
    simpa [Real.dist_eq] using hcont hdist_n
  have hfn0 : f (r n) = 0 := by
    have h := congrFun heq n
    dsimp only [ev, u] at h
    rwa [if_neg (not_le.mpr hn2)] at h
  have hR_open : IsOpen (Subtype.val ⁻¹' Set.Ioo (1 / 2) (1 / 2 + ε) : Set I) :=
    isOpen_Ioo.preimage continuous_subtype_val
  have hR_ne : (Subtype.val ⁻¹' Set.Ioo (1 / 2) (1 / 2 + ε) : Set I).Nonempty :=
    ⟨⟨1 / 2 + ε / 2, by constructor <;> linarith⟩, by constructor <;> linarith⟩
  rcases r_dense.exists_mem_open hR_open hR_ne with ⟨m, hm1, hm2⟩
  have hdist_m : dist (r m) half < δ := by
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    change -δ < (r m : ℝ) - 1 / 2 ∧ (r m : ℝ) - 1 / 2 < δ
    constructor <;> linarith
  have hfm : |f (r m) - f half| < 1 / 2 := by
    simpa [Real.dist_eq] using hcont hdist_m
  have hfm1 : f (r m) = 1 := by
    have h := congrFun heq m
    dsimp only [ev, u] at h
    rwa [if_pos hm1.le] at h
  rw [hfn0, zero_sub, abs_neg, abs_lt] at hfn
  rw [hfm1, abs_lt] at hfm
  linarith

private noncomputable def gap (j : ℕ) : ℝ :=
  if (r j : ℝ) < 1 / 2 then 1 / 2 - (r j : ℝ) else 1 / 2

private lemma gap_pos (j : ℕ) : 0 < gap j := by
  unfold gap; split_ifs with h <;> linarith

private noncomputable def minGap : ℕ → ℝ
  | 0 => 1 / 2
  | m + 1 => min (minGap m) (gap m)

private lemma minGap_pos : ∀ m : ℕ, 0 < minGap m
  | 0 => by unfold minGap; norm_num
  | m + 1 => lt_min (minGap_pos m) (gap_pos m)

private lemma minGap_le {m j : ℕ} (hj : j < m) : minGap m ≤ gap j := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact (min_le_left _ _).trans (ih hlt)
    · exact min_le_right _ _

private noncomputable def ramp (δ : ℝ) : X :=
  ⟨fun x => max 0 (min 1 (1 + ((x : ℝ) - 1 / 2) / δ)), by fun_prop⟩

private lemma ramp_nonneg (δ : ℝ) (x : I) : 0 ≤ ramp δ x := le_max_left _ _

private lemma ramp_le_one (δ : ℝ) (x : I) : ramp δ x ≤ 1 :=
  max_le zero_le_one (min_le_left _ _)

private lemma ramp_eq_one {δ : ℝ} (hδ : 0 < δ) {x : I} (hx : (1 / 2 : ℝ) ≤ (x : ℝ)) :
    ramp δ x = 1 := by
  change max 0 (min 1 (1 + ((x : ℝ) - 1 / 2) / δ)) = 1
  have h1 : (1 : ℝ) ≤ 1 + ((x : ℝ) - 1 / 2) / δ := by
    have : 0 ≤ ((x : ℝ) - 1 / 2) / δ := div_nonneg (by linarith) hδ.le
    linarith
  rw [min_eq_left h1, max_eq_right zero_le_one]

private lemma ramp_eq_zero {δ : ℝ} (hδ : 0 < δ) {x : I} (hx : (x : ℝ) ≤ 1 / 2 - δ) :
    ramp δ x = 0 := by
  change max 0 (min 1 (1 + ((x : ℝ) - 1 / 2) / δ)) = 0
  have h0 : 1 + ((x : ℝ) - 1 / 2) / δ ≤ 0 := by
    have hdiv : ((x : ℝ) - 1 / 2) / δ ≤ -1 := by
      rw [div_le_iff₀ hδ]; linarith
    linarith
  rw [min_eq_right (h0.trans zero_le_one), max_eq_left h0]

private noncomputable def g : ℕ → X
  | 0 => 0
  | k + 1 => ramp (minGap (k + 3))

private lemma g_range (k : ℕ) (x : I) : 0 ≤ g k x ∧ g k x ≤ 1 := by
  cases k with
  | zero => exact ⟨le_rfl, zero_le_one⟩
  | succ k => exact ⟨ramp_nonneg _ _, ramp_le_one _ _⟩

private lemma g_eq_u {k : ℕ} (hk : 1 ≤ k) {j : ℕ} (hj : j < k + 2) :
    g k (r j) = u j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  change ramp (minGap (m + 3)) (r j) = u j
  have hδ : 0 < minGap (m + 3) := minGap_pos (m + 3)
  unfold u
  split_ifs with h
  · exact ramp_eq_one hδ h
  · have hlt : (r j : ℝ) < 1 / 2 := not_le.mp h
    have hmg : minGap (m + 3) ≤ 1 / 2 - (r j : ℝ) := by
      have hle := minGap_le (m := m + 3) (j := j) (by omega)
      unfold gap at hle
      rwa [if_pos hlt] at hle
    exact ramp_eq_zero hδ (by linarith)

private lemma N_le_of_zero_lt {a : ℕ → ℝ} {m : ℕ}
    (h0 : ∀ j < m, a j = 0) (h1 : ∀ n, |a n| ≤ 1) :
    N a ≤ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ m := by
  have hsum : Summable (fun n => w n * |a n|) := summable_N ⟨1, h1⟩
  have hsplit := hsum.sum_add_tsum_nat_add m
  have hhead : ∑ j ∈ Finset.range m, w j * |a j| = 0 := by
    refine Finset.sum_eq_zero (fun j hj => ?_)
    rw [h0 j (Finset.mem_range.mp hj), abs_zero, mul_zero]
  have htail_le : ∀ n : ℕ, w (n + m) * |a (n + m)| ≤ (1 / 2 : ℝ) ^ m * w n := by
    intro n
    have hw : w (n + m) = (1 / 2 : ℝ) ^ m * w n := by
      unfold w; rw [pow_add]; ring
    rw [hw]
    have hnn : 0 ≤ (1 / 2 : ℝ) ^ m * w n :=
      mul_nonneg (pow_nonneg (by norm_num) _) (w_pos n).le
    calc (1 / 2 : ℝ) ^ m * w n * |a (n + m)|
        ≤ (1 / 2 : ℝ) ^ m * w n * 1 := mul_le_mul_of_nonneg_left (h1 (n + m)) hnn
      _ = (1 / 2 : ℝ) ^ m * w n := mul_one _
  have htail_sum : Summable (fun n => w (n + m) * |a (n + m)|) :=
    (summable_nat_add_iff m).mpr hsum
  have hN : N a = ∑' n, w (n + m) * |a (n + m)| := by
    unfold N
    rw [← hsplit, hhead, zero_add]
  rw [hN]
  refine (htail_sum.tsum_le_tsum htail_le (summable_w.mul_left ((1 / 2 : ℝ) ^ m))).trans_eq ?_
  rw [tsum_mul_left, tsum_w]
  ring

private lemma N_g_sub_u {k : ℕ} (hk : 1 ≤ k) :
    N (ev (g k) - u) ≤ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := by
  refine N_le_of_zero_lt (fun j hj => ?_) (fun n => ?_)
  · rw [Pi.sub_apply, ev, g_eq_u hk hj, sub_self]
  · rw [Pi.sub_apply, ev]
    have hgr := g_range k (r n)
    have hu : 0 ≤ u n ∧ u n ≤ 1 := by unfold u; split_ifs <;> norm_num
    exact abs_sub_le_iff.mpr ⟨by linarith [hgr.2, hu.1], by linarith [hgr.1, hu.2]⟩

private lemma N_g_sub_g_succ (k : ℕ) :
    N (ev (g k) - ev (g (k + 1))) ≤ (1 / 2 : ℝ) ^ (k + 2) := by
  cases k with
  | zero =>
    have hle : N (ev (g 0) - ev (g 1)) ≤ (1 / 5 : ℝ) * 1 :=
      N_le_of_bdd (fun n => by
        have hr := g_range 1 (r n)
        change |0 - g 1 (r n)| ≤ 1
        rw [zero_sub, abs_neg, abs_of_nonneg hr.1]
        exact hr.2)
    linarith [show (1 / 2 : ℝ) ^ (0 + 2) = 1 / 4 by norm_num]
  | succ m =>
    have h1 := N_g_sub_u (k := m + 1) (by omega)
    have h2 := N_g_sub_u (k := m + 2) (by omega)
    have htri := N_sub_le (a := ev (g (m + 1))) (b := u) (c := ev (g (m + 2)))
      (bdd_sub (bdd_ev _) bdd_u) (bdd_sub bdd_u (bdd_ev _))
    rw [N_sub_comm u (ev (g (m + 2)))] at htri
    have hpow : (1 / 2 : ℝ) ^ (m + 2 + 2) = (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (m + 1 + 2) := by
      rw [show m + 2 + 2 = (m + 1 + 2) + 1 by omega, pow_succ]; ring
    linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (m + 1 + 2)]

private noncomputable def seg (k : ℕ) (t : ℝ) : X :=
  g (k + 1) + ((2 : ℝ) ^ (k + 1) * t - 1) • (g k - g (k + 1))

private lemma seg_continuous (k : ℕ) : Continuous (seg k) := by
  unfold seg; fun_prop

private lemma seg_left (k : ℕ) : seg k ((1 / 2 : ℝ) ^ (k + 1)) = g (k + 1) := by
  unfold seg
  have h : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) - 1 = 0 := by
    rw [← mul_pow]; norm_num
  rw [h, zero_smul, add_zero]

private lemma seg_right (k : ℕ) : seg k ((1 / 2 : ℝ) ^ k) = g k := by
  unfold seg
  have h : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ k - 1 = 1 := by
    rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
  rw [h, one_smul, add_sub_cancel]

private lemma exists_dyadic_lt {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) < t := by
  rcases exists_pow_lt_of_lt_one ht (by norm_num : (1 / 2 : ℝ) < 1) with ⟨k, hk⟩
  refine ⟨k, lt_of_le_of_lt ?_ hk⟩
  rw [pow_succ]
  linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) k]

private lemma exists_dyadic {t : ℝ} (ht : 0 < t) :
    ∃ k : ℕ, (1 / 2 : ℝ) ^ (k + 1) ≤ t := by
  rcases exists_dyadic_lt ht with ⟨k, hk⟩
  exact ⟨k, hk.le⟩

private noncomputable def p (t : ℝ) : X :=
  if ht : 0 < t then
    if 1 ≤ t then 0 else seg (Nat.find (exists_dyadic ht)) t
  else 0

private lemma p_eq_zero {t : ℝ} (ht : 1 ≤ t) : p t = 0 := by
  unfold p
  rw [dif_pos (lt_of_lt_of_le zero_lt_one ht), if_pos ht]

private lemma p_eq_seg (k : ℕ) {t : ℝ} (h1 : (1 / 2 : ℝ) ^ (k + 1) ≤ t)
    (h2 : t ≤ (1 / 2 : ℝ) ^ k) : p t = seg k t := by
  have ht : 0 < t := lt_of_lt_of_le (by positivity) h1
  rcases eq_or_lt_of_le h2 with rfl | hlt
  · cases k with
    | zero =>
      simpa [g] using (p_eq_zero (t := 1) le_rfl).trans (seg_right 0).symm
    | succ m =>
      have hlt1 : (1 / 2 : ℝ) ^ (m + 1) < 1 :=
        pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero m)
      have hfind : Nat.find (exists_dyadic ht) = m := by
        refine le_antisymm (Nat.find_min' _ le_rfl) ?_
        by_contra hltm
        push Not at hltm
        have hspec : (1 / 2 : ℝ) ^ (Nat.find (exists_dyadic ht) + 1) ≤ (1 / 2 : ℝ) ^ (m + 1) :=
          Nat.find_spec (exists_dyadic ht)
        have hstrict : (1 / 2 : ℝ) ^ (m + 1) < (1 / 2 : ℝ) ^ (Nat.find (exists_dyadic ht) + 1) :=
          pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (by omega)
        linarith
      unfold p
      rw [dif_pos ht, if_neg (not_le.mpr hlt1), hfind, seg_left m, seg_right (m + 1)]
  · have hpow_le : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hlt1 : t < 1 := hlt.trans_le hpow_le
    have hfind : Nat.find (exists_dyadic ht) = k := by
      refine le_antisymm (Nat.find_min' _ h1) ?_
      by_contra hltk
      push Not at hltk
      have hspec : (1 / 2 : ℝ) ^ (Nat.find (exists_dyadic ht) + 1) ≤ t :=
        Nat.find_spec (exists_dyadic ht)
      have hle : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ (Nat.find (exists_dyadic ht) + 1) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    unfold p
    rw [dif_pos ht, if_neg (not_le.mpr hlt1), hfind]

private lemma p_continuousAt {t₀ : ℝ} (ht₀ : 0 < t₀) : ContinuousAt p t₀ := by
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · by_cases h1 : 1 < t₀
    · refine (continuousWithinAt_const (b := (0 : X))).congr_of_eventuallyEq ?_ (p_eq_zero h1.le)
      filter_upwards [Ioc_mem_nhdsLE h1] with t ht
      exact p_eq_zero ht.1.le
    · push Not at h1
      set k := Nat.find (exists_dyadic_lt ht₀)
      have hk1 : (1 / 2 : ℝ) ^ (k + 1) < t₀ := Nat.find_spec (exists_dyadic_lt ht₀)
      have hk2 : t₀ ≤ (1 / 2 : ℝ) ^ k := by
        cases hk : k with
        | zero => simpa using h1
        | succ m =>
          have hmin := Nat.find_min (exists_dyadic_lt ht₀) (by omega : m < k)
          exact not_lt.mp hmin
      refine (seg_continuous k).continuousWithinAt.congr_of_eventuallyEq ?_
        (p_eq_seg k hk1.le hk2)
      filter_upwards [Ioc_mem_nhdsLE hk1] with t ht
      exact p_eq_seg k ht.1.le (ht.2.trans hk2)
  · by_cases h1 : 1 ≤ t₀
    · refine (continuousWithinAt_const (b := (0 : X))).congr_of_eventuallyEq ?_ (p_eq_zero h1)
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact p_eq_zero (h1.trans ht)
    · push Not at h1
      set k := Nat.find (exists_dyadic ht₀)
      have hk1 : (1 / 2 : ℝ) ^ (k + 1) ≤ t₀ := Nat.find_spec (exists_dyadic ht₀)
      have hk2 : t₀ < (1 / 2 : ℝ) ^ k := by
        cases hk : k with
        | zero => simpa using h1
        | succ m =>
          have hmin := Nat.find_min (exists_dyadic ht₀) (by omega : m < k)
          exact not_le.mp hmin
      refine (seg_continuous k).continuousWithinAt.congr_of_eventuallyEq ?_
        (p_eq_seg k hk1 hk2.le)
      filter_upwards [Ico_mem_nhdsGE hk2] with t ht
      exact p_eq_seg k (hk1.trans ht.1) ht.2.le

private noncomputable def q (t : ℝ) : ℕ → ℝ :=
  if t ≤ 0 then u else ev (p t)

private lemma bdd_q (t : ℝ) : Bdd (q t) := by
  unfold q; split_ifs
  · exact bdd_u
  · exact bdd_ev _

private lemma q_eq_ev_p {t : ℝ} (ht : 0 < t) : q t = ev (p t) := by
  unfold q; rw [if_neg (not_le.mpr ht)]

private lemma q_eq_zero {t : ℝ} (ht : 1 ≤ t) : q t = 0 := by
  rw [q_eq_ev_p (lt_of_lt_of_le zero_lt_one ht), p_eq_zero ht]
  rfl

private lemma N_q_sub_q_seg (k : ℕ) {s t : ℝ}
    (hs : (1 / 2 : ℝ) ^ (k + 1) ≤ s) (hst : s ≤ t) (ht : t ≤ (1 / 2 : ℝ) ^ k) :
    N (q t - q s) ≤ (1 / 2 : ℝ) * (t - s) := by
  have hs_pos : 0 < s := lt_of_lt_of_le (by positivity) hs
  have ht_pos : 0 < t := lt_of_lt_of_le hs_pos hst
  rw [q_eq_ev_p ht_pos, q_eq_ev_p hs_pos, p_eq_seg k (hs.trans hst) ht, p_eq_seg k hs (hst.trans ht)]
  have hdiff : ev (seg k t) - ev (seg k s) =
      fun n => ((2 : ℝ) ^ (k + 1) * (t - s)) * (ev (g k) - ev (g (k + 1))) n := by
    funext n
    change seg k t (r n) - seg k s (r n) = _
    simp only [seg, ev, ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.sub_apply,
      smul_eq_mul, Pi.sub_apply]
    ring
  rw [hdiff, N_smul, abs_of_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hst))]
  calc (2 : ℝ) ^ (k + 1) * (t - s) * N (ev (g k) - ev (g (k + 1)))
      ≤ (2 : ℝ) ^ (k + 1) * (t - s) * (1 / 2 : ℝ) ^ (k + 2) :=
        mul_le_mul_of_nonneg_left (N_g_sub_g_succ k)
          (mul_nonneg (by positivity) (sub_nonneg.mpr hst))
    _ = (1 / 2 : ℝ) * (t - s) := by
        rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]
        have h2 : (2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1) = 1 := by
          rw [← mul_pow]; norm_num
        calc (2 : ℝ) ^ (k + 1) * (t - s) * ((1 / 2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ))
            = ((2 : ℝ) ^ (k + 1) * (1 / 2 : ℝ) ^ (k + 1)) * ((1 / 2 : ℝ) * (t - s)) := by ring
          _ = (1 / 2 : ℝ) * (t - s) := by rw [h2, one_mul]

private lemma N_q_sub_q_dyadic (d : ℕ) :
    ∀ {s t : ℝ}, (1 / 2 : ℝ) ^ (d + 1) ≤ s → s ≤ t → t ≤ 1 →
      N (q t - q s) ≤ (1 / 2 : ℝ) * (t - s) := by
  induction d with
  | zero =>
    intro s t hs hst ht
    exact N_q_sub_q_seg 0 hs hst (by simpa using ht)
  | succ d ih =>
    intro s t hs hst ht
    set m : ℝ := (1 / 2 : ℝ) ^ (d + 1)
    by_cases hms : m ≤ s
    · exact ih hms hst ht
    · by_cases htm : t ≤ m
      · exact N_q_sub_q_seg (d + 1) hs hst htm
      · push Not at hms htm
        have htri := N_sub_le (a := q t) (b := q m) (c := q s)
          (bdd_sub (bdd_q _) (bdd_q _)) (bdd_sub (bdd_q _) (bdd_q _))
        have h1 := ih le_rfl htm.le ht
        have h2 := N_q_sub_q_seg (d + 1) hs hms.le le_rfl
        linarith

private lemma N_q_sub_q_pos {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    N (q t - q s) ≤ (1 / 2 : ℝ) * (t - s) := by
  by_cases hs1 : 1 ≤ s
  · rw [q_eq_zero (hs1.trans hst), q_eq_zero hs1, sub_self, N_zero]
    linarith
  · push Not at hs1
    rcases exists_dyadic hs with ⟨d, hd⟩
    by_cases ht1 : t ≤ 1
    · exact N_q_sub_q_dyadic d hd hst ht1
    · push Not at ht1
      have hqt : q t = q 1 := by rw [q_eq_zero ht1.le, q_eq_zero le_rfl]
      rw [hqt]
      have h1 := N_q_sub_q_dyadic d hd hs1.le le_rfl
      linarith

private lemma N_q_sub_q_nonneg {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) :
    N (q t - q s) ≤ (1 / 2 : ℝ) * (t - s) := by
  rcases eq_or_lt_of_le hs with rfl | hs_pos
  · rcases eq_or_lt_of_le hst with rfl | ht_pos
    · simp [N_zero]
    · rcases exists_dyadic ht_pos with ⟨m, hm⟩
      set k : ℕ := m + 1
      have hkp : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le m)
      have hpow_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ k := by positivity
      have htri := N_sub_le (a := q t) (b := q ((1 / 2 : ℝ) ^ k)) (c := q 0)
        (bdd_sub (bdd_q _) (bdd_q _)) (bdd_sub (bdd_q _) (bdd_q _))
      have h1 := N_q_sub_q_pos hpow_pos hm
      have hqk : q ((1 / 2 : ℝ) ^ k) = ev (g k) := by
        rw [q_eq_ev_p hpow_pos, p_eq_seg k (by rw [pow_succ]; linarith) le_rfl, seg_right k]
      have hq0 : q 0 = u := by unfold q; rw [if_pos le_rfl]
      have h2 : N (q ((1 / 2 : ℝ) ^ k) - q 0) ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by
        rw [hqk, hq0]
        calc N (ev (g k) - u) ≤ (1 / 5 : ℝ) * (1 / 2 : ℝ) ^ (k + 2) := N_g_sub_u hkp
          _ = (1 / 20 : ℝ) * (1 / 2 : ℝ) ^ k := by
            rw [show k + 2 = k + 1 + 1 by omega, pow_succ, pow_succ]; ring
          _ ≤ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k := by linarith
      linarith
  · exact N_q_sub_q_pos hs_pos hst

private lemma q_max_zero (t : ℝ) : q t = q (max 0 t) := by
  by_cases ht : t ≤ 0
  · rw [max_eq_left ht]; unfold q; rw [if_pos ht, if_pos le_rfl]
  · rw [max_eq_right (le_of_not_ge ht)]

private lemma N_q_sub_q (s t : ℝ) : N (q t - q s) ≤ (1 / 2 : ℝ) * |t - s| := by
  rw [q_max_zero t, q_max_zero s]
  set s' := max 0 s
  set t' := max 0 t
  have hs' : 0 ≤ s' := le_max_left _ _
  have ht' : 0 ≤ t' := le_max_left _ _
  have hlip : |t' - s'| ≤ |t - s| := by
    simp only [s', t']
    rw [max_comm 0 t, max_comm 0 s]
    exact abs_max_sub_max_le_abs t s 0
  have h1 : N (q t' - q s') ≤ (1 / 2 : ℝ) * |t' - s'| := by
    rcases le_total s' t' with hst | hts
    · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
      exact N_q_sub_q_nonneg hs' hst
    · rw [N_sub_comm, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact N_q_sub_q_nonneg ht' hts
  linarith

private noncomputable def F (z : X) (t : ℝ) : ℝ := N (ev z - q t)

private lemma F_contracting (z : X) : ContractingWith (1 / 2 : NNReal) (F z) := by
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul (fun s t => ?_)⟩
  change |N (ev z - q s) - N (ev z - q t)| ≤ (1 / 2 : ℝ) * |s - t|
  calc |N (ev z - q s) - N (ev z - q t)|
      ≤ N ((ev z - q s) - (ev z - q t)) :=
        abs_N_sub_N_le (bdd_sub (bdd_ev z) (bdd_q s)) (bdd_sub (bdd_ev z) (bdd_q t))
    _ = N (q t - q s) := by
        congr 1; funext n; simp [Pi.sub_apply]
    _ ≤ (1 / 2 : ℝ) * |t - s| := N_q_sub_q s t
    _ = (1 / 2 : ℝ) * |s - t| := by rw [abs_sub_comm]

private noncomputable def τ (z : X) : ℝ := (F_contracting z).fixedPoint (F z)

private lemma τ_eq (z : X) : N (ev z - q (τ z)) = τ z :=
  (F_contracting z).fixedPoint_isFixedPt

private lemma τ_unique {z : X} {t : ℝ} (ht : N (ev z - q t) = t) : t = τ z :=
  (F_contracting z).fixedPoint_unique ht

private lemma τ_pos (z : X) : 0 < τ z := by
  have hnn : 0 ≤ τ z := by rw [← τ_eq z]; exact N_nonneg _
  refine lt_of_le_of_ne hnn (fun h0 => ev_ne_u z ?_)
  have hN0 : N (ev z - u) = 0 := by
    have hq0 : q (τ z) = u := by unfold q; rw [if_pos (by linarith)]
    rw [← hq0, τ_eq z, ← h0]
  funext n
  have := eq_zero_of_N_eq_zero (bdd_sub (bdd_ev z) bdd_u) hN0 n
  exact sub_eq_zero.mp this

private lemma τ_continuous : Continuous τ := by
  have hlip : LipschitzWith (2 / 5 : NNReal) τ := by
    refine LipschitzWith.of_dist_le_mul (fun z z' => ?_)
    rw [Real.dist_eq, dist_eq_norm]
    have hcoe : ((2 / 5 : NNReal) : ℝ) = 2 / 5 := by norm_num
    rw [hcoe]
    have h1 : |N (ev z - q (τ z)) - N (ev z' - q (τ z))| ≤ (1 / 5 : ℝ) * ‖z - z'‖ := by
      calc |N (ev z - q (τ z)) - N (ev z' - q (τ z))|
          ≤ N ((ev z - q (τ z)) - (ev z' - q (τ z))) :=
            abs_N_sub_N_le (bdd_sub (bdd_ev z) (bdd_q _)) (bdd_sub (bdd_ev z') (bdd_q _))
        _ = N (ev (z - z')) := by
            congr 1; funext n; simp [ev, Pi.sub_apply]
        _ ≤ (1 / 5 : ℝ) * ‖z - z'‖ := N_ev_le (z - z')
    have h2 : |N (ev z' - q (τ z)) - N (ev z' - q (τ z'))| ≤ (1 / 2 : ℝ) * |τ z - τ z'| := by
      calc |N (ev z' - q (τ z)) - N (ev z' - q (τ z'))|
          ≤ N ((ev z' - q (τ z)) - (ev z' - q (τ z'))) :=
            abs_N_sub_N_le (bdd_sub (bdd_ev z') (bdd_q _)) (bdd_sub (bdd_ev z') (bdd_q _))
        _ = N (q (τ z') - q (τ z)) := by congr 1; funext n; simp [Pi.sub_apply]
        _ ≤ (1 / 2 : ℝ) * |τ z' - τ z| := N_q_sub_q (τ z) (τ z')
        _ = (1 / 2 : ℝ) * |τ z - τ z'| := by rw [abs_sub_comm]
    have htri : |τ z - τ z'| ≤ |N (ev z - q (τ z)) - N (ev z' - q (τ z))| +
        |N (ev z' - q (τ z)) - N (ev z' - q (τ z'))| := by
      calc |τ z - τ z'|
          = |N (ev z - q (τ z)) - N (ev z' - q (τ z'))| := by rw [τ_eq z, τ_eq z']
        _ ≤ _ := abs_sub_le _ _ _
    linarith
  exact hlip.continuous

private lemma N_ev_continuous : Continuous (fun f : X => N (ev f)) := by
  have hlip : LipschitzWith (1 / 5 : NNReal) (fun f : X => N (ev f)) := by
    refine LipschitzWith.of_dist_le_mul (fun f h => ?_)
    rw [Real.dist_eq, dist_eq_norm]
    have hcoe : ((1 / 5 : NNReal) : ℝ) = 1 / 5 := by norm_num
    rw [hcoe]
    calc |N (ev f) - N (ev h)| ≤ N (ev f - ev h) := abs_N_sub_N_le (bdd_ev f) (bdd_ev h)
      _ = N (ev (f - h)) := rfl
      _ ≤ (1 / 5 : ℝ) * ‖f - h‖ := N_ev_le (f - h)
  exact hlip.continuous

private lemma Ψ_ne_zero (z : X) : z - p (τ z) ≠ 0 := by
  intro h0
  have hN : N (ev (z - p (τ z))) = τ z := by
    have heq : ev (z - p (τ z)) = ev z - q (τ z) := by
      rw [q_eq_ev_p (τ_pos z)]; rfl
    rw [heq, τ_eq z]
  rw [h0] at hN
  have hzero : N (ev (0 : X)) = 0 := N_zero
  linarith [τ_pos z]

private noncomputable def Ψ (z : X) : {f : X // f ≠ 0} :=
  ⟨z - p (τ z), Ψ_ne_zero z⟩

private noncomputable def Φ (y : {f : X // f ≠ 0}) : X :=
  y.1 + p (N (ev y.1))

private lemma Φ_Ψ (z : X) : Φ (Ψ z) = z := by
  change (z - p (τ z)) + p (N (ev (z - p (τ z)))) = z
  have hN : N (ev (z - p (τ z))) = τ z := by
    have heq : ev (z - p (τ z)) = ev z - q (τ z) := by
      rw [q_eq_ev_p (τ_pos z)]; rfl
    rw [heq, τ_eq z]
  rw [hN, sub_add_cancel]

private lemma Ψ_Φ (y : {f : X // f ≠ 0}) : Ψ (Φ y) = y := by
  apply Subtype.ext
  change Φ y - p (τ (Φ y)) = y.1
  have ht0 : 0 < N (ev y.1) := N_ev_pos y.2
  have hfix : N (ev (Φ y) - q (N (ev y.1))) = N (ev y.1) := by
    have heq : ev (Φ y) - q (N (ev y.1)) = ev y.1 := by
      rw [q_eq_ev_p ht0]
      funext n
      change (y.1 (r n) + p (N (ev y.1)) (r n)) - p (N (ev y.1)) (r n) = y.1 (r n)
      ring
    rw [heq]
  rw [← τ_unique hfix]
  exact add_sub_cancel_right y.1 (p (N (ev y.1)))

private lemma Ψ_continuous : Continuous Ψ := by
  refine Continuous.subtype_mk (continuous_id.sub ?_) _
  rw [continuous_iff_continuousAt]
  intro z
  exact (p_continuousAt (τ_pos z)).comp τ_continuous.continuousAt

private lemma Φ_continuous : Continuous Φ := by
  refine continuous_subtype_val.add ?_
  rw [continuous_iff_continuousAt]
  intro y
  exact ContinuousAt.comp (g := p) (f := fun y : {f : X // f ≠ 0} => N (ev y.1))
    (p_continuousAt (N_ev_pos y.2))
    (N_ev_continuous.comp continuous_subtype_val).continuousAt

end OMA.Mo133837

theorem OMA.solution : type_of% @OMA.S_mo_133837.main :=
  ⟨{
    toFun := OMA.Mo133837.Ψ
    invFun := OMA.Mo133837.Φ
    left_inv := OMA.Mo133837.Φ_Ψ
    right_inv := OMA.Mo133837.Ψ_Φ
    continuous_toFun := OMA.Mo133837.Ψ_continuous
    continuous_invFun := OMA.Mo133837.Φ_continuous
  }⟩
