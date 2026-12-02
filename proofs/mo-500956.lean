import OMAStatements.S_mo_500956

/-!
# mo-500956: Snell rays on refined grids need not converge to rays (disproof)

Take the smooth bounded index `n(x) = 2 + sin(x₀ + x₁)/2` on `ℝ³` and, for each `k`, the partition
of space into the half-open dyadic cubes of side `2⁻ᵏ`, with the step index `N k` equal on each cube
to the value of `n` at its centre. These partitions refine each other, `N k → n` uniformly
(`|N k − n| ≤ 2 · 2⁻ᵏ`, since `n` is 1-Lipschitz), and every cube is a convex polyhedron.

The straight line `Γ(s) = (s, 1/3, 1/3)` is a Snell ray of every `N k` on `[0, 1]`: since `1/3` is
not a dyadic rational, it never meets a face parallel to it, and it meets the faces
`x₀ = j 2⁻ᵏ` at normal incidence, where Snell's law sends the ray straight on whatever the two
indices are (`n₂ e₀ − n₁ e₀` is a multiple of the normal `e₀`). So the constant sequence `Γ`
converges to `Γ`, a unit-speed straight line that crosses the level surfaces of `n` transversally
(`∂n/∂x₀ = cos(s + 1/3)/2 > 0` along it). But `Γ` does not solve the ray equation of `n`: along `Γ`
the left side `d/ds (n(Γ) e₀)` is a multiple of `e₀`, while `∇n` has the transverse component
`∂n/∂x₁ = cos(x₀ + x₁)/2 > 0` at `s = 1/2`.

`Γ` is also away from caustics: the aligned lines `s ↦ (s, 1/3 + u₀, 1/3 + u₁)` form a field around it
whose map `(s, u) ↦ (s, 1/3 + u₀, 1/3 + u₁)` is an affine bijection, and each of them is the uniform limit
of the lines through the centres of the rows of cubes of level `k` that contain it, which are Snell rays
(normal incidence) for the same reason as `Γ`.
-/

namespace Sol500956

open Set Filter Topology Metric OMA.S_mo_500956
open scoped RealInnerProductSpace ContDiff

noncomputable section

/-! ## Coordinates in `ℝ³` -/

/-- The point with coordinates `(a, b, c)`. -/
def pt (a b c : ℝ) : E3 := WithLp.toLp 2 ![a, b, c]

@[simp] lemma pt_zero (a b c : ℝ) : pt a b c 0 = a := rfl

@[simp] lemma pt_one (a b c : ℝ) : pt a b c 1 = b := rfl

@[simp] lemma pt_two (a b c : ℝ) : pt a b c 2 = c := rfl

/-- The unit coordinate vectors. -/
def e (i : Fin 3) : E3 := EuclideanSpace.single i 1

lemma e_apply (i j : Fin 3) : e i j = if j = i then 1 else 0 := by
  simp [e, PiLp.single_apply]

lemma norm_e (i : Fin 3) : ‖e i‖ = 1 := by
  simp [e]

lemma inner_e_left (i : Fin 3) (x : E3) : ⟪e i, x⟫ = x i := by
  simp [e, EuclideanSpace.inner_single_left]

lemma inner_e_right (i : Fin 3) (x : E3) : ⟪x, e i⟫ = x i := by
  rw [real_inner_comm, inner_e_left]

lemma abs_apply_le_norm (x : E3) (i : Fin 3) : |x i| ≤ ‖x‖ := by
  have h := abs_real_inner_le_norm (e i) x
  rwa [inner_e_left, norm_e, one_mul] at h

lemma norm_le_of_abs_apply_le (x : E3) (c : ℝ) (h : ∀ i, |x i| ≤ c) : ‖x‖ ≤ 2 * c := by
  have hc : 0 ≤ c := (abs_nonneg _).trans (h 0)
  have hsq : ∀ i, ‖x i‖ ^ 2 ≤ c ^ 2 := fun i =>
    pow_le_pow_left₀ (norm_nonneg _) (by rw [Real.norm_eq_abs]; exact h i) 2
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
  calc Real.sqrt (‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 + ‖x 2‖ ^ 2) ≤ Real.sqrt ((2 * c) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [hsq 0, hsq 1, hsq 2]
    _ = 2 * c := Real.sqrt_sq (by linarith)

/-! ## The smooth index `n(x) = 2 + sin(x₀ + x₁)/2` -/

/-- The smooth index. -/
def nIdx (x : E3) : ℝ := 2 + Real.sin (x 0 + x 1) / 2

lemma contDiff_nIdx : ContDiff ℝ ∞ nIdx := by
  unfold nIdx
  apply contDiff_const.add
  apply ContDiff.div_const
  apply Real.contDiff_sin.comp
  exact (EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3).contDiff.add
    (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3).contDiff

lemma nIdx_pos (x : E3) : 0 < nIdx x := by
  unfold nIdx
  linarith [Real.neg_one_le_sin (x 0 + x 1)]

lemma nIdx_le (x : E3) : nIdx x ≤ 3 := by
  unfold nIdx
  linarith [Real.sin_le_one (x 0 + x 1)]

lemma nIdx_lip (x y : E3) : |nIdx x - nIdx y| ≤ ‖x - y‖ := by
  have h0 := abs_apply_le_norm (x - y) 0
  have h1 := abs_apply_le_norm (x - y) 1
  simp only [PiLp.sub_apply] at h0 h1
  have hs := Real.abs_sin_sub_sin_le (x 0 + x 1) (y 0 + y 1)
  have ht : |x 0 + x 1 - (y 0 + y 1)| ≤ |x 0 - y 0| + |x 1 - y 1| := by
    rw [show x 0 + x 1 - (y 0 + y 1) = (x 0 - y 0) + (x 1 - y 1) by ring]
    exact abs_add_le _ _
  have hxy : nIdx x - nIdx y = (Real.sin (x 0 + x 1) - Real.sin (y 0 + y 1)) / 2 := by
    unfold nIdx; ring
  rw [hxy, abs_div, abs_two]
  linarith

/-- The derivative of the index. -/
def nDer (x : E3) : StrongDual ℝ E3 :=
  (Real.cos (x 0 + x 1) / 2) • ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
    (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3))

lemma hasFDerivAt_nIdx (x : E3) : HasFDerivAt nIdx (nDer x) x := by
  have h1 : HasFDerivAt (fun y : E3 => y 0 + y 1)
      ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
        (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3)) x :=
    (EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3).hasFDerivAt.add
      (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3).hasFDerivAt
  have h2 := (((Real.hasDerivAt_sin (x 0 + x 1)).comp_hasFDerivAt x h1).const_mul
    (1 / 2 : ℝ)).const_add 2
  have hf : nIdx = fun y => 2 + (1 / 2 : ℝ) * (Real.sin ∘ fun y : E3 => y 0 + y 1) y := by
    funext y
    simp only [nIdx, Function.comp]
    ring
  have hD : nDer x = (1 / 2 : ℝ) • (Real.cos (x 0 + x 1) •
      ((EuclideanSpace.proj (0 : Fin 3) : StrongDual ℝ E3) +
        (EuclideanSpace.proj (1 : Fin 3) : StrongDual ℝ E3))) := by
    unfold nDer
    rw [smul_smul]
    congr 1
    ring
  rw [hf, hD]
  exact h2

lemma inner_gradient_nIdx_e_one (x : E3) : ⟪gradient nIdx x, e 1⟫ = Real.cos (x 0 + x 1) / 2 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_nIdx x).fderiv]
  simp [nDer, e]

/-! ## Dyadic cubes and the step index -/

/-- The half-open dyadic cube of side `2⁻ᵏ` with integer corner `a`. -/
def cube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i < a i + 1}

/-- The corner of the dyadic cube containing `x`. -/
def idx (k : ℕ) (x : E3) : Fin 3 → ℤ := fun i => ⌊(2 : ℝ) ^ k * x i⌋

lemma mem_cube_iff (k : ℕ) (a : Fin 3 → ℤ) (x : E3) : x ∈ cube k a ↔ idx k x = a := by
  simp only [cube, idx, Set.mem_ofPred_eq, funext_iff, Int.floor_eq_iff]

lemma mem_cube_idx (k : ℕ) (x : E3) : x ∈ cube k (idx k x) := (mem_cube_iff k _ x).2 rfl

/-- The dyadic partition of level `k`. -/
def cells (k : ℕ) : Set (Set E3) := range (cube k)

/-- The centre of a dyadic cube. -/
def ctr (k : ℕ) (a : Fin 3 → ℤ) : E3 :=
  pt ((a 0 + 1 / 2) / 2 ^ k) ((a 1 + 1 / 2) / 2 ^ k) ((a 2 + 1 / 2) / 2 ^ k)

lemma ctr_apply (k : ℕ) (a : Fin 3 → ℤ) (i : Fin 3) : ctr k a i = (a i + 1 / 2) / 2 ^ k := by
  fin_cases i <;> rfl

/-- The step index of level `k`: the value of `n` at the centre of the cube. -/
def Nk (k : ℕ) (x : E3) : ℝ := nIdx (ctr k (idx k x))

lemma abs_ctr_sub_le (k : ℕ) (x : E3) (i : Fin 3) : |ctr k (idx k x) i - x i| ≤ 1 / 2 ^ k := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ k * x i)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
  have hx : x i = (2 ^ k * x i) / 2 ^ k := by field_simp
  rw [ctr_apply, hx, ← sub_div, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  simp only [idx]
  rw [abs_le]
  constructor <;> linarith

lemma abs_Nk_sub_le (k : ℕ) (x : E3) : |Nk k x - nIdx x| ≤ 2 / 2 ^ k := by
  have h := norm_le_of_abs_apply_le (ctr k (idx k x) - x) (1 / 2 ^ k) (fun i => by
    simpa only [PiLp.sub_apply] using abs_ctr_sub_le k x i)
  calc |Nk k x - nIdx x| ≤ ‖ctr k (idx k x) - x‖ := nIdx_lip _ _
    _ ≤ 2 * (1 / 2 ^ k) := h
    _ = 2 / 2 ^ k := by ring

lemma tendsto_mesh : Tendsto (fun k : ℕ => (2 : ℝ) / 2 ^ k) atTop (𝓝 0) := by
  have h : Tendsto (fun k : ℕ => (2 : ℝ) * (1 / 2) ^ k) atTop (𝓝 (2 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul 2
  rw [mul_zero] at h
  refine h.congr (fun k => ?_)
  rw [one_div, inv_pow, div_eq_mul_inv]

lemma tendstoUniformly_Nk : TendstoUniformly Nk nIdx atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  filter_upwards [(tendsto_order.1 tendsto_mesh).2 ε hε] with k hk x
  rw [dist_comm, Real.dist_eq]
  exact lt_of_le_of_lt (abs_Nk_sub_le k x) hk

/-! ## The dyadic partition is a polyhedral step medium -/

lemma cube_disjoint (k : ℕ) : (cells k).PairwiseDisjoint id := by
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne
  refine Set.disjoint_left.2 (fun x hxa hxb => hne ?_)
  rw [(mem_cube_iff k a x).1 hxa |>.symm.trans ((mem_cube_iff k b x).1 hxb)]

lemma cube_cover (k : ℕ) : ⋃₀ cells k = univ :=
  eq_univ_of_forall (fun x => ⟨cube k (idx k x), ⟨_, rfl⟩, mem_cube_idx k x⟩)

lemma cube_locFin (k : ℕ) (x : E3) : ∃ r > 0, {C ∈ cells k | (C ∩ ball x r).Nonempty}.Finite := by
  refine ⟨1, one_pos, ?_⟩
  have hBf : (Set.pi univ (fun i : Fin 3 =>
      Icc (idx k x i - 2 ^ k - 1) (idx k x i + 2 ^ k + 1))).Finite :=
    Set.Finite.pi (fun i => Set.finite_Icc _ _)
  refine (hBf.image (cube k)).subset ?_
  rintro C ⟨⟨a, rfl⟩, y, hya, hyx⟩
  refine ⟨a, fun i _ => ?_, rfl⟩
  have hy := (mem_cube_iff k a y).1 hya
  have hd : |y i - x i| < 1 := by
    have h := abs_apply_le_norm (y - x) i
    rw [PiLp.sub_apply] at h
    rw [mem_ball, dist_eq_norm] at hyx
    linarith
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ k * y i)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * y i)
  have h3 := Int.floor_le ((2 : ℝ) ^ k * x i)
  have h4 := Int.lt_floor_add_one ((2 : ℝ) ^ k * x i)
  rw [abs_lt] at hd
  have hlo : (2 : ℝ) ^ k * x i - 2 ^ k < 2 ^ k * y i := by nlinarith
  have hhi : (2 : ℝ) ^ k * y i < 2 ^ k * x i + 2 ^ k := by nlinarith
  rw [← hy]
  simp only [idx, mem_Icc]
  constructor
  · refine le_of_lt ((Int.cast_lt (R := ℝ)).1 ?_)
    push_cast
    linarith
  · refine le_of_lt ((Int.cast_lt (R := ℝ)).1 ?_)
    push_cast
    linarith

/-- The open dyadic cube. -/
def openCube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) < 2 ^ k * x i ∧ 2 ^ k * x i < a i + 1}

lemma continuous_coord (k : ℕ) (i : Fin 3) : Continuous (fun x : E3 => (2 : ℝ) ^ k * x i) :=
  continuous_const.mul (EuclideanSpace.proj i : StrongDual ℝ E3).continuous

lemma isOpen_openCube (k : ℕ) (a : Fin 3 → ℤ) : IsOpen (openCube k a) := by
  simp only [openCube, Set.ofPred_forall, Set.ofPred_and]
  exact isOpen_iInter_of_finite (fun i => (isOpen_lt continuous_const (continuous_coord k i)).inter
    (isOpen_lt (continuous_coord k i) continuous_const))

lemma ctr_mem_openCube (k : ℕ) (a : Fin 3 → ℤ) : ctr k a ∈ openCube k a := by
  intro i
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h : (2 : ℝ) ^ k * ctr k a i = a i + 1 / 2 := by
    rw [ctr_apply]
    field_simp
  rw [h]
  constructor <;> linarith

lemma cube_interior (k : ℕ) (a : Fin 3 → ℤ) : (interior (cube k a)).Nonempty := by
  have hsub : openCube k a ⊆ cube k a := fun x hx i => ⟨(hx i).1.le, (hx i).2⟩
  exact ⟨ctr k a, (isOpen_openCube k a).subset_interior_iff.2 hsub (ctr_mem_openCube k a)⟩

lemma cube_diam (k : ℕ) (a : Fin 3 → ℤ) : ∀ x ∈ cube k a, ∀ y ∈ cube k a, dist x y ≤ 2 / 2 ^ k := by
  intro x hx y hy
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  rw [dist_eq_norm]
  have h := norm_le_of_abs_apply_le (x - y) (1 / 2 ^ k) (fun i => by
    rw [PiLp.sub_apply]
    have h1 := hx i
    have h2 := hy i
    have hb : |2 ^ k * x i - 2 ^ k * y i| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
    have he : x i - y i = (2 ^ k * x i - 2 ^ k * y i) / 2 ^ k := by field_simp
    rw [he, abs_div, abs_of_pos hp]
    exact div_le_div_of_nonneg_right hb hp.le)
  calc ‖x - y‖ ≤ 2 * (1 / 2 ^ k) := h
    _ = 2 / 2 ^ k := by ring

/-- The closed dyadic cube. -/
def closedCube (k : ℕ) (a : Fin 3 → ℤ) : Set E3 :=
  {x | ∀ i, (a i : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i ≤ a i + 1}

lemma isClosed_closedCube (k : ℕ) (a : Fin 3 → ℤ) : IsClosed (closedCube k a) := by
  simp only [closedCube, Set.ofPred_forall, Set.ofPred_and]
  exact isClosed_iInter (fun i => (isClosed_le continuous_const (continuous_coord k i)).inter
    (isClosed_le (continuous_coord k i) continuous_const))

lemma closure_cube_eq (k : ℕ) (a : Fin 3 → ℤ) : closure (cube k a) = closedCube k a := by
  apply Subset.antisymm
  · exact closure_minimal (fun x hx i => ⟨(hx i).1, (hx i).2.le⟩) (isClosed_closedCube k a)
  · intro x hx
    have hp : (0 : ℝ) < 2 ^ k := by positivity
    have hcont : Continuous (fun t : ℝ => x + t • (ctr k a - x)) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have hlim : Tendsto (fun t : ℝ => x + t • (ctr k a - x)) (𝓝[>] 0) (𝓝 x) := by
      have h := hcont.tendsto 0
      simp only [zero_smul, add_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
    intro i
    have hc : (2 : ℝ) ^ k * ctr k a i = a i + 1 / 2 := by
      rw [ctr_apply]
      field_simp
    have h1 := (hx i).1
    have h2 := (hx i).2
    have hti : (2 : ℝ) ^ k * (x + t • (ctr k a - x)) i =
        (1 - t) * (2 ^ k * x i) + t * (2 ^ k * ctr k a i) := by
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      ring
    rw [hti, hc]
    obtain ⟨ht0, ht1⟩ := ht
    constructor <;> nlinarith

/-- The closed dyadic cube as an intersection of six closed half-spaces. -/
def boxNormal (k : ℕ) (j : Fin 6) : E3 :=
  ![(2 : ℝ) ^ k • e 0, (2 : ℝ) ^ k • e 1, (2 : ℝ) ^ k • e 2,
    -((2 : ℝ) ^ k • e 0), -((2 : ℝ) ^ k • e 1), -((2 : ℝ) ^ k • e 2)] j

/-- The bounds of the six half-spaces. -/
def boxBound (a : Fin 3 → ℤ) (j : Fin 6) : ℝ :=
  ![(a 0 : ℝ) + 1, (a 1 : ℝ) + 1, (a 2 : ℝ) + 1, -(a 0 : ℝ), -(a 1 : ℝ), -(a 2 : ℝ)] j

lemma inner_boxNormal (k : ℕ) (j : Fin 6) (x : E3) :
    ⟪boxNormal k j, x⟫ = ![(2 : ℝ) ^ k * x 0, (2 : ℝ) ^ k * x 1, (2 : ℝ) ^ k * x 2,
      -((2 : ℝ) ^ k * x 0), -((2 : ℝ) ^ k * x 1), -((2 : ℝ) ^ k * x 2)] j := by
  fin_cases j <;> simp [boxNormal, inner_e_left, real_inner_smul_left, inner_neg_left]

lemma closedCube_eq_box (k : ℕ) (a : Fin 3 → ℤ) :
    closedCube k a = {x | ∀ j, ⟪boxNormal k j, x⟫ ≤ boxBound a j} := by
  ext x
  simp only [closedCube, Set.mem_ofPred_eq]
  constructor
  · intro h j
    rw [inner_boxNormal]
    fin_cases j <;> simp [boxBound] <;> linarith [(h 0).1, (h 0).2, (h 1).1, (h 1).2, (h 2).1, (h 2).2]
  · intro h i
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    have h4 := h 4
    have h5 := h 5
    simp only [inner_boxNormal, boxBound] at h0 h1 h2 h3 h4 h5
    simp at h0 h1 h2 h3 h4 h5
    fin_cases i <;> simp <;> constructor <;> linarith

lemma closure_cube (k : ℕ) (a : Fin 3 → ℤ) :
    closure (cube k a) = {x | ∀ j, ⟪boxNormal k j, x⟫ ≤ boxBound a j} := by
  rw [closure_cube_eq, closedCube_eq_box]

/-- The interior of the closed cube lies in the half-open cube: a point of the interior can be
pushed a little along `e i`, so its `i`-th coordinate is strictly below the upper face. -/
lemma interior_closure_cube_subset (k : ℕ) (a : Fin 3 → ℤ) :
    interior (closure (cube k a)) ⊆ cube k a := by
  rw [closure_cube_eq]
  intro x hx i
  have hx0 : x ∈ closedCube k a := interior_subset hx
  have hmem : closedCube k a ∈ 𝓝 x := mem_interior_iff_mem_nhds.1 hx
  have hcont : Continuous (fun t : ℝ => x + t • e i) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hlim : Tendsto (fun t : ℝ => x + t • e i) (𝓝 0) (𝓝 x) := by
    have h := hcont.tendsto 0
    simp only [zero_smul, add_zero] at h
    exact h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 (hlim hmem)
  have hy : dist (ε / 2) (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
    linarith
  have h2 := ((hball hy : x + (ε / 2) • e i ∈ closedCube k a) i).2
  have hcoord : (x + (ε / 2) • e i) i = x i + ε / 2 := by
    simp [PiLp.add_apply, PiLp.smul_apply, e_apply]
  rw [hcoord] at h2
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨(hx0 i).1, ?_⟩
  nlinarith

lemma isStepMedium (k : ℕ) : IsStepMedium (cells k) (Nk k) (2 / 2 ^ k) := by
  refine ⟨cube_disjoint k, cube_cover k, cube_locFin k, ?_⟩
  rintro _ ⟨a, rfl⟩
  refine ⟨cube_interior k a, cube_diam k a, ⟨6, boxNormal k, boxBound a, closure_cube k a⟩,
    interior_closure_cube_subset k a, nIdx (ctr k a), fun x hx => ?_⟩
  rw [Nk, (mem_cube_iff k a x).1 hx]

lemma refines (k : ℕ) : ∀ C ∈ cells (k + 1), ∃ D ∈ cells k, C ⊆ D := by
  rintro _ ⟨a, rfl⟩
  refine ⟨cube k (fun i => a i / 2), ⟨_, rfl⟩, fun x hx i => ?_⟩
  have h1 := hx i
  have hq1 : 2 * (a i / 2) ≤ a i := by omega
  have hq2 : a i + 1 ≤ 2 * (a i / 2) + 2 := by omega
  have hq1' : (2 : ℝ) * ((a i / 2 : ℤ) : ℝ) ≤ a i := by exact_mod_cast hq1
  have hq2' : (a i : ℝ) + 1 ≤ 2 * ((a i / 2 : ℤ) : ℝ) + 2 := by exact_mod_cast hq2
  rw [pow_succ] at h1
  show ((a i / 2 : ℤ) : ℝ) ≤ 2 ^ k * x i ∧ 2 ^ k * x i < ((a i / 2 : ℤ) : ℝ) + 1
  obtain ⟨h1a, h1b⟩ := h1
  constructor <;> nlinarith

/-! ## The straight ray along `x₀` -/

/-- The ray `s ↦ (s, 1/3, 1/3)`. -/
def ray (s : ℝ) : E3 := pt s (1 / 3) (1 / 3)

@[simp] lemma ray_zero (s : ℝ) : ray s 0 = s := rfl

@[simp] lemma ray_one (s : ℝ) : ray s 1 = 1 / 3 := rfl

@[simp] lemma ray_two (s : ℝ) : ray s 2 = 1 / 3 := rfl

lemma ray_eq (s σ : ℝ) : ray σ = ray s + (σ - s) • e 0 := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i <;> simp [e_apply]

lemma hasDerivAt_ray (s : ℝ) : HasDerivAt ray (e 0) s := by
  have h := ((hasDerivAt_id s).smul_const (e 0)).const_add (ray 0)
  rw [one_smul] at h
  have hfun : ray = fun σ => ray 0 + id σ • e 0 :=
    funext fun σ => by rw [ray_eq 0 σ, sub_zero]; rfl
  rw [hfun]
  exact h

lemma continuous_ray : Continuous ray :=
  continuous_iff_continuousAt.2 (fun s => (hasDerivAt_ray s).continuousAt)

lemma tendstoUniformlyOn_ray : TendstoUniformlyOn (fun _ : ℕ => ray) ray atTop (Icc 0 1) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  exact Eventually.of_forall (fun _ x _ => by simpa using hε)

/-- `2ᵏ/3` stays at distance at least `1/3` from the integers. -/
lemma third_floor (k : ℕ) :
    (⌊(2 : ℝ) ^ k * (1 / 3)⌋ : ℝ) + 1 / 3 ≤ (2 : ℝ) ^ k * (1 / 3) ∧
      (2 : ℝ) ^ k * (1 / 3) + 1 / 3 ≤ ⌊(2 : ℝ) ^ k * (1 / 3)⌋ + 1 := by
  have hnd : ¬ ((3 : ℤ) ∣ 2 ^ k) := fun h => by
    have := Prime.dvd_of_dvd_pow Int.prime_three h
    omega
  have h1 := Int.floor_le ((2 : ℝ) ^ k * (1 / 3))
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * (1 / 3))
  set m := ⌊(2 : ℝ) ^ k * (1 / 3)⌋ with hm
  have hA : 3 * m ≤ 2 ^ k := by
    have : ((3 * m : ℤ) : ℝ) ≤ ((2 ^ k : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hB : 2 ^ k < 3 * m + 3 := by
    have : ((2 ^ k : ℤ) : ℝ) < ((3 * m + 3 : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hC : (2 : ℤ) ^ k ≠ 3 * m := fun h => hnd ⟨m, h⟩
  have hD : 3 * m + 1 ≤ 2 ^ k := by
    generalize (2 : ℤ) ^ k = N at hA hB hC ⊢
    omega
  have hE : 2 ^ k ≤ 3 * m + 2 := by
    generalize (2 : ℤ) ^ k = N at hA hB hC ⊢
    omega
  have hD' : ((3 * m + 1 : ℤ) : ℝ) ≤ ((2 ^ k : ℤ) : ℝ) := by exact_mod_cast hD
  have hE' : ((2 ^ k : ℤ) : ℝ) ≤ ((3 * m + 2 : ℤ) : ℝ) := by exact_mod_cast hE
  push_cast at hD' hE'
  constructor <;> linarith

lemma floor_eq_of_near (u v δ : ℝ) (hlo : (⌊v⌋ : ℝ) + δ ≤ v) (hhi : v + δ ≤ ⌊v⌋ + 1)
    (h : |u - v| < δ) : ⌊u⌋ = ⌊v⌋ := by
  rw [Int.floor_eq_iff]
  rw [abs_lt] at h
  constructor <;> linarith

/-- `v` stays at distance at least `1/3` from the integers. -/
def Margin (v : ℝ) : Prop := (⌊v⌋ : ℝ) + 1 / 3 ≤ v ∧ v + 1 / 3 ≤ ⌊v⌋ + 1

/-- The straight line `s ↦ (s, y, z)` along `x₀`. -/
def lineR (y z : ℝ) (s : ℝ) : E3 := pt s y z

@[simp] lemma lineR_zero (y z s : ℝ) : lineR y z s 0 = s := rfl

@[simp] lemma lineR_one (y z s : ℝ) : lineR y z s 1 = y := rfl

@[simp] lemma lineR_two (y z s : ℝ) : lineR y z s 2 = z := rfl

lemma lineR_eq (y z s σ : ℝ) : lineR y z σ = lineR y z s + (σ - s) • e 0 := by
  refine PiLp.ext (fun i => ?_)
  fin_cases i <;> simp [e_apply]

lemma hasDerivAt_lineR (y z s : ℝ) : HasDerivAt (lineR y z) (e 0) s := by
  have h := ((hasDerivAt_id s).smul_const (e 0)).const_add (lineR y z 0)
  rw [one_smul] at h
  have hfun : lineR y z = fun σ => lineR y z 0 + id σ • e 0 :=
    funext fun σ => by rw [lineR_eq y z 0 σ, sub_zero]; rfl
  rw [hfun]
  exact h

lemma continuous_lineR (y z : ℝ) : Continuous (lineR y z) :=
  continuous_iff_continuousAt.2 (fun s => (hasDerivAt_lineR y z s).continuousAt)

/-- The cube index of the row of cubes along the line, with first coordinate `j`. -/
def rowIdx (k : ℕ) (y z : ℝ) (j : ℤ) : Fin 3 → ℤ :=
  fun i => if i = 0 then j else ⌊(2 : ℝ) ^ k * lineR y z 0 i⌋

lemma lineR_apply_ne_zero (y z s σ : ℝ) (i : Fin 3) (hi : i ≠ 0) : lineR y z s i = lineR y z σ i := by
  fin_cases i
  · exact absurd rfl hi
  · rfl
  · rfl

/-- Near the line, the second and third cube coordinates are those of the line. -/
lemma floor_near_lineR (k : ℕ) (y z : ℝ) (hy : Margin ((2 : ℝ) ^ k * y))
    (hz : Margin ((2 : ℝ) ^ k * z)) (x : E3) (s : ℝ) (hx : ‖x - lineR y z s‖ < 1 / (3 * 2 ^ k))
    (i : Fin 3) (hi : i ≠ 0) : ⌊(2 : ℝ) ^ k * x i⌋ = ⌊(2 : ℝ) ^ k * lineR y z s i⌋ := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have hm : Margin ((2 : ℝ) ^ k * lineR y z s i) := by
    fin_cases i
    · exact absurd rfl hi
    · exact hy
    · exact hz
  apply floor_eq_of_near _ _ (1 / 3) hm.1 hm.2
  have h := abs_apply_le_norm (x - lineR y z s) i
  rw [PiLp.sub_apply] at h
  rw [← mul_sub, abs_mul, abs_of_pos hp]
  calc (2 : ℝ) ^ k * |x i - lineR y z s i| < 2 ^ k * (1 / (3 * 2 ^ k)) := by
        apply mul_lt_mul_of_pos_left _ hp
        linarith
    _ = 1 / 3 := by field_simp

/-- The cube of a point near the line, from its first coordinate. -/
lemma idx_near_lineR (k : ℕ) (y z : ℝ) (hy : Margin ((2 : ℝ) ^ k * y))
    (hz : Margin ((2 : ℝ) ^ k * z)) (x : E3) (s : ℝ) (hx : ‖x - lineR y z s‖ < 1 / (3 * 2 ^ k))
    (j : ℤ) (h0 : ⌊(2 : ℝ) ^ k * x 0⌋ = j) : idx k x = rowIdx k y z j := by
  funext i
  simp only [idx, rowIdx]
  by_cases hi : i = 0
  · subst hi
    simpa using h0
  · rw [if_neg hi, floor_near_lineR k y z hy hz x s hx i hi, lineR_apply_ne_zero y z s 0 i hi]

lemma isSnellRay_lineR (k : ℕ) (y z : ℝ) (hy : Margin ((2 : ℝ) ^ k * y))
    (hz : Margin ((2 : ℝ) ^ k * z)) : IsSnellRay (Nk k) 1 1 (lineR y z) := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  refine ⟨(continuous_lineR y z).continuousOn,
    (Finset.Ioo 0 (2 ^ k)).image (fun j : ℕ => (j : ℝ) / 2 ^ k), ?_, ?_, ?_⟩
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_image] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    rw [Finset.mem_Ioo] at hj
    constructor
    · exact div_pos (by exact_mod_cast hj.1) hp
    · rw [div_lt_one hp]
      exact_mod_cast hj.2
  · intro s hs hsS
    have hnz : (2 : ℝ) ^ k * s ≠ ⌊(2 : ℝ) ^ k * s⌋ := by
      intro heq
      apply hsS
      rw [Finset.mem_image]
      have hpos : 0 < ⌊(2 : ℝ) ^ k * s⌋ := by
        have : (0 : ℝ) < ⌊(2 : ℝ) ^ k * s⌋ := by rw [← heq]; exact mul_pos hp hs.1
        exact_mod_cast this
      have hlt : ⌊(2 : ℝ) ^ k * s⌋ < 2 ^ k := by
        have : (⌊(2 : ℝ) ^ k * s⌋ : ℝ) < 2 ^ k := by
          rw [← heq]
          nlinarith [hs.2]
        exact_mod_cast this
      refine ⟨⌊(2 : ℝ) ^ k * s⌋.toNat, ?_, ?_⟩
      · rw [Finset.mem_Ioo]
        constructor
        · omega
        · have : (⌊(2 : ℝ) ^ k * s⌋.toNat : ℤ) < 2 ^ k := by
            rw [Int.toNat_of_nonneg hpos.le]
            exact hlt
          exact_mod_cast this
      · have hc : ((⌊(2 : ℝ) ^ k * s⌋.toNat : ℕ) : ℝ) = (⌊(2 : ℝ) ^ k * s⌋ : ℝ) := by
          have : ((⌊(2 : ℝ) ^ k * s⌋.toNat : ℕ) : ℤ) = ⌊(2 : ℝ) ^ k * s⌋ :=
            Int.toNat_of_nonneg hpos.le
          exact_mod_cast this
        rw [hc, ← heq]
        field_simp
    have hf0 : 0 < Int.fract ((2 : ℝ) ^ k * s) := Int.fract_pos.2 hnz
    have hf1 : Int.fract ((2 : ℝ) ^ k * s) < 1 := Int.fract_lt_one _
    set f := Int.fract ((2 : ℝ) ^ k * s) with hfdef
    set δ := min (min f (1 - f)) (1 / 3) with hδ
    have hδpos : 0 < δ := lt_min (lt_min hf0 (by linarith)) (by norm_num)
    have hδf : δ ≤ f := (min_le_left _ _).trans (min_le_left _ _)
    have hδf' : δ ≤ 1 - f := (min_le_left _ _).trans (min_le_right _ _)
    have hδ3 : δ ≤ 1 / 3 := min_le_right _ _
    refine ⟨e 0, norm_e 0, δ / 2 ^ k, div_pos hδpos hp, fun σ _ => lineR_eq y z s σ, fun x hx => ?_⟩
    rw [mem_ball, dist_eq_norm] at hx
    have hx3 : ‖x - lineR y z s‖ < 1 / (3 * 2 ^ k) := by
      calc ‖x - lineR y z s‖ < δ / 2 ^ k := hx
        _ ≤ (1 / 3) / 2 ^ k := div_le_div_of_nonneg_right hδ3 hp.le
        _ = 1 / (3 * 2 ^ k) := by field_simp
    have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = ⌊(2 : ℝ) ^ k * s⌋ := by
      apply floor_eq_of_near _ _ δ
      · have := Int.floor_add_fract ((2 : ℝ) ^ k * s)
        linarith
      · have := Int.floor_add_fract ((2 : ℝ) ^ k * s)
        linarith
      · have h := abs_apply_le_norm (x - lineR y z s) 0
        rw [PiLp.sub_apply, lineR_zero] at h
        rw [← mul_sub, abs_mul, abs_of_pos hp]
        calc (2 : ℝ) ^ k * |x 0 - s| < 2 ^ k * (δ / 2 ^ k) := by
              apply mul_lt_mul_of_pos_left _ hp
              linarith
          _ = δ := by field_simp
    have hs0 : ‖lineR y z s - lineR y z s‖ < 1 / (3 * 2 ^ k) := by
      rw [sub_self, norm_zero]
      positivity
    unfold Nk
    rw [idx_near_lineR k y z hy hz x s hx3 _ hx0, idx_near_lineR k y z hy hz (lineR y z s) s hs0 _ (by rw [lineR_zero])]
  · intro s hs
    rw [Finset.mem_image] at hs
    obtain ⟨j, hj, rfl⟩ := hs
    set r : ℝ := 1 / (3 * 2 ^ k) with hr
    have hr0 : 0 < r := by positivity
    have hjs : (2 : ℝ) ^ k * ((j : ℝ) / 2 ^ k) = j := by field_simp
    refine ⟨e 0, e 0, e 0,
      nIdx (ctr k (rowIdx k y z ((j : ℤ) - 1))),
      nIdx (ctr k (rowIdx k y z (j : ℤ))), r,
      norm_e 0, norm_e 0, norm_e 0, hr0, fun σ _ => lineR_eq y z _ σ, fun σ _ => lineR_eq y z _ σ,
      ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx hneg
      rw [mem_ball, dist_eq_norm] at hx
      rw [inner_e_right, PiLp.sub_apply, lineR_zero] at hneg
      have h := abs_apply_le_norm (x - lineR y z ((j : ℝ) / 2 ^ k)) 0
      rw [PiLp.sub_apply, lineR_zero] at h
      have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = (j : ℤ) - 1 := by
        rw [Int.floor_eq_iff]
        have h1 : (2 : ℝ) ^ k * x 0 < j := by
          rw [← hjs]
          exact mul_lt_mul_of_pos_left (by linarith) hp
        have h2 : (j : ℝ) - 1 / 3 < 2 ^ k * x 0 := by
          have h3 : |x 0 - (j : ℝ) / 2 ^ k| < r := lt_of_le_of_lt h hx
          rw [abs_lt] at h3
          have h4 : (2 : ℝ) ^ k * r = 1 / 3 := by rw [hr]; field_simp
          nlinarith [h3.1]
        push_cast
        constructor <;> linarith
      unfold Nk
      rw [idx_near_lineR k y z hy hz x _ hx _ hx0]
    · intro x hx hpos
      rw [mem_ball, dist_eq_norm] at hx
      rw [inner_e_right, PiLp.sub_apply, lineR_zero] at hpos
      have h := abs_apply_le_norm (x - lineR y z ((j : ℝ) / 2 ^ k)) 0
      rw [PiLp.sub_apply, lineR_zero] at h
      have hx0 : ⌊(2 : ℝ) ^ k * x 0⌋ = (j : ℤ) := by
        rw [Int.floor_eq_iff]
        have h1 : (j : ℝ) < 2 ^ k * x 0 := by
          rw [← hjs]
          exact mul_lt_mul_of_pos_left (by linarith) hp
        have h2 : (2 : ℝ) ^ k * x 0 < j + 1 / 3 := by
          have h3 : |x 0 - (j : ℝ) / 2 ^ k| < r := lt_of_le_of_lt h hx
          rw [abs_lt] at h3
          have h4 : (2 : ℝ) ^ k * r = 1 / 3 := by rw [hr]; field_simp
          nlinarith [h3.2]
        push_cast
        constructor <;> linarith
      unfold Nk
      rw [idx_near_lineR k y z hy hz x _ hx _ hx0]
    · rw [real_inner_self_eq_norm_sq, norm_e]
      norm_num
    · rw [real_inner_self_eq_norm_sq, norm_e]
      norm_num
    · exact ⟨_, (sub_smul _ _ _).symm⟩

lemma isSnellRay (k : ℕ) : IsSnellRay (Nk k) 1 1 ray :=
  isSnellRay_lineR k (1 / 3) (1 / 3) (third_floor k) (third_floor k)

/-! ## Away from caustics: the field of aligned lines around `ray` -/

/-- The centre of the dyadic interval of length `2⁻ᵏ` that contains `y`. -/
def rowC (k : ℕ) (y : ℝ) : ℝ := (⌊(2 : ℝ) ^ k * y⌋ + 1 / 2) / 2 ^ k

lemma margin_rowC (k : ℕ) (y : ℝ) : Margin ((2 : ℝ) ^ k * rowC k y) := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h : (2 : ℝ) ^ k * rowC k y = ⌊(2 : ℝ) ^ k * y⌋ + 1 / 2 := by
    unfold rowC
    field_simp
  have hf : ⌊(2 : ℝ) ^ k * rowC k y⌋ = ⌊(2 : ℝ) ^ k * y⌋ := by
    rw [h, Int.floor_eq_iff]
    constructor <;> linarith
  unfold Margin
  rw [hf, h]
  constructor <;> linarith

lemma abs_rowC_sub (k : ℕ) (y : ℝ) : |rowC k y - y| ≤ 1 / 2 ^ k := by
  have hp : (0 : ℝ) < 2 ^ k := by positivity
  have h1 := Int.floor_le ((2 : ℝ) ^ k * y)
  have h2 := Int.lt_floor_add_one ((2 : ℝ) ^ k * y)
  have h : rowC k y - y = ((⌊(2 : ℝ) ^ k * y⌋ + 1 / 2) - 2 ^ k * y) / 2 ^ k := by
    unfold rowC
    field_simp
  rw [h, abs_div, abs_of_pos hp]
  apply div_le_div_of_nonneg_right _ hp.le
  rw [abs_le]
  constructor <;> linarith

/-- The aligned lines `s ↦ (s, 1/3 + u₀, 1/3 + u₁)`. -/
def fam (s : ℝ) (u : Fin 2 → ℝ) : E3 := lineR (1 / 3 + u 0) (1 / 3 + u 1) s

/-- `(s, u) ↦ (s, u₀, u₁)` as a linear equivalence. -/
def famLE : (ℝ × (Fin 2 → ℝ)) ≃ₗ[ℝ] E3 where
  toFun p := pt p.1 (p.2 0) (p.2 1)
  invFun x := (x 0, ![x 1, x 2])
  map_add' p q := by
    refine PiLp.ext (fun i => ?_)
    fin_cases i <;> simp
  map_smul' c p := by
    refine PiLp.ext (fun i => ?_)
    fin_cases i <;> simp
  left_inv p := by
    refine Prod.ext rfl ?_
    funext j
    fin_cases j <;> simp
  right_inv x := by
    refine PiLp.ext (fun i => ?_)
    fin_cases i <;> simp

/-- The same map as a continuous linear equivalence. -/
noncomputable def famE : (ℝ × (Fin 2 → ℝ)) ≃L[ℝ] E3 := famLE.toContinuousLinearEquiv

lemma famE_apply (p : ℝ × (Fin 2 → ℝ)) : famE p = pt p.1 (p.2 0) (p.2 1) := rfl

lemma fam_eq : (fun p : ℝ × (Fin 2 → ℝ) => fam p.1 p.2) = fun p => famE p + pt 0 (1 / 3) (1 / 3) := by
  funext p
  refine PiLp.ext (fun i => ?_)
  rw [famE_apply]
  fin_cases i <;> simp [fam] <;> ring

lemma norm_lineR_sub_le (y z y' z' s : ℝ) (c : ℝ) (hy : |y' - y| ≤ c) (hz : |z' - z| ≤ c)
    (hc : 0 ≤ c) : ‖lineR y' z' s - lineR y z s‖ ≤ 2 * c := by
  apply norm_le_of_abs_apply_le
  intro i
  fin_cases i
  · simpa using hc
  · simpa using hy
  · simpa using hz

lemma causticFree : IsCausticFree Nk 1 1 ray := by
  refine ⟨1, fam, one_pos, fun s _ => ?_, ?_, fun s _ => ⟨famE, ?_⟩, fun u _ => ?_⟩
  · refine PiLp.ext (fun i => ?_)
    fin_cases i <;> simp [fam]
  · rw [fam_eq]
    exact (famE.contDiff.add contDiff_const).contDiffOn
  · rw [fam_eq]
    exact famE.hasFDerivAt.add_const _
  · refine ⟨fun k => lineR (rowC k (1 / 3 + u 0)) (rowC k (1 / 3 + u 1)),
      fun k => isSnellRay_lineR k _ _ (margin_rowC k _) (margin_rowC k _), ?_⟩
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 tendsto_mesh).2 ε hε] with k hk s _
    rw [dist_comm, dist_eq_norm]
    have hc : (0 : ℝ) ≤ 1 / 2 ^ k := by positivity
    calc ‖lineR (rowC k (1 / 3 + u 0)) (rowC k (1 / 3 + u 1)) s - fam s u‖
        ≤ 2 * (1 / 2 ^ k) := norm_lineR_sub_le _ _ _ _ s _ (abs_rowC_sub k _) (abs_rowC_sub k _) hc
      _ = 2 / 2 ^ k := by ring
      _ < ε := hk

lemma deriv_ray : deriv ray = fun _ => e 0 := funext fun σ => (hasDerivAt_ray σ).deriv

lemma contDiffOn_ray : ContDiffOn ℝ 2 ray (Ioo 0 1) := by
  have hfun : ray = fun σ => ray 0 + σ • e 0 :=
    funext fun σ => by rw [ray_eq 0 σ, sub_zero]
  rw [hfun]
  exact (contDiff_const.add (contDiff_id.smul contDiff_const)).contDiffOn

lemma norm_deriv_ray (s : ℝ) : ‖deriv ray s‖ = 1 := by
  rw [deriv_ray, norm_e]

lemma inner_gradient_nIdx_e_zero (x : E3) :
    ⟪gradient nIdx x, e 0⟫ = Real.cos (x 0 + x 1) / 2 := by
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hasFDerivAt_nIdx x).fderiv]
  simp [nDer, e]

lemma cos_ray_pos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < Real.cos (s + 1 / 3) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_gt_three, hs.1], by linarith [Real.pi_gt_three, hs.2]⟩

/-- The ray crosses the level surfaces of `n` transversally. -/
lemma transversal (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : ⟪gradient nIdx (ray s), deriv ray s⟫ ≠ 0 := by
  rw [deriv_ray, inner_gradient_nIdx_e_zero, ray_zero, ray_one]
  exact (div_pos (cos_ray_pos s hs) two_pos).ne'

/-- The ray equation fails at `s = 1/2`: its transverse component is missing. -/
lemma not_rayEq :
    ¬ HasDerivAt (fun σ => nIdx (ray σ) • deriv ray σ) (gradient nIdx (ray (1 / 2))) (1 / 2) := by
  intro hd
  simp only [deriv_ray] at hd
  have hc : HasDerivAt (fun σ => nIdx (ray σ)) (nDer (ray (1 / 2)) (e 0)) (1 / 2) :=
    (hasFDerivAt_nIdx (ray (1 / 2))).comp_hasDerivAt (1 / 2) (hasDerivAt_ray (1 / 2))
  have heq := hd.unique (hc.smul_const (e 0))
  have h1 := congrArg (fun v => ⟪v, e 1⟫) heq
  rw [inner_gradient_nIdx_e_one, real_inner_smul_left, inner_e_right, e_apply] at h1
  simp only [ray_zero, ray_one] at h1
  have hcos := cos_ray_pos (1 / 2) ⟨by norm_num, by norm_num⟩
  norm_num at h1
  linarith

end

end Sol500956

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500956.main) := by
  intro hmain
  exact Sol500956.not_rayEq
    (hmain Sol500956.nIdx Sol500956.contDiff_nIdx Sol500956.nIdx_pos ⟨3, Sol500956.nIdx_le⟩
      Sol500956.cells Sol500956.Nk (fun k => 2 / 2 ^ k) Sol500956.isStepMedium
      (fun k x => Sol500956.nIdx_pos _) Sol500956.refines
      Sol500956.tendsto_mesh Sol500956.tendstoUniformly_Nk 1 1 (fun _ => Sol500956.ray)
      Sol500956.ray one_pos one_pos Sol500956.isSnellRay Sol500956.tendstoUniformlyOn_ray
      Sol500956.causticFree Sol500956.contDiffOn_ray (fun s _ => Sol500956.norm_deriv_ray s) Sol500956.transversal
      (1 / 2) ⟨by norm_num, by norm_num⟩)
