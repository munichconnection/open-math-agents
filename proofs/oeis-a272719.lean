import OMAStatements.S_oeis_a272719

/-!
OEIS A272719, refuted by a path in the 8 by 8 grid.
Source: https://oeis.org/A272719
Related increasing-path problem: https://oeis.org/A226595
Credit: @munichconnection

The explicit path has 28 distinct step lengths. The upper-bound search reverses
any increasing path of at least 19 edges after taking its first 19 edges.
Squared distances take 34 ordered values on the grid, including zero, so a
decreasing sequence of a given remaining length needs at least that many smaller
distance ranks. Reflections and the coordinate swap reduce the initial point to
ten positions. A single ordinary segment intersection between nonadjacent edges
invalidates a branch. The kernel checks the complete child list at each split
of the search and evaluates the remaining subtrees in bounded groups.
-/

namespace A272719Geometry

abbrev Point := ℝ × ℝ

def pointAt (a b : Point) (t : ℝ) : Point :=
  (a.1 + t * (b.1 - a.1), a.2 + t * (b.2 - a.2))

def det (x y : Point) : ℝ := x.1 * y.2 - x.2 * y.1

def cross (a b c : Point) : ℝ := det (b - a) (c - a)

def dot (a b c : Point) : ℝ :=
  (b.1 - a.1) * (c.1 - a.1) + (b.2 - a.2) * (c.2 - a.2)

private theorem pointAt_eq (a b : Point) (t : ℝ) :
    pointAt a b t = (1 - t) • a + t • b := by
  apply Prod.ext <;> simp [pointAt, smul_eq_mul] <;> ring

theorem mem_segment_iff_pointAt {a b x : Point} :
    x ∈ segment ℝ a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ pointAt a b t = x := by
  rw [segment_eq_image ℝ]
  constructor
  · rintro ⟨t, ⟨h0, h1⟩, hx⟩
    exact ⟨t, h0, h1, (pointAt_eq a b t).trans hx⟩
  · rintro ⟨t, h0, h1, hx⟩
    exact ⟨t, ⟨h0, h1⟩, (pointAt_eq a b t).symm.trans hx⟩

private theorem ratio_unit {q u : ℝ} (hq : q ≠ 0) (h : u * (u - q) ≤ 0) :
    0 ≤ u / q ∧ u / q ≤ 1 := by
  rcases mul_nonpos_iff.mp h with h | h <;> rcases lt_or_gt_of_ne hq with hneg | hpos
  · have := h.1
    have := h.2
    exfalso
    linarith
  · constructor
    · exact div_nonneg h.1 hpos.le
    · apply (div_le_iff₀ hpos).2
      linarith [h.2]
  · constructor
    · have h' := div_nonneg (neg_nonneg.mpr h.1) (neg_nonneg.mpr hneg.le)
      simpa using h'
    · apply (div_le_iff_of_neg hneg).2
      linarith [h.2]
  · have := h.1
    have := h.2
    exfalso
    linarith

/-- For nonparallel segments, the two closed orientation tests certify a shared point. -/
theorem inter_of_cross (a b c d : Point) (hdet : det (b - a) (d - c) ≠ 0)
    (h₁ : cross a b c * cross a b d ≤ 0)
    (h₂ : cross c d a * cross c d b ≤ 0) :
    ¬ Disjoint (segment ℝ a b) (segment ℝ c d) := by
  let q := det (b - a) (d - c)
  let u := det (c - a) (d - c)
  let v := det (c - a) (b - a)
  have hq : q ≠ 0 := hdet
  have hc : cross a b c = -v := by simp [cross, v, det]; ring
  have hd : cross a b d = q - v := by simp [cross, q, v, det]; ring
  have ha : cross c d a = u := by simp [cross, u, det]; ring
  have hb : cross c d b = u - q := by simp [cross, u, q, det]; ring
  have hu : 0 ≤ u / q ∧ u / q ≤ 1 := ratio_unit hq (by simpa only [ha, hb] using h₂)
  have hv : 0 ≤ v / q ∧ v / q ≤ 1 := ratio_unit hq (by
    rw [hc, hd] at h₁
    convert h₁ using 1
    ring)
  have heq : pointAt a b (u / q) = pointAt c d (v / q) := by
    apply Prod.ext
    all_goals
      simp only [pointAt]
      field_simp [hq]
      simp only [q, u, v, det, Prod.fst_sub, Prod.snd_sub]
      ring
  intro h
  exact Set.disjoint_left.mp h
    (mem_segment_iff_pointAt.mpr ⟨u / q, hu.1, hu.2, rfl⟩)
    (mem_segment_iff_pointAt.mpr ⟨v / q, hv.1, hv.2, heq.symm⟩)

private theorem mix_bounds (a b t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min a b ≤ a + t * (b - a) ∧ a + t * (b - a) ≤ max a b := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, max_eq_right h]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]
  · rw [min_eq_right h, max_eq_left h]
    constructor <;> nlinarith [mul_nonneg h0 (sub_nonneg.mpr h),
      mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h)]

private theorem cross_pointAt (a b c d : Point) (t : ℝ) :
    cross a b (pointAt c d t) = (1 - t) * cross a b c + t * cross a b d := by
  simp [cross, det, pointAt]
  ring

private theorem cross_self (a b : Point) (t : ℝ) :
    cross a b (pointAt a b t) = 0 := by
  simp [cross, det, pointAt]
  ring

private theorem mix_ne_zero {u v t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (h : 0 < u * v) :
    (1 - t) * u + t * v ≠ 0 := by
  rcases eq_or_lt_of_le h0 with rfl | ht
  · simp only [sub_zero, one_mul, zero_mul, add_zero]
    intro hu
    simp [hu] at h
  · rcases mul_pos_iff.mp h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ne_of_gt (add_pos_of_nonneg_of_pos
        (mul_nonneg (sub_nonneg.mpr h1) hu.le) (mul_pos ht hv))
    · exact ne_of_lt (add_neg_of_nonpos_of_neg
        (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr h1) hu.le)
        (mul_neg_of_pos_of_neg ht hv))

/-- A strict coordinate or orientation separation certifies disjoint segments. -/
theorem disjoint_of_separate (a b c d : Point)
    (h : max a.1 b.1 < min c.1 d.1 ∨ max c.1 d.1 < min a.1 b.1 ∨
      max a.2 b.2 < min c.2 d.2 ∨ max c.2 d.2 < min a.2 b.2 ∨
      0 < cross a b c * cross a b d ∨ 0 < cross c d a * cross c d b) :
    Disjoint (segment ℝ a b) (segment ℝ c d) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  rcases mem_segment_iff_pointAt.mp hx₁ with ⟨t, ht0, ht1, htx⟩
  rcases mem_segment_iff_pointAt.mp hx₂ with ⟨s, hs0, hs1, hsx⟩
  have eq := htx.trans hsx.symm
  rcases h with h | h | h | h | h | h
  · have hi := (mix_bounds a.1 b.1 t ht0 ht1).2
    have hj := (mix_bounds c.1 d.1 s hs0 hs1).1
    have he := congrArg Prod.fst eq
    dsimp [pointAt] at he
    linarith
  · have hi := (mix_bounds a.1 b.1 t ht0 ht1).1
    have hj := (mix_bounds c.1 d.1 s hs0 hs1).2
    have he := congrArg Prod.fst eq
    dsimp [pointAt] at he
    linarith
  · have hi := (mix_bounds a.2 b.2 t ht0 ht1).2
    have hj := (mix_bounds c.2 d.2 s hs0 hs1).1
    have he := congrArg Prod.snd eq
    dsimp [pointAt] at he
    linarith
  · have hi := (mix_bounds a.2 b.2 t ht0 ht1).1
    have hj := (mix_bounds c.2 d.2 s hs0 hs1).2
    have he := congrArg Prod.snd eq
    dsimp [pointAt] at he
    linarith
  · have he := congrArg (cross a b) eq
    rw [cross_self, cross_pointAt] at he
    exact mix_ne_zero hs0 hs1 h he.symm
  · have he := congrArg (cross c d) eq.symm
    rw [cross_self, cross_pointAt] at he
    exact mix_ne_zero ht0 ht1 h he.symm

private theorem pointAt_reverse (a b : Point) (t : ℝ) :
    pointAt a b t = pointAt b a (1 - t) := by
  apply Prod.ext <;> dsimp [pointAt] <;> ring

/-- Two incident segments with distinct outgoing rays meet only at their vertex. -/
theorem inter_eq_endpoint (a b c : Point) (h : cross b a c ≠ 0 ∨ dot b a c < 0) :
    segment ℝ a b ∩ segment ℝ b c = {b} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro x hx
    rcases mem_segment_iff_pointAt.mp hx.1 with ⟨t, ht0, ht1, ht⟩
    rcases mem_segment_iff_pointAt.mp hx.2 with ⟨s, hs0, hs1, hs⟩
    rw [pointAt_reverse] at ht
    have eq := ht.trans hs.symm
    rw [Set.mem_singleton_iff]
    rcases eq_or_lt_of_le hs0 with rfl | hspos
    · simpa [pointAt] using hs.symm
    · rcases h with hcross | hdot
      · have he := congrArg (cross b a) eq
        rw [cross_self, cross_pointAt] at he
        have hzero : cross b a b = 0 := by simp [cross, det]
        exact False.elim ((mul_ne_zero hspos.ne' hcross) (by simpa [hzero] using he.symm))
      · have he := congrArg (dot b a) eq
        have hl : dot b a (pointAt b a (1 - t)) =
            (1 - t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) := by
          simp [dot, pointAt]
          ring
        have hr : dot b a (pointAt b c s) = s * dot b a c := by
          simp [dot, pointAt]
          ring
        rw [hl, hr] at he
        have hnonneg : 0 ≤ (1 - t) * ((a.1 - b.1) ^ 2 + (a.2 - b.2) ^ 2) :=
          mul_nonneg (sub_nonneg.mpr ht1) (add_nonneg (sq_nonneg _) (sq_nonneg _))
        rw [he] at hnonneg
        exact False.elim (not_lt_of_ge hnonneg (mul_neg_of_pos_of_neg hspos hdot))
  · intro x hx
    simp only [Set.mem_singleton_iff] at hx
    subst x
    exact ⟨right_mem_segment ℝ a b, left_mem_segment ℝ b c⟩

end A272719Geometry



namespace A272719Search

open OMA.S_oeis_a272719

abbrev Point := GridPoint 8

def classes : Array ℤ := #[0, 1, 2, 4, 5, 8, 9, 10, 13, 16, 17, 18, 20, 25, 26, 29, 32, 34, 36, 37, 40, 41, 45, 49, 50, 52, 53, 58, 61, 65, 72, 74, 85, 98]

def rankTable : Array (Array (Fin 34)) := #[
  #[0, 1, 3, 6, 9, 13, 18, 23],
  #[1, 2, 4, 7, 10, 14, 19, 24],
  #[3, 4, 5, 8, 12, 15, 20, 26],
  #[6, 7, 8, 11, 13, 17, 22, 27],
  #[9, 10, 12, 13, 16, 21, 25, 29],
  #[13, 14, 15, 17, 21, 24, 28, 31],
  #[18, 19, 20, 22, 25, 28, 30, 32],
  #[23, 24, 26, 27, 29, 31, 32, 33]
]

def classValue (r : Fin 34) : ℤ := classes[r.val]!

def tableRank (x y : Fin 8) : Fin 34 := (rankTable[x.val]!)[y.val]!

def gap (x y : Fin 8) : Fin 8 :=
  ⟨if x ≤ y then y.val - x.val else x.val - y.val, by
    have hx := x.isLt
    have hy := y.isLt
    split <;> omega⟩

def rank (a b : Point) : Fin 34 := tableRank (gap a.1 b.1) (gap a.2 b.2)

private theorem table_correct :
    ∀ x y : Fin 8, classValue (tableRank x y) = (x.val : ℤ) ^ 2 + (y.val : ℤ) ^ 2 := by
  decide +kernel

theorem classes_increasing :
    ∀ x y : Fin 34, x < y → classValue x < classValue y := by
  decide +kernel

private theorem gap_squared (x y : Fin 8) :
    ((gap x y).val : ℤ) ^ 2 = ((x.val : ℤ) - y.val) ^ 2 := by
  change ((if x ≤ y then y.val - x.val else x.val - y.val : ℕ) : ℤ) ^ 2 = _
  by_cases h : x ≤ y
  · have hy : x.val ≤ y.val := h
    rw [if_pos h, Int.ofNat_sub hy]
    ring
  · have hy : y.val ≤ x.val := by
      exact (le_of_not_ge h : y ≤ x)
    rw [if_neg h, Int.ofNat_sub hy]

theorem classValue_rank (a b : Point) :
    classValue (rank a b) = lengthSq a b := by
  simp only [rank, table_correct, gap_squared, lengthSq]

theorem rank_lt_of_lengthSq_lt {a b c d : Point} (h : lengthSq a b < lengthSq c d) :
    rank a b < rank c d := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have heq' := congrArg classValue heq
    rw [classValue_rank, classValue_rank] at heq'
    exact h.ne heq'.symm
  · have hlt' := classes_increasing _ _ hlt
    rw [classValue_rank, classValue_rank] at hlt'
    exact (not_lt_of_ge hlt'.le) h

theorem rank_positive_of_lengthSq_pos {a b : Point} (h : 0 < lengthSq a b) :
    0 < (rank a b).val := by
  by_contra! hzero
  have heq : rank a b = 0 := Fin.ext (by omega)
  rw [← classValue_rank, heq] at h
  norm_num [classValue, classes] at h

def det (x y : ℤ × ℤ) : ℤ := x.1 * y.2 - x.2 * y.1

def vector (a b : Point) : ℤ × ℤ :=
  ((b.1.val : ℤ) - a.1.val, (b.2.val : ℤ) - a.2.val)

def cross (a b c : Point) : ℤ := det (vector a b) (vector a c)

/-- A positive answer certifies a nonparallel intersection, possibly at an endpoint. -/
def obstructs (a b c d : Point) : Bool :=
  decide (cross a b c * cross a b d ≤ 0 ∧
    cross c d a * cross c d b ≤ 0 ∧ det (vector a b) (vector c d) ≠ 0)

private def offsets : Array (List (Fin 8 × Fin 8)) :=
  #[
    [(0, 0)],
    [(0, 1), (1, 0)],
    [(1, 1)],
    [(0, 2), (2, 0)],
    [(1, 2), (2, 1)],
    [(2, 2)],
    [(0, 3), (3, 0)],
    [(1, 3), (3, 1)],
    [(2, 3), (3, 2)],
    [(0, 4), (4, 0)],
    [(1, 4), (4, 1)],
    [(3, 3)],
    [(2, 4), (4, 2)],
    [(0, 5), (3, 4), (4, 3), (5, 0)],
    [(1, 5), (5, 1)],
    [(2, 5), (5, 2)],
    [(4, 4)],
    [(3, 5), (5, 3)],
    [(0, 6), (6, 0)],
    [(1, 6), (6, 1)],
    [(2, 6), (6, 2)],
    [(4, 5), (5, 4)],
    [(3, 6), (6, 3)],
    [(0, 7), (7, 0)],
    [(1, 7), (5, 5), (7, 1)],
    [(4, 6), (6, 4)],
    [(2, 7), (7, 2)],
    [(3, 7), (7, 3)],
    [(5, 6), (6, 5)],
    [(4, 7), (7, 4)],
    [(6, 6)],
    [(5, 7), (7, 5)],
    [(6, 7), (7, 6)],
    [(7, 7)]
  ]

private def moves (x d : Fin 8) : List (Fin 8) :=
  if d.val = 0 then [x] else
    (if h : x.val + d.val < 8 then [⟨x.val + d.val, h⟩] else []) ++
    (if h : d.val ≤ x.val then [⟨x.val - d.val, by have := x.isLt; omega⟩] else [])

def partners (a : Point) (r : ℕ) : List Point :=
  offsets[r]!.flatMap fun (dx, dy) =>
    (moves a.1 dx).flatMap fun x =>
      (moves a.2 dy).map fun y => (x, y)

private theorem offsets_contain :
    ∀ dx dy : Fin 8, (dx, dy) ∈ offsets[(tableRank dx dy).val]! := by
  decide +kernel

private theorem moves_contain :
    ∀ a b : Fin 8, b ∈ moves a (gap a b) := by
  decide +kernel

theorem mem_partners (a b : Point) : b ∈ partners a (rank a b).val := by
  rw [partners]
  apply List.mem_flatMap.mpr
  refine ⟨(gap a.1 b.1, gap a.2 b.2), offsets_contain _ _, ?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨b.1, moves_contain _ _, List.mem_map.mpr ⟨b.2, moves_contain _ _, ?_⟩⟩
  exact Prod.eta _

def steps : List Point → List (Point × Point)
  | a :: b :: rest => (a, b) :: steps (b :: rest)
  | _ => []

private def separateBoxes (a b c d : Point) : Bool :=
  decide (max a.1.val b.1.val < min c.1.val d.1.val ∨
    max c.1.val d.1.val < min a.1.val b.1.val ∨
    max a.2.val b.2.val < min c.2.val d.2.val ∨
    max c.2.val d.2.val < min a.2.val b.2.val)

/-- The immediate preceding edge ends at the current vertex and is omitted from the test. -/
def clear (old : List Point) (a b : Point) : Bool :=
  (steps old).all fun (c, d) => separateBoxes c d a b || !obstructs c d a b

def canExtend (fuel : ℕ) (upper : ℕ) (current : Point) (old : List Point) : Bool :=
  match fuel with
  | 0 => true
  | left + 1 => (List.range (upper - (left + 1))).any fun shift =>
      let r := left + 1 + shift
      (partners current r).any fun next =>
        clear old current next && canExtend left r next (current :: old)

/-- At a diagonal starting point, transposition lets us keep the first move on one side. -/
def startAllowed (current next : Point) : Bool :=
  decide (current.1 ≠ current.2 ∨ next.1 ≤ next.2)

def canStart (fuel upper : ℕ) (current : Point) : Bool :=
  match fuel with
  | 0 => true
  | left + 1 => (List.range (upper - (left + 1))).any fun shift =>
      let r := left + 1 + shift
      (partners current r).any fun next =>
        startAllowed current next && canExtend left r next [current]

end A272719Search



namespace A272719Search

open OMA.S_oeis_a272719

private def history (p : ℕ → Point) : ℕ → List Point
  | 0 => []
  | i + 1 => p i :: history p i

private theorem step_in_history (p : ℕ → Point) (i : ℕ) {c d : Point}
    (h : (c, d) ∈ steps (history p i)) :
    ∃ j, j + 1 < i ∧ c = p (j + 1) ∧ d = p j := by
  induction i with
  | zero => simp [history, steps] at h
  | succ i ih =>
    cases i with
    | zero => simp [history, steps] at h
    | succ i =>
      change (c, d) ∈ (p (i + 1), p i) :: steps (history p (i + 1)) at h
      rcases List.mem_cons.mp h with h | h
      · rcases Prod.mk.inj h with ⟨hc, hd⟩
        exact ⟨i, by omega, hc, hd⟩
      · obtain ⟨j, hj, hc, hd⟩ := ih h
        exact ⟨j, by omega, hc, hd⟩

private def pathRank (p : ℕ → Point) (i : ℕ) : ℕ := (rank (p i) (p (i + 1))).val

private theorem rank_ge_remaining (p : ℕ → Point) (n : ℕ)
    (positive : ∀ i < n, 0 < pathRank p i)
    (drop : ∀ i, i + 1 < n → pathRank p (i + 1) < pathRank p i) :
    ∀ remaining i, remaining + i ≤ n → remaining ≤ pathRank p i := by
  intro remaining
  induction remaining with
  | zero => simp
  | succ remaining ih =>
    intro i hi
    cases remaining with
    | zero => exact positive i (by omega)
    | succ k =>
      have hnext := ih (i + 1) (by omega)
      have hd := drop i (by omega)
      omega

/-- Every length-decreasing sequence satisfying the nonadjacent obstruction test is searched. -/
theorem canStart_of_path (p : ℕ → Point) (n : ℕ)
    (positive : ∀ i < n, 0 < pathRank p i)
    (drop : ∀ i, i + 1 < n → pathRank p (i + 1) < pathRank p i)
    (avoid : ∀ i j, j + 1 < i → i < n →
      obstructs (p (j + 1)) (p j) (p i) (p (i + 1)) = false)
    (allowed : startAllowed (p 0) (p 1) = true) :
    canStart n 34 (p 0) = true := by
  have lower := rank_ge_remaining p n positive drop
  have aux : ∀ remaining i upper, remaining + i ≤ n →
      (remaining = 0 ∨ pathRank p i < upper) →
      canExtend remaining upper (p i) (history p i) = true := by
    intro remaining
    induction remaining with
    | zero => simp [canExtend]
    | succ remaining ih =>
      intro i upper hi hupper
      have hlt : pathRank p i < upper := hupper.resolve_left (by omega)
      have hge := lower (remaining + 1) i hi
      have hclear : clear (history p i) (p i) (p (i + 1)) = true := by
        rw [clear, List.all_eq_true]
        rintro ⟨c, d⟩ hstep
        obtain ⟨j, hj, rfl, rfl⟩ := step_in_history p i hstep
        simp [avoid i j hj (by omega)]
      have hrec : canExtend remaining (pathRank p i) (p (i + 1))
          (history p (i + 1)) = true := by
        refine ih (i + 1) (pathRank p i) (by omega) ?_
        by_cases h : remaining = 0
        · exact Or.inl h
        · exact Or.inr (drop i (by omega))
      let shift := pathRank p i - (remaining + 1)
      have hshift : remaining + 1 + shift = pathRank p i := by
        dsimp [shift]
        omega
      have hshift_lt : shift < upper - (remaining + 1) := by
        dsimp [shift]
        omega
      change (List.range (upper - (remaining + 1))).any _ = true
      apply List.any_eq_true.mpr
      refine ⟨shift, List.mem_range.mpr hshift_lt, ?_⟩
      dsimp only
      rw [hshift]
      apply List.any_eq_true.mpr
      refine ⟨p (i + 1), mem_partners _ _, ?_⟩
      change (clear (history p i) (p i) (p (i + 1)) &&
        canExtend remaining (pathRank p i) (p (i + 1)) (history p (i + 1))) = true
      simp [hclear, hrec]
  cases n with
  | zero => rfl
  | succ n =>
    have hge := lower (n + 1) 0 (by omega)
    have hlt : pathRank p 0 < 34 := (rank (p 0) (p 1)).isLt
    have hrec : canExtend n (pathRank p 0) (p 1) (history p 1) = true := by
      refine aux n 1 (pathRank p 0) (by omega) ?_
      by_cases h : n = 0
      · exact Or.inl h
      · exact Or.inr (drop 0 (by omega))
    let shift := pathRank p 0 - (n + 1)
    have hshift : n + 1 + shift = pathRank p 0 := by
      dsimp [shift]
      omega
    have hshift_lt : shift < 34 - (n + 1) := by
      dsimp [shift]
      omega
    change (List.range (34 - (n + 1))).any _ = true
    apply List.any_eq_true.mpr
    refine ⟨shift, List.mem_range.mpr hshift_lt, ?_⟩
    dsimp only
    rw [hshift]
    apply List.any_eq_true.mpr
    exact ⟨p 1, mem_partners _ _, by
      change (startAllowed (p 0) (p 1) &&
        canExtend n (pathRank p 0) (p 1) (history p 1)) = true
      simp [allowed, hrec]⟩

private theorem det_cast (a b c d : Point) :
    (det (vector a b) (vector c d) : ℝ) =
      A272719Geometry.det (coordinates b - coordinates a) (coordinates d - coordinates c) := by
  simp [det, vector, A272719Geometry.det, coordinates]

private theorem cross_cast (a b c : Point) :
    (cross a b c : ℝ) = A272719Geometry.cross (coordinates a) (coordinates b) (coordinates c) := by
  exact det_cast a b a c

theorem obstructs_not_disjoint (a b c d : Point) (h : obstructs a b c d = true) :
    ¬ Disjoint (segment ℝ (coordinates a) (coordinates b))
      (segment ℝ (coordinates c) (coordinates d)) := by
  have h' := of_decide_eq_true h
  apply A272719Geometry.inter_of_cross
  · rw [← det_cast]
    exact_mod_cast h'.2.2
  · rw [← cross_cast, ← cross_cast]
    exact_mod_cast h'.1
  · rw [← cross_cast, ← cross_cast]
    exact_mod_cast h'.2.1

private theorem lengthSq_symm (a b : Point) : lengthSq a b = lengthSq b a := by
  simp only [lengthSq]
  ring

private theorem lengthSq_pos_of_ne {a b : Point} (h : a ≠ b) : 0 < lengthSq a b := by
  have hne : (a.1.val : ℤ) - b.1.val ≠ 0 ∨ (a.2.val : ℤ) - b.2.val ≠ 0 := by
    by_contra! hzero
    apply h
    apply Prod.ext <;> apply Fin.ext
    · exact_mod_cast (sub_eq_zero.mp hzero.1)
    · exact_mod_cast (sub_eq_zero.mp hzero.2)
  change 0 < ((a.1.val : ℤ) - b.1.val) ^ 2 + ((a.2.val : ℤ) - b.2.val) ^ 2
  rcases hne with hx | hy
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hx) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hy)

private def revAt (p : Fin 20 → Point) (j : ℕ) : Point := p ⟨19 - j, by omega⟩

private def revStep (j : ℕ) : Fin 19 := ⟨18 - j, by omega⟩

private theorem revAt_first (p : Fin 20 → Point) (j : ℕ) (hj : j < 19) :
    revAt p (j + 1) = p (revStep j).castSucc := by
  unfold revAt revStep
  congr 1
  apply Fin.ext
  change 19 - (j + 1) = 18 - j
  omega

private theorem revAt_second (p : Fin 20 → Point) (j : ℕ) (hj : j < 19) :
    revAt p j = p (revStep j).succ := by
  unfold revAt revStep
  congr 1
  apply Fin.ext
  change 19 - j = 18 - j + 1
  omega

private theorem revAt_length (p : Fin 20 → Point) (j : ℕ) (hj : j < 19) :
    lengthSq (revAt p j) (revAt p (j + 1)) =
      lengthSq (p (revStep j).castSucc) (p (revStep j).succ) := by
  rw [revAt_second p j hj, revAt_first p j hj, lengthSq_symm]

theorem canStart_of_mapped_increasing (p : Fin 20 → Point) (hnt : Nontouching p)
    (hmono : StrictMono (fun i : Fin 19 => lengthSq (p i.castSucc) (p i.succ)))
    (f : Point → Point) (presRank : ∀ a b, rank (f a) (f b) = rank a b)
    (presObstructs : ∀ a b c d,
      obstructs (f a) (f b) (f c) (f d) = obstructs a b c d)
    (allowed : startAllowed (f (p 19)) (f (p 18)) = true) :
    canStart 19 34 (f (p 19)) = true := by
  change canStart 19 34 ((fun j => f (revAt p j)) 0) = true
  apply canStart_of_path (fun j => f (revAt p j))
  · intro j hj
    change 0 < (rank (f (revAt p j)) (f (revAt p (j + 1)))).val
    rw [presRank]
    apply rank_positive_of_lengthSq_pos
    rw [revAt_length p j hj]
    apply lengthSq_pos_of_ne
    intro hsame
    have := hnt.1 hsame
    have hv := congrArg Fin.val this
    simp at hv
  · intro j hj
    change rank (f (revAt p (j + 1))) (f (revAt p (j + 1 + 1))) <
      rank (f (revAt p j)) (f (revAt p (j + 1)))
    simp only [presRank]
    apply rank_lt_of_lengthSq_lt
    rw [revAt_length p (j + 1) hj, revAt_length p j (by omega)]
    apply hmono
    change 18 - (j + 1) < 18 - j
    omega
  · intro i j hji hi
    simp only [presObstructs]
    by_cases h : obstructs (revAt p (j + 1)) (revAt p j) (revAt p i) (revAt p (i + 1)) = true
    · exfalso
      apply obstructs_not_disjoint _ _ _ _ h
      rw [revAt_first p j (by omega), revAt_second p j (by omega),
        revAt_second p i hi, revAt_first p i hi, segment_symm ℝ
          (coordinates (p (revStep i).succ))]
      have hlt : revStep i < revStep j := by
        change 18 - i < 18 - j
        omega
      have hnotAdj : (revStep i).val + 1 ≠ (revStep j).val := by
        change 18 - i + 1 ≠ 18 - j
        omega
      have hsep : Disjoint (edge p (revStep i)) (edge p (revStep j)) := by
        simpa only [if_neg hnotAdj] using hnt.2 _ _ hlt
      simpa only [edge] using hsep.symm
    · exact Bool.eq_false_of_not_eq_true h
  · exact allowed

end A272719Search



namespace A272719Search

open OMA.S_oeis_a272719

def witnessPath (i : Fin 29) : Point := (#[
  (7, 0), (4, 0), (3, 0), (7, 1), (7, 3), (6, 1), (7, 4), (4, 1), (7, 5), (2, 0), (7, 6), (3, 2), (7, 7), (1, 0), (6, 7), (4, 5), (2, 2), (5, 7), (1, 1), (4, 7), (3, 6), (1, 2), (3, 7), (0, 0), (2, 7), (0, 1), (1, 7), (0, 2), (0, 6)] : Array Point)[i.val]!

def separates (a b c d : Point) : Bool :=
  decide (max a.1.val b.1.val < min c.1.val d.1.val ∨
    max c.1.val d.1.val < min a.1.val b.1.val ∨
    max a.2.val b.2.val < min c.2.val d.2.val ∨
    max c.2.val d.2.val < min a.2.val b.2.val ∨
    0 < cross a b c * cross a b d ∨ 0 < cross c d a * cross c d b)

def dotInt (a b c : Point) : ℤ :=
  (vector a b).1 * (vector a c).1 + (vector a b).2 * (vector a c).2

def incidentGood (a b c : Point) : Bool :=
  decide (cross b a c ≠ 0 ∨ dotInt b a c < 0)

private theorem witnessPath_inj :
    ∀ i j : Fin 29, witnessPath i = witnessPath j → i = j := by
  decide +kernel

theorem witness_lengths_inj :
    ∀ i j : Fin 28, lengthSq (witnessPath i.castSucc) (witnessPath i.succ) =
      lengthSq (witnessPath j.castSucc) (witnessPath j.succ) → i = j := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem witness_segments_good :
    ∀ i j : Fin 28, i < j →
      (if i.val + 1 = j.val then
        incidentGood (witnessPath i.castSucc) (witnessPath j.castSucc) (witnessPath j.succ)
      else
        separates (witnessPath i.castSucc) (witnessPath i.succ)
          (witnessPath j.castSucc) (witnessPath j.succ)) = true := by
  decide +kernel

private theorem cast_cross (a b c : Point) :
    (cross a b c : ℝ) = A272719Geometry.cross (coordinates a) (coordinates b) (coordinates c) := by
  simp [cross, det, vector, A272719Geometry.cross, A272719Geometry.det, coordinates]

private theorem cast_dot (a b c : Point) :
    (dotInt a b c : ℝ) = A272719Geometry.dot (coordinates a) (coordinates b) (coordinates c) := by
  simp [dotInt, vector, A272719Geometry.dot, coordinates]

private theorem disjoint_of_separates (a b c d : Point) (h : separates a b c d = true) :
    Disjoint (segment ℝ (coordinates a) (coordinates b)) (segment ℝ (coordinates c) (coordinates d)) := by
  change decide (_ ∨ _ ∨ _ ∨ _ ∨ _ ∨ _) = true at h
  have hc := of_decide_eq_true h
  apply A272719Geometry.disjoint_of_separate
  rw [← cast_cross, ← cast_cross, ← cast_cross, ← cast_cross]
  rcases hc with h0 | h1 | h2 | h3 | h4 | h5
  · have hh : ((max a.1.val b.1.val : ℕ) : ℝ) < ((min c.1.val d.1.val : ℕ) : ℝ) := by
      exact_mod_cast h0
    exact Or.inl (by simpa [coordinates, Nat.cast_max, Nat.cast_min] using hh)
  · have hh : ((max c.1.val d.1.val : ℕ) : ℝ) < ((min a.1.val b.1.val : ℕ) : ℝ) := by
      exact_mod_cast h1
    exact Or.inr (Or.inl (by simpa [coordinates, Nat.cast_max, Nat.cast_min] using hh))
  · have hh : ((max a.2.val b.2.val : ℕ) : ℝ) < ((min c.2.val d.2.val : ℕ) : ℝ) := by
      exact_mod_cast h2
    exact Or.inr (Or.inr (Or.inl (by simpa [coordinates, Nat.cast_max, Nat.cast_min] using hh)))
  · have hh : ((max c.2.val d.2.val : ℕ) : ℝ) < ((min a.2.val b.2.val : ℕ) : ℝ) := by
      exact_mod_cast h3
    exact Or.inr (Or.inr (Or.inr (Or.inl
      (by simpa [coordinates, Nat.cast_max, Nat.cast_min] using hh))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by exact_mod_cast h4)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by exact_mod_cast h5)))))

private theorem inter_of_incidentGood (a b c : Point) (h : incidentGood a b c = true) :
    segment ℝ (coordinates a) (coordinates b) ∩ segment ℝ (coordinates b) (coordinates c) =
      {coordinates b} := by
  change decide (_ ∨ _) = true at h
  have hw := of_decide_eq_true h
  apply A272719Geometry.inter_eq_endpoint
  rw [← cast_cross, ← cast_dot]
  rcases hw with h | h
  · exact Or.inl (by exact_mod_cast h)
  · exact Or.inr (by exact_mod_cast h)

theorem witness_nontouching : Nontouching witnessPath := by
  refine ⟨fun i j h => witnessPath_inj i j h, ?_⟩
  intro i j hij
  have good := witness_segments_good i j hij
  by_cases heq : i.val + 1 = j.val
  · rw [if_pos heq] at good ⊢
    have same : i.succ = j.castSucc := Fin.ext heq
    simpa [edge, same] using inter_of_incidentGood _ _ _ good
  · rw [if_neg heq] at good ⊢
    simpa [edge] using disjoint_of_separates _ _ _ _ good

end A272719Search



namespace A272719Search

open OMA.S_oeis_a272719

private def flipCoordinate (x : Fin 8) : Fin 8 :=
  ⟨7 - x.val, by omega⟩

private theorem flipCoordinate_cast (x : Fin 8) :
    ((flipCoordinate x).val : ℤ) = 7 - x.val := by
  change ((7 - x.val : ℕ) : ℤ) = _
  rw [Int.ofNat_sub (by have := x.isLt; omega)]
  rfl

private def flipX (p : Point) : Point := (flipCoordinate p.1, p.2)
private def flipY (p : Point) : Point := (p.1, flipCoordinate p.2)
private def swap (p : Point) : Point := (p.2, p.1)

private def Preserves (f : Point → Point) : Prop :=
  (∀ a b, rank (f a) (f b) = rank a b) ∧
  (∀ a b c d, obstructs (f a) (f b) (f c) (f d) = obstructs a b c d)

private theorem preserves_of_signed
    (f : Point → Point)
    (hlen : ∀ a b, lengthSq (f a) (f b) = lengthSq a b)
    (hsign : ∀ a b c d, det (vector (f a) (f b)) (vector (f c) (f d)) =
      - det (vector a b) (vector c d)) :
    Preserves f := by
  constructor
  · intro a b
    have hc : classValue (rank (f a) (f b)) = classValue (rank a b) := by
      simpa only [classValue_rank] using hlen a b
    rcases lt_trichotomy (rank (f a) (f b)) (rank a b) with h | h | h
    · exact False.elim ((classes_increasing _ _ h).ne hc)
    · exact h
    · exact False.elim ((classes_increasing _ _ h).ne hc.symm)
  · intro a b c d
    have nonzero : -det (vector a b) (vector c d) ≠ 0 ↔
        det (vector a b) (vector c d) ≠ 0 := not_congr neg_eq_zero
    unfold obstructs
    apply decide_eq_decide.mpr
    simp only [cross, hsign, neg_mul_neg, nonzero]

private theorem preserves_flipX : Preserves flipX := by
  apply preserves_of_signed
  · intro a b
    simp [flipX, flipCoordinate_cast, lengthSq]
    ring
  · intro a b c d
    simp [flipX, flipCoordinate_cast, det, vector]
    ring

private theorem preserves_flipY : Preserves flipY := by
  apply preserves_of_signed
  · intro a b
    simp [flipY, flipCoordinate_cast, lengthSq]
    ring
  · intro a b c d
    simp [flipY, flipCoordinate_cast, det, vector]
    ring

private theorem preserves_swap : Preserves swap := by
  apply preserves_of_signed
  · intro a b
    simp [swap, lengthSq]
    ring
  · intro a b c d
    simp [swap, det, vector]

private theorem preserves_id : Preserves id := by
  exact ⟨fun _ _ => rfl, fun _ _ _ _ => rfl⟩

private theorem preserves_comp {f g : Point → Point} (hf : Preserves f) (hg : Preserves g) :
    Preserves (f ∘ g) := by
  exact ⟨fun a b => (hf.1 (g a) (g b)).trans (hg.1 a b),
    fun a b c d => (hf.2 (g a) (g b) (g c) (g d)).trans (hg.2 a b c d)⟩

private def bringLeft (p : Point) : Point → Point := if p.1.val < 4 then id else flipX
private def bringBottom (p : Point) : Point → Point := if p.2.val < 4 then id else flipY
private def orderCoordinates (p : Point) : Point → Point := if p.1 ≤ p.2 then id else swap

private def normalize (p : Point) : Point → Point :=
  let move := bringBottom p ∘ bringLeft p
  orderCoordinates (move p) ∘ move

abbrev Canonical (p : Point) : Prop := p.1 ≤ p.2 ∧ p.2.val < 4

private theorem normalize_is_canonical (p : Point) : Canonical (normalize p p) := by
  have normalized : ∀ x y : Fin 8, Canonical (normalize (x, y) (x, y)) := by
    decide +kernel
  exact normalized p.1 p.2

private theorem normalize_preserves (p : Point) : Preserves (normalize p) := by
  let move := bringBottom p ∘ bringLeft p
  change Preserves (orderCoordinates (move p) ∘ move)
  refine preserves_comp (f := orderCoordinates (move p)) (g := move) ?_ ?_
  · unfold orderCoordinates
    split
    · exact preserves_id
    · exact preserves_swap
  · refine preserves_comp (f := bringBottom p) (g := bringLeft p) ?_ ?_
    · unfold bringBottom
      split
      · exact preserves_id
      · exact preserves_flipY
    · unfold bringLeft
      split
      · exact preserves_id
      · exact preserves_flipX

theorem canStart_of_increasing (p : Fin 20 → Point) (hnt : Nontouching p)
    (hmono : StrictMono (fun i : Fin 19 => lengthSq (p i.castSucc) (p i.succ))) :
    ∃ q, Canonical q ∧ canStart 19 34 q = true := by
  let f := normalize (p 19)
  have pres := normalize_preserves (p 19)
  have canon : Canonical (f (p 19)) := normalize_is_canonical _
  by_cases reverse : (f (p 19)).1 = (f (p 19)).2 ∧ (f (p 18)).2 < (f (p 18)).1
  · have swapped := preserves_comp (g := f) preserves_swap pres
    have fixed : swap (f (p 19)) = f (p 19) := by
      apply Prod.ext
      · exact reverse.1.symm
      · exact reverse.1
    have allowed : startAllowed ((swap ∘ f) (p 19)) ((swap ∘ f) (p 18)) = true := by
      simp only [startAllowed, decide_eq_true_eq]
      exact Or.inr (le_of_lt reverse.2)
    exact ⟨(swap ∘ f) (p 19), by simpa only [Function.comp_apply, fixed] using canon,
      canStart_of_mapped_increasing p hnt hmono (swap ∘ f) swapped.1 swapped.2 allowed⟩
  · have allowed : startAllowed (f (p 19)) (f (p 18)) = true := by
      simp only [startAllowed, decide_eq_true_eq]
      by_cases diag : (f (p 19)).1 = (f (p 19)).2
      · exact Or.inr (le_of_not_gt (fun h => reverse ⟨diag, h⟩))
      · exact Or.inl diag
    exact ⟨f (p 19), canon, canStart_of_mapped_increasing p hnt hmono f pres.1 pres.2 allowed⟩

end A272719Search


namespace A272719Search

open OMA.S_oeis_a272719

private def truncate19 {k : ℕ} (p : Fin (k + 1) → Point) (h : 19 ≤ k) :
    Fin 20 → Point := fun i => p (Fin.castLE (Nat.succ_le_succ h) i)

private theorem truncate19_nontouching {k : ℕ} {p : Fin (k + 1) → Point}
    (hnt : Nontouching p) (h : 19 ≤ k) : Nontouching (truncate19 p h) := by
  refine ⟨?_, ?_⟩
  · intro i j eq
    have e := hnt.1 eq
    exact Fin.castLE_injective _ e
  · intro i j hij
    let i' := Fin.castLE h i
    let j' := Fin.castLE h j
    have hij' : i' < j' := hij
    simpa [edge, truncate19, i', j'] using hnt.2 i' j' hij'

private theorem truncate19_mono {k : ℕ} {p : Fin (k + 1) → Point}
    (hmono : StrictMono (fun i : Fin k => lengthSq (p i.castSucc) (p i.succ)))
    (h : 19 ≤ k) :
    StrictMono (fun i : Fin 19 => lengthSq ((truncate19 p h) i.castSucc)
      ((truncate19 p h) i.succ)) := by
  intro i j hij
  let i' := Fin.castLE h i
  let j' := Fin.castLE h j
  have hij' : i' < j' := hij
  simpa [truncate19, i', j'] using hmono hij'

set_option maxHeartbeats 0 in
private theorem max_increasing_le_18
    (computed : ∀ p : Point, Canonical p → canStart 19 34 p = false) :
    maxSteps 8 (fun _ => StrictMono) ≤ 18 := by
  unfold maxSteps
  apply csSup_le
  · refine ⟨0, fun _ => (0, 0), ?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · intro i j _
        have hi := i.isLt
        have hj := j.isLt
        exact Fin.ext (by omega)
      · intro i
        exact Fin.elim0 i
    · intro i
      exact Fin.elim0 i
  · intro k hk
    obtain ⟨p, hnt, hm⟩ := hk
    by_contra! h
    have h19 : 19 ≤ k := by omega
    obtain ⟨q, hcanon, ht⟩ :=
      canStart_of_increasing (truncate19 p h19) (truncate19_nontouching hnt h19)
      (truncate19_mono hm h19)
    exact Bool.false_ne_true ((computed q hcanon).symm.trans ht)

private theorem max_distinct_ge_28 : 28 ≤ maxSteps 8 (fun _ => Function.Injective) := by
  unfold maxSteps
  apply le_csSup
  · refine ⟨64, ?_⟩
    intro k hk
    obtain ⟨p, hnt, _⟩ := hk
    have hcard : k + 1 ≤ 64 := by
      simpa [GridPoint] using Fintype.card_le_of_injective p hnt.1
    omega
  · exact ⟨witnessPath, witness_nontouching, fun i j h => witness_lengths_inj i j h⟩

theorem refutation_of_computation
    (computed : ∀ p : Point, Canonical p → canStart 19 34 p = false) :
    ¬ (type_of% @OMA.S_oeis_a272719.main) := by
  intro h
  have h8 := (h 8 (by decide)).2
  have upper := max_increasing_le_18 computed
  have lower := max_distinct_ge_28
  have ceilBound :
      ⌈(3 / 2 : ℚ) * (maxSteps 8 (fun _ => StrictMono) : ℚ)⌉ ≤ 27 := by
    rw [Int.ceil_le]
    have urat : (maxSteps 8 (fun _ => StrictMono) : ℚ) ≤ 18 := by exact_mod_cast upper
    linarith
  exact False.elim (by omega)

end A272719Search



namespace A272719Search

/-- The immediate legal extensions of a search prefix. -/
private def eligibleChoices (fuel upper : ℕ) (p : Point) (old : List Point) :
    List (ℕ × Point) :=
  (List.range (upper - fuel)).flatMap fun gap =>
    let r := fuel + gap
    ((partners p r).filter (clear old p)).map fun next => (r, next)

private def allClosed (left : ℕ) (p : Point) (old : List Point) (xs : List (ℕ × Point)) : Bool :=
  xs.all fun (r, next) => !canExtend left r next (p :: old)

private theorem allClosed_append (left : ℕ) (p : Point) (old : List Point) (xs ys : List (ℕ × Point)) :
    allClosed left p old (xs ++ ys) = (allClosed left p old xs && allClosed left p old ys) := by
  simp [allClosed, List.all_append]

/-- Lean checks the complete list of eligible children at each split. The leaves
are smaller calls to the same exhaustive search. -/
private theorem closeFromChildren (left upper : ℕ) (p : Point) (old : List Point)
    (h : allClosed left p old (eligibleChoices (left + 1) upper p old) = true) :
    canExtend (left + 1) upper p old = false := by
  change (List.range (upper - (left + 1))).any (fun gap =>
    let r := left + 1 + gap
    (partners p r).any fun next =>
      clear old p next && canExtend left r next (p :: old)) = false
  apply List.any_eq_false.mpr
  intro gap hgap hit
  obtain ⟨next, hnext, hcheck⟩ := List.any_eq_true.mp hit
  have passed : clear old p next = true ∧ canExtend left (left + 1 + gap) next (p :: old) = true := by
    simpa using hcheck
  have hm : (left + 1 + gap, next) ∈ eligibleChoices (left + 1) upper p old := by
    exact List.mem_flatMap.mpr ⟨gap, hgap, List.mem_map.mpr
      ⟨next, List.mem_filter.mpr ⟨hnext, passed.1⟩, rfl⟩⟩
  have checked : (!canExtend left (left + 1 + gap) next (p :: old)) = true :=
    List.all_eq_true.mp h _ hm
  simp [passed.2] at checked

/-- Eligible first moves after applying the additional diagonal symmetry. -/
private def eligibleStart (fuel upper : ℕ) (p : Point) : List (ℕ × Point) :=
  (List.range (upper - fuel)).flatMap fun gap =>
    let r := fuel + gap
    ((partners p r).filter (startAllowed p)).map fun next => (r, next)

private theorem closeFromStartChildren (left upper : ℕ) (p : Point)
    (h : allClosed left p [] (eligibleStart (left + 1) upper p) = true) :
    canStart (left + 1) upper p = false := by
  change (List.range (upper - (left + 1))).any (fun gap =>
    let r := left + 1 + gap
    (partners p r).any fun next =>
      startAllowed p next && canExtend left r next [p]) = false
  apply List.any_eq_false.mpr
  intro gap hgap hit
  obtain ⟨next, hnext, hcheck⟩ := List.any_eq_true.mp hit
  have passed : startAllowed p next = true ∧ canExtend left (left + 1 + gap) next [p] = true := by
    simpa using hcheck
  have hm : (left + 1 + gap, next) ∈ eligibleStart (left + 1) upper p := by
    exact List.mem_flatMap.mpr ⟨gap, hgap, List.mem_map.mpr
      ⟨next, List.mem_filter.mpr ⟨hnext, passed.1⟩, rfl⟩⟩
  have checked : (!canExtend left (left + 1 + gap) next [p]) = true :=
    List.all_eq_true.mp h _ hm
  simp [passed.2] at checked

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_1 : allClosed 18 (0, 0) [] [(19, (1, 6)), (20, (2, 6)), (21, (4, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_2 : allClosed 18 (0, 0) [] [(22, (3, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_4 : allClosed 17 (0, 7) [(0, 0)] [(18, (0, 1)), (18, (6, 7)), (19, (1, 1)), (19, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_6 : allClosed 16 (2, 1) [(0, 7), (0, 0)] [(17, (5, 6)), (17, (7, 4)), (18, (2, 7)), (19, (3, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_8 : allClosed 15 (1, 7) [(2, 1), (0, 7), (0, 0)] [(16, (5, 3)), (17, (4, 2)), (17, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_10 : allClosed 14 (7, 7) [(1, 7), (2, 1), (0, 7), (0, 0)] [(15, (5, 2)), (15, (2, 5)), (16, (3, 3)), (17, (4, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_11 : allClosed 14 (7, 7) [(1, 7), (2, 1), (0, 7), (0, 0)] [(17, (2, 4))] = true := by
  decide +kernel

private theorem case_9_child : canExtend 15 18 (7, 7) [(1, 7), (2, 1), (0, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 18 (7, 7) [(1, 7), (2, 1), (0, 7), (0, 0)] =
      [(15, (5, 2)), (15, (2, 5)), (16, (3, 3)), (17, (4, 2))] ++
      [(17, (2, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_10, case_11]

private theorem case_9 : allClosed 15 (1, 7) [(2, 1), (0, 7), (0, 0)] [(18, (7, 7))] = true := by
  simp [allClosed, case_9_child]

private theorem case_7_child : canExtend 16 19 (1, 7) [(2, 1), (0, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 19 (1, 7) [(2, 1), (0, 7), (0, 0)] =
      [(16, (5, 3)), (17, (4, 2)), (17, (6, 4))] ++
      [(18, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_8, case_9]

private theorem case_7 : allClosed 16 (2, 1) [(0, 7), (0, 0)] [(19, (1, 7))] = true := by
  simp [allClosed, case_7_child]

private theorem case_5_child : canExtend 17 20 (2, 1) [(0, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 20 (2, 1) [(0, 7), (0, 0)] =
      [(17, (5, 6)), (17, (7, 4)), (18, (2, 7)), (19, (3, 7))] ++
      [(19, (1, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_6, case_7]

private theorem case_5 : allClosed 17 (0, 7) [(0, 0)] [(20, (2, 1))] = true := by
  simp [allClosed, case_5_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_12 : allClosed 17 (0, 7) [(0, 0)] [(20, (6, 5)), (21, (4, 2)), (21, (5, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_14 : allClosed 16 (3, 1) [(0, 7), (0, 0)] [(17, (6, 6)), (18, (3, 7)), (19, (4, 7)), (19, (2, 7)), (20, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_15 : allClosed 16 (3, 1) [(0, 7), (0, 0)] [(20, (1, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_16 : allClosed 16 (3, 1) [(0, 7), (0, 0)] [(21, (7, 6))] = true := by
  decide +kernel

private theorem case_13_child : canExtend 17 22 (3, 1) [(0, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (3, 1) [(0, 7), (0, 0)] =
      [(17, (6, 6)), (18, (3, 7)), (19, (4, 7)), (19, (2, 7)), (20, (5, 7))] ++
      [(20, (1, 7))] ++
      [(21, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_14, case_15, case_16]

private theorem case_13 : allClosed 17 (0, 7) [(0, 0)] [(22, (3, 1))] = true := by
  simp [allClosed, case_13_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_17 : allClosed 17 (0, 7) [(0, 0)] [(22, (6, 4))] = true := by
  decide +kernel

private theorem case_3_child : canExtend 18 23 (0, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 23 (0, 7) [(0, 0)] =
      [(18, (0, 1)), (18, (6, 7)), (19, (1, 1)), (19, (6, 6))] ++
      [(20, (2, 1))] ++
      [(20, (6, 5)), (21, (4, 2)), (21, (5, 3))] ++
      [(22, (3, 1))] ++
      [(22, (6, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_4, case_5, case_12, case_13, case_17]

private theorem case_3 : allClosed 18 (0, 0) [] [(23, (0, 7))] = true := by
  simp [allClosed, case_3_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_19 : allClosed 17 (1, 7) [(0, 0)] [(18, (1, 1)), (18, (7, 7)), (19, (2, 1)), (19, (0, 1)), (19, (7, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_20 : allClosed 17 (1, 7) [(0, 0)] [(20, (3, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_22 : allClosed 16 (7, 5) [(1, 7), (0, 0)] [(17, (4, 0)), (17, (2, 2)), (18, (1, 5)), (19, (1, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_23 : allClosed 16 (7, 5) [(1, 7), (0, 0)] [(19, (1, 4))] = true := by
  decide +kernel

private theorem case_21_child : canExtend 17 20 (7, 5) [(1, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 20 (7, 5) [(1, 7), (0, 0)] =
      [(17, (4, 0)), (17, (2, 2)), (18, (1, 5)), (19, (1, 6))] ++
      [(19, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_22, case_23]

private theorem case_21 : allClosed 17 (1, 7) [(0, 0)] [(20, (7, 5))] = true := by
  simp [allClosed, case_21_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_24 : allClosed 17 (1, 7) [(0, 0)] [(21, (5, 2)), (21, (6, 3)), (22, (4, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_26 : allClosed 16 (7, 4) [(1, 7), (0, 0)] [(17, (2, 7)), (17, (2, 1)), (18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_27 : allClosed 16 (7, 4) [(1, 7), (0, 0)] [(21, (2, 0))] = true := by
  decide +kernel

private theorem case_25_child : canExtend 17 22 (7, 4) [(1, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (7, 4) [(1, 7), (0, 0)] =
      [(17, (2, 7)), (17, (2, 1)), (18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2))] ++
      [(21, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_26, case_27]

private theorem case_25 : allClosed 17 (1, 7) [(0, 0)] [(22, (7, 4))] = true := by
  simp [allClosed, case_25_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_29 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(17, (4, 5)), (17, (6, 3)), (18, (1, 6)), (18, (7, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_30 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(19, (2, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_31 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(19, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_33 : allClosed 15 (3, 6) [(1, 0), (1, 7), (0, 0)] [(16, (7, 2)), (17, (6, 1)), (18, (3, 0)), (19, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_34 : allClosed 15 (3, 6) [(1, 0), (1, 7), (0, 0)] [(19, (2, 0))] = true := by
  decide +kernel

private theorem case_32_child : canExtend 16 20 (3, 6) [(1, 0), (1, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 20 (3, 6) [(1, 0), (1, 7), (0, 0)] =
      [(16, (7, 2)), (17, (6, 1)), (18, (3, 0)), (19, (4, 0))] ++
      [(19, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_33, case_34]

private theorem case_32 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(20, (3, 6))] = true := by
  simp [allClosed, case_32_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_35 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_37 : allClosed 15 (4, 6) [(1, 0), (1, 7), (0, 0)] [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_38 : allClosed 15 (4, 6) [(1, 0), (1, 7), (0, 0)] [(20, (2, 0))] = true := by
  decide +kernel

private theorem case_36_child : canExtend 16 22 (4, 6) [(1, 0), (1, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 6) [(1, 0), (1, 7), (0, 0)] =
      [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0))] ++
      [(20, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_37, case_38]

private theorem case_36 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(22, (4, 6))] = true := by
  simp [allClosed, case_36_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_39 : allClosed 16 (1, 0) [(1, 7), (0, 0)] [(22, (7, 3))] = true := by
  decide +kernel

private theorem case_28_child : canExtend 17 23 (1, 0) [(1, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (1, 0) [(1, 7), (0, 0)] =
      [(17, (4, 5)), (17, (6, 3)), (18, (1, 6)), (18, (7, 0))] ++
      [(19, (2, 6))] ++
      [(19, (7, 1))] ++
      [(20, (3, 6))] ++
      [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] ++
      [(22, (4, 6))] ++
      [(22, (7, 3))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_29, case_30, case_31, case_32, case_35, case_36, case_39]

private theorem case_28 : allClosed 17 (1, 7) [(0, 0)] [(23, (1, 0))] = true := by
  simp [allClosed, case_28_child]

private theorem case_18_child : canExtend 18 24 (1, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 24 (1, 7) [(0, 0)] =
      [(18, (1, 1)), (18, (7, 7)), (19, (2, 1)), (19, (0, 1)), (19, (7, 6))] ++
      [(20, (3, 1))] ++
      [(20, (7, 5))] ++
      [(21, (5, 2)), (21, (6, 3)), (22, (4, 1))] ++
      [(22, (7, 4))] ++
      [(23, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_19, case_20, case_21, case_24, case_25, case_28]

private theorem case_18 : allClosed 18 (0, 0) [] [(24, (1, 7))] = true := by
  simp [allClosed, case_18_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_40 : allClosed 18 (0, 0) [] [(24, (5, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_41 : allClosed 18 (0, 0) [] [(25, (4, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_43 : allClosed 17 (2, 7) [(0, 0)] [(18, (2, 1)), (19, (3, 1)), (19, (1, 1)), (20, (4, 1)), (20, (0, 1)), (21, (6, 2)), (21, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_44 : allClosed 17 (2, 7) [(0, 0)] [(22, (5, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_46 : allClosed 16 (2, 0) [(2, 7), (0, 0)] [(17, (5, 5)), (17, (7, 3)), (18, (2, 6)), (19, (3, 6)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_47 : allClosed 16 (2, 0) [(2, 7), (0, 0)] [(22, (5, 6))] = true := by
  decide +kernel

private theorem case_45_child : canExtend 17 23 (2, 0) [(2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (2, 0) [(2, 7), (0, 0)] =
      [(17, (5, 5)), (17, (7, 3)), (18, (2, 6)), (19, (3, 6)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4))] ++
      [(22, (5, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_46, case_47]

private theorem case_45 : allClosed 17 (2, 7) [(0, 0)] [(23, (2, 0))] = true := by
  simp [allClosed, case_45_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_49 : allClosed 16 (3, 0) [(2, 7), (0, 0)] [(17, (6, 5)), (18, (3, 6)), (19, (4, 6)), (19, (2, 6)), (20, (5, 6)), (21, (7, 5)), (22, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_51 : allClosed 15 (3, 7) [(3, 0), (2, 7), (0, 0)] [(16, (7, 3)), (17, (6, 2)), (18, (3, 1)), (19, (4, 1)), (20, (5, 1)), (21, (7, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_52 : allClosed 15 (3, 7) [(3, 0), (2, 7), (0, 0)] [(22, (6, 1))] = true := by
  decide +kernel

private theorem case_50_child : canExtend 16 23 (3, 7) [(3, 0), (2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 23 (3, 7) [(3, 0), (2, 7), (0, 0)] =
      [(16, (7, 3)), (17, (6, 2)), (18, (3, 1)), (19, (4, 1)), (20, (5, 1)), (21, (7, 2))] ++
      [(22, (6, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_51, case_52]

private theorem case_50 : allClosed 16 (3, 0) [(2, 7), (0, 0)] [(23, (3, 7))] = true := by
  simp [allClosed, case_50_child]

private theorem case_48_child : canExtend 17 24 (3, 0) [(2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (3, 0) [(2, 7), (0, 0)] =
      [(17, (6, 5)), (18, (3, 6)), (19, (4, 6)), (19, (2, 6)), (20, (5, 6)), (21, (7, 5)), (22, (6, 6))] ++
      [(23, (3, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_49, case_50]

private theorem case_48 : allClosed 17 (2, 7) [(0, 0)] [(24, (3, 0))] = true := by
  simp [allClosed, case_48_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_54 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (2, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_55 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(19, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_57 : allClosed 15 (3, 6) [(1, 0), (2, 7), (0, 0)] [(16, (7, 2)), (17, (6, 1)), (18, (3, 0)), (19, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_58 : allClosed 15 (3, 6) [(1, 0), (2, 7), (0, 0)] [(19, (2, 0))] = true := by
  decide +kernel

private theorem case_56_child : canExtend 16 20 (3, 6) [(1, 0), (2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 20 (3, 6) [(1, 0), (2, 7), (0, 0)] =
      [(16, (7, 2)), (17, (6, 1)), (18, (3, 0)), (19, (4, 0))] ++
      [(19, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_57, case_58]

private theorem case_56 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(20, (3, 6))] = true := by
  simp [allClosed, case_56_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_59 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_61 : allClosed 15 (4, 6) [(1, 0), (2, 7), (0, 0)] [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_62 : allClosed 15 (4, 6) [(1, 0), (2, 7), (0, 0)] [(20, (2, 0))] = true := by
  decide +kernel

private theorem case_60_child : canExtend 16 22 (4, 6) [(1, 0), (2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 6) [(1, 0), (2, 7), (0, 0)] =
      [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0))] ++
      [(20, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_61, case_62]

private theorem case_60 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(22, (4, 6))] = true := by
  simp [allClosed, case_60_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_63 : allClosed 16 (1, 0) [(2, 7), (0, 0)] [(22, (7, 3))] = true := by
  decide +kernel

private theorem case_53_child : canExtend 17 24 (1, 0) [(2, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (1, 0) [(2, 7), (0, 0)] =
      [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (2, 6))] ++
      [(19, (7, 1))] ++
      [(20, (3, 6))] ++
      [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] ++
      [(22, (4, 6))] ++
      [(22, (7, 3))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_54, case_55, case_56, case_59, case_60, case_63]

private theorem case_53 : allClosed 17 (2, 7) [(0, 0)] [(24, (1, 0))] = true := by
  simp [allClosed, case_53_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_64 : allClosed 17 (2, 7) [(0, 0)] [(24, (7, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_65 : allClosed 17 (2, 7) [(0, 0)] [(25, (6, 1))] = true := by
  decide +kernel

private theorem case_42_child : canExtend 18 26 (2, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (2, 7) [(0, 0)] =
      [(18, (2, 1)), (19, (3, 1)), (19, (1, 1)), (20, (4, 1)), (20, (0, 1)), (21, (6, 2)), (21, (7, 3))] ++
      [(22, (5, 1))] ++
      [(23, (2, 0))] ++
      [(24, (3, 0))] ++
      [(24, (1, 0))] ++
      [(24, (7, 2))] ++
      [(25, (6, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_43, case_44, case_45, case_48, case_53, case_64, case_65]

private theorem case_42 : allClosed 18 (0, 0) [] [(26, (2, 7))] = true := by
  simp [allClosed, case_42_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_67 : allClosed 17 (3, 7) [(0, 0)] [(18, (3, 1)), (19, (4, 1)), (19, (2, 1)), (20, (5, 1)), (20, (1, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_68 : allClosed 17 (3, 7) [(0, 0)] [(21, (7, 2)), (22, (6, 1)), (22, (0, 1)), (23, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_69 : allClosed 17 (3, 7) [(0, 0)] [(24, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_71 : allClosed 16 (2, 0) [(3, 7), (0, 0)] [(17, (5, 5)), (17, (7, 3)), (19, (3, 6)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_72 : allClosed 16 (2, 0) [(3, 7), (0, 0)] [(22, (5, 6))] = true := by
  decide +kernel

private theorem case_70_child : canExtend 17 24 (2, 0) [(3, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (2, 0) [(3, 7), (0, 0)] =
      [(17, (5, 5)), (17, (7, 3)), (19, (3, 6)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4))] ++
      [(22, (5, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_71, case_72]

private theorem case_70 : allClosed 17 (3, 7) [(0, 0)] [(24, (2, 0))] = true := by
  simp [allClosed, case_70_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_73 : allClosed 17 (3, 7) [(0, 0)] [(25, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_74 : allClosed 17 (3, 7) [(0, 0)] [(26, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_76 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_77 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(20, (3, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_78 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_80 : allClosed 15 (4, 6) [(1, 0), (3, 7), (0, 0)] [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0)), (20, (2, 0))] = true := by
  decide +kernel

private theorem case_79_child : canExtend 16 22 (4, 6) [(1, 0), (3, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 6) [(1, 0), (3, 7), (0, 0)] =
      [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0)), (20, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_80]

private theorem case_79 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(22, (4, 6))] = true := by
  simp [allClosed, case_79_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_81 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(22, (7, 3)), (24, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_83 : allClosed 15 (5, 6) [(1, 0), (3, 7), (0, 0)] [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_84 : allClosed 15 (5, 6) [(1, 0), (3, 7), (0, 0)] [(22, (2, 0))] = true := by
  decide +kernel

private theorem case_82_child : canExtend 16 25 (5, 6) [(1, 0), (3, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 25 (5, 6) [(1, 0), (3, 7), (0, 0)] =
      [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] ++
      [(22, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_83, case_84]

private theorem case_82 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(25, (5, 6))] = true := by
  simp [allClosed, case_82_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_85 : allClosed 16 (1, 0) [(3, 7), (0, 0)] [(25, (7, 4))] = true := by
  decide +kernel

private theorem case_75_child : canExtend 17 26 (1, 0) [(3, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 26 (1, 0) [(3, 7), (0, 0)] =
      [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1))] ++
      [(20, (3, 6))] ++
      [(20, (7, 2)), (21, (5, 5)), (21, (6, 4))] ++
      [(22, (4, 6))] ++
      [(22, (7, 3)), (24, (6, 5))] ++
      [(25, (5, 6))] ++
      [(25, (7, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_76, case_77, case_78, case_79, case_81, case_82, case_85]

private theorem case_75 : allClosed 17 (3, 7) [(0, 0)] [(26, (1, 0))] = true := by
  simp [allClosed, case_75_child]

private theorem case_66_child : canExtend 18 27 (3, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 27 (3, 7) [(0, 0)] =
      [(18, (3, 1)), (19, (4, 1)), (19, (2, 1)), (20, (5, 1)), (20, (1, 1))] ++
      [(21, (7, 2)), (22, (6, 1)), (22, (0, 1)), (23, (3, 0))] ++
      [(24, (4, 0))] ++
      [(24, (2, 0))] ++
      [(25, (7, 1))] ++
      [(26, (5, 0))] ++
      [(26, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_67, case_68, case_69, case_70, case_73, case_74, case_75]

private theorem case_66 : allClosed 18 (0, 0) [] [(27, (3, 7))] = true := by
  simp [allClosed, case_66_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_87 : allClosed 17 (5, 6) [(0, 0)] [(18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0)), (21, (1, 1)), (21, (0, 2)), (22, (2, 0)), (24, (0, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_88 : allClosed 17 (5, 6) [(0, 0)] [(25, (1, 0))] = true := by
  decide +kernel

private theorem case_86_child : canExtend 18 28 (5, 6) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (5, 6) [(0, 0)] =
      [(18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0)), (21, (1, 1)), (21, (0, 2)), (22, (2, 0)), (24, (0, 1))] ++
      [(25, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_87, case_88]

private theorem case_86 : allClosed 18 (0, 0) [] [(28, (5, 6))] = true := by
  simp [allClosed, case_86_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_90 : allClosed 17 (4, 7) [(0, 0)] [(18, (4, 1)), (19, (5, 1)), (19, (3, 1)), (20, (6, 1)), (20, (2, 1)), (21, (0, 2)), (22, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_92 : allClosed 16 (1, 1) [(4, 7), (0, 0)] [(17, (4, 6)), (17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_93 : allClosed 16 (1, 1) [(4, 7), (0, 0)] [(21, (5, 6)), (21, (6, 5))] = true := by
  decide +kernel

private theorem case_91_child : canExtend 17 22 (1, 1) [(4, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (1, 1) [(4, 7), (0, 0)] =
      [(17, (4, 6)), (17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] ++
      [(21, (5, 6)), (21, (6, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_92, case_93]

private theorem case_91 : allClosed 17 (4, 7) [(0, 0)] [(22, (1, 1))] = true := by
  simp [allClosed, case_91_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_94 : allClosed 17 (4, 7) [(0, 0)] [(23, (4, 0)), (24, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_95 : allClosed 17 (4, 7) [(0, 0)] [(24, (3, 0)), (25, (0, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_96 : allClosed 17 (4, 7) [(0, 0)] [(26, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_98 : allClosed 16 (2, 0) [(4, 7), (0, 0)] [(17, (5, 5)), (17, (7, 3)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_99 : allClosed 16 (2, 0) [(4, 7), (0, 0)] [(24, (7, 5)), (25, (6, 6))] = true := by
  decide +kernel

private theorem case_97_child : canExtend 17 26 (2, 0) [(4, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 26 (2, 0) [(4, 7), (0, 0)] =
      [(17, (5, 5)), (17, (7, 3)), (20, (4, 6)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6))] ++
      [(24, (7, 5)), (25, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_98, case_99]

private theorem case_97 : allClosed 17 (4, 7) [(0, 0)] [(26, (2, 0))] = true := by
  simp [allClosed, case_97_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_100 : allClosed 17 (4, 7) [(0, 0)] [(27, (7, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_102 : allClosed 16 (1, 0) [(4, 7), (0, 0)] [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_104 : allClosed 15 (4, 6) [(1, 0), (4, 7), (0, 0)] [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0)), (20, (2, 0))] = true := by
  decide +kernel

private theorem case_103_child : canExtend 16 22 (4, 6) [(1, 0), (4, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 6) [(1, 0), (4, 7), (0, 0)] =
      [(17, (7, 1)), (18, (4, 0)), (19, (5, 0)), (19, (3, 0)), (20, (6, 0)), (20, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_104]

private theorem case_103 : allClosed 16 (1, 0) [(4, 7), (0, 0)] [(22, (4, 6))] = true := by
  simp [allClosed, case_103_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_105 : allClosed 16 (1, 0) [(4, 7), (0, 0)] [(22, (7, 3)), (24, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_107 : allClosed 15 (5, 6) [(1, 0), (4, 7), (0, 0)] [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_108 : allClosed 15 (5, 6) [(1, 0), (4, 7), (0, 0)] [(22, (2, 0))] = true := by
  decide +kernel

private theorem case_106_child : canExtend 16 25 (5, 6) [(1, 0), (4, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 25 (5, 6) [(1, 0), (4, 7), (0, 0)] =
      [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] ++
      [(22, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_107, case_108]

private theorem case_106 : allClosed 16 (1, 0) [(4, 7), (0, 0)] [(25, (5, 6))] = true := by
  simp [allClosed, case_106_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_109 : allClosed 16 (1, 0) [(4, 7), (0, 0)] [(25, (7, 4))] = true := by
  decide +kernel

private theorem case_101_child : canExtend 17 27 (1, 0) [(4, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 27 (1, 0) [(4, 7), (0, 0)] =
      [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4))] ++
      [(22, (4, 6))] ++
      [(22, (7, 3)), (24, (6, 5))] ++
      [(25, (5, 6))] ++
      [(25, (7, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_102, case_103, case_105, case_106, case_109]

private theorem case_101 : allClosed 17 (4, 7) [(0, 0)] [(27, (1, 0))] = true := by
  simp [allClosed, case_101_child]

private theorem case_89_child : canExtend 18 29 (4, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 29 (4, 7) [(0, 0)] =
      [(18, (4, 1)), (19, (5, 1)), (19, (3, 1)), (20, (6, 1)), (20, (2, 1)), (21, (0, 2)), (22, (7, 1))] ++
      [(22, (1, 1))] ++
      [(23, (4, 0)), (24, (5, 0))] ++
      [(24, (3, 0)), (25, (0, 1))] ++
      [(26, (6, 0))] ++
      [(26, (2, 0))] ++
      [(27, (7, 0))] ++
      [(27, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_90, case_91, case_94, case_95, case_96, case_97, case_100, case_101]

private theorem case_89 : allClosed 18 (0, 0) [] [(29, (4, 7))] = true := by
  simp [allClosed, case_89_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_111 : allClosed 17 (6, 6) [(0, 0)] [(18, (6, 0)), (18, (0, 6)), (19, (7, 0)), (19, (5, 0)), (19, (0, 7)), (19, (0, 5)), (20, (4, 0)), (20, (0, 4)), (21, (2, 1)), (21, (1, 2)), (22, (3, 0)), (22, (0, 3)), (24, (1, 1)), (25, (2, 0)), (25, (0, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_112 : allClosed 17 (6, 6) [(0, 0)] [(28, (1, 0)), (28, (0, 1))] = true := by
  decide +kernel

private theorem case_110_child : canExtend 18 30 (6, 6) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 30 (6, 6) [(0, 0)] =
      [(18, (6, 0)), (18, (0, 6)), (19, (7, 0)), (19, (5, 0)), (19, (0, 7)), (19, (0, 5)), (20, (4, 0)), (20, (0, 4)), (21, (2, 1)), (21, (1, 2)), (22, (3, 0)), (22, (0, 3)), (24, (1, 1)), (25, (2, 0)), (25, (0, 2))] ++
      [(28, (1, 0)), (28, (0, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_111, case_112]

private theorem case_110 : allClosed 18 (0, 0) [] [(30, (6, 6))] = true := by
  simp [allClosed, case_110_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_114 : allClosed 17 (5, 7) [(0, 0)] [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3)), (22, (2, 1)), (23, (5, 0)), (24, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_115 : allClosed 17 (5, 7) [(0, 0)] [(24, (4, 0)), (24, (0, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_117 : allClosed 16 (1, 1) [(5, 7), (0, 0)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_118 : allClosed 16 (1, 1) [(5, 7), (0, 0)] [(21, (6, 5)), (22, (7, 4)), (24, (6, 6))] = true := by
  decide +kernel

private theorem case_116_child : canExtend 17 25 (1, 1) [(5, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 25 (1, 1) [(5, 7), (0, 0)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (5, 6))] ++
      [(21, (6, 5)), (22, (7, 4)), (24, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_117, case_118]

private theorem case_116 : allClosed 17 (5, 7) [(0, 0)] [(25, (1, 1))] = true := by
  simp [allClosed, case_116_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_119 : allClosed 17 (5, 7) [(0, 0)] [(26, (7, 0)), (26, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_121 : allClosed 16 (2, 0) [(5, 7), (0, 0)] [(17, (5, 5)), (17, (7, 3)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6)), (24, (7, 5)), (25, (6, 6))] = true := by
  decide +kernel

private theorem case_120_child : canExtend 17 27 (2, 0) [(5, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 27 (2, 0) [(5, 7), (0, 0)] =
      [(17, (5, 5)), (17, (7, 3)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6)), (24, (7, 5)), (25, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_121]

private theorem case_120 : allClosed 17 (5, 7) [(0, 0)] [(27, (2, 0))] = true := by
  simp [allClosed, case_120_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_122 : allClosed 17 (5, 7) [(0, 0)] [(28, (0, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_124 : allClosed 16 (1, 0) [(5, 7), (0, 0)] [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_126 : allClosed 15 (5, 6) [(1, 0), (5, 7), (0, 0)] [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_127 : allClosed 15 (5, 6) [(1, 0), (5, 7), (0, 0)] [(22, (2, 0))] = true := by
  decide +kernel

private theorem case_125_child : canExtend 16 25 (5, 6) [(1, 0), (5, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 25 (5, 6) [(1, 0), (5, 7), (0, 0)] =
      [(17, (2, 1)), (18, (5, 0)), (19, (6, 0)), (19, (4, 0)), (20, (7, 0)), (20, (3, 0))] ++
      [(22, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_126, case_127]

private theorem case_125 : allClosed 16 (1, 0) [(5, 7), (0, 0)] [(25, (5, 6))] = true := by
  simp [allClosed, case_125_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_128 : allClosed 16 (1, 0) [(5, 7), (0, 0)] [(25, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_130 : allClosed 15 (6, 6) [(1, 0), (5, 7), (0, 0)] [(17, (3, 1)), (18, (6, 0)), (19, (7, 0)), (19, (5, 0)), (20, (4, 0)), (21, (2, 1)), (22, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_131 : allClosed 15 (6, 6) [(1, 0), (5, 7), (0, 0)] [(25, (2, 0))] = true := by
  decide +kernel

private theorem case_129_child : canExtend 16 28 (6, 6) [(1, 0), (5, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 28 (6, 6) [(1, 0), (5, 7), (0, 0)] =
      [(17, (3, 1)), (18, (6, 0)), (19, (7, 0)), (19, (5, 0)), (20, (4, 0)), (21, (2, 1)), (22, (3, 0))] ++
      [(25, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_130, case_131]

private theorem case_129 : allClosed 16 (1, 0) [(5, 7), (0, 0)] [(28, (6, 6))] = true := by
  simp [allClosed, case_129_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_132 : allClosed 16 (1, 0) [(5, 7), (0, 0)] [(28, (7, 5))] = true := by
  decide +kernel

private theorem case_123_child : canExtend 17 29 (1, 0) [(5, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 29 (1, 0) [(5, 7), (0, 0)] =
      [(17, (4, 5)), (17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5))] ++
      [(25, (5, 6))] ++
      [(25, (7, 4))] ++
      [(28, (6, 6))] ++
      [(28, (7, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_124, case_125, case_128, case_129, case_132]

private theorem case_123 : allClosed 17 (5, 7) [(0, 0)] [(29, (1, 0))] = true := by
  simp [allClosed, case_123_child]

private theorem case_113_child : canExtend 18 31 (5, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 31 (5, 7) [(0, 0)] =
      [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3)), (22, (2, 1)), (23, (5, 0)), (24, (6, 0))] ++
      [(24, (4, 0)), (24, (0, 2))] ++
      [(25, (1, 1))] ++
      [(26, (7, 0)), (26, (3, 0))] ++
      [(27, (2, 0))] ++
      [(28, (0, 1))] ++
      [(29, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_114, case_115, case_116, case_119, case_120, case_122, case_123]

private theorem case_113 : allClosed 18 (0, 0) [] [(31, (5, 7))] = true := by
  simp [allClosed, case_113_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_134 : allClosed 17 (6, 7) [(0, 0)] [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0)), (24, (1, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_135 : allClosed 17 (6, 7) [(0, 0)] [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_136 : allClosed 17 (6, 7) [(0, 0)] [(27, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_138 : allClosed 16 (1, 1) [(6, 7), (0, 0)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_139 : allClosed 16 (1, 1) [(6, 7), (0, 0)] [(25, (7, 5))] = true := by
  decide +kernel

private theorem case_137_child : canExtend 17 28 (1, 1) [(6, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 28 (1, 1) [(6, 7), (0, 0)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6))] ++
      [(25, (7, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_138, case_139]

private theorem case_137 : allClosed 17 (6, 7) [(0, 0)] [(28, (1, 1))] = true := by
  simp [allClosed, case_137_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_140 : allClosed 17 (6, 7) [(0, 0)] [(28, (0, 2)), (29, (2, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_141 : allClosed 17 (6, 7) [(0, 0)] [(30, (0, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_143 : allClosed 16 (1, 0) [(6, 7), (0, 0)] [(17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5)), (25, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_144 : allClosed 16 (1, 0) [(6, 7), (0, 0)] [(28, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_145 : allClosed 16 (1, 0) [(6, 7), (0, 0)] [(28, (7, 5)), (30, (7, 6))] = true := by
  decide +kernel

private theorem case_142_child : canExtend 17 31 (1, 0) [(6, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 31 (1, 0) [(6, 7), (0, 0)] =
      [(17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (5, 5)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5)), (25, (7, 4))] ++
      [(28, (6, 6))] ++
      [(28, (7, 5)), (30, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_143, case_144, case_145]

private theorem case_142 : allClosed 17 (6, 7) [(0, 0)] [(31, (1, 0))] = true := by
  simp [allClosed, case_142_child]

private theorem case_133_child : canExtend 18 32 (6, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 32 (6, 7) [(0, 0)] =
      [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0)), (24, (1, 2))] ++
      [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] ++
      [(27, (3, 0))] ++
      [(28, (1, 1))] ++
      [(28, (0, 2)), (29, (2, 0))] ++
      [(30, (0, 1))] ++
      [(31, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_134, case_135, case_136, case_137, case_140, case_141, case_142]

private theorem case_133 : allClosed 18 (0, 0) [] [(32, (6, 7))] = true := by
  simp [allClosed, case_133_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_147 : allClosed 17 (7, 7) [(0, 0)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_148 : allClosed 17 (7, 7) [(0, 0)] [(28, (2, 1)), (28, (1, 2)), (29, (3, 0)), (29, (0, 3)), (30, (1, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_149 : allClosed 17 (7, 7) [(0, 0)] [(31, (2, 0)), (31, (0, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_151 : allClosed 16 (1, 0) [(7, 7), (0, 0)] [(17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5)), (25, (7, 4)), (28, (7, 5)), (30, (7, 6))] = true := by
  decide +kernel

private theorem case_150_child : canExtend 17 32 (1, 0) [(7, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 32 (1, 0) [(7, 7), (0, 0)] =
      [(17, (6, 3)), (18, (7, 0)), (19, (7, 1)), (20, (7, 2)), (21, (6, 4)), (22, (7, 3)), (24, (6, 5)), (25, (7, 4)), (28, (7, 5)), (30, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_151]

private theorem case_150 : allClosed 17 (7, 7) [(0, 0)] [(32, (1, 0))] = true := by
  simp [allClosed, case_150_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_153 : allClosed 16 (0, 1) [(7, 7), (0, 0)] [(17, (3, 6)), (18, (0, 7)), (19, (1, 7)), (20, (2, 7)), (21, (4, 6)), (22, (3, 7)), (24, (5, 6)), (25, (4, 7)), (28, (5, 7)), (30, (6, 7))] = true := by
  decide +kernel

private theorem case_152_child : canExtend 17 32 (0, 1) [(7, 7), (0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 32 (0, 1) [(7, 7), (0, 0)] =
      [(17, (3, 6)), (18, (0, 7)), (19, (1, 7)), (20, (2, 7)), (21, (4, 6)), (22, (3, 7)), (24, (5, 6)), (25, (4, 7)), (28, (5, 7)), (30, (6, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_153]

private theorem case_152 : allClosed 17 (7, 7) [(0, 0)] [(32, (0, 1))] = true := by
  simp [allClosed, case_152_child]

private theorem case_146_child : canExtend 18 33 (7, 7) [(0, 0)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 33 (7, 7) [(0, 0)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] ++
      [(28, (2, 1)), (28, (1, 2)), (29, (3, 0)), (29, (0, 3)), (30, (1, 1))] ++
      [(31, (2, 0)), (31, (0, 2))] ++
      [(32, (1, 0))] ++
      [(32, (0, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_147, case_148, case_149, case_150, case_152]

private theorem case_146 : allClosed 18 (0, 0) [] [(33, (7, 7))] = true := by
  simp [allClosed, case_146_child]

private theorem from_0_0 : canStart 19 34 (0, 0) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (0, 0) =
      [(19, (1, 6)), (20, (2, 6)), (21, (4, 5))] ++
      [(22, (3, 6))] ++
      [(23, (0, 7))] ++
      [(24, (1, 7))] ++
      [(24, (5, 5))] ++
      [(25, (4, 6))] ++
      [(26, (2, 7))] ++
      [(27, (3, 7))] ++
      [(28, (5, 6))] ++
      [(29, (4, 7))] ++
      [(30, (6, 6))] ++
      [(31, (5, 7))] ++
      [(32, (6, 7))] ++
      [(33, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_1, case_2, case_3, case_18, case_40, case_41, case_42, case_66, case_86, case_89, case_110, case_113, case_133, case_146]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_154 : allClosed 18 (0, 1) [] [(19, (1, 7)), (19, (6, 2)), (19, (6, 0)), (20, (2, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_155 : allClosed 18 (0, 1) [] [(20, (6, 3)), (21, (4, 6)), (21, (5, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_157 : allClosed 17 (3, 7) [(0, 1)] [(18, (3, 1)), (19, (4, 1)), (19, (2, 1)), (20, (5, 1)), (20, (1, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_158 : allClosed 17 (3, 7) [(0, 1)] [(21, (7, 2))] = true := by
  decide +kernel

private theorem case_156_child : canExtend 18 22 (3, 7) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 22 (3, 7) [(0, 1)] =
      [(18, (3, 1)), (19, (4, 1)), (19, (2, 1)), (20, (5, 1)), (20, (1, 1))] ++
      [(21, (7, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_157, case_158]

private theorem case_156 : allClosed 18 (0, 1) [] [(22, (3, 7))] = true := by
  simp [allClosed, case_156_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_159 : allClosed 18 (0, 1) [] [(22, (6, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_161 : allClosed 17 (7, 1) [(0, 1)] [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_162 : allClosed 17 (7, 1) [(0, 1)] [(22, (1, 4))] = true := by
  decide +kernel

private theorem case_160_child : canExtend 18 23 (7, 1) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 23 (7, 1) [(0, 1)] =
      [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7))] ++
      [(22, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_161, case_162]

private theorem case_160 : allClosed 18 (0, 1) [] [(23, (7, 1))] = true := by
  simp [allClosed, case_160_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_163 : allClosed 18 (0, 1) [] [(24, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_165 : allClosed 17 (7, 2) [(0, 1)] [(18, (1, 2)), (19, (1, 3)), (19, (1, 1)), (20, (1, 4)), (20, (1, 0)), (21, (3, 7)), (21, (2, 6)), (22, (1, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_167 : allClosed 16 (0, 2) [(7, 2), (0, 1)] [(17, (3, 7)), (17, (5, 5)), (18, (6, 2)), (19, (6, 3)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_168 : allClosed 16 (0, 2) [(7, 2), (0, 1)] [(22, (6, 5))] = true := by
  decide +kernel

private theorem case_166_child : canExtend 17 23 (0, 2) [(7, 2), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (0, 2) [(7, 2), (0, 1)] =
      [(17, (3, 7)), (17, (5, 5)), (18, (6, 2)), (19, (6, 3)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6))] ++
      [(22, (6, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_167, case_168]

private theorem case_166 : allClosed 17 (7, 2) [(0, 1)] [(23, (0, 2))] = true := by
  simp [allClosed, case_166_child]

private theorem case_164_child : canExtend 18 24 (7, 2) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 24 (7, 2) [(0, 1)] =
      [(18, (1, 2)), (19, (1, 3)), (19, (1, 1)), (20, (1, 4)), (20, (1, 0)), (21, (3, 7)), (21, (2, 6)), (22, (1, 5))] ++
      [(23, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_165, case_166]

private theorem case_164 : allClosed 18 (0, 1) [] [(24, (7, 2))] = true := by
  simp [allClosed, case_164_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_170 : allClosed 17 (7, 0) [(0, 1)] [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_172 : allClosed 16 (1, 2) [(7, 0), (0, 1)] [(17, (4, 7)), (17, (6, 5)), (18, (7, 2)), (19, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_174 : allClosed 15 (7, 1) [(1, 2), (7, 0), (0, 1)] [(16, (3, 5)), (17, (4, 6)), (17, (2, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_176 : allClosed 14 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 1)] [(15, (5, 2)), (15, (2, 5)), (16, (3, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_177 : allClosed 14 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 1)] [(17, (4, 2)), (17, (2, 4))] = true := by
  decide +kernel

private theorem case_175_child : canExtend 15 18 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 18 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 1)] =
      [(15, (5, 2)), (15, (2, 5)), (16, (3, 3))] ++
      [(17, (4, 2)), (17, (2, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_176, case_177]

private theorem case_175 : allClosed 15 (7, 1) [(1, 2), (7, 0), (0, 1)] [(18, (7, 7))] = true := by
  simp [allClosed, case_175_child]

private theorem case_173_child : canExtend 16 19 (7, 1) [(1, 2), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 19 (7, 1) [(1, 2), (7, 0), (0, 1)] =
      [(16, (3, 5)), (17, (4, 6)), (17, (2, 4))] ++
      [(18, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_174, case_175]

private theorem case_173 : allClosed 16 (1, 2) [(7, 0), (0, 1)] [(19, (7, 1))] = true := by
  simp [allClosed, case_173_child]

private theorem case_171_child : canExtend 17 20 (1, 2) [(7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 20 (1, 2) [(7, 0), (0, 1)] =
      [(17, (4, 7)), (17, (6, 5)), (18, (7, 2)), (19, (7, 3))] ++
      [(19, (7, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_172, case_173]

private theorem case_171 : allClosed 17 (7, 0) [(0, 1)] [(20, (1, 2))] = true := by
  simp [allClosed, case_171_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_178 : allClosed 17 (7, 0) [(0, 1)] [(21, (3, 5)), (21, (2, 4)), (22, (4, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_180 : allClosed 16 (1, 3) [(7, 0), (0, 1)] [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_181 : allClosed 16 (1, 3) [(7, 0), (0, 1)] [(20, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_182 : allClosed 16 (1, 3) [(7, 0), (0, 1)] [(21, (6, 7))] = true := by
  decide +kernel

private theorem case_179_child : canExtend 17 22 (1, 3) [(7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (1, 3) [(7, 0), (0, 1)] =
      [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] ++
      [(20, (7, 1))] ++
      [(21, (6, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_180, case_181, case_182]

private theorem case_179 : allClosed 17 (7, 0) [(0, 1)] [(22, (1, 3))] = true := by
  simp [allClosed, case_179_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_184 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_185 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(19, (6, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_186 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(19, (1, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_188 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 1)] [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_190 : allClosed 14 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 1)] [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_192 : allClosed 13 (0, 7) [(6, 7), (5, 1), (7, 7), (7, 0), (0, 1)] [(14, (1, 2)), (14, (5, 6)), (15, (2, 2)), (15, (5, 5)), (16, (4, 3)), (17, (3, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_193 : allClosed 13 (0, 7) [(6, 7), (5, 1), (7, 7), (7, 0), (0, 1)] [(17, (5, 4))] = true := by
  decide +kernel

private theorem case_191_child : canExtend 14 18 (0, 7) [(6, 7), (5, 1), (7, 7), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 14 18 (0, 7) [(6, 7), (5, 1), (7, 7), (7, 0), (0, 1)] =
      [(14, (1, 2)), (14, (5, 6)), (15, (2, 2)), (15, (5, 5)), (16, (4, 3)), (17, (3, 2))] ++
      [(17, (5, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_192, case_193]

private theorem case_191 : allClosed 14 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 1)] [(18, (0, 7))] = true := by
  simp [allClosed, case_191_child]

private theorem case_189_child : canExtend 15 19 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 19 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 1)] =
      [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] ++
      [(18, (0, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_190, case_191]

private theorem case_189 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 1)] [(19, (6, 7))] = true := by
  simp [allClosed, case_189_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_194 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 1)] [(19, (4, 7))] = true := by
  decide +kernel

private theorem case_187_child : canExtend 16 20 (5, 1) [(7, 7), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 20 (5, 1) [(7, 7), (7, 0), (0, 1)] =
      [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] ++
      [(19, (6, 7))] ++
      [(19, (4, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_188, case_189, case_194]

private theorem case_187 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(20, (5, 1))] = true := by
  simp [allClosed, case_187_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_195 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(20, (1, 5)), (21, (3, 2)), (21, (2, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_197 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 1)] [(16, (0, 5)), (17, (1, 6)), (18, (4, 7)), (19, (5, 7)), (19, (3, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_199 : allClosed 14 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 1)] [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_200 : allClosed 14 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 1)] [(18, (0, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_201 : allClosed 14 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 1)] [(19, (0, 6))] = true := by
  decide +kernel

private theorem case_198_child : canExtend 15 20 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 20 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 1)] =
      [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] ++
      [(18, (0, 7))] ++
      [(19, (0, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_199, case_200, case_201]

private theorem case_198 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 1)] [(20, (6, 7))] = true := by
  simp [allClosed, case_198_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_202 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 1)] [(20, (2, 7)), (21, (0, 6))] = true := by
  decide +kernel

private theorem case_196_child : canExtend 16 22 (4, 1) [(7, 7), (7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 1) [(7, 7), (7, 0), (0, 1)] =
      [(16, (0, 5)), (17, (1, 6)), (18, (4, 7)), (19, (5, 7)), (19, (3, 7))] ++
      [(20, (6, 7))] ++
      [(20, (2, 7)), (21, (0, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_197, case_198, case_202]

private theorem case_196 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(22, (4, 1))] = true := by
  simp [allClosed, case_196_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_203 : allClosed 16 (7, 7) [(7, 0), (0, 1)] [(22, (1, 4))] = true := by
  decide +kernel

private theorem case_183_child : canExtend 17 23 (7, 7) [(7, 0), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (7, 7) [(7, 0), (0, 1)] =
      [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7))] ++
      [(19, (6, 1))] ++
      [(19, (1, 6))] ++
      [(20, (5, 1))] ++
      [(20, (1, 5)), (21, (3, 2)), (21, (2, 3))] ++
      [(22, (4, 1))] ++
      [(22, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_184, case_185, case_186, case_187, case_195, case_196, case_203]

private theorem case_183 : allClosed 17 (7, 0) [(0, 1)] [(23, (7, 7))] = true := by
  simp [allClosed, case_183_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_204 : allClosed 17 (7, 0) [(0, 1)] [(23, (0, 0))] = true := by
  decide +kernel

private theorem case_169_child : canExtend 18 24 (7, 0) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 24 (7, 0) [(0, 1)] =
      [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6))] ++
      [(20, (1, 2))] ++
      [(21, (3, 5)), (21, (2, 4)), (22, (4, 6))] ++
      [(22, (1, 3))] ++
      [(23, (7, 7))] ++
      [(23, (0, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_170, case_171, case_178, case_179, case_183, case_204]

private theorem case_169 : allClosed 18 (0, 1) [] [(24, (7, 0))] = true := by
  simp [allClosed, case_169_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_206 : allClosed 17 (4, 7) [(0, 1)] [(18, (4, 1)), (19, (5, 1)), (19, (3, 1)), (20, (6, 1)), (20, (2, 1)), (21, (0, 2)), (22, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_208 : allClosed 16 (1, 1) [(4, 7), (0, 1)] [(17, (4, 6)), (17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_209 : allClosed 16 (1, 1) [(4, 7), (0, 1)] [(21, (5, 6)), (21, (6, 5))] = true := by
  decide +kernel

private theorem case_207_child : canExtend 17 22 (1, 1) [(4, 7), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (1, 1) [(4, 7), (0, 1)] =
      [(17, (4, 6)), (17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] ++
      [(21, (5, 6)), (21, (6, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_208, case_209]

private theorem case_207 : allClosed 17 (4, 7) [(0, 1)] [(22, (1, 1))] = true := by
  simp [allClosed, case_207_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_210 : allClosed 17 (4, 7) [(0, 1)] [(23, (4, 0)), (24, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_211 : allClosed 17 (4, 7) [(0, 1)] [(24, (3, 0))] = true := by
  decide +kernel

private theorem case_205_child : canExtend 18 25 (4, 7) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 25 (4, 7) [(0, 1)] =
      [(18, (4, 1)), (19, (5, 1)), (19, (3, 1)), (20, (6, 1)), (20, (2, 1)), (21, (0, 2)), (22, (7, 1))] ++
      [(22, (1, 1))] ++
      [(23, (4, 0)), (24, (5, 0))] ++
      [(24, (3, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_206, case_207, case_210, case_211]

private theorem case_205 : allClosed 18 (0, 1) [] [(25, (4, 7))] = true := by
  simp [allClosed, case_205_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_212 : allClosed 18 (0, 1) [] [(25, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_214 : allClosed 17 (7, 3) [(0, 1)] [(18, (1, 3)), (19, (1, 4)), (19, (1, 2)), (20, (1, 5)), (20, (1, 1)), (21, (2, 7)), (22, (1, 6)), (22, (1, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_215 : allClosed 17 (7, 3) [(0, 1)] [(23, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_216 : allClosed 17 (7, 3) [(0, 1)] [(24, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_218 : allClosed 16 (0, 2) [(7, 3), (0, 1)] [(17, (3, 7)), (17, (5, 5)), (19, (6, 3)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_219 : allClosed 16 (0, 2) [(7, 3), (0, 1)] [(22, (6, 5))] = true := by
  decide +kernel

private theorem case_217_child : canExtend 17 24 (0, 2) [(7, 3), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (0, 2) [(7, 3), (0, 1)] =
      [(17, (3, 7)), (17, (5, 5)), (19, (6, 3)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6))] ++
      [(22, (6, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_218, case_219]

private theorem case_217 : allClosed 17 (7, 3) [(0, 1)] [(24, (0, 2))] = true := by
  simp [allClosed, case_217_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_220 : allClosed 17 (7, 3) [(0, 1)] [(25, (1, 7))] = true := by
  decide +kernel

private theorem case_213_child : canExtend 18 26 (7, 3) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (7, 3) [(0, 1)] =
      [(18, (1, 3)), (19, (1, 4)), (19, (1, 2)), (20, (1, 5)), (20, (1, 1)), (21, (2, 7)), (22, (1, 6)), (22, (1, 0))] ++
      [(23, (0, 3))] ++
      [(24, (0, 4))] ++
      [(24, (0, 2))] ++
      [(25, (1, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_214, case_215, case_216, case_217, case_220]

private theorem case_213 : allClosed 18 (0, 1) [] [(26, (7, 3))] = true := by
  simp [allClosed, case_213_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_222 : allClosed 17 (7, 4) [(0, 1)] [(18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2)), (21, (2, 0)), (22, (1, 7)), (22, (1, 1)), (23, (0, 4)), (24, (0, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_223 : allClosed 17 (7, 4) [(0, 1)] [(24, (0, 3)), (25, (1, 0)), (26, (0, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_225 : allClosed 16 (0, 2) [(7, 4), (0, 1)] [(17, (3, 7)), (17, (5, 5)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6)), (22, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_226 : allClosed 16 (0, 2) [(7, 4), (0, 1)] [(24, (5, 7)), (25, (6, 6))] = true := by
  decide +kernel

private theorem case_224_child : canExtend 17 26 (0, 2) [(7, 4), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 26 (0, 2) [(7, 4), (0, 1)] =
      [(17, (3, 7)), (17, (5, 5)), (20, (6, 4)), (21, (4, 7)), (21, (5, 6)), (22, (6, 5))] ++
      [(24, (5, 7)), (25, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_225, case_226]

private theorem case_224 : allClosed 17 (7, 4) [(0, 1)] [(26, (0, 2))] = true := by
  simp [allClosed, case_224_child]

private theorem case_221_child : canExtend 18 27 (7, 4) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 27 (7, 4) [(0, 1)] =
      [(18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2)), (21, (2, 0)), (22, (1, 7)), (22, (1, 1)), (23, (0, 4)), (24, (0, 5))] ++
      [(24, (0, 3)), (25, (1, 0)), (26, (0, 6))] ++
      [(26, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_222, case_223, case_224]

private theorem case_221 : allClosed 18 (0, 1) [] [(27, (7, 4))] = true := by
  simp [allClosed, case_221_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_228 : allClosed 17 (5, 7) [(0, 1)] [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_229 : allClosed 17 (5, 7) [(0, 1)] [(22, (2, 1)), (23, (5, 0)), (24, (6, 0)), (24, (4, 0)), (24, (0, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_231 : allClosed 16 (1, 1) [(5, 7), (0, 1)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_232 : allClosed 16 (1, 1) [(5, 7), (0, 1)] [(21, (5, 6)), (21, (6, 5)), (22, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_233 : allClosed 16 (1, 1) [(5, 7), (0, 1)] [(24, (6, 6))] = true := by
  decide +kernel

private theorem case_230_child : canExtend 17 25 (1, 1) [(5, 7), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 25 (1, 1) [(5, 7), (0, 1)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3))] ++
      [(21, (5, 6)), (21, (6, 5)), (22, (7, 4))] ++
      [(24, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_231, case_232, case_233]

private theorem case_230 : allClosed 17 (5, 7) [(0, 1)] [(25, (1, 1))] = true := by
  simp [allClosed, case_230_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_234 : allClosed 17 (5, 7) [(0, 1)] [(26, (7, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_235 : allClosed 17 (5, 7) [(0, 1)] [(26, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_237 : allClosed 16 (2, 0) [(5, 7), (0, 1)] [(17, (5, 5)), (17, (7, 3)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6)), (24, (7, 5)), (25, (6, 6))] = true := by
  decide +kernel

private theorem case_236_child : canExtend 17 27 (2, 0) [(5, 7), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 27 (2, 0) [(5, 7), (0, 1)] =
      [(17, (5, 5)), (17, (7, 3)), (21, (6, 5)), (21, (7, 4)), (22, (5, 6)), (24, (7, 5)), (25, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_237]

private theorem case_236 : allClosed 17 (5, 7) [(0, 1)] [(27, (2, 0))] = true := by
  simp [allClosed, case_236_child]

private theorem case_227_child : canExtend 18 28 (5, 7) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (5, 7) [(0, 1)] =
      [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3))] ++
      [(22, (2, 1)), (23, (5, 0)), (24, (6, 0)), (24, (4, 0)), (24, (0, 2))] ++
      [(25, (1, 1))] ++
      [(26, (7, 0))] ++
      [(26, (3, 0))] ++
      [(27, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_228, case_229, case_230, case_234, case_235, case_236]

private theorem case_227 : allClosed 18 (0, 1) [] [(28, (5, 7))] = true := by
  simp [allClosed, case_227_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_239 : allClosed 17 (6, 6) [(0, 1)] [(18, (6, 0)), (18, (0, 6)), (19, (7, 0)), (19, (5, 0)), (19, (0, 7)), (19, (0, 5)), (20, (4, 0)), (20, (0, 4)), (21, (2, 1)), (21, (1, 2)), (22, (3, 0)), (22, (0, 3)), (24, (1, 1)), (25, (2, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_240 : allClosed 17 (6, 6) [(0, 1)] [(25, (0, 2))] = true := by
  decide +kernel

private theorem case_238_child : canExtend 18 28 (6, 6) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (6, 6) [(0, 1)] =
      [(18, (6, 0)), (18, (0, 6)), (19, (7, 0)), (19, (5, 0)), (19, (0, 7)), (19, (0, 5)), (20, (4, 0)), (20, (0, 4)), (21, (2, 1)), (21, (1, 2)), (22, (3, 0)), (22, (0, 3)), (24, (1, 1)), (25, (2, 0))] ++
      [(25, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_239, case_240]

private theorem case_238 : allClosed 18 (0, 1) [] [(28, (6, 6))] = true := by
  simp [allClosed, case_238_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_242 : allClosed 17 (7, 5) [(0, 1)] [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_243 : allClosed 17 (7, 5) [(0, 1)] [(25, (1, 1)), (26, (0, 7)), (26, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_245 : allClosed 16 (0, 2) [(7, 5), (0, 1)] [(17, (3, 7)), (17, (5, 5)), (21, (4, 7)), (21, (5, 6)), (22, (6, 5)), (24, (5, 7)), (25, (6, 6))] = true := by
  decide +kernel

private theorem case_244_child : canExtend 17 27 (0, 2) [(7, 5), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 27 (0, 2) [(7, 5), (0, 1)] =
      [(17, (3, 7)), (17, (5, 5)), (21, (4, 7)), (21, (5, 6)), (22, (6, 5)), (24, (5, 7)), (25, (6, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_245]

private theorem case_244 : allClosed 17 (7, 5) [(0, 1)] [(27, (0, 2))] = true := by
  simp [allClosed, case_244_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_246 : allClosed 17 (7, 5) [(0, 1)] [(28, (1, 0))] = true := by
  decide +kernel

private theorem case_241_child : canExtend 18 29 (7, 5) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 29 (7, 5) [(0, 1)] =
      [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] ++
      [(25, (1, 1)), (26, (0, 7)), (26, (0, 3))] ++
      [(27, (0, 2))] ++
      [(28, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_242, case_243, case_244, case_246]

private theorem case_241 : allClosed 18 (0, 1) [] [(29, (7, 5))] = true := by
  simp [allClosed, case_241_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_248 : allClosed 17 (6, 7) [(0, 1)] [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0)), (24, (1, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_249 : allClosed 17 (6, 7) [(0, 1)] [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_250 : allClosed 17 (6, 7) [(0, 1)] [(27, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_252 : allClosed 16 (1, 1) [(6, 7), (0, 1)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_253 : allClosed 16 (1, 1) [(6, 7), (0, 1)] [(24, (6, 6)), (25, (7, 5))] = true := by
  decide +kernel

private theorem case_251_child : canExtend 17 28 (1, 1) [(6, 7), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 28 (1, 1) [(6, 7), (0, 1)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4))] ++
      [(24, (6, 6)), (25, (7, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_252, case_253]

private theorem case_251 : allClosed 17 (6, 7) [(0, 1)] [(28, (1, 1))] = true := by
  simp [allClosed, case_251_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_254 : allClosed 17 (6, 7) [(0, 1)] [(28, (0, 2)), (29, (2, 0))] = true := by
  decide +kernel

private theorem case_247_child : canExtend 18 30 (6, 7) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 30 (6, 7) [(0, 1)] =
      [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0)), (24, (1, 2))] ++
      [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] ++
      [(27, (3, 0))] ++
      [(28, (1, 1))] ++
      [(28, (0, 2)), (29, (2, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_248, case_249, case_250, case_251, case_254]

private theorem case_247 : allClosed 18 (0, 1) [] [(30, (6, 7))] = true := by
  simp [allClosed, case_247_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_256 : allClosed 17 (7, 6) [(0, 1)] [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_257 : allClosed 17 (7, 6) [(0, 1)] [(25, (1, 2)), (26, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_258 : allClosed 17 (7, 6) [(0, 1)] [(27, (0, 3)), (28, (2, 0)), (28, (1, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_259 : allClosed 17 (7, 6) [(0, 1)] [(29, (0, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_260 : allClosed 17 (7, 6) [(0, 1)] [(30, (1, 0))] = true := by
  decide +kernel

private theorem case_255_child : canExtend 18 31 (7, 6) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 31 (7, 6) [(0, 1)] =
      [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] ++
      [(25, (1, 2)), (26, (0, 4))] ++
      [(27, (0, 3)), (28, (2, 0)), (28, (1, 1))] ++
      [(29, (0, 2))] ++
      [(30, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_256, case_257, case_258, case_259, case_260]

private theorem case_255 : allClosed 18 (0, 1) [] [(31, (7, 6))] = true := by
  simp [allClosed, case_255_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_262 : allClosed 17 (7, 7) [(0, 1)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_263 : allClosed 17 (7, 7) [(0, 1)] [(26, (0, 5)), (27, (4, 0)), (27, (0, 4)), (28, (2, 1)), (28, (1, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_264 : allClosed 17 (7, 7) [(0, 1)] [(29, (3, 0)), (29, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_266 : allClosed 16 (1, 1) [(7, 7), (0, 1)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6)), (25, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_267 : allClosed 16 (1, 1) [(7, 7), (0, 1)] [(28, (7, 6))] = true := by
  decide +kernel

private theorem case_265_child : canExtend 17 30 (1, 1) [(7, 7), (0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 30 (1, 1) [(7, 7), (0, 1)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6)), (25, (7, 5))] ++
      [(28, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_266, case_267]

private theorem case_265 : allClosed 17 (7, 7) [(0, 1)] [(30, (1, 1))] = true := by
  simp [allClosed, case_265_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_268 : allClosed 17 (7, 7) [(0, 1)] [(31, (2, 0)), (31, (0, 2))] = true := by
  decide +kernel

private theorem case_261_child : canExtend 18 32 (7, 7) [(0, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 32 (7, 7) [(0, 1)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0))] ++
      [(26, (0, 5)), (27, (4, 0)), (27, (0, 4)), (28, (2, 1)), (28, (1, 2))] ++
      [(29, (3, 0)), (29, (0, 3))] ++
      [(30, (1, 1))] ++
      [(31, (2, 0)), (31, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_262, case_263, case_264, case_265, case_268]

private theorem case_261 : allClosed 18 (0, 1) [] [(32, (7, 7))] = true := by
  simp [allClosed, case_261_child]

private theorem from_0_1 : canStart 19 34 (0, 1) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (0, 1) =
      [(19, (1, 7)), (19, (6, 2)), (19, (6, 0)), (20, (2, 7))] ++
      [(20, (6, 3)), (21, (4, 6)), (21, (5, 5))] ++
      [(22, (3, 7))] ++
      [(22, (6, 4))] ++
      [(23, (7, 1))] ++
      [(24, (5, 6))] ++
      [(24, (7, 2))] ++
      [(24, (7, 0))] ++
      [(25, (4, 7))] ++
      [(25, (6, 5))] ++
      [(26, (7, 3))] ++
      [(27, (7, 4))] ++
      [(28, (5, 7))] ++
      [(28, (6, 6))] ++
      [(29, (7, 5))] ++
      [(30, (6, 7))] ++
      [(31, (7, 6))] ++
      [(32, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_154, case_155, case_156, case_159, case_160, case_163, case_164, case_169, case_205, case_212, case_213, case_221, case_227, case_238, case_241, case_247, case_255, case_261]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_269 : allClosed 18 (1, 1) [] [(19, (2, 7)), (19, (0, 7)), (20, (3, 7)), (21, (5, 6)), (22, (4, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_270 : allClosed 18 (1, 1) [] [(24, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_272 : allClosed 17 (5, 7) [(1, 1)] [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3)), (22, (2, 1)), (23, (5, 0)), (24, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_273 : allClosed 17 (5, 7) [(1, 1)] [(24, (4, 0)), (24, (0, 2))] = true := by
  decide +kernel

private theorem case_271_child : canExtend 18 25 (5, 7) [(1, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 25 (5, 7) [(1, 1)] =
      [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3)), (22, (2, 1)), (23, (5, 0)), (24, (6, 0))] ++
      [(24, (4, 0)), (24, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_272, case_273]

private theorem case_271 : allClosed 18 (1, 1) [] [(25, (5, 7))] = true := by
  simp [allClosed, case_271_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_275 : allClosed 17 (6, 7) [(1, 1)] [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_276 : allClosed 17 (6, 7) [(1, 1)] [(24, (1, 2)), (25, (2, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_277 : allClosed 17 (6, 7) [(1, 1)] [(25, (0, 3)), (26, (4, 0)), (27, (3, 0))] = true := by
  decide +kernel

private theorem case_274_child : canExtend 18 28 (6, 7) [(1, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (6, 7) [(1, 1)] =
      [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0)), (24, (7, 0)), (24, (5, 0))] ++
      [(24, (1, 2)), (25, (2, 1))] ++
      [(25, (0, 3)), (26, (4, 0)), (27, (3, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_275, case_276, case_277]

private theorem case_274 : allClosed 18 (1, 1) [] [(28, (6, 7))] = true := by
  simp [allClosed, case_274_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_279 : allClosed 17 (7, 7) [(1, 1)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_280 : allClosed 17 (7, 7) [(1, 1)] [(27, (4, 0)), (27, (0, 4)), (28, (2, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_281 : allClosed 17 (7, 7) [(1, 1)] [(28, (1, 2)), (29, (3, 0)), (29, (0, 3))] = true := by
  decide +kernel

private theorem case_278_child : canExtend 18 30 (7, 7) [(1, 1)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 30 (7, 7) [(1, 1)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5))] ++
      [(27, (4, 0)), (27, (0, 4)), (28, (2, 1))] ++
      [(28, (1, 2)), (29, (3, 0)), (29, (0, 3))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_279, case_280, case_281]

private theorem case_278 : allClosed 18 (1, 1) [] [(30, (7, 7))] = true := by
  simp [allClosed, case_278_child]

private theorem from_1_1 : canStart 19 34 (1, 1) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (1, 1) =
      [(19, (2, 7)), (19, (0, 7)), (20, (3, 7)), (21, (5, 6)), (22, (4, 7))] ++
      [(24, (6, 6))] ++
      [(25, (5, 7))] ++
      [(28, (6, 7))] ++
      [(30, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_269, case_270, case_271, case_274, case_278]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_282 : allClosed 18 (0, 2) [] [(19, (6, 3)), (19, (6, 1)), (20, (6, 4)), (20, (6, 0)), (21, (4, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_283 : allClosed 18 (0, 2) [] [(21, (5, 6)), (22, (6, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_284 : allClosed 18 (0, 2) [] [(23, (7, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_286 : allClosed 17 (5, 7) [(0, 2)] [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_287 : allClosed 17 (5, 7) [(0, 2)] [(22, (2, 1)), (23, (5, 0))] = true := by
  decide +kernel

private theorem case_285_child : canExtend 18 24 (5, 7) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 24 (5, 7) [(0, 2)] =
      [(18, (5, 1)), (19, (6, 1)), (19, (4, 1)), (20, (7, 1)), (20, (3, 1)), (21, (1, 2)), (21, (0, 3))] ++
      [(22, (2, 1)), (23, (5, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_286, case_287]

private theorem case_285 : allClosed 18 (0, 2) [] [(24, (5, 7))] = true := by
  simp [allClosed, case_285_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_288 : allClosed 18 (0, 2) [] [(24, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_290 : allClosed 17 (7, 1) [(0, 2)] [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_291 : allClosed 17 (7, 1) [(0, 2)] [(22, (1, 4)), (23, (0, 1))] = true := by
  decide +kernel

private theorem case_289_child : canExtend 18 24 (7, 1) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 24 (7, 1) [(0, 2)] =
      [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7))] ++
      [(22, (1, 4)), (23, (0, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_290, case_291]

private theorem case_289 : allClosed 18 (0, 2) [] [(24, (7, 1))] = true := by
  simp [allClosed, case_289_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_292 : allClosed 18 (0, 2) [] [(25, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_294 : allClosed 17 (7, 4) [(0, 2)] [(18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2)), (21, (2, 0)), (22, (1, 7)), (22, (1, 1)), (23, (0, 4)), (24, (0, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_295 : allClosed 17 (7, 4) [(0, 2)] [(24, (0, 3)), (25, (1, 0))] = true := by
  decide +kernel

private theorem case_293_child : canExtend 18 26 (7, 4) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (7, 4) [(0, 2)] =
      [(18, (1, 4)), (19, (1, 5)), (19, (1, 3)), (20, (1, 6)), (20, (1, 2)), (21, (2, 0)), (22, (1, 7)), (22, (1, 1)), (23, (0, 4)), (24, (0, 5))] ++
      [(24, (0, 3)), (25, (1, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_294, case_295]

private theorem case_293 : allClosed 18 (0, 2) [] [(26, (7, 4))] = true := by
  simp [allClosed, case_293_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_297 : allClosed 17 (7, 0) [(0, 2)] [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_299 : allClosed 16 (1, 2) [(7, 0), (0, 2)] [(17, (4, 7)), (17, (6, 5)), (18, (7, 2)), (19, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_301 : allClosed 15 (7, 1) [(1, 2), (7, 0), (0, 2)] [(16, (3, 5)), (17, (4, 6)), (17, (2, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_303 : allClosed 14 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 2)] [(15, (5, 2)), (15, (2, 5)), (16, (3, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_304 : allClosed 14 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 2)] [(17, (4, 2)), (17, (2, 4))] = true := by
  decide +kernel

private theorem case_302_child : canExtend 15 18 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 18 (7, 7) [(7, 1), (1, 2), (7, 0), (0, 2)] =
      [(15, (5, 2)), (15, (2, 5)), (16, (3, 3))] ++
      [(17, (4, 2)), (17, (2, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_303, case_304]

private theorem case_302 : allClosed 15 (7, 1) [(1, 2), (7, 0), (0, 2)] [(18, (7, 7))] = true := by
  simp [allClosed, case_302_child]

private theorem case_300_child : canExtend 16 19 (7, 1) [(1, 2), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 19 (7, 1) [(1, 2), (7, 0), (0, 2)] =
      [(16, (3, 5)), (17, (4, 6)), (17, (2, 4))] ++
      [(18, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_301, case_302]

private theorem case_300 : allClosed 16 (1, 2) [(7, 0), (0, 2)] [(19, (7, 1))] = true := by
  simp [allClosed, case_300_child]

private theorem case_298_child : canExtend 17 20 (1, 2) [(7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 20 (1, 2) [(7, 0), (0, 2)] =
      [(17, (4, 7)), (17, (6, 5)), (18, (7, 2)), (19, (7, 3))] ++
      [(19, (7, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_299, case_300]

private theorem case_298 : allClosed 17 (7, 0) [(0, 2)] [(20, (1, 2))] = true := by
  simp [allClosed, case_298_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_305 : allClosed 17 (7, 0) [(0, 2)] [(21, (3, 5)), (21, (2, 4)), (22, (4, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_307 : allClosed 16 (1, 3) [(7, 0), (0, 2)] [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_308 : allClosed 16 (1, 3) [(7, 0), (0, 2)] [(20, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_309 : allClosed 16 (1, 3) [(7, 0), (0, 2)] [(21, (6, 7))] = true := by
  decide +kernel

private theorem case_306_child : canExtend 17 22 (1, 3) [(7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (1, 3) [(7, 0), (0, 2)] =
      [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] ++
      [(20, (7, 1))] ++
      [(21, (6, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_307, case_308, case_309]

private theorem case_306 : allClosed 17 (7, 0) [(0, 2)] [(22, (1, 3))] = true := by
  simp [allClosed, case_306_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_311 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7)), (19, (6, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_312 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(19, (1, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_314 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 2)] [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_316 : allClosed 14 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 2)] [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_317 : allClosed 14 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 2)] [(18, (0, 7))] = true := by
  decide +kernel

private theorem case_315_child : canExtend 15 19 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 19 (6, 7) [(5, 1), (7, 7), (7, 0), (0, 2)] =
      [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] ++
      [(18, (0, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_316, case_317]

private theorem case_315 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 2)] [(19, (6, 7))] = true := by
  simp [allClosed, case_315_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_318 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 2)] [(19, (4, 7))] = true := by
  decide +kernel

private theorem case_313_child : canExtend 16 20 (5, 1) [(7, 7), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 20 (5, 1) [(7, 7), (7, 0), (0, 2)] =
      [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] ++
      [(19, (6, 7))] ++
      [(19, (4, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_314, case_315, case_318]

private theorem case_313 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(20, (5, 1))] = true := by
  simp [allClosed, case_313_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_319 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(20, (1, 5)), (21, (3, 2)), (21, (2, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_321 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 2)] [(16, (0, 5)), (17, (1, 6)), (18, (4, 7)), (19, (5, 7)), (19, (3, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_323 : allClosed 14 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 2)] [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_324 : allClosed 14 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 2)] [(18, (0, 7)), (19, (0, 6))] = true := by
  decide +kernel

private theorem case_322_child : canExtend 15 20 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 15 20 (6, 7) [(4, 1), (7, 7), (7, 0), (0, 2)] =
      [(15, (4, 2)), (15, (1, 5)), (16, (2, 3)), (17, (3, 2)), (17, (1, 4))] ++
      [(18, (0, 7)), (19, (0, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_323, case_324]

private theorem case_322 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 2)] [(20, (6, 7))] = true := by
  simp [allClosed, case_322_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_325 : allClosed 15 (4, 1) [(7, 7), (7, 0), (0, 2)] [(20, (2, 7)), (21, (0, 6))] = true := by
  decide +kernel

private theorem case_320_child : canExtend 16 22 (4, 1) [(7, 7), (7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 22 (4, 1) [(7, 7), (7, 0), (0, 2)] =
      [(16, (0, 5)), (17, (1, 6)), (18, (4, 7)), (19, (5, 7)), (19, (3, 7))] ++
      [(20, (6, 7))] ++
      [(20, (2, 7)), (21, (0, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_321, case_322, case_325]

private theorem case_320 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(22, (4, 1))] = true := by
  simp [allClosed, case_320_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_326 : allClosed 16 (7, 7) [(7, 0), (0, 2)] [(22, (1, 4))] = true := by
  decide +kernel

private theorem case_310_child : canExtend 17 23 (7, 7) [(7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (7, 7) [(7, 0), (0, 2)] =
      [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7)), (19, (6, 1))] ++
      [(19, (1, 6))] ++
      [(20, (5, 1))] ++
      [(20, (1, 5)), (21, (3, 2)), (21, (2, 3))] ++
      [(22, (4, 1))] ++
      [(22, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_311, case_312, case_313, case_319, case_320, case_326]

private theorem case_310 : allClosed 17 (7, 0) [(0, 2)] [(23, (7, 7))] = true := by
  simp [allClosed, case_310_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_327 : allClosed 17 (7, 0) [(0, 2)] [(23, (0, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_329 : allClosed 16 (6, 7) [(7, 0), (0, 2)] [(17, (3, 2)), (17, (1, 4)), (18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_330 : allClosed 16 (6, 7) [(7, 0), (0, 2)] [(20, (4, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_331 : allClosed 16 (6, 7) [(7, 0), (0, 2)] [(20, (0, 5)), (21, (2, 2)), (21, (1, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_332 : allClosed 16 (6, 7) [(7, 0), (0, 2)] [(22, (0, 4))] = true := by
  decide +kernel

private theorem case_328_child : canExtend 17 24 (6, 7) [(7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (6, 7) [(7, 0), (0, 2)] =
      [(17, (3, 2)), (17, (1, 4)), (18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6))] ++
      [(20, (4, 1))] ++
      [(20, (0, 5)), (21, (2, 2)), (21, (1, 3))] ++
      [(22, (0, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_329, case_330, case_331, case_332]

private theorem case_328 : allClosed 17 (7, 0) [(0, 2)] [(24, (6, 7))] = true := by
  simp [allClosed, case_328_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_333 : allClosed 17 (7, 0) [(0, 2)] [(24, (2, 5)), (24, (0, 1)), (25, (3, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_335 : allClosed 16 (1, 4) [(7, 0), (0, 2)] [(17, (6, 7)), (17, (6, 1)), (18, (7, 4)), (19, (7, 5)), (19, (7, 3)), (20, (7, 6)), (20, (7, 2)), (22, (7, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_336 : allClosed 16 (1, 4) [(7, 0), (0, 2)] [(22, (7, 1))] = true := by
  decide +kernel

private theorem case_334_child : canExtend 17 25 (1, 4) [(7, 0), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 25 (1, 4) [(7, 0), (0, 2)] =
      [(17, (6, 7)), (17, (6, 1)), (18, (7, 4)), (19, (7, 5)), (19, (7, 3)), (20, (7, 6)), (20, (7, 2)), (22, (7, 7))] ++
      [(22, (7, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_335, case_336]

private theorem case_334 : allClosed 17 (7, 0) [(0, 2)] [(25, (1, 4))] = true := by
  simp [allClosed, case_334_child]

private theorem case_296_child : canExtend 18 26 (7, 0) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (7, 0) [(0, 2)] =
      [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6))] ++
      [(20, (1, 2))] ++
      [(21, (3, 5)), (21, (2, 4)), (22, (4, 6))] ++
      [(22, (1, 3))] ++
      [(23, (7, 7))] ++
      [(23, (0, 0))] ++
      [(24, (6, 7))] ++
      [(24, (2, 5)), (24, (0, 1)), (25, (3, 6))] ++
      [(25, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_297, case_298, case_305, case_306, case_310, case_327, case_328, case_333, case_334]

private theorem case_296 : allClosed 18 (0, 2) [] [(26, (7, 0))] = true := by
  simp [allClosed, case_296_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_338 : allClosed 17 (7, 5) [(0, 2)] [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_339 : allClosed 17 (7, 5) [(0, 2)] [(25, (1, 1)), (26, (0, 7)), (26, (0, 3))] = true := by
  decide +kernel

private theorem case_337_child : canExtend 18 27 (7, 5) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 27 (7, 5) [(0, 2)] =
      [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] ++
      [(25, (1, 1)), (26, (0, 7)), (26, (0, 3))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_338, case_339]

private theorem case_337 : allClosed 18 (0, 2) [] [(27, (7, 5))] = true := by
  simp [allClosed, case_337_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_341 : allClosed 17 (6, 7) [(0, 2)] [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_343 : allClosed 16 (7, 0) [(6, 7), (0, 2)] [(17, (4, 5)), (17, (2, 3)), (18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6)), (20, (1, 2)), (23, (7, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_344 : allClosed 16 (7, 0) [(6, 7), (0, 2)] [(23, (0, 0))] = true := by
  decide +kernel

private theorem case_342_child : canExtend 17 24 (7, 0) [(6, 7), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (7, 0) [(6, 7), (0, 2)] =
      [(17, (4, 5)), (17, (2, 3)), (18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6)), (20, (1, 2)), (23, (7, 7))] ++
      [(23, (0, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_343, case_344]

private theorem case_342 : allClosed 17 (6, 7) [(0, 2)] [(24, (7, 0))] = true := by
  simp [allClosed, case_342_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_345 : allClosed 17 (6, 7) [(0, 2)] [(24, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_347 : allClosed 16 (1, 2) [(6, 7), (0, 2)] [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_348 : allClosed 16 (1, 2) [(6, 7), (0, 2)] [(22, (7, 5))] = true := by
  decide +kernel

private theorem case_346_child : canExtend 17 24 (1, 2) [(6, 7), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (1, 2) [(6, 7), (0, 2)] =
      [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] ++
      [(22, (7, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_347, case_348]

private theorem case_346 : allClosed 17 (6, 7) [(0, 2)] [(24, (1, 2))] = true := by
  simp [allClosed, case_346_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_349 : allClosed 17 (6, 7) [(0, 2)] [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_350 : allClosed 17 (6, 7) [(0, 2)] [(27, (3, 0))] = true := by
  decide +kernel

private theorem case_340_child : canExtend 18 28 (6, 7) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (6, 7) [(0, 2)] =
      [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4)), (23, (6, 0))] ++
      [(24, (7, 0))] ++
      [(24, (5, 0))] ++
      [(24, (1, 2))] ++
      [(25, (2, 1)), (25, (0, 3)), (26, (4, 0))] ++
      [(27, (3, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_341, case_342, case_345, case_346, case_349, case_350]

private theorem case_340 : allClosed 18 (0, 2) [] [(28, (6, 7))] = true := by
  simp [allClosed, case_340_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_352 : allClosed 17 (7, 6) [(0, 2)] [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_353 : allClosed 17 (7, 6) [(0, 2)] [(25, (1, 2)), (26, (0, 4)), (27, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_354 : allClosed 17 (7, 6) [(0, 2)] [(28, (2, 0)), (28, (1, 1))] = true := by
  decide +kernel

private theorem case_351_child : canExtend 18 29 (7, 6) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 29 (7, 6) [(0, 2)] =
      [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] ++
      [(25, (1, 2)), (26, (0, 4)), (27, (0, 3))] ++
      [(28, (2, 0)), (28, (1, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_352, case_353, case_354]

private theorem case_351 : allClosed 18 (0, 2) [] [(29, (7, 6))] = true := by
  simp [allClosed, case_351_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_356 : allClosed 17 (7, 7) [(0, 2)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_357 : allClosed 17 (7, 7) [(0, 2)] [(25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_358 : allClosed 17 (7, 7) [(0, 2)] [(28, (2, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_360 : allClosed 16 (1, 2) [(7, 7), (0, 2)] [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_361 : allClosed 16 (1, 2) [(7, 7), (0, 2)] [(22, (7, 5)), (25, (7, 6))] = true := by
  decide +kernel

private theorem case_359_child : canExtend 17 28 (1, 2) [(7, 7), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 28 (1, 2) [(7, 7), (0, 2)] =
      [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] ++
      [(22, (7, 5)), (25, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_360, case_361]

private theorem case_359 : allClosed 17 (7, 7) [(0, 2)] [(28, (1, 2))] = true := by
  simp [allClosed, case_359_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_362 : allClosed 17 (7, 7) [(0, 2)] [(29, (3, 0)), (29, (0, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_364 : allClosed 16 (1, 1) [(7, 7), (0, 2)] [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6)), (25, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_365 : allClosed 16 (1, 1) [(7, 7), (0, 2)] [(28, (7, 6))] = true := by
  decide +kernel

private theorem case_363_child : canExtend 17 30 (1, 1) [(7, 7), (0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 30 (1, 1) [(7, 7), (0, 2)] =
      [(17, (6, 4)), (18, (7, 1)), (19, (7, 2)), (19, (7, 0)), (20, (7, 3)), (21, (6, 5)), (22, (7, 4)), (24, (6, 6)), (25, (7, 5))] ++
      [(28, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_364, case_365]

private theorem case_363 : allClosed 17 (7, 7) [(0, 2)] [(30, (1, 1))] = true := by
  simp [allClosed, case_363_child]

private theorem case_355_child : canExtend 18 31 (7, 7) [(0, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 31 (7, 7) [(0, 2)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0)), (24, (2, 2)), (24, (0, 6))] ++
      [(25, (3, 1)), (25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] ++
      [(28, (2, 1))] ++
      [(28, (1, 2))] ++
      [(29, (3, 0)), (29, (0, 3))] ++
      [(30, (1, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_356, case_357, case_358, case_359, case_362, case_363]

private theorem case_355 : allClosed 18 (0, 2) [] [(31, (7, 7))] = true := by
  simp [allClosed, case_355_child]

private theorem from_0_2 : canStart 19 34 (0, 2) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (0, 2) =
      [(19, (6, 3)), (19, (6, 1)), (20, (6, 4)), (20, (6, 0)), (21, (4, 7))] ++
      [(21, (5, 6)), (22, (6, 5))] ++
      [(23, (7, 2))] ++
      [(24, (5, 7))] ++
      [(24, (7, 3))] ++
      [(24, (7, 1))] ++
      [(25, (6, 6))] ++
      [(26, (7, 4))] ++
      [(26, (7, 0))] ++
      [(27, (7, 5))] ++
      [(28, (6, 7))] ++
      [(29, (7, 6))] ++
      [(31, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_282, case_283, case_284, case_285, case_288, case_289, case_292, case_293, case_296, case_337, case_340, case_351, case_355]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_366 : allClosed 18 (1, 2) [] [(19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_367 : allClosed 18 (1, 2) [] [(21, (6, 6)), (22, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_368 : allClosed 18 (1, 2) [] [(24, (6, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_370 : allClosed 17 (7, 6) [(1, 2)] [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_371 : allClosed 17 (7, 6) [(1, 2)] [(24, (0, 7)), (24, (0, 5))] = true := by
  decide +kernel

private theorem case_369_child : canExtend 18 25 (7, 6) [(1, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 25 (7, 6) [(1, 2)] =
      [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1))] ++
      [(24, (0, 7)), (24, (0, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_370, case_371]

private theorem case_369 : allClosed 18 (1, 2) [] [(25, (7, 6))] = true := by
  simp [allClosed, case_369_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_373 : allClosed 17 (7, 7) [(1, 2)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_374 : allClosed 17 (7, 7) [(1, 2)] [(24, (2, 2)), (24, (0, 6)), (25, (3, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_375 : allClosed 17 (7, 7) [(1, 2)] [(25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] = true := by
  decide +kernel

private theorem case_372_child : canExtend 18 28 (7, 7) [(1, 2)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 28 (7, 7) [(1, 2)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7)), (24, (6, 0))] ++
      [(24, (2, 2)), (24, (0, 6)), (25, (3, 1))] ++
      [(25, (1, 3)), (26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_373, case_374, case_375]

private theorem case_372 : allClosed 18 (1, 2) [] [(28, (7, 7))] = true := by
  simp [allClosed, case_372_child]

private theorem from_1_2 : canStart 19 34 (1, 2) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (1, 2) =
      [(19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (5, 7))] ++
      [(21, (6, 6)), (22, (7, 5))] ++
      [(24, (6, 7))] ++
      [(25, (7, 6))] ++
      [(28, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_366, case_367, case_368, case_369, case_372]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_376 : allClosed 18 (2, 2) [] [(21, (6, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_377 : allClosed 18 (2, 2) [] [(24, (7, 7))] = true := by
  decide +kernel

private theorem from_2_2 : canStart 19 34 (2, 2) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (2, 2) =
      [(21, (6, 7))] ++
      [(24, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_376, case_377]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_378 : allClosed 18 (0, 3) [] [(19, (6, 4)), (19, (6, 2)), (20, (6, 5)), (20, (6, 1)), (21, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_379 : allClosed 18 (0, 3) [] [(22, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_380 : allClosed 18 (0, 3) [] [(22, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_381 : allClosed 18 (0, 3) [] [(23, (7, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_382 : allClosed 18 (0, 3) [] [(24, (7, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_383 : allClosed 18 (0, 3) [] [(24, (7, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_385 : allClosed 17 (6, 7) [(0, 3)] [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_386 : allClosed 17 (6, 7) [(0, 3)] [(23, (6, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_388 : allClosed 16 (7, 0) [(6, 7), (0, 3)] [(17, (4, 5)), (17, (2, 3)), (18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_389 : allClosed 16 (7, 0) [(6, 7), (0, 3)] [(20, (5, 6)), (20, (1, 2)), (21, (2, 4)), (22, (1, 3)), (23, (7, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_390 : allClosed 16 (7, 0) [(6, 7), (0, 3)] [(23, (0, 0))] = true := by
  decide +kernel

private theorem case_387_child : canExtend 17 24 (7, 0) [(6, 7), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (7, 0) [(6, 7), (0, 3)] =
      [(17, (4, 5)), (17, (2, 3)), (18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1))] ++
      [(20, (5, 6)), (20, (1, 2)), (21, (2, 4)), (22, (1, 3)), (23, (7, 7))] ++
      [(23, (0, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_388, case_389, case_390]

private theorem case_387 : allClosed 17 (6, 7) [(0, 3)] [(24, (7, 0))] = true := by
  simp [allClosed, case_387_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_391 : allClosed 17 (6, 7) [(0, 3)] [(24, (5, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_393 : allClosed 16 (1, 2) [(6, 7), (0, 3)] [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_394 : allClosed 16 (1, 2) [(6, 7), (0, 3)] [(22, (7, 5))] = true := by
  decide +kernel

private theorem case_392_child : canExtend 17 24 (1, 2) [(6, 7), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (1, 2) [(6, 7), (0, 3)] =
      [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] ++
      [(22, (7, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_393, case_394]

private theorem case_392 : allClosed 17 (6, 7) [(0, 3)] [(24, (1, 2))] = true := by
  simp [allClosed, case_392_child]

private theorem case_384_child : canExtend 18 25 (6, 7) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 25 (6, 7) [(0, 3)] =
      [(18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (4, 1)), (20, (0, 5)), (21, (2, 2)), (21, (1, 3)), (22, (3, 1)), (22, (0, 4))] ++
      [(23, (6, 0))] ++
      [(24, (7, 0))] ++
      [(24, (5, 0))] ++
      [(24, (1, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_385, case_386, case_387, case_391, case_392]

private theorem case_384 : allClosed 18 (0, 3) [] [(25, (6, 7))] = true := by
  simp [allClosed, case_384_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_396 : allClosed 17 (7, 5) [(0, 3)] [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_397 : allClosed 17 (7, 5) [(0, 3)] [(25, (1, 1))] = true := by
  decide +kernel

private theorem case_395_child : canExtend 18 26 (7, 5) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (7, 5) [(0, 3)] =
      [(18, (1, 5)), (19, (1, 6)), (19, (1, 4)), (20, (1, 7)), (20, (1, 3)), (21, (3, 0)), (21, (2, 1)), (22, (1, 2)), (23, (0, 5)), (24, (2, 0)), (24, (0, 6)), (24, (0, 4))] ++
      [(25, (1, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_396, case_397]

private theorem case_395 : allClosed 18 (0, 3) [] [(26, (7, 5))] = true := by
  simp [allClosed, case_395_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_399 : allClosed 17 (7, 1) [(0, 3)] [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7)), (22, (1, 4)), (23, (0, 1)), (24, (2, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_400 : allClosed 17 (7, 1) [(0, 3)] [(24, (0, 2)), (24, (0, 0)), (25, (3, 7)), (25, (1, 5))] = true := by
  decide +kernel

private theorem case_398_child : canExtend 18 26 (7, 1) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 26 (7, 1) [(0, 3)] =
      [(18, (7, 7)), (18, (1, 1)), (19, (6, 7)), (19, (1, 2)), (19, (1, 0)), (20, (5, 7)), (20, (1, 3)), (21, (3, 6)), (21, (2, 5)), (22, (4, 7)), (22, (1, 4)), (23, (0, 1)), (24, (2, 6))] ++
      [(24, (0, 2)), (24, (0, 0)), (25, (3, 7)), (25, (1, 5))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_399, case_400]

private theorem case_398 : allClosed 18 (0, 3) [] [(26, (7, 1))] = true := by
  simp [allClosed, case_398_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_402 : allClosed 17 (7, 6) [(0, 3)] [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_403 : allClosed 17 (7, 6) [(0, 3)] [(25, (1, 2)), (26, (0, 4))] = true := by
  decide +kernel

private theorem case_401_child : canExtend 18 27 (7, 6) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 27 (7, 6) [(0, 3)] =
      [(18, (7, 0)), (18, (1, 6)), (19, (6, 0)), (19, (1, 7)), (19, (1, 5)), (20, (5, 0)), (20, (1, 4)), (21, (3, 1)), (21, (2, 2)), (22, (4, 0)), (22, (1, 3)), (23, (0, 6)), (24, (2, 1)), (24, (0, 7)), (24, (0, 5)), (25, (3, 0))] ++
      [(25, (1, 2)), (26, (0, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_402, case_403]

private theorem case_401 : allClosed 18 (0, 3) [] [(27, (7, 6))] = true := by
  simp [allClosed, case_401_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_405 : allClosed 17 (7, 0) [(0, 3)] [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6)), (20, (1, 2)), (21, (3, 5)), (21, (2, 4)), (22, (4, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_407 : allClosed 16 (1, 3) [(7, 0), (0, 3)] [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_408 : allClosed 16 (1, 3) [(7, 0), (0, 3)] [(20, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_409 : allClosed 16 (1, 3) [(7, 0), (0, 3)] [(21, (6, 7))] = true := by
  decide +kernel

private theorem case_406_child : canExtend 17 22 (1, 3) [(7, 0), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 22 (1, 3) [(7, 0), (0, 3)] =
      [(17, (6, 6)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5))] ++
      [(20, (7, 1))] ++
      [(21, (6, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_407, case_408, case_409]

private theorem case_406 : allClosed 17 (7, 0) [(0, 3)] [(22, (1, 3))] = true := by
  simp [allClosed, case_406_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_411 : allClosed 16 (7, 7) [(7, 0), (0, 3)] [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_413 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 3)] [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_414 : allClosed 15 (5, 1) [(7, 7), (7, 0), (0, 3)] [(19, (6, 7)), (19, (4, 7))] = true := by
  decide +kernel

private theorem case_412_child : canExtend 16 20 (5, 1) [(7, 7), (7, 0), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 16 20 (5, 1) [(7, 7), (7, 0), (0, 3)] =
      [(16, (1, 5)), (17, (2, 6)), (17, (0, 4)), (18, (5, 7))] ++
      [(19, (6, 7)), (19, (4, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_413, case_414]

private theorem case_412 : allClosed 16 (7, 7) [(7, 0), (0, 3)] [(20, (5, 1))] = true := by
  simp [allClosed, case_412_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_415 : allClosed 16 (7, 7) [(7, 0), (0, 3)] [(20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (1, 4))] = true := by
  decide +kernel

private theorem case_410_child : canExtend 17 23 (7, 7) [(7, 0), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 23 (7, 7) [(7, 0), (0, 3)] =
      [(17, (4, 2)), (17, (2, 4)), (18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6))] ++
      [(20, (5, 1))] ++
      [(20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (1, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_411, case_412, case_415]

private theorem case_410 : allClosed 17 (7, 0) [(0, 3)] [(23, (7, 7))] = true := by
  simp [allClosed, case_410_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_416 : allClosed 17 (7, 0) [(0, 3)] [(23, (0, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_418 : allClosed 16 (6, 7) [(7, 0), (0, 3)] [(17, (3, 2)), (17, (1, 4)), (18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (0, 5)), (21, (1, 3))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_419 : allClosed 16 (6, 7) [(7, 0), (0, 3)] [(22, (0, 4))] = true := by
  decide +kernel

private theorem case_417_child : canExtend 17 24 (6, 7) [(7, 0), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 24 (6, 7) [(7, 0), (0, 3)] =
      [(17, (3, 2)), (17, (1, 4)), (18, (6, 1)), (18, (0, 7)), (19, (7, 1)), (19, (5, 1)), (19, (0, 6)), (20, (0, 5)), (21, (1, 3))] ++
      [(22, (0, 4))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_418, case_419]

private theorem case_417 : allClosed 17 (7, 0) [(0, 3)] [(24, (6, 7))] = true := by
  simp [allClosed, case_417_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_420 : allClosed 17 (7, 0) [(0, 3)] [(24, (2, 5)), (24, (0, 1)), (25, (3, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_422 : allClosed 16 (1, 4) [(7, 0), (0, 3)] [(17, (6, 7)), (17, (6, 1)), (18, (7, 4)), (19, (7, 5)), (19, (7, 3)), (20, (7, 6)), (20, (7, 2)), (22, (7, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_423 : allClosed 16 (1, 4) [(7, 0), (0, 3)] [(22, (7, 1))] = true := by
  decide +kernel

private theorem case_421_child : canExtend 17 25 (1, 4) [(7, 0), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 25 (1, 4) [(7, 0), (0, 3)] =
      [(17, (6, 7)), (17, (6, 1)), (18, (7, 4)), (19, (7, 5)), (19, (7, 3)), (20, (7, 6)), (20, (7, 2)), (22, (7, 7))] ++
      [(22, (7, 1))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_422, case_423]

private theorem case_421 : allClosed 17 (7, 0) [(0, 3)] [(25, (1, 4))] = true := by
  simp [allClosed, case_421_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_424 : allClosed 17 (7, 0) [(0, 3)] [(26, (5, 7)), (26, (0, 2))] = true := by
  decide +kernel

private theorem case_404_child : canExtend 18 27 (7, 0) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 27 (7, 0) [(0, 3)] =
      [(18, (7, 6)), (18, (1, 0)), (19, (6, 6)), (19, (1, 1)), (20, (5, 6)), (20, (1, 2)), (21, (3, 5)), (21, (2, 4)), (22, (4, 6))] ++
      [(22, (1, 3))] ++
      [(23, (7, 7))] ++
      [(23, (0, 0))] ++
      [(24, (6, 7))] ++
      [(24, (2, 5)), (24, (0, 1)), (25, (3, 6))] ++
      [(25, (1, 4))] ++
      [(26, (5, 7)), (26, (0, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_405, case_406, case_410, case_416, case_417, case_420, case_421, case_424]

private theorem case_404 : allClosed 18 (0, 3) [] [(27, (7, 0))] = true := by
  simp [allClosed, case_404_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_426 : allClosed 17 (7, 7) [(0, 3)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_427 : allClosed 17 (7, 7) [(0, 3)] [(24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_429 : allClosed 16 (1, 3) [(7, 7), (0, 3)] [(17, (6, 6)), (17, (6, 0)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5)), (20, (7, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_430 : allClosed 16 (1, 3) [(7, 7), (0, 3)] [(22, (7, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_431 : allClosed 16 (1, 3) [(7, 7), (0, 3)] [(22, (7, 0))] = true := by
  decide +kernel

private theorem case_428_child : canExtend 17 25 (1, 3) [(7, 7), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 25 (1, 3) [(7, 7), (0, 3)] =
      [(17, (6, 6)), (17, (6, 0)), (18, (7, 3)), (19, (7, 4)), (19, (7, 2)), (20, (7, 5)), (20, (7, 1))] ++
      [(22, (7, 6))] ++
      [(22, (7, 0))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_429, case_430, case_431]

private theorem case_428 : allClosed 17 (7, 7) [(0, 3)] [(25, (1, 3))] = true := by
  simp [allClosed, case_428_child]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_432 : allClosed 17 (7, 7) [(0, 3)] [(26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4)), (28, (2, 1))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_434 : allClosed 16 (1, 2) [(7, 7), (0, 3)] [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_435 : allClosed 16 (1, 2) [(7, 7), (0, 3)] [(22, (7, 5)), (25, (7, 6))] = true := by
  decide +kernel

private theorem case_433_child : canExtend 17 28 (1, 2) [(7, 7), (0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 17 28 (1, 2) [(7, 7), (0, 3)] =
      [(17, (6, 5)), (18, (7, 2)), (19, (7, 3)), (19, (7, 1)), (20, (7, 4)), (20, (7, 0)), (21, (6, 6))] ++
      [(22, (7, 5)), (25, (7, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_434, case_435]

private theorem case_433 : allClosed 17 (7, 7) [(0, 3)] [(28, (1, 2))] = true := by
  simp [allClosed, case_433_child]

private theorem case_425_child : canExtend 18 29 (7, 7) [(0, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 29 (7, 7) [(0, 3)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7))] ++
      [(24, (6, 0)), (24, (2, 2)), (24, (0, 6)), (25, (3, 1))] ++
      [(25, (1, 3))] ++
      [(26, (5, 0)), (26, (0, 5)), (27, (4, 0)), (27, (0, 4)), (28, (2, 1))] ++
      [(28, (1, 2))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_426, case_427, case_428, case_432, case_433]

private theorem case_425 : allClosed 18 (0, 3) [] [(29, (7, 7))] = true := by
  simp [allClosed, case_425_child]

private theorem from_0_3 : canStart 19 34 (0, 3) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (0, 3) =
      [(19, (6, 4)), (19, (6, 2)), (20, (6, 5)), (20, (6, 1)), (21, (5, 7))] ++
      [(22, (6, 6))] ++
      [(22, (6, 0))] ++
      [(23, (7, 3))] ++
      [(24, (7, 4))] ++
      [(24, (7, 2))] ++
      [(25, (6, 7))] ++
      [(26, (7, 5))] ++
      [(26, (7, 1))] ++
      [(27, (7, 6))] ++
      [(27, (7, 0))] ++
      [(29, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_378, case_379, case_380, case_381, case_382, case_383, case_384, case_395, case_398, case_401, case_404, case_425]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_436 : allClosed 18 (1, 3) [] [(19, (7, 4)), (19, (7, 2)), (20, (7, 5)), (20, (7, 1)), (21, (6, 7)), (22, (7, 6))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_437 : allClosed 18 (1, 3) [] [(22, (7, 0))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_439 : allClosed 17 (7, 7) [(1, 3)] [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_440 : allClosed 17 (7, 7) [(1, 3)] [(24, (6, 0)), (24, (2, 2))] = true := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem case_441 : allClosed 17 (7, 7) [(1, 3)] [(24, (0, 6))] = true := by
  decide +kernel

private theorem case_438_child : canExtend 18 25 (7, 7) [(1, 3)] = false := by
  apply closeFromChildren
  have children : eligibleChoices 18 25 (7, 7) [(1, 3)] =
      [(18, (7, 1)), (18, (1, 7)), (19, (6, 1)), (19, (1, 6)), (20, (5, 1)), (20, (1, 5)), (21, (3, 2)), (21, (2, 3)), (22, (4, 1)), (22, (1, 4)), (23, (7, 0)), (23, (0, 7))] ++
      [(24, (6, 0)), (24, (2, 2))] ++
      [(24, (0, 6))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_439, case_440, case_441]

private theorem case_438 : allClosed 18 (1, 3) [] [(25, (7, 7))] = true := by
  simp [allClosed, case_438_child]

private theorem from_1_3 : canStart 19 34 (1, 3) = false := by
  apply closeFromStartChildren
  have children : eligibleStart 19 34 (1, 3) =
      [(19, (7, 4)), (19, (7, 2)), (20, (7, 5)), (20, (7, 1)), (21, (6, 7)), (22, (7, 6))] ++
      [(22, (7, 0))] ++
      [(25, (7, 7))] := by
    decide +kernel
  simp only [children, allClosed_append, Bool.true_and, case_436, case_437, case_438]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem from_2_3 : canStart 19 34 (2, 3) = false := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem from_3_3 : canStart 19 34 (3, 3) = false := by
  decide +kernel

private theorem canonical_cases (p : Point) (h : Canonical p) :
    p = (0, 0) ∨
    p = (0, 1) ∨
    p = (1, 1) ∨
    p = (0, 2) ∨
    p = (1, 2) ∨
    p = (2, 2) ∨
    p = (0, 3) ∨
    p = (1, 3) ∨
    p = (2, 3) ∨
    p = (3, 3) := by
  obtain ⟨x, y⟩ := p
  have classify : ∀ a b : Fin 8, Canonical (a, b) →
      (a, b) = (0, 0) ∨
      (a, b) = (0, 1) ∨
      (a, b) = (1, 1) ∨
      (a, b) = (0, 2) ∨
      (a, b) = (1, 2) ∨
      (a, b) = (2, 2) ∨
      (a, b) = (0, 3) ∨
      (a, b) = (1, 3) ∨
      (a, b) = (2, 3) ∨
      (a, b) = (3, 3) := by
    decide +kernel
  exact classify x y h

theorem checked (p : Point) (h : Canonical p) : canStart 19 34 p = false := by
  rcases canonical_cases p h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact from_0_0
  · exact from_0_1
  · exact from_1_1
  · exact from_0_2
  · exact from_1_2
  · exact from_2_2
  · exact from_0_3
  · exact from_1_3
  · exact from_2_3
  · exact from_3_3

end A272719Search

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a272719.main) :=
  A272719Search.refutation_of_computation A272719Search.checked
