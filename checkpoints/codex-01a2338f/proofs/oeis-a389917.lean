import OMAStatements.S_oeis_a389917

/-!
The finite half-plane estimate used for the normalized continued fractions
in Altizio's proof of Stern polynomial irreducibility.
-/

namespace SternHalfPlane

theorem reciprocalNorm (z : ℂ) (c : ℝ) (hc : 0 < c) (hz : c ≤ z.re) :
    ‖((2 * c : ℝ) : ℂ) / z - 1‖ ≤ 1 := by
  have hz0 : z ≠ 0 := by
    intro he
    rw [he, Complex.zero_re] at hz
    linarith
  have hsub : ‖((2 * c : ℝ) : ℂ) - z‖ ≤ ‖z‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re,
      Complex.sub_im, Complex.ofReal_im, zero_sub]
    nlinarith [mul_nonneg hc.le (sub_nonneg.mpr hz)]
  rw [show ((2 * c : ℝ) : ℂ) / z - 1 = (((2 * c : ℝ) : ℂ) - z) / z by
    rw [sub_div]
    simp [hz0], norm_div]
  exact (div_le_one (norm_pos_iff.mpr hz0)).2 hsub

/-- In the rotated coordinates, the reciprocal step stays in the same half-plane
when the coefficient lies in the corresponding parabolic region. -/
theorem step {a w u : ℂ} {c : ℝ} (hc : 0 < c) (hu : ‖u‖ = 1) (hur : u.re = 2 * c)
    (ha : ‖a‖ - (a * u ^ 2).re ≤ 2 * c ^ 2) (hw : -c ≤ (w * u).re) :
    -c ≤ ((a / (1 + w)) * u).re := by
  let z := (1 + w) * u
  have hre : c ≤ z.re := by
    dsimp [z]
    rw [add_mul, one_mul, Complex.add_re, hur]
    linarith
  have hw0 : 1 + w ≠ 0 := by
    intro h
    simp [z, h] at hre
    linarith
  have hu0 : u ≠ 0 := by
    intro h
    simp [h] at hu
  let e := ((2 * c : ℝ) : ℂ) / z - 1
  have he : ‖e‖ ≤ 1 := reciprocalNorm z c hc hre
  have heq : (((2 * c : ℝ) : ℂ) * (a / (1 + w) * u)).re =
      (a * u ^ 2).re + ((a * u ^ 2) * e).re := by
    have hid : ((2 * c : ℝ) : ℂ) * (a / (1 + w) * u) =
        a * u ^ 2 + (a * u ^ 2) * e := by
      dsimp [e, z]
      field_simp [hw0, hu0]
      ring
    rw [hid, Complex.add_re]
  have hnorm : ‖(a * u ^ 2) * e‖ ≤ ‖a‖ := by
    rw [norm_mul, norm_mul a, norm_pow, hu, one_pow, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _) he
  have hprod : -‖a‖ ≤ ((a * u ^ 2) * e).re :=
    (abs_le.mp ((Complex.abs_re_le_norm _).trans hnorm)).1
  rw [Complex.re_ofReal_mul] at heq
  have hm : (2 * c) * (-c) ≤ (2 * c) * ((a / (1 + w)) * u).re := by
    nlinarith
  exact (mul_le_mul_iff_right₀ (by linarith : 0 < 2 * c)).mp hm

theorem add_one_ne_zero {u w : ℂ} {c : ℝ} (hc : 0 < c) (hur : u.re = 2 * c)
    (hw : -c ≤ (w * u).re) : 1 + w ≠ 0 := by
  intro h
  have hre : ((1 + w) * u).re = 0 := by simp [h]
  rw [add_mul, one_mul, Complex.add_re, hur] at hre
  linarith

theorem tail {u : ℂ} {c : ℝ} (hc : 0 < c) (hu : ‖u‖ = 1) (hur : u.re = 2 * c)
    (terms : List ℂ) (ht : ∀ a ∈ terms, ‖a‖ - (a * u ^ 2).re ≤ 2 * c ^ 2) :
    -c ≤ ((terms.foldr (fun a w => a / (1 + w)) 0) * u).re := by
  induction terms with
  | nil =>
      simp
      exact hc.le
  | cons a terms ih =>
      simp only [List.foldr_cons]
      apply step hc hu hur (ht a (List.mem_cons_self ..))
      exact ih (fun b hb => ht b (List.mem_cons_of_mem _ hb))

end SternHalfPlane

/-!
Binary runs for the Stern recurrence and the normalized fraction invariant.
-/

open scoped BigOperators

namespace SternRuns

def geom (z : ℂ) (n : ℕ) : ℂ := ∑ k ∈ Finset.range n, z ^ k

theorem geom_succ_right (z : ℂ) (n : ℕ) :
    geom z (n + 1) = geom z n + z ^ n := by
  simp [geom, Finset.sum_range_succ]

theorem geom_succ_left (z : ℂ) (n : ℕ) :
    geom z (n + 1) = 1 + z * geom z n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
      calc
        geom z (n + 1 + 1) = geom z (n + 1) + z ^ (n + 1) := geom_succ_right z (n + 1)
        _ = 1 + z * geom z n + z ^ (n + 1) := by rw [ih]
        _ = 1 + z * geom z (n + 1) := by rw [geom_succ_right z n, pow_succ]; ring

private def digit (z : ℂ) (p : ℂ × ℂ) : Bool → ℂ × ℂ
  | false => (z * p.1, p.1 + p.2)
  | true => (p.1 + p.2, z * p.2)

private def normalize (b : Bool) (p : ℂ × ℂ) : ℂ × ℂ :=
  if b then (p.2, p.1) else p

private def nextRun (z : ℂ) (a : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (z ^ a * p.2, geom z a * p.2 + p.1)

private def readRun (z : ℂ) (b : Bool) (a : ℕ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (List.replicate a b).foldl (digit z) p

private theorem readRunFormula (z : ℂ) (b : Bool) (a : ℕ) (p : ℂ × ℂ) :
    readRun z b a p =
      if b then (p.1 + geom z a * p.2, z ^ a * p.2)
      else (z ^ a * p.1, geom z a * p.1 + p.2) := by
  induction a generalizing p with
  | zero =>
      cases b <;> simp [readRun, geom]
  | succ a ih =>
      have h : readRun z b (a + 1) p = readRun z b a (digit z p b) := rfl
      rw [h, ih, geom_succ_left, pow_succ]
      cases b <;> apply Prod.ext <;> simp [digit] <;> ring

private theorem normalize_readRun (z : ℂ) (b : Bool) (a : ℕ) (p : ℂ × ℂ) :
    normalize (!b) (readRun z (!b) a p) = nextRun z a (normalize b p) := by
  cases b <;> simp [normalize, readRunFormula, nextRun, add_comm]

/-- Nonvanishing of geometric sums and membership of all two-run coefficients
in a region preserved by the finite fraction operation. -/
structure Geometry (z : ℂ) where
  neZero : z ≠ 0
  direction : ℂ
  bound : ℝ
  boundPos : 0 < bound
  unitDirection : ‖direction‖ = 1
  reDirection : direction.re = 2 * bound
  geomNonzero : ∀ a : ℕ, 0 < a → geom z a ≠ 0
  coefficients : ∀ a b : ℕ, 0 < a → 0 < b →
    let ξ := z ^ a / (geom z a * geom z b)
    ‖ξ‖ - (ξ * direction ^ 2).re ≤ 2 * bound ^ 2

private def RunInvariant {z : ℂ} (G : Geometry z) (a : ℕ) (p : ℂ × ℂ) : Prop :=
  ∃ t w : ℂ, t ≠ 0 ∧ -G.bound ≤ (w * G.direction).re ∧
    p.1 = z ^ a * t ∧ p.2 = geom z a * (1 + w) * t

private def BothNonzero (p : ℂ × ℂ) : Prop := p.1 ≠ 0 ∧ p.2 ≠ 0

private theorem invariantNonzero {z : ℂ} (G : Geometry z)
    {a : ℕ} (ha : 0 < a) {p : ℂ × ℂ} (hp : RunInvariant G a p) : BothNonzero p := by
  obtain ⟨t, w, ht, hw, h₁, h₂⟩ := hp
  refine ⟨?_, ?_⟩
  · rw [h₁]
    exact mul_ne_zero (pow_ne_zero _ G.neZero) ht
  · rw [h₂]
    exact mul_ne_zero (mul_ne_zero (G.geomNonzero a ha)
      (SternHalfPlane.add_one_ne_zero G.boundPos G.reDirection hw)) ht

private theorem invariantNext {z : ℂ} (G : Geometry z)
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {p : ℂ × ℂ} (hp : RunInvariant G a p) :
    RunInvariant G b (nextRun z b p) := by
  have hpa := (invariantNonzero G ha hp).2
  obtain ⟨t, w, ht, hw, h₁, h₂⟩ := hp
  let w' := (z ^ a / (geom z a * geom z b)) / (1 + w)
  have hhalf : -G.bound ≤ (w' * G.direction).re :=
    SternHalfPlane.step G.boundPos G.unitDirection G.reDirection (G.coefficients a b ha hb) hw
  refine ⟨p.2, w', hpa, hhalf, rfl, ?_⟩
  have hDen := SternHalfPlane.add_one_ne_zero G.boundPos G.reDirection hw
  change geom z b * p.2 + p.1 = geom z b * (1 + w') * p.2
  rw [h₁, h₂]
  dsimp [w']
  field_simp [G.geomNonzero a ha, G.geomNonzero b hb, hDen]
  <;> ring

private theorem initialInvariant {z : ℂ} (G : Geometry z) (a : ℕ) :
    RunInvariant G a (normalize true (readRun z true a (0, 1))) := by
  refine ⟨1, 0, one_ne_zero, ?_, ?_, ?_⟩
  · simp [G.boundPos.le]
  · simp [normalize, readRunFormula]
  · simp [normalize, readRunFormula]

private def runs (b : Bool) : List ℕ → List Bool
  | [] => []
  | a :: as => List.replicate a b ++ runs (!b) as

private theorem runsDecompose (b : Bool) (bs : List Bool) :
    ∃ a as, 0 < a ∧ (∀ k ∈ as, 0 < k) ∧ b :: bs = runs b (a :: as) := by
  induction bs generalizing b with
  | nil =>
      exact ⟨1, [], by decide, by simp, by simp [runs]⟩
  | cons c cs ih =>
      obtain ⟨a, as, ha, has, he⟩ := ih c
      by_cases h : c = b
      · subst c
        refine ⟨a + 1, as, by omega, has, ?_⟩
        rw [show runs b ((a + 1) :: as) = b :: runs b (a :: as) by rfl]
        exact congrArg (List.cons b) he
      · have hc : c = !b := by cases b <;> cases c <;> simp_all
        refine ⟨1, a :: as, by decide, ?_, ?_⟩
        · intro k hk
          rcases List.mem_cons.mp hk with rfl | hk
          · exact ha
          · exact has k hk
        · change b :: (c :: cs) = b :: runs (!b) (a :: as)
          exact congrArg (List.cons b) (he.trans (by rw [hc]))

private theorem nonzeroFrom {z : ℂ} (G : Geometry z) (as : List ℕ)
    (has : ∀ k ∈ as, 0 < k) (b : Bool) (a : ℕ) (ha : 0 < a) (p : ℂ × ℂ)
    (hp : RunInvariant G a (normalize b p)) :
    BothNonzero ((runs (!b) as).foldl (digit z) p) := by
  induction as generalizing a b p with
  | nil =>
      have h := invariantNonzero G ha hp
      cases b
      · simpa [normalize, runs] using h
      · simpa [normalize, runs, BothNonzero, and_comm] using h
  | cons k ks ih =>
      have hk := has k (List.mem_cons_self ..)
      have h := invariantNext G ha hk hp
      simp only [runs, List.foldl_append]
      apply ih (fun n hn => has n (List.mem_cons_of_mem _ hn)) (!b) k hk
        (readRun z (!b) k p)
      rw [normalize_readRun]
      exact h

private theorem startingOne {z : ℂ} (G : Geometry z) (bs : List Bool) :
    BothNonzero ((true :: bs).foldl (digit z) (0, 1)) := by
  obtain ⟨a, as, ha, has, h⟩ := runsDecompose true bs
  rw [h, runs, List.foldl_append]
  exact nonzeroFrom G as has true a ha _ (initialInvariant G a)

private def appendBit (k : ℕ) (b : Bool) : ℕ := 2 * k + if b then 1 else 0

private theorem positiveBits (n : ℕ) (hn : 0 < n) :
    ∃ bs : List Bool, (true :: bs).foldl appendBit 0 = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h₁ : n = 1
    · subst n
      exact ⟨[], by decide⟩
    · obtain ⟨bs, hbs⟩ := ih (n / 2) (by omega) (by omega)
      let b := decide (n % 2 = 1)
      refine ⟨bs ++ [b], ?_⟩
      rw [show true :: (bs ++ [b]) = (true :: bs) ++ [b] by rfl, List.foldl_append, hbs]
      simp only [List.foldl_cons, List.foldl_nil, appendBit, b, decide_eq_true_eq]
      split <;> omega

private theorem foldRecurrence (z : ℂ) (f : ℕ → ℂ)
    (he : ∀ n : ℕ, f (2 * n) = z * f n)
    (ho : ∀ n : ℕ, f (2 * n + 1) = f n + f (n + 1))
    (word : List Bool) (k : ℕ) :
    word.foldl (digit z) (f k, f (k + 1)) =
      (f (word.foldl appendBit k), f (word.foldl appendBit k + 1)) := by
  induction word generalizing k with
  | nil => rfl
  | cons b bs ih =>
      have hd : digit z (f k, f (k + 1)) b =
          (f (appendBit k b), f (appendBit k b + 1)) := by
        cases b
        · simp [digit, appendBit, he, ho]
        · simp [digit, appendBit, ho, show 2 * k + 1 + 1 = 2 * (k + 1) by omega, he]
      simp only [List.foldl_cons, hd, ih]

theorem nonzeroOfRecurrence {z : ℂ} (G : Geometry z) (f : ℕ → ℂ)
    (h0 : f 0 = 0) (h1 : f 1 = 1)
    (he : ∀ n : ℕ, f (2 * n) = z * f n)
    (ho : ∀ n : ℕ, f (2 * n + 1) = f n + f (n + 1))
    (n : ℕ) (hn : 0 < n) : f n ≠ 0 := by
  obtain ⟨bs, hbs⟩ := positiveBits n hn
  have h := foldRecurrence z f he ho (true :: bs) 0
  rw [hbs, h0, show 0 + 1 = 1 by rfl, h1] at h
  have hb := startingOne G bs
  rw [h] at hb
  exact hb.1

end SternRuns

/-!
Exact parabolic-region estimates for the disks in the Stern-polynomial
proof. On the boundary of each disk we use a rational circle chart and
certify a quartic by its nonnegative Bernstein coefficients.
-/

namespace SternRegion

def region (w : ℂ) : Prop :=
  ‖w‖ - (Real.sqrt 3 / 2 * w.re + w.im / 2) ≤ (2 + Real.sqrt 3) / 8

private def approx (w : ℂ) : Prop :=
  ‖w‖ ≤ 93 / 200 + 433 / 500 * w.re + w.im / 2

private theorem ofApprox {w : ℂ} (hx : -(1 / 5 : ℝ) ≤ w.re) (h : approx w) :
    region w := by
  have hs : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hp := Real.sqrt_nonneg (3 : ℝ)
  have hlo : (1732 / 1000 : ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) hp).mp
    rw [hs]
    norm_num
  have hhi : Real.sqrt 3 ≤ (1733 / 1000 : ℝ) := by
    apply (sq_le_sq₀ hp (by norm_num)).mp
    rw [hs]
    norm_num
  have herr := mul_le_mul_of_nonneg_left hx
    (show 0 ≤ Real.sqrt 3 / 2 - (433 / 500 : ℝ) by linarith)
  unfold approx at h
  unfold region
  nlinarith

private theorem approx_mix {x y : ℂ} {s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (hx : approx x) (hy : approx y) : approx ((1 - s) • x + s • y) := by
  have ht : 0 ≤ 1 - s := sub_nonneg.mpr hs₁
  have hm := norm_add_le ((1 - s) • x) (s • y)
  rw [norm_smul, norm_smul, Real.norm_of_nonneg ht, Real.norm_of_nonneg hs₀] at hm
  have hl := mul_le_mul_of_nonneg_left hx ht
  have hr := mul_le_mul_of_nonneg_left hy hs₀
  unfold approx at hx hy ⊢
  change (1 - s) * ‖x‖ ≤
      (1 - s) * (93 / 200 + 433 / 500 * x.re + x.im / 2) at hl
  change s * ‖y‖ ≤ s * (93 / 200 + 433 / 500 * y.re + y.im / 2) at hr
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul]
  nlinarith

private theorem bernstein {a b c d e t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (ha : 0 ≤ a) (hb : 0 ≤ 4 * a + b) (hc : 0 ≤ 6 * a + 3 * b + c)
    (hd : 0 ≤ 4 * a + 3 * b + 2 * c + d) (he : 0 ≤ a + b + c + d + e) :
    0 ≤ a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 := by
  have hs : 0 ≤ 1 - t := sub_nonneg.mpr ht₁
  rw [show a + b * t + c * t ^ 2 + d * t ^ 3 + e * t ^ 4 =
    a * (1 - t) ^ 4 + (4 * a + b) * t * (1 - t) ^ 3 +
      (6 * a + 3 * b + c) * t ^ 2 * (1 - t) ^ 2 +
      (4 * a + 3 * b + 2 * c + d) * t ^ 3 * (1 - t) +
      (a + b + c + d + e) * t ^ 4 by ring]
  positivity

private def certificate (C R ex ey : ℝ) : Prop :=
  let x₀ := C + ex * R
  let x₂ := C - ex * R
  let y₁ := ey * (2 * R)
  let m₀ := 93 / 200 + 433 / 500 * x₀
  let m₁ := y₁ / 2
  let m₂ := 93 / 200 + 433 / 500 * x₂
  let a := m₀ ^ 2 - x₀ ^ 2
  let b := 2 * m₀ * m₁
  let c := m₁ ^ 2 + 2 * m₀ * m₂ - 2 * x₀ * x₂ - y₁ ^ 2
  let d := 2 * m₁ * m₂
  let e := m₂ ^ 2 - x₂ ^ 2
  0 ≤ a ∧ 0 ≤ 4 * a + b ∧ 0 ≤ 6 * a + 3 * b + c ∧
    0 ≤ 4 * a + 3 * b + 2 * c + d ∧ 0 ≤ a + b + c + d + e

private theorem boundary_square {C R ex ey t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : certificate C R ex ey) :
    let X := C + ex * R + (C - ex * R) * t ^ 2
    let Y := ey * (2 * R) * t
    X ^ 2 + Y ^ 2 ≤ (93 / 200 * (1 + t ^ 2) + 433 / 500 * X + Y / 2) ^ 2 := by
  dsimp only [certificate] at h
  dsimp
  have hpoly := bernstein ht₀ ht₁ h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2
  apply sub_nonneg.mp
  convert hpoly using 1 <;> ring

private def sign (neg : Bool) : ℝ := if neg then -1 else 1

private theorem chart_certified {C R : ℝ} {w : ℂ} (hR : 0 < R)
    (hx : -(1 / 5 : ℝ) ≤ w.re) (hy : -(3 / 8 : ℝ) ≤ w.im)
    (hN : ‖w - (C : ℂ)‖ = R)
    (hCert : ∀ bx : Bool, w.im < 0 → certificate C R (sign bx) (-1))
    (hCertPos : ∀ bx : Bool, certificate C R (sign bx) 1) : approx w := by
  let x := |w.re - C|
  let y := |w.im|
  have hxy : x ^ 2 + y ^ 2 = R ^ 2 := by
    have h := congrArg (fun r : ℝ => r ^ 2) hN
    change ‖w - (C : ℂ)‖ ^ 2 = R ^ 2 at h
    rw [Complex.sq_norm, Complex.normSq_apply] at h
    simpa [x, y, sq_abs, Complex.sub_re, Complex.sub_im,
      Complex.ofReal_re, Complex.ofReal_im, sub_zero, pow_two] using h
  have hx₀ : 0 ≤ x := abs_nonneg _
  have hy₀ : 0 ≤ y := abs_nonneg _
  have hyR : y ≤ R :=
    (sq_le_sq₀ hy₀ hR.le).mp (by nlinarith [sq_nonneg x])
  let t := y / (R + x)
  have hD₀ : 0 < R + x := by linarith
  have ht₀ : 0 ≤ t := div_nonneg hy₀ hD₀.le
  have ht₁ : t ≤ 1 := (div_le_one hD₀).mpr (by linarith)
  have hxchart : x * (1 + t ^ 2) = R * (1 - t ^ 2) := by
    dsimp [t]
    field_simp [hD₀.ne']
    linear_combination (R + x) * hxy
  have hychart : y * (1 + t ^ 2) = 2 * R * t := by
    dsimp [t]
    field_simp [hD₀.ne']
    linear_combination y * hxy
  let bx := decide (w.re - C < 0)
  let byy := decide (w.im < 0)
  have hxs : w.re = C + sign bx * x := by
    dsimp [bx, x, sign]
    by_cases h : w.re - C < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have hys : w.im = sign byy * y := by
    dsimp [byy, y, sign]
    by_cases h : w.im < 0
    · simp [h, abs_of_neg h]
    · simp [h, abs_of_nonneg (le_of_not_gt h)]
  have hc : certificate C R (sign bx) (sign byy) := by
    by_cases h : w.im < 0
    · simpa [byy, h, sign] using hCert bx h
    · simpa [byy, h, sign] using hCertPos bx
  have hchart := boundary_square ht₀ ht₁ hc
  dsimp at hchart
  have hX : C + sign bx * R + (C - sign bx * R) * t ^ 2 = w.re * (1 + t ^ 2) := by
    rw [hxs, show C + sign bx * R + (C - sign bx * R) * t ^ 2 =
      C * (1 + t ^ 2) + sign bx * (R * (1 - t ^ 2)) by ring, ← hxchart]
    ring
  have hY : sign byy * (2 * R) * t = w.im * (1 + t ^ 2) := by
    rw [hys, mul_assoc, ← hychart]
    ring
  rw [hX, hY] at hchart
  have hM : 0 ≤ (93 / 200 : ℝ) + 433 / 500 * w.re + w.im / 2 := by linarith
  have hsquare : ‖w‖ ^ 2 ≤ (93 / 200 + 433 / 500 * w.re + w.im / 2) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply (mul_le_mul_iff_left₀ (show 0 < (1 + t ^ 2) ^ 2 by positivity)).mp
    have hL : (w.re * (1 + t ^ 2)) ^ 2 + (w.im * (1 + t ^ 2)) ^ 2 =
        (w.re * w.re + w.im * w.im) * (1 + t ^ 2) ^ 2 := by ring
    have hR' : (93 / 200 * (1 + t ^ 2) + 433 / 500 * (w.re * (1 + t ^ 2)) +
          w.im * (1 + t ^ 2) / 2) ^ 2 =
        (93 / 200 + 433 / 500 * w.re + w.im / 2) ^ 2 * (1 + t ^ 2) ^ 2 := by ring
    rwa [hL, hR'] at hchart
  exact (sq_le_sq₀ (norm_nonneg w) hM).mp hsquare

private theorem disk_approx {C R : ℝ} {w : ℂ} (hR : 0 < R)
    (hC : 0 ≤ C) (hC' : C ≤ 3) (hL : -(1 / 5 : ℝ) ≤ C - R)
    (hLower : R ≤ (3 / 8 : ℝ) ∨ 0 ≤ w.im)
    (hN : ‖w - (C : ℂ)‖ ≤ R)
    (hCertNeg : ∀ bx : Bool, w.im < 0 → certificate C R (sign bx) (-1))
    (hCertPos : ∀ bx : Bool, certificate C R (sign bx) 1) : approx w := by
  have hCenter : approx (C : ℂ) := by
    unfold approx
    rw [Complex.norm_real, Real.norm_of_nonneg hC]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, add_zero]
    linarith
  by_cases hw : w = (C : ℂ)
  · rw [hw]
    exact hCenter
  let v := w - (C : ℂ)
  have hv : 0 < ‖v‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hw)
  let q := R / ‖v‖
  have hq : 0 < q := div_pos hR hv
  let z := (C : ℂ) + q • v
  have hB : ‖z - (C : ℂ)‖ = R := by
    rw [show z - (C : ℂ) = q • v by simp [z, add_sub_cancel_left],
      norm_smul, Real.norm_of_nonneg hq.le]
    exact div_mul_cancel₀ _ hv.ne'
  have hre : - (1 / 5 : ℝ) ≤ z.re := by
    have hz := Complex.abs_re_le_norm (z - (C : ℂ))
    rw [hB, Complex.sub_re, Complex.ofReal_re] at hz
    linarith [(abs_le.mp hz).1]
  have him : z.im = q * w.im := by simp [z, v, Complex.smul_im]
  have hlow : -(3 / 8 : ℝ) ≤ z.im := by
    rcases hLower with h | h
    · have hzi := Complex.abs_im_le_norm (z - (C : ℂ))
      rw [hB, Complex.sub_im, Complex.ofReal_im, sub_zero] at hzi
      linarith [(abs_le.mp hzi).1]
    · rw [him]
      linarith [mul_nonneg hq.le h]
  have hz : approx z := by
    apply chart_certified hR hre hlow hB _ hCertPos
    intro bx hY
    apply hCertNeg bx
    rw [him] at hY
    by_contra! h
    exact (not_lt_of_ge (mul_nonneg hq.le h)) hY
  let t := ‖v‖ / R
  have ht₀ : 0 ≤ t := div_nonneg hv.le hR.le
  have ht₁ : t ≤ 1 := (div_le_one hR).mpr hN
  have hqinv : t * q = 1 := by
    dsimp [t, q]
    field_simp [hv.ne', hR.ne']
  have hwMix : (1 - t) • (C : ℂ) + t • z = w := by
    rw [show z = (C : ℂ) + q • v by rfl, smul_add, ← mul_smul, hqinv, one_smul,
      ← add_assoc, ← add_smul, sub_add_cancel]
    simp [v, add_sub_cancel_left]
  simpa only [hwMix] using approx_mix ht₀ ht₁ hCenter hz

private theorem disk_left {C R : ℝ} {w : ℂ}
    (hL : -(1 / 5 : ℝ) ≤ C - R) (h : ‖w - (C : ℂ)‖ ≤ R) :
    -(1 / 5 : ℝ) ≤ w.re := by
  have hr := (Complex.abs_re_le_norm (w - (C : ℂ))).trans h
  rw [Complex.sub_re, Complex.ofReal_re] at hr
  linarith [(abs_le.mp hr).1]

theorem disk_three_eighths (w : ℂ) (h : ‖w - ((3 / 8 : ℝ) : ℂ)‖ ≤ 3 / 8) :
    region w := by
  apply ofApprox (disk_left (by norm_num) h)
  apply disk_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl le_rfl) h
  · intro bx _
    cases bx <;> norm_num [certificate, sign]
  · intro bx
    cases bx <;> norm_num [certificate, sign]

theorem disk_one_quarter (w : ℂ) (h : ‖w - ((1 / 4 : ℝ) : ℂ)‖ ≤ 7 / 20) :
    region w := by
  apply ofApprox (disk_left (by norm_num) h)
  apply disk_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inl (by norm_num)) h
  · intro bx _
    cases bx <;> norm_num [certificate, sign]
  · intro bx
    cases bx <;> norm_num [certificate, sign]

theorem upper_disk_three_halves (w : ℂ) (hy : 0 ≤ w.im)
    (h : ‖w - ((3 / 2 : ℝ) : ℂ)‖ ≤ 3 / 2) : region w := by
  apply ofApprox (disk_left (by norm_num) h)
  apply disk_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr hy) h
  · intro bx hn
    exact (not_lt_of_ge hy hn).elim
  · intro bx
    cases bx <;> norm_num [certificate, sign]

theorem upper_disk_one (w : ℂ) (hy : 0 ≤ w.im) (h : ‖w - 1‖ ≤ 6 / 5) : region w := by
  change ‖w - ((1 : ℝ) : ℂ)‖ ≤ 6 / 5 at h
  apply ofApprox (disk_left (by norm_num) h)
  apply disk_approx (by norm_num) (by norm_num) (by norm_num) (by norm_num) (Or.inr hy) h
  · intro bx hn
    exact (not_lt_of_ge hy hn).elim
  · intro bx
    cases bx <;> norm_num [certificate, sign]

private noncomputable def rotation : ℂ := ⟨Real.sqrt 3 / 2, -(1 / 2)⟩

private theorem rotationNorm : ‖rotation‖ = 1 := by
  have hr : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs : ‖rotation‖ ^ 2 = 1 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [rotation]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hs

theorem small_disk (w : ℂ) (h : ‖w‖ ≤ 2 / 9) : region w := by
  have hr := Complex.abs_re_le_norm (w * rotation)
  rw [norm_mul, rotationNorm, mul_one] at hr
  have hbound := (abs_le.mp hr).1
  rw [Complex.mul_re] at hbound
  dsimp [rotation] at hbound
  have hs : (14 / 9 : ℝ) ≤ Real.sqrt 3 := by
    apply (sq_le_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt (by norm_num)]
    norm_num
  unfold region
  linarith

theorem rectangle (w : ℂ) (hx₀ : 0 ≤ w.re) (hx₁ : w.re ≤ 11 / 5)
    (hy₀ : -(1 / 5 : ℝ) ≤ w.im) (hy₁ : w.im ≤ 0) : region w := by
  apply ofApprox (by linarith)
  have hTop : approx (w.re : ℂ) := by
    unfold approx
    rw [Complex.norm_real, Real.norm_of_nonneg hx₀]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_div, add_zero]
    linarith
  let bl : ℂ := ⟨0, -(1 / 5)⟩
  let br : ℂ := ⟨11 / 5, -(1 / 5)⟩
  have hbl : approx bl := by
    apply (sq_le_sq₀ (norm_nonneg bl) (by norm_num [bl])).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [bl]
  have hbr : approx br := by
    apply (sq_le_sq₀ (norm_nonneg br) (by norm_num [br])).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    norm_num [br]
  let s := w.re / (11 / 5)
  have hs₀ : 0 ≤ s := div_nonneg hx₀ (by norm_num)
  have hs₁ : s ≤ 1 := (div_le_one (by norm_num)).mpr hx₁
  let bot : ℂ := ⟨w.re, -(1 / 5)⟩
  have hb : (1 - s) • bl + s • br = bot := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.smul_re, smul_eq_mul]
      dsimp [bl, br, bot, s]
      ring
    · simp only [Complex.add_im, Complex.smul_im, smul_eq_mul]
      dsimp [bl, br, bot, s]
      ring
  have hBot : approx bot := hb ▸ approx_mix hs₀ hs₁ hbl hbr
  let t := (-5 : ℝ) * w.im
  have ht₀ : 0 ≤ t := by dsimp [t]; linarith
  have ht₁ : t ≤ 1 := by dsimp [t]; linarith
  have hm : (1 - t) • (w.re : ℂ) + t • bot = w := by
    apply Complex.ext <;> simp [Complex.smul_re, Complex.smul_im, bot, t] <;> ring
  exact hm ▸ approx_mix ht₀ ht₁ hTop hBot

theorem parabolicDirection :
    ∃ (u : ℂ) (c : ℝ), 0 < c ∧ ‖u‖ = 1 ∧ u.re = 2 * c ∧
      ∀ w : ℂ, region w → ‖w‖ - (w * u ^ 2).re ≤ 2 * c ^ 2 := by
  have hr : Real.sqrt (3 : ℝ) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let a := Real.sqrt ((2 + Real.sqrt 3) / 4)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have ha2 : a ^ 2 = (2 + Real.sqrt 3) / 4 := Real.sq_sqrt (by positivity)
  let b := 1 / (4 * a)
  have hab : 2 * a * b = 1 / 2 := by
    dsimp [b]
    field_simp [ha.ne']
    norm_num
  have hb2 : b ^ 2 = (2 - Real.sqrt 3) / 4 := by
    have hmul : a ^ 2 * (2 - Real.sqrt 3) = 1 / 4 := by
      rw [ha2]
      nlinarith
    dsimp [b]
    field_simp [ha.ne']
    nlinarith
  let u : ℂ := ⟨a, -b⟩
  have hu : ‖u‖ = 1 := by
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [u]
    nlinarith
  have hu2 : u ^ 2 = rotation := by
    rw [pow_two]
    apply Complex.ext
    · rw [Complex.mul_re]
      dsimp [u, rotation]
      nlinarith
    · rw [Complex.mul_im]
      dsimp [u, rotation]
      nlinarith
  refine ⟨u, a / 2, by positivity, hu, by dsimp [u]; ring, ?_⟩
  intro w hw
  rw [hu2, Complex.mul_re]
  dsimp [rotation]
  unfold region at hw
  nlinarith

end SternRegion

namespace OMA.SternDisk

theorem re_bounds {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 1 ≤ z.re ∧ z.re ≤ 3 := by
  have h : |z.re - 2| ≤ 1 := by simpa using (Complex.abs_re_le_norm (z - 2)).trans hz
  obtain ⟨hl, hh⟩ := abs_le.mp h
  exact ⟨by linarith, by linarith⟩

theorem norm_lower {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 1 ≤ ‖z‖ :=
  (re_bounds hz).1.trans ((le_abs_self z.re).trans (Complex.abs_re_le_norm z))

private theorem disk_sq {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : (z.re - 2) ^ 2 + z.im ^ 2 ≤ 1 := by
  have h : ‖z - 2‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr hz
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  norm_num [Complex.sub_re, Complex.sub_im] at h
  nlinarith only [h]

theorem sq_norm_le_four_re_sub_three {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    Complex.normSq z ≤ 4 * z.re - 3 := by
  rw [Complex.normSq_apply]
  nlinarith only [disk_sq hz]

theorem three_im_sq_le_re_sq {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 3 * z.im ^ 2 ≤ z.re ^ 2 := by
  nlinarith only [disk_sq hz, sq_nonneg (2 * z.re - 3)]

theorem re_sq_nonneg {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 0 ≤ (z ^ 2).re := by
  rw [pow_two, Complex.mul_re]
  nlinarith only [three_im_sq_le_re_sq hz, sq_nonneg z.im]

private theorem inv_parts (z : ℂ) :
    z⁻¹.re = z.re / Complex.normSq z ∧ z⁻¹.im = -z.im / Complex.normSq z := by
  constructor <;> simp only [Complex.inv_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add, add_zero, div_eq_mul_inv]

theorem inv_re_lower {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : (1 / 3 : ℝ) ≤ z⁻¹.re := by
  have hpos : 0 < Complex.normSq z := by rw [← Complex.sq_norm]; nlinarith [norm_lower hz]
  rw [(inv_parts z).1, le_div_iff₀ hpos]
  nlinarith only [sq_norm_le_four_re_sub_three hz, (re_bounds hz).2]

theorem sub_one_inv_re_lower {z : ℂ} (hz : ‖z - 2‖ ≤ 1) (hz₁ : z ≠ 1) :
    (1 / 2 : ℝ) ≤ (z - 1)⁻¹.re := by
  have hp : 0 < Complex.normSq (z - 1) := by
    rw [← Complex.sq_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁))
  rw [(inv_parts (z - 1)).1, le_div_iff₀ hp]
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  nlinarith only [disk_sq hz]

private theorem inverse_in_cone {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    3 * z⁻¹.im ^ 2 ≤ z⁻¹.re ^ 2 := by
  rw [(inv_parts z).1, (inv_parts z).2, div_pow, div_pow, neg_sq]
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (three_im_sq_le_re_sq hz) (sq_nonneg _)

private theorem re_pow_two (w : ℂ) : (w ^ 2).re = w.re ^ 2 - w.im ^ 2 := by
  rw [pow_two, Complex.mul_re]
  ring

private theorem re_pow_three (w : ℂ) : (w ^ 3).re = w.re * (w.re ^ 2 - 3 * w.im ^ 2) := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem re_pow_four (w : ℂ) :
    (w ^ 4).re = (w.re ^ 2 - w.im ^ 2) ^ 2 - 4 * w.re ^ 2 * w.im ^ 2 := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem im_pow_two (w : ℂ) : (w ^ 2).im = 2 * w.re * w.im := by
  rw [pow_two, Complex.mul_im]
  ring

private theorem im_pow_three (w : ℂ) : (w ^ 3).im = w.im * (3 * w.re ^ 2 - w.im ^ 2) := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

private theorem im_pow_four (w : ℂ) : (w ^ 4).im = 4 * w.re * w.im * (w.re ^ 2 - w.im ^ 2) := by
  norm_num [pow_succ, Complex.mul_re, Complex.mul_im]
  ring

theorem inverse_sq_re_nonneg {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 0 ≤ (z⁻¹ ^ 2).re := by
  rw [re_pow_two]
  nlinarith only [inverse_in_cone hz, sq_nonneg z⁻¹.im]

theorem inverse_cube_re_nonneg {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : 0 ≤ (z⁻¹ ^ 3).re := by
  rw [re_pow_three]
  exact mul_nonneg (by linarith only [inv_re_lower hz]) (sub_nonneg.mpr (inverse_in_cone hz))

theorem inverse_four_re_abs_le {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    |(z⁻¹ ^ 4).re| ≤ (z⁻¹ ^ 2).re := by
  let w := z⁻¹
  let x := w.re ^ 2 - w.im ^ 2
  let r := w.re ^ 2 + w.im ^ 2
  have hr₀ : 0 ≤ r := by dsimp [r]; positivity
  have hr₁ : r ≤ 1 := by
    have h : ‖w‖ ≤ 1 := by
      dsimp [w]; rw [norm_inv]; exact inv_le_one_of_one_le₀ (norm_lower hz)
    have hs : ‖w‖ ^ 2 ≤ (1 : ℝ) ^ 2 := (sq_le_sq₀ (norm_nonneg _) (by norm_num)).mpr h
    rw [Complex.sq_norm, Complex.normSq_apply] at hs
    dsimp [r]
    nlinarith only [hs]
  have hx₀ : r / 2 ≤ x := by dsimp [r, x, w]; nlinarith only [inverse_in_cone hz]
  have hx₁ : x ≤ r := by dsimp [x, r]; nlinarith [sq_nonneg w.im]
  have hx : 0 ≤ x := by linarith only [hx₀, hr₀]
  have hlow : (r / 2) ^ 2 ≤ x ^ 2 := (sq_le_sq₀ (by positivity) hx).mpr hx₀
  have hhigh : x ^ 2 ≤ x := by
    have h := mul_le_mul_of_nonneg_left (hx₁.trans hr₁) hx
    nlinarith only [h]
  have hr_sq : r ^ 2 ≤ r := by nlinarith only [mul_le_mul_of_nonneg_left hr₁ hr₀]
  have hw : (w ^ 4).re = 2 * x ^ 2 - r ^ 2 := by rw [re_pow_four]; dsimp [x, r]; ring
  change |(w ^ 4).re| ≤ (w ^ 2).re
  rw [re_pow_two]
  change |(w ^ 4).re| ≤ x
  rw [abs_le]
  constructor
  · nlinarith only [hw, hlow, hr_sq, hx₀]
  · rw [re_pow_four]
    change x ^ 2 - 4 * w.re ^ 2 * w.im ^ 2 ≤ x
    nlinarith only [hhigh, mul_nonneg (sq_nonneg w.re) (sq_nonneg w.im)]

theorem inverse_powers_im_nonpos {z : ℂ} (hz : ‖z - 2‖ ≤ 1) (hupper : 0 ≤ z.im) :
    z⁻¹.im ≤ 0 ∧ (z⁻¹ ^ 2).im ≤ 0 ∧ (z⁻¹ ^ 3).im ≤ 0 ∧ (z⁻¹ ^ 4).im ≤ 0 := by
  have hr : 0 ≤ z⁻¹.re := by linarith only [inv_re_lower hz]
  have hi : z⁻¹.im ≤ 0 := by
    rw [(inv_parts z).2]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hupper) (Complex.normSq_nonneg z)
  have hsq : 0 ≤ z⁻¹.re ^ 2 - z⁻¹.im ^ 2 := by nlinarith only [inverse_in_cone hz, sq_nonneg z⁻¹.im]
  have hc : 0 ≤ 3 * z⁻¹.re ^ 2 - z⁻¹.im ^ 2 := by nlinarith only [inverse_in_cone hz, sq_nonneg z⁻¹.im]
  refine ⟨hi, ?_, ?_, ?_⟩
  · rw [im_pow_two]; exact mul_nonpos_of_nonneg_of_nonpos (by positivity) hi
  · rw [im_pow_three]; exact mul_nonpos_of_nonpos_of_nonneg hi hc
  · rw [im_pow_four]; exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by positivity) hi) hsq

theorem inverse_im_nonneg {z : ℂ} (h : z.im ≤ 0) : 0 ≤ z⁻¹.im := by
  rw [(inv_parts z).2]
  exact div_nonneg (neg_nonneg.mpr h) (Complex.normSq_nonneg z)

theorem inverse_in_disk {z : ℂ} {c : ℝ} (hc : 0 < c) (hre : 1 ≤ 2 * c * z.re) :
    ‖z⁻¹ - (c : ℂ)‖ ≤ c := by
  have hz : z ≠ 0 := by
    intro h
    norm_num [h] at hre
  have hs : ‖1 - (c : ℂ) * z‖ ^ 2 ≤ (c * ‖z‖) ^ 2 := by
    rw [mul_pow, Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    nlinarith only [hre]
  have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hs
  have he : z⁻¹ - (c : ℂ) = (1 - (c : ℂ) * z) / z := by field_simp [hz]
  rw [he, norm_div, div_le_iff₀ (norm_pos_iff.mpr hz)]
  exact h

end OMA.SternDisk

/-!
Bounds for normalized Stern coefficients arising from large runs.
-/

open SternRuns (geom)

namespace SternCoeff

structure Bounds (z : ℂ) : Prop where
  lower : ∀ n : ℕ, 0 < n → min (n : ℝ) (11 / 2) ≤ ‖geom z n‖
  five : 5 * ‖z‖ ≤ ‖geom z 5‖
  six : 6 * ‖z‖ ≤ ‖geom z 6‖

noncomputable def coeff (z : ℂ) (a b : ℕ) : ℂ := z ^ a / (geom z a * geom z b)

theorem lowerInteger {z : ℂ} (G : Bounds z) {n k : ℕ}
    (hk : 0 < k) (hkn : k ≤ n) (hk₅ : k ≤ 5) : (k : ℝ) ≤ ‖geom z n‖ := by
  apply le_trans (le_min ?_ ?_) (G.lower n (lt_of_lt_of_le hk hkn))
  · exact_mod_cast hkn
  · have h : (k : ℝ) ≤ 5 := by exact_mod_cast hk₅
    linarith

theorem geomNeZero {z : ℂ} (G : Bounds z) {n : ℕ} (hn : 0 < n) :
    geom z n ≠ 0 := by
  have h := lowerInteger G (n := n) (k := 1) (by decide) (by omega) (by decide)
  intro he
  norm_num [he] at h

private theorem euler (z : ℂ) (n : ℕ) : (z - 1) * geom z n = z ^ n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
      rw [SternRuns.geom_succ_right, mul_add, ih, pow_succ]
      ring

private theorem normInput {z : ℂ} (hd : ‖z - 2‖ ≤ 1) : 1 ≤ ‖z‖ :=
  OMA.SternDisk.norm_lower hd

private theorem reInput {z : ℂ} (hd : ‖z - 2‖ ≤ 1) : 1 ≤ z.re ∧ z.re ≤ 3 :=
  OMA.SternDisk.re_bounds hd

private theorem radicalInput {z : ℂ} (hd : ‖z - 2‖ ≤ 1) :
    ‖z - 1‖ + 1 / 2 ≤ ‖z‖ := by
  have hd' := OMA.SternDisk.sq_norm_le_four_re_sub_three hd
  rw [Complex.normSq_apply] at hd'
  have h₁ : ‖z - 1‖ ^ 2 ≤ (‖z‖ ^ 2 - 1) / 2 := by
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, sub_zero]
    nlinarith
  have hR := normInput hd
  have h₀ : 0 ≤ ‖z‖ - 1 / 2 := by linarith
  have hv : ‖z - 1‖ ≤ ‖z‖ - 1 / 2 :=
    (sq_le_sq₀ (norm_nonneg _) h₀).mp (by nlinarith [sq_nonneg (‖z‖ - 1)])
  linarith

private theorem numeratorForm {z : ℂ} {a : ℕ} (h : geom z a ≠ 0) :
    z ^ a / geom z a = z - 1 + 1 / geom z a := by
  apply (div_eq_iff h).mpr
  rw [add_mul, div_mul_cancel₀ _ h, euler]
  ring

private theorem numeratorBound {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (G : Bounds z)
    {a : ℕ} (ha : 0 < a) : ‖z ^ a / geom z a‖ ≤ ‖z‖ := by
  by_cases ha' : a = 1
  · simp [ha', geom]
  have hnorm := lowerInteger G (n := a) (k := 2) (by decide) (by omega) (by decide)
  have hInv : ‖(1 : ℂ) / geom z a‖ ≤ 1 / 2 := by
    rw [norm_div, norm_one]
    exact one_div_le_one_div_of_le (by norm_num) hnorm
  rw [numeratorForm (geomNeZero G ha)]
  have h := norm_add_le (z - 1) ((1 : ℂ) / geom z a)
  linarith [radicalInput hd]

private theorem ratioBoundForBigB {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (G : Bounds z)
    {b : ℕ} (hb : 5 ≤ b) : ‖z‖ / ‖geom z b‖ ≤ 2 / 9 := by
  have hz : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (normInput hd)
  have nz : z ≠ 0 := norm_pos_iff.mp hz
  have hb₀ : 0 < b := by omega
  have hB := norm_pos_iff.mpr (geomNeZero G hb₀)
  rcases Nat.eq_or_lt_of_le hb with rfl | hb
  · apply (div_le_iff₀ hB).2
    linarith [G.five]
  rcases Nat.eq_or_lt_of_le (show 6 ≤ b by omega) with rfl | hb₆
  · apply (div_le_iff₀ hB).2
    linarith [G.six]
  have hh : (11 / 2 : ℝ) ≤ ‖geom z (b - 1)‖ := by
    have hNat : 6 ≤ b - 1 := by omega
    have hR : (6 : ℝ) ≤ ((b - 1 : ℕ) : ℝ) := by exact_mod_cast hNat
    have h := G.lower (b - 1) (by omega)
    rwa [min_eq_right (by linarith : (11 / 2 : ℝ) ≤ ((b - 1 : ℕ) : ℝ))] at h
  have he : geom z (b - 1) = geom z b / z - 1 / z := by
    have h := SternRuns.geom_succ_left z (b - 1)
    rw [show b - 1 + 1 = b by omega] at h
    rw [h]
    field_simp [nz]
    <;> ring
  have hI : ‖(1 : ℂ) / z‖ ≤ 1 := by
    rw [norm_div, norm_one]
    exact (div_le_one hz).mpr (normInput hd)
  have hsum : ‖geom z (b - 1)‖ ≤ ‖geom z b‖ / ‖z‖ + 1 := by
    rw [he]
    have h := norm_sub_le (geom z b / z) (1 / z)
    rw [norm_div (geom z b) z] at h
    linarith
  apply (div_le_iff₀ hB).2
  have hh' : (9 / 2 : ℝ) ≤ ‖geom z b‖ / ‖z‖ := by linarith
  have hmul := (le_div_iff₀ hz).1 hh'
  linarith

theorem coeffBigB {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (G : Bounds z) {a b : ℕ}
    (ha : 0 < a) (hb : 5 ≤ b) : SternRegion.region (coeff z a b) := by
  apply SternRegion.small_disk
  unfold coeff
  rw [← div_div, norm_div]
  exact (div_le_div_of_nonneg_right (numeratorBound hd G ha) (norm_nonneg _)).trans
    (ratioBoundForBigB hd G hb)

private theorem coefficientForm {z : ℂ} (G : Bounds z) {a b : ℕ} (ha : 0 < a) :
    coeff z a b = (z - 1) / geom z b + 1 / (geom z a * geom z b) := by
  rw [coeff, ← div_div, numeratorForm (geomNeZero G ha), add_div, div_div]

private theorem errorBound {z : ℂ} (G : Bounds z) {a b k : ℕ} (ha : 5 ≤ a)
    (hk : 0 < k) (hkb : k ≤ b) (hk₅ : k ≤ 5) :
    ‖(1 : ℂ) / (geom z a * geom z b)‖ ≤ 1 / (5 * k) := by
  have ha₁ := lowerInteger G (k := 5) (by decide) ha le_rfl
  have hb₁ := lowerInteger G hk hkb hk₅
  have hkR : 0 < (k : ℝ) := by exact_mod_cast hk
  rw [norm_div, norm_one, norm_mul]
  apply one_div_le_one_div_of_le (by positivity)
  exact mul_le_mul ha₁ hb₁ hkR.le (norm_nonneg _)

private theorem diskCoordinates {z : ℂ} (hd : ‖z - 2‖ ≤ 1) :
    (z.re - 2) ^ 2 + z.im ^ 2 ≤ 1 := by
  have h := (sq_le_sq₀ (norm_nonneg _) zero_le_one).2 hd
  rw [Complex.sq_norm, Complex.normSq_apply] at h
  norm_num [Complex.sub_re, Complex.sub_im] at h
  nlinarith only [h]

private theorem geomOne (z : ℂ) : geom z 1 = 1 := by simp [geom]

private theorem geomTwo (z : ℂ) : geom z 2 = 1 + z := by
  rw [show (2 : ℕ) = 1 + 1 by decide, SternRuns.geom_succ_right, geomOne, pow_one]

private theorem geomThree (z : ℂ) : geom z 3 = 1 + z + z ^ 2 := by
  rw [show (3 : ℕ) = 2 + 1 by decide, SternRuns.geom_succ_right, geomTwo]

private theorem geomFour (z : ℂ) : geom z 4 = 1 + z + z ^ 2 + z ^ 3 := by
  rw [show (4 : ℕ) = 3 + 1 by decide, SternRuns.geom_succ_right, geomThree]

private theorem norm_nonpos_sum {u e : ℂ} (hur : 0 ≤ u.re) (hui : 0 ≤ u.im)
    (hr : (u + e).re ≤ 0) (hi : (u + e).im ≤ 0) : ‖u + e‖ ≤ ‖e‖ := by
  have h₁ : |(u + e).re| ≤ |e.re| := by
    rw [abs_of_nonpos hr, Complex.add_re]
    linarith [neg_le_abs e.re]
  have h₂ : |(u + e).im| ≤ |e.im| := by
    rw [abs_of_nonpos hi, Complex.add_im]
    linarith [neg_le_abs e.im]
  have h₁' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h₁
  have h₂' := (sq_le_sq₀ (abs_nonneg _) (abs_nonneg _)).2 h₂
  rw [sq_abs, sq_abs] at h₁' h₂'
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
  nlinarith

theorem coeffBigAOne {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (hzIm : 0 ≤ z.im) (G : Bounds z)
    {a : ℕ} (ha : 5 ≤ a) : SternRegion.region (coeff z a 1) := by
  have ha₀ : 0 < a := by omega
  rw [coefficientForm G ha₀, geomOne, div_one, mul_one]
  let e := (1 : ℂ) / geom z a
  let u := z - 1
  change SternRegion.region (u + e)
  have hE : ‖e‖ ≤ 1 / 5 := by
    have h := errorBound G (b := 1) (k := 1) ha (by decide) le_rfl (by decide)
    simpa [e, geomOne] using h
  have eRe := abs_le.mp ((Complex.abs_re_le_norm e).trans hE)
  have eIm := abs_le.mp ((Complex.abs_im_le_norm e).trans hE)
  have uRe : 0 ≤ u.re := by simp [u, (reInput hd).1]
  have uRe' : u.re ≤ 2 := by
    rw [show u.re = z.re - 1 by simp [u]]
    linarith [(reInput hd).2]
  have uIm : 0 ≤ u.im := by simpa [u] using hzIm
  by_cases hi : 0 ≤ (u + e).im
  · apply SternRegion.upper_disk_one _ hi
    rw [show u + e - 1 = (z - 2) + e by dsimp [u]; ring]
    have h := norm_add_le (z - 2) e
    linarith
  · have him : (u + e).im ≤ 0 := le_of_lt (lt_of_not_ge hi)
    by_cases hr : 0 ≤ (u + e).re
    · apply SternRegion.rectangle _ hr _ _ him
      · rw [Complex.add_re]
        linarith [eRe.2]
      · rw [Complex.add_im]
        linarith [eIm.1]
    · apply SternRegion.small_disk
      have h := norm_nonpos_sum uRe uIm (le_of_lt (lt_of_not_ge hr)) him
      linarith

private theorem mobius_quarter {z : ℂ} (hd : ‖z - 2‖ ≤ 1) :
    ‖(z - 1) / (1 + z) - ((1 / 4 : ℝ) : ℂ)‖ ≤ 1 / 4 := by
  have hR := (reInput hd).1
  have hne : (1 : ℂ) + z ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp only [Complex.add_re, Complex.one_re, Complex.zero_re] at hr
    linarith
  have hnorm : ‖3 * z - 5‖ ≤ ‖1 + z‖ := by
    have h := diskCoordinates hd
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    norm_num [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im]
    nlinarith
  have hEq : (z - 1) / (1 + z) - ((1 / 4 : ℝ) : ℂ) =
      (3 * z - 5) / (4 * (1 + z)) := by
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
    field_simp [hne]
    ring
  rw [hEq, norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  apply (div_le_iff₀ (by positivity : 0 < 4 * ‖1 + z‖)).2
  linarith

theorem coeffBigATwo {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (G : Bounds z) {a : ℕ}
    (ha : 5 ≤ a) : SternRegion.region (coeff z a 2) := by
  apply SternRegion.disk_one_quarter
  rw [coefficientForm G (by omega)]
  let v := (z - 1) / geom z 2 - ((1 / 4 : ℝ) : ℂ)
  let e := (1 : ℂ) / (geom z a * geom z 2)
  have hV : ‖v‖ ≤ 1 / 4 := by simpa [v, geomTwo] using mobius_quarter hd
  have hE : ‖e‖ ≤ 1 / 10 := by
    change ‖(1 : ℂ) / (geom z a * geom z 2)‖ ≤ 1 / 10
    convert errorBound G (k := 2) ha (by decide) le_rfl (by decide) using 1 <;> norm_num
  rw [show (z - 1) / geom z 2 + e - ((1 / 4 : ℝ) : ℂ) = v + e by dsimp [v]; ring]
  have h := norm_add_le v e
  linarith

private theorem reciprocal_centre {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (hz : z ≠ 1)
    {b : ℕ} (hb₃ : 3 ≤ b) (hb₄ : b ≤ 4) :
    ‖(z - 1) / geom z b - ((1 / 9 : ℝ) : ℂ)‖ ≤ 1 / 9 := by
  have ho : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  have hr := (reInput hd).1
  have hinv := OMA.SternDisk.sub_one_inv_re_lower hd hz
  rw [Complex.inv_re, Complex.sub_re, Complex.one_re] at hinv
  have hb : (9 / 2 : ℝ) ≤ (geom z b / (z - 1)).re := by
    have hbb : b = 3 ∨ b = 4 := by omega
    rcases hbb with rfl | rfl
    · have hEq : geom z 3 / (z - 1) = z + 2 + 3 * (z - 1)⁻¹ := by
        rw [geomThree, ← div_eq_mul_inv]
        field_simp [ho]
        ring
      rw [hEq]
      norm_num [Complex.add_re, Complex.mul_re]
      linarith
    · have hEq : geom z 4 / (z - 1) = z ^ 2 + 2 * z + 3 + 4 * (z - 1)⁻¹ := by
        rw [geomFour, ← div_eq_mul_inv]
        field_simp [ho]
        ring
      rw [hEq]
      norm_num [Complex.add_re, Complex.mul_re]
      linarith [OMA.SternDisk.re_sq_nonneg hd]
  have hcond : 1 ≤ 2 * (1 / 9 : ℝ) * (geom z b / (z - 1)).re := by linarith
  simpa only [inv_div] using OMA.SternDisk.inverse_in_disk (by norm_num) hcond

theorem coeffBigAThreeFour {z : ℂ} (hd : ‖z - 2‖ ≤ 1) (G : Bounds z)
    {a b : ℕ} (ha : 5 ≤ a) (hb₃ : 3 ≤ b) (hb₄ : b ≤ 4) :
    SternRegion.region (coeff z a b) := by
  have ha₀ : 0 < a := by omega
  rw [coefficientForm G ha₀]
  let e := (1 : ℂ) / (geom z a * geom z b)
  have hE : ‖e‖ ≤ 1 / 15 := by
    change ‖(1 : ℂ) / (geom z a * geom z b)‖ ≤ 1 / 15
    convert errorBound G (k := 3) ha (by decide) hb₃ (by decide) using 1 <;> norm_num
  by_cases hz : z = 1
  · rw [hz, sub_self, zero_div, zero_add]
    apply SternRegion.small_disk
    dsimp [e] at hE
    rw [hz] at hE
    linarith
  · have hV := reciprocal_centre hd hz hb₃ hb₄
    apply SternRegion.disk_one_quarter
    let c₁ : ℂ := ((1 / 9 : ℝ) : ℂ)
    let c₂ : ℂ := ((1 / 4 : ℝ) : ℂ)
    have hdC : ‖c₁ - c₂‖ = 5 / 36 := by
      dsimp [c₁, c₂]
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      norm_num
    let v := (z - 1) / geom z b
    change ‖v + e - c₂‖ ≤ 7 / 20
    rw [show v + e - c₂ = (v - c₁) + (c₁ - c₂) + e by ring]
    have h₁ := norm_add_le (v - c₁) (c₁ - c₂)
    have h₂ := norm_add_le ((v - c₁) + (c₁ - c₂)) e
    change ‖v - c₁‖ ≤ 1 / 9 at hV
    linarith

end SternCoeff

namespace OMA.SternIrreducibility

open Polynomial OMA.S_oeis_a389917

private theorem fuel_stable (n : ℕ) : ∀ a b : ℕ, n ≤ a → n ≤ b → Bf a n = Bf b n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b ha hb
    cases a with
    | zero =>
      have hn : n = 0 := by omega
      subst n
      cases b <;> simp [Bf]
    | succ a =>
      cases b with
      | zero =>
        have hn : n = 0 := by omega
        simp [hn, Bf]
      | succ b =>
        by_cases hn₀ : n = 0
        · simp [hn₀, Bf]
        by_cases hn₁ : n = 1
        · simp [hn₁, Bf]
        simp only [Bf, if_neg hn₀, if_neg hn₁]
        have h₀ := ih (n / 2) (by omega) a b (by omega) (by omega)
        by_cases he : n % 2 = 0
        · simp only [if_pos he, h₀]
        · have h₁ := ih (n / 2 + 1) (by omega) a b (by omega) (by omega)
          simp only [if_neg he, h₀, h₁]

theorem Bf_eq_B {n f : ℕ} (h : n ≤ f) : Bf f n = B n :=
  fuel_stable n f n h le_rfl

theorem B_zero : B 0 = 0 := rfl

theorem B_one : B 1 = 1 := rfl

theorem B_two_mul (n : ℕ) : B (2 * n) = X * B n := by
  by_cases hn : n = 0
  · simp [hn, B_zero]
  have hr : B (2 * n) = Bf ((2 * n - 1) + 1) (2 * n) := by
    unfold B
    congr 1
    omega
  rw [hr, Bf, if_neg (by omega : 2 * n ≠ 0), if_neg (by omega : 2 * n ≠ 1),
    if_pos (by omega : (2 * n) % 2 = 0), show (2 * n) / 2 = n by omega,
    Bf_eq_B (by omega : n ≤ 2 * n - 1)]

theorem B_two_mul_add_one (n : ℕ) : B (2 * n + 1) = B n + B (n + 1) := by
  by_cases hn : n = 0
  · simp [hn, B_zero]
  change Bf (2 * n + 1) (2 * n + 1) = _
  rw [Bf, if_neg (by omega : 2 * n + 1 ≠ 0), if_neg (by omega : 2 * n + 1 ≠ 1),
    if_neg (by omega : (2 * n + 1) % 2 ≠ 0), show (2 * n + 1) / 2 = n by omega,
    Bf_eq_B (by omega : n ≤ 2 * n), Bf_eq_B (by omega : n + 1 ≤ 2 * n)]

private theorem eval_two_Bf (n : ℕ) : ∀ r : ℕ, n ≤ r → (Bf r n).eval 2 = (n : ℤ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro r hr
    cases r with
    | zero =>
      have hn : n = 0 := by omega
      simp [hn, Bf]
    | succ r =>
      by_cases hn₀ : n = 0
      · simp [hn₀, Bf]
      by_cases hn₁ : n = 1
      · simp [hn₁, Bf]
      rw [Bf, if_neg hn₀, if_neg hn₁]
      have h₀ := ih (n / 2) (by omega) r (by omega)
      by_cases he : n % 2 = 0
      · rw [if_pos he, eval_mul, eval_X, h₀]
        omega
      · have h₁ := ih (n / 2 + 1) (by omega) r (by omega)
        rw [if_neg he, eval_add, h₀, h₁]
        omega

theorem eval_two_B (n : ℕ) : (B n).eval 2 = (n : ℤ) :=
  eval_two_Bf n n le_rfl

private theorem product_norm_gt_one {roots : Multiset ℂ} (hne : roots ≠ 0)
    (h : ∀ z ∈ roots, 1 < ‖(2 : ℂ) - z‖) :
    1 < ‖(roots.map ((2 : ℂ) - ·)).prod‖ := by
  induction roots using Multiset.induction_on with
  | empty => exact (hne rfl).elim
  | cons a xs ih =>
    have ha := h a (by simp)
    by_cases hxs : xs = 0
    · simpa [hxs] using ha
    · have htail := ih hxs (fun z hz => h z (by simp [hz]))
      rw [Multiset.map_cons, Multiset.prod_cons, norm_mul]
      exact ha.trans_le (by
        simpa using mul_le_mul_of_nonneg_left htail.le (norm_nonneg ((2 : ℂ) - a)))

private theorem absolute_eval_gt_one (f : Polynomial ℤ) (hd : 0 < f.natDegree)
    (hroot : ∀ z : ℂ, f.eval₂ (Int.castRingHom ℂ) z = 0 → 1 < ‖(2 : ℂ) - z‖) :
    1 < |(↑(f.eval (2 : ℤ)) : ℝ)| := by
  let i := Int.castRingHom ℂ
  let g := f.map i
  have hi : Function.Injective i := Int.cast_injective
  have hf : f ≠ 0 := by intro hf; simp [hf] at hd
  have hs : g.Splits := IsAlgClosed.splits g
  have hgd : 0 < g.natDegree := by simpa [g, natDegree_map_eq_of_injective hi] using hd
  have hroots : g.roots ≠ 0 := by
    intro hr
    rw [hs.natDegree_eq_card_roots, hr] at hgd
    simp at hgd
  have hnorm := product_norm_gt_one hroots fun z hz => hroot z (by
    rw [eval₂_eq_eval_map]
    exact isRoot_of_mem_roots hz)
  have hlead : 1 ≤ ‖g.leadingCoeff‖ := by
    change 1 ≤ ‖(f.map i).leadingCoeff‖
    rw [leadingCoeff_map_of_injective hi]
    change 1 ≤ ‖(f.leadingCoeff : ℂ)‖
    rw [Complex.norm_intCast]
    have hpos : 0 < |f.leadingCoeff| := abs_pos.mpr (leadingCoeff_ne_zero.mpr hf)
    exact_mod_cast (show (1 : ℤ) ≤ |f.leadingCoeff| by omega)
  have heval : g.eval 2 = (↑(f.eval (2 : ℤ)) : ℂ) := by
    change (f.map i).eval 2 = _
    rw [eval_map]
    simpa [i] using (eval₂_at_apply (p := f) i (2 : ℤ))
  have hn := mul_le_mul_of_nonneg_right hlead (norm_nonneg (g.roots.map ((2 : ℂ) - ·)).prod)
  rw [one_mul, ← norm_mul, ← hs.eval_eq_prod_roots 2, heval, Complex.norm_intCast] at hn
  exact hnorm.trans_le hn

private theorem unit_of_eval_unit (f : Polynomial ℤ) (hu : IsUnit (f.eval 2))
    (hroot : ∀ z : ℂ, f.eval₂ (Int.castRingHom ℂ) z = 0 → 1 < ‖(2 : ℂ) - z‖) : IsUnit f := by
  have hd : f.natDegree = 0 := Nat.eq_zero_of_not_pos fun hpos => by
    have hn := absolute_eval_gt_one f hpos hroot
    have h₁ := Int.isUnit_iff_natAbs_eq.mp hu
    have hout : f.eval 2 = 1 ∨ f.eval 2 = -1 := by omega
    rcases hout with h | h <;> norm_num [h] at hn
  rw [eq_C_of_natDegree_eq_zero hd] at hu ⊢
  simp only [eval_C] at hu
  exact hu.map (C : ℤ →+* Polynomial ℤ)

def ZeroFree : Prop := ∀ n : ℕ, 0 < n → ∀ z : ℂ, ‖z - 2‖ ≤ 1 →
  (B n).eval₂ (Int.castRingHom ℂ) z ≠ 0

theorem irreducible_of_zero_free (hz : ZeroFree) : ∀ p : ℕ, p.Prime → Irreducible (B p) := by
  intro p hp
  have hev : Irreducible ((B p).eval 2) := by
    rw [eval_two_B]
    exact (Nat.prime_iff_prime_int.mp hp).irreducible
  refine irreducible_iff.mpr ⟨fun hu => (irreducible_iff.mp hev).1 (hu.map (evalRingHom 2)), ?_⟩
  intro f g hfg
  have he : (B p).eval 2 = f.eval 2 * g.eval 2 := by rw [hfg, eval_mul]
  have havoid (z : ℂ) (hzero : (B p).eval₂ (Int.castRingHom ℂ) z = 0) :
      1 < ‖(2 : ℂ) - z‖ := by
    rw [norm_sub_rev]
    exact lt_of_not_ge fun h => hz p hp.pos z h hzero
  rcases hev.isUnit_or_isUnit he with hf | hg
  · exact Or.inl (unit_of_eval_unit f hf fun z h => havoid z (by rw [hfg, eval₂_mul, h, zero_mul]))
  · exact Or.inr (unit_of_eval_unit g hg fun z h => havoid z (by rw [hfg, eval₂_mul, h, mul_zero]))


end OMA.SternIrreducibility

/-!
Combination of the geometric estimates with the exact Stern recurrence.
-/

namespace SternProof

open Polynomial OMA.S_oeis_a389917 OMA.SternIrreducibility

private theorem coefficients {z : ℂ} (hD : ‖z - 2‖ ≤ 1) (hIm : 0 ≤ z.im)
    (G : SternCoeff.Bounds z)
    (small : ∀ a b : ℕ, 0 < a → a ≤ 4 → 0 < b → b ≤ 4 →
      SternRegion.region (SternCoeff.coeff z a b)) :
    ∀ a b : ℕ, 0 < a → 0 < b → SternRegion.region (SternCoeff.coeff z a b) := by
  intro a b ha hb
  by_cases hb₅ : 5 ≤ b
  · exact SternCoeff.coeffBigB hD G ha hb₅
  by_cases ha₅ : 5 ≤ a
  · have hs : b = 1 ∨ b = 2 ∨ (3 ≤ b ∧ b ≤ 4) := by omega
    rcases hs with rfl | rfl | ⟨hl, hh⟩
    · exact SternCoeff.coeffBigAOne hD hIm G ha₅
    · exact SternCoeff.coeffBigATwo hD G ha₅
    · exact SternCoeff.coeffBigAThreeFour hD G ha₅ hl hh
  · exact small a b ha (by omega) hb (by omega)

private theorem upperNonzero {z : ℂ} (hD : ‖z - 2‖ ≤ 1) (hIm : 0 ≤ z.im)
    (G : SternCoeff.Bounds z)
    (small : ∀ a b : ℕ, 0 < a → a ≤ 4 → 0 < b → b ≤ 4 →
      SternRegion.region (SternCoeff.coeff z a b))
    (n : ℕ) (hn : 0 < n) : (B n).eval₂ (Int.castRingHom ℂ) z ≠ 0 := by
  have hz : z ≠ 0 := by
    intro he
    rw [he, zero_sub, norm_neg, show ‖(2 : ℂ)‖ = 2 by norm_num] at hD
    linarith
  obtain ⟨u, c, hc, hu, hRe, hpar⟩ := SternRegion.parabolicDirection
  let geometry : SternRuns.Geometry z :=
    { neZero := hz
      direction := u
      bound := c
      boundPos := hc
      unitDirection := hu
      reDirection := hRe
      geomNonzero := fun _ h => SternCoeff.geomNeZero G h
      coefficients := fun a b ha hb => hpar _ (coefficients hD hIm G small a b ha hb) }
  apply SternRuns.nonzeroOfRecurrence geometry
      (fun k => (B k).eval₂ (Int.castRingHom ℂ) z) _ _ _ _ n hn
  · simp [B_zero]
  · simp [B_one]
  · intro k
    simp only [B_two_mul, eval₂_mul, eval₂_X]
  · intro k
    simp only [B_two_mul_add_one, eval₂_add]

private theorem conjEval (p : Polynomial ℤ) (z : ℂ) :
    p.eval₂ (Int.castRingHom ℂ) ((starRingEnd ℂ) z) =
      (starRingEnd ℂ) (p.eval₂ (Int.castRingHom ℂ) z) := by
  have h : (starRingEnd ℂ).comp (Int.castRingHom ℂ) = Int.castRingHom ℂ := by ext n; simp
  rw [Polynomial.hom_eval₂, h]

theorem irreducibleFromEstimates
    (bounds : ∀ z : ℂ, ‖z - 2‖ ≤ 1 → SternCoeff.Bounds z)
    (small : ∀ z : ℂ, ‖z - 2‖ ≤ 1 → 0 ≤ z.im →
      ∀ a b : ℕ, 0 < a → a ≤ 4 → 0 < b → b ≤ 4 →
        SternRegion.region (SternCoeff.coeff z a b)) :
    ∀ p : ℕ, p.Prime → Irreducible (B p) := by
  apply irreducible_of_zero_free
  intro n hn z hD
  by_cases hIm : 0 ≤ z.im
  · exact upperNonzero hD hIm (bounds z hD) (small z hD hIm) n hn
  have hs₁ : ‖(starRingEnd ℂ) z - 2‖ ≤ 1 := by
    have htwo : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
    rw [show (starRingEnd ℂ) z - 2 = (starRingEnd ℂ) (z - 2) by rw [map_sub, htwo],
      Complex.norm_conj]
    exact hD
  have hs₂ : 0 ≤ ((starRingEnd ℂ) z).im := by change 0 ≤ -z.im; linarith
  have h := upperNonzero hs₁ hs₂ (bounds _ hs₁) (small _ hs₁ hs₂) n hn
  intro he
  rw [conjEval, he, map_zero] at h
  exact h rfl

end SternProof

namespace OMA.SternGeometricFinite

private def evaluate (u : ℝ) : List ℤ → ℝ
  | [] => 0
  | c :: cs => (c : ℝ) + u * evaluate u cs

private def addCoeffs : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | as, [] => as
  | a :: as, b :: bs => (a + b) :: addCoeffs as bs

private def scaleCoeffs (k : ℤ) (as : List ℤ) : List ℤ := as.map (k * ·)

private def affineMul (a b : ℤ) (cs : List ℤ) : List ℤ :=
  addCoeffs (scaleCoeffs a cs) (0 :: scaleCoeffs b cs)

private theorem evaluate_add (u : ℝ) (as bs : List ℤ) :
    evaluate u (addCoeffs as bs) = evaluate u as + evaluate u bs := by
  induction as generalizing bs with
  | nil => simp [addCoeffs, evaluate]
  | cons a as ih =>
    cases bs with
    | nil => simp [addCoeffs, evaluate]
    | cons b bs =>
      simp [addCoeffs, evaluate, ih]
      ring

private theorem evaluate_scale (u : ℝ) (k : ℤ) (as : List ℤ) :
    evaluate u (scaleCoeffs k as) = (k : ℝ) * evaluate u as := by
  induction as with
  | nil => simp [scaleCoeffs, evaluate]
  | cons a as ih =>
    change (↑(k * a) : ℝ) + u * evaluate u (scaleCoeffs k as) = _
    rw [ih]
    simp [evaluate]
    ring

private theorem evaluate_affine (u : ℝ) (a b : ℤ) (cs : List ℤ) :
    evaluate u (affineMul a b cs) = ((a : ℝ) + (b : ℝ) * u) * evaluate u cs := by
  simp only [affineMul, evaluate_add, evaluate, Int.cast_zero, zero_add, evaluate_scale]
  ring

private def rePowers : ℕ → List ℤ × List ℤ
  | 0 => ([1], [1, 2])
  | n + 1 =>
    let (a, b) := rePowers n
    (b, addCoeffs (affineMul 2 4 b) (affineMul (-1) (-8) a))

private def normPowers : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => affineMul 1 8 (normPowers n)

private def numerator (n : ℕ) : List ℤ :=
  addCoeffs (addCoeffs (normPowers n) (scaleCoeffs (-2) (rePowers n).1)) [1]

private def squaredLowerTest (n : ℕ) (bound : List ℤ) : List ℤ :=
  addCoeffs (numerator n).tail (scaleCoeffs (-1) bound)

private def linearEstimate (a b t : ℤ) : ℤ :=
  if 0 ≤ t then a * t else b * t

private def intervalLower (a b d : ℤ) : List ℤ → ℤ
  | [] => 0
  | c :: cs => c * d ^ (cs.length + 1) + linearEstimate a b (intervalLower a b d cs)

private theorem linearEstimate_sound {a b t : ℤ} {u : ℝ}
    (ha : (a : ℝ) ≤ u) (hb : u ≤ (b : ℝ)) :
    (linearEstimate a b t : ℝ) ≤ u * (t : ℝ) := by
  by_cases ht : 0 ≤ t
  · rw [linearEstimate, if_pos ht, Int.cast_mul]
    exact mul_le_mul_of_nonneg_right ha (by exact_mod_cast ht)
  · rw [linearEstimate, if_neg ht, Int.cast_mul]
    exact mul_le_mul_of_nonpos_right hb (by exact_mod_cast (le_of_not_ge ht))

private theorem intervalLower_sound {a b d : ℤ} {u : ℝ} (hd : 0 ≤ d) (hu : 0 ≤ u)
    (ha : (a : ℝ) ≤ (d : ℝ) * u) (hb : (d : ℝ) * u ≤ (b : ℝ)) (cs : List ℤ) :
    (intervalLower a b d cs : ℝ) ≤ (d : ℝ) ^ cs.length * evaluate u cs := by
  induction cs with
  | nil => simp [intervalLower, evaluate]
  | cons c cs ih =>
    rw [intervalLower, Int.cast_add, Int.cast_mul, Int.cast_pow]
    have hdu : 0 ≤ (d : ℝ) * u := mul_nonneg (by exact_mod_cast hd) hu
    calc
      _ ≤ (c : ℝ) * (d : ℝ) ^ (cs.length + 1) +
            ((d : ℝ) * u) * (intervalLower a b d cs : ℝ) :=
        add_le_add (le_refl _) (linearEstimate_sound ha hb)
      _ ≤ (c : ℝ) * (d : ℝ) ^ (cs.length + 1) +
            ((d : ℝ) * u) * ((d : ℝ) ^ cs.length * evaluate u cs) :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left ih hdu)
      _ = _ := by simp only [List.length_cons, evaluate, pow_succ]; ring

private theorem interval_nonneg {a b d : ℤ} {u : ℝ} (hd : 0 < d) (hu : 0 ≤ u)
    (ha : (a : ℝ) ≤ (d : ℝ) * u) (hb : (d : ℝ) * u ≤ (b : ℝ))
    {cs : List ℤ} (h : 0 ≤ intervalLower a b d cs) : 0 ≤ evaluate u cs := by
  have hp := (show (0 : ℝ) ≤ (intervalLower a b d cs : ℝ) by exact_mod_cast h).trans
    (intervalLower_sound hd.le hu ha hb cs)
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  by_contra hn
  exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (pow_pos hd' _) (lt_of_not_ge hn))

private def certified (cs : List ℤ) (a b d : ℤ) : ℕ → Bool
  | 0 => decide (0 ≤ intervalLower a b d cs)
  | k + 1 =>
    if 0 ≤ intervalLower a b d cs then true
    else certified cs (a + a) (a + b) (d + d) k &&
      certified cs (a + b) (b + b) (d + d) k

private theorem certified_sound (cs : List ℤ) (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    ∀ a b d : ℤ, 0 < d → (a : ℝ) ≤ (d : ℝ) * u → (d : ℝ) * u ≤ (b : ℝ) →
      certified cs a b d k = true → 0 ≤ evaluate u cs := by
  induction k with
  | zero =>
    intro a b d hd ha hb hc
    exact interval_nonneg hd hu ha hb (by simpa [certified] using hc)
  | succ k ih =>
    intro a b d hd ha hb hc
    by_cases h : 0 ≤ intervalLower a b d cs
    · exact interval_nonneg hd hu ha hb h
    simp only [certified, if_neg h, Bool.and_eq_true] at hc
    have hd' : 0 < d + d := by omega
    by_cases hm : (d : ℝ) * u ≤ ((a : ℝ) + (b : ℝ)) / 2
    · apply ih (a + a) (a + b) (d + d) hd' _ _ hc.1
      · push_cast; linarith
      · push_cast; linarith
    · apply ih (a + b) (b + b) (d + d) hd' _ _ hc.2
      · push_cast; linarith
      · push_cast; linarith

private theorem certified_on_unit_interval {cs : List ℤ} {k : ℕ}
    (hc : certified cs 0 1 1 k = true) {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1) :
    0 ≤ evaluate u cs := by
  apply certified_sound cs k h₀ 0 1 1 (by decide) _ _ hc
  · simpa using h₀
  · simpa using h₁

private def finiteTarget (n : ℕ) : List ℤ := [min (4 * (n : ℤ) ^ 2) 121]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem finite_certificates : ∀ i : Fin 41,
    certified (squaredLowerTest (i.val + 1) (finiteTarget (i.val + 1))) 0 1 1 13 = true := by
  decide

private def relativeTarget (n : ℕ) : List ℤ := [4 * (n : ℤ) ^ 2, 32 * (n : ℤ) ^ 2]

private theorem five_certificate : certified (squaredLowerTest 5 (relativeTarget 5)) 0 1 1 0 = true := by decide

private theorem six_certificate : certified (squaredLowerTest 6 (relativeTarget 6)) 0 1 1 0 = true := by decide

open scoped BigOperators

def geom (n : ℕ) (z : ℂ) : ℂ := ∑ i ∈ Finset.range n, z ^ i

theorem geom_mul_sub_one (n : ℕ) (z : ℂ) : geom n z * (z - 1) = z ^ n - 1 := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    simp only [geom, Finset.sum_range_succ, add_mul, pow_succ]
    change geom n z * (z - 1) + z ^ n * (z - 1) = _
    rw [ih]
    ring

private theorem complex_quadratic (z : ℂ) :
    z ^ 2 = ((2 * z.re : ℝ) : ℂ) * z - (Complex.normSq z : ℂ) := by
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, Complex.normSq_apply] <;> ring

private theorem re_pow_succ_succ (n : ℕ) (z : ℂ) :
    (z ^ (n + 2)).re = 2 * z.re * (z ^ (n + 1)).re - Complex.normSq z * (z ^ n).re := by
  have h : z ^ (n + 2) = ((2 * z.re : ℝ) : ℂ) * z ^ (n + 1) - (Complex.normSq z : ℂ) * z ^ n :=
    calc
      z ^ (n + 2) = z ^ 2 * z ^ n := by rw [← pow_add]; congr 1; omega
      _ = _ := by rw [complex_quadratic z, pow_succ]; ring
  rw [h]
  simp [Complex.mul_re]

private theorem rePowers_eval (u : ℝ) (z : ℂ) (hx : z.re = 1 + 2 * u)
    (hy : Complex.normSq z = 1 + 8 * u) (n : ℕ) :
    evaluate u (rePowers n).1 = (z ^ n).re ∧ evaluate u (rePowers n).2 = (z ^ (n + 1)).re := by
  induction n with
  | zero => norm_num [rePowers, evaluate, hx, mul_comm]
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change evaluate u (addCoeffs (affineMul 2 4 (rePowers n).2) (affineMul (-1) (-8) (rePowers n).1)) = _
    rw [evaluate_add, evaluate_affine, evaluate_affine, ih.1, ih.2, re_pow_succ_succ n z, hx, hy]
    norm_num
    ring

private theorem normPowers_eval (u : ℝ) (n : ℕ) :
    evaluate u (normPowers n) = (1 + 8 * u) ^ n := by
  induction n with
  | zero => norm_num [normPowers, evaluate]
  | succ n ih => rw [normPowers, evaluate_affine, ih, pow_succ]; norm_num; ring

private theorem numerator_eval (u : ℝ) (z : ℂ) (hx : z.re = 1 + 2 * u)
    (hy : Complex.normSq z = 1 + 8 * u) (n : ℕ) :
    evaluate u (numerator n) = (Complex.normSq z) ^ n - 2 * (z ^ n).re + 1 := by
  simp only [numerator, evaluate_add, normPowers_eval, evaluate_scale, (rePowers_eval u z hx hy n).1]
  rw [← hy]
  norm_num [evaluate]
  ring

private theorem remainder_eval (cs : List ℤ) (u : ℝ) (h : evaluate 0 cs = 0) :
    u * evaluate u cs.tail = evaluate u cs := by
  cases cs with
  | nil => simp [evaluate]
  | cons c cs =>
    have hc : (c : ℝ) = 0 := by simpa [evaluate] using h
    simp [evaluate, hc]

theorem normSq_sub_one (z : ℂ) :
    Complex.normSq (z - 1) = Complex.normSq z - 2 * z.re + 1 := by
  simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

theorem boundary_parameters {z : ℂ} (hz : ‖z - 2‖ = 1) :
    let u := Complex.normSq (z - 1) / 4
    0 ≤ u ∧ u ≤ 1 ∧ z.re = 1 + 2 * u ∧ Complex.normSq z = 1 + 8 * u := by
  dsimp
  have hboundary : Complex.normSq (z - 2) = 1 := by
    rw [← Complex.sq_norm, hz]
    norm_num
  have hs : Complex.normSq (z - 1) ≤ 4 := by
    rw [← Complex.sq_norm]
    have ht := norm_add_le (z - 2) (1 : ℂ)
    have he : z - 2 + 1 = z - 1 := by ring
    rw [he, hz, norm_one] at ht
    nlinarith [norm_nonneg (z - 1)]
  have hz1 := Complex.normSq_nonneg (z - 1)
  refine ⟨by linarith, by linarith, ?_, ?_⟩
  all_goals
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hboundary ⊢
    nlinarith

private theorem boundary_four_norm_sq {z : ℂ} (hz : ‖z - 2‖ = 1) (hz₁ : z ≠ 1) (n : ℕ) :
    evaluate (Complex.normSq (z - 1) / 4) (numerator n).tail = 4 * (‖geom n z‖ ^ 2) := by
  let u := Complex.normSq (z - 1) / 4
  obtain ⟨hu₀, hu₁, hu₂, hu₃⟩ := boundary_parameters hz
  have hhead : evaluate 0 (numerator n) = 0 := by
    rw [numerator_eval 0 1 (by norm_num) (by norm_num)]
    norm_num
  have hgeom : Complex.normSq (z ^ n - 1) = Complex.normSq (geom n z) * (4 * u) := by
    rw [← geom_mul_sub_one, Complex.normSq_mul]
    dsimp [u]
    ring
  have hprod : u * evaluate u (numerator n).tail = u * (4 * (‖geom n z‖ ^ 2)) := by
    change _ = _
    rw [remainder_eval _ _ hhead, numerator_eval u z hu₂ hu₃, ← map_pow Complex.normSq,
      ← normSq_sub_one, hgeom, Complex.sq_norm]
    ring
  have hup : u ≠ 0 := by
    have h : Complex.normSq (z - 1) ≠ 0 := by
      simpa [Complex.normSq_eq_zero, sub_eq_zero] using hz₁
    exact div_ne_zero h (by norm_num)
  exact mul_left_cancel₀ hup hprod

private theorem boundary_certificate {z : ℂ} (hz : ‖z - 2‖ = 1) (hz₁ : z ≠ 1) (n : ℕ)
    {target : List ℤ} {k : ℕ} (h : certified (squaredLowerTest n target) 0 1 1 k = true) :
    evaluate (Complex.normSq (z - 1) / 4) target ≤ 4 * (‖geom n z‖ ^ 2) := by
  obtain ⟨hu₀, hu₁, _, _⟩ := boundary_parameters hz
  have hnon := certified_on_unit_interval h hu₀ hu₁
  rw [squaredLowerTest, evaluate_add, evaluate_scale, boundary_four_norm_sq hz hz₁] at hnon
  norm_num at hnon
  linarith

theorem finite_boundary {z : ℂ} (hz : ‖z - 2‖ = 1) {n : ℕ} (hn₀ : 0 < n) (hn₁ : n < 42) :
    min (n : ℝ) (11 / 2) ≤ ‖geom n z‖ := by
  by_cases hz₁ : z = 1
  · subst z
    simp [geom]
  let i : Fin 41 := ⟨n - 1, by omega⟩
  have hindex : i.val + 1 = n := by dsimp [i]; omega
  have hcheck := finite_certificates i
  rw [hindex] at hcheck
  have h := boundary_certificate hz hz₁ n hcheck
  have hn := norm_nonneg (geom n z)
  by_cases hs : n ≤ 5
  · have hsℝ : (n : ℝ) ≤ 5 := by exact_mod_cast hs
    have hminℝ : min (n : ℝ) (11 / 2) = n := min_eq_left (by linarith)
    have hsℤ : (n : ℤ) ≤ 5 := by exact_mod_cast hs
    have hminℤ : min (4 * (n : ℤ) ^ 2) 121 = 4 * (n : ℤ) ^ 2 := min_eq_left (by nlinarith [show 0 ≤ (n : ℤ) by positivity])
    simp [finiteTarget, evaluate, hminℤ] at h
    rw [hminℝ]
    exact (sq_le_sq₀ (by positivity) hn).mp (by linarith)
  · have hsℝ : (6 : ℝ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    have hminℝ : min (n : ℝ) (11 / 2) = 11 / 2 := min_eq_right (by linarith)
    have hsℤ : (6 : ℤ) ≤ n := by exact_mod_cast (show 6 ≤ n by omega)
    have hminℤ : min (4 * (n : ℤ) ^ 2) 121 = 121 := min_eq_right (by nlinarith)
    simp [finiteTarget, evaluate, hminℤ] at h
    rw [hminℝ]
    exact (sq_le_sq₀ (by norm_num) hn).mp (by linarith)

theorem five_six_boundary {z : ℂ} (hz : ‖z - 2‖ = 1) {n : ℕ} (hn : n = 5 ∨ n = 6) :
    (n : ℝ) * ‖z‖ ≤ ‖geom n z‖ := by
  by_cases hz₁ : z = 1
  · subst z
    simp [geom]
  have hcheck : certified (squaredLowerTest n (relativeTarget n)) 0 1 1 0 = true := by
    rcases hn with rfl | rfl
    · exact five_certificate
    · exact six_certificate
  have hnorm := (boundary_parameters hz).2.2.2
  have h := boundary_certificate hz hz₁ n hcheck
  simp [relativeTarget, evaluate] at h
  have h' : (4 : ℝ) * ((n : ℝ) * ‖z‖) ^ 2 ≤ 4 * ‖geom n z‖ ^ 2 := by
    rw [mul_pow, Complex.sq_norm, hnorm]
    nlinarith
  exact (sq_le_sq₀ (by positivity) (norm_nonneg (geom n z))).mp (by linarith)

end OMA.SternGeometricFinite

namespace OMA.SternGeometricFinite

open Set

private theorem radial_power {r : ℝ} (hr : 1 ≤ r) (n : ℕ) (hn : 2 ≤ n) :
    1 + (n : ℝ) / 2 * (r ^ 2 - 1) ≤ r ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.eq_or_lt_of_le hn with rfl | hn
    · norm_num
    rcases Nat.eq_or_lt_of_le (show 3 ≤ n by omega) with rfl | hn
    · norm_num
      nlinarith [mul_nonneg (sq_nonneg (r - 1)) (show 0 ≤ r + 1 / 2 by linarith)]
    let m := n - 2
    have hmn : m + 2 = n := by dsimp [m]; omega
    have hmnℝ : (m : ℝ) + 2 = n := by exact_mod_cast hmn
    have hrec := ih m (by omega) (by omega)
    calc
      _ ≤ (1 + (m : ℝ) / 2 * (r ^ 2 - 1)) * r ^ 2 := by
        nlinarith [mul_nonneg (show 0 ≤ (m : ℝ) / 2 by positivity) (sq_nonneg (r ^ 2 - 1))]
      _ ≤ r ^ m * r ^ 2 := mul_le_mul_of_nonneg_right hrec (sq_nonneg r)
      _ = _ := by rw [← pow_add, hmn]

private theorem sin_eleven_quarters : (3 / 8 : ℝ) ≤ Real.sin (11 / 4) := by
  have hlo : (39 / 100 : ℝ) ≤ Real.pi - 11 / 4 := by linarith [Real.pi_gt_d2]
  have hhi : Real.pi - 11 / 4 ≤ Real.pi / 2 := by linarith [Real.pi_lt_four]
  have hs : Real.sin (39 / 100) ≤ Real.sin (Real.pi - 11 / 4) :=
    Real.strictMonoOn_sin.monotoneOn ⟨by linarith [Real.pi_pos], hlo.trans hhi⟩
      ⟨by linarith [Real.pi_pos], hhi⟩ hlo
  rw [Real.sin_pi_sub] at hs
  linarith [Real.sin_ge_sub_cube (by norm_num : (0 : ℝ) ≤ 39 / 100)]

private theorem sin_chord {v : ℝ} (h₀ : 0 ≤ v) (h₁ : v ≤ 11 / 4) :
    (3 / 22 : ℝ) * v ≤ Real.sin v := by
  let t := v / (11 / 4)
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have ht' : 0 ≤ 1 - t := by dsimp [t]; linarith
  have h := strictConcaveOn_sin_Icc.concaveOn.2
    (show (0 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨le_rfl, Real.pi_pos.le⟩)
    (show (11 / 4 : ℝ) ∈ Set.Icc 0 Real.pi from ⟨by norm_num, by linarith [Real.pi_gt_d2]⟩)
    ht' ht (by ring : (1 - t) + t = 1)
  have hv : (1 - t) * (0 : ℝ) + t * (11 / 4 : ℝ) = v := by dsimp [t]; ring
  simp only [smul_eq_mul, Real.sin_zero, mul_zero, zero_add] at h
  have hv' : t * (11 / 4 : ℝ) = v := by simpa using hv
  rw [hv'] at h
  have hh := mul_le_mul_of_nonneg_left sin_eleven_quarters ht
  exact (by dsimp [t] at *; linarith)

private theorem angle_bounds {z : ℂ} {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 11 / 168)
    (hx : z.re = 1 + 2 * t ^ 2) (hr : ‖z‖ ^ 2 = 1 + 8 * t ^ 2) (hi : 0 ≤ z.im) :
    2 * t * (1 - 5 * t ^ 2) ≤ z.arg ∧ z.arg ≤ 2 * t := by
  have ht2 : t ^ 2 ≤ (11 / 168 : ℝ) ^ 2 := pow_le_pow_left₀ ht ht' _
  have hsq : z.im ^ 2 = 4 * t ^ 2 * (1 - t ^ 2) := by
    rw [Complex.sq_norm, Complex.normSq_apply, hx] at hr
    nlinarith only [hr]
  have hf₁ : 0 ≤ 1 - t ^ 2 := by nlinarith only [ht2]
  have hf₅ : 0 ≤ 1 - 5 * t ^ 2 := by nlinarith only [ht2]
  have hlarge : 0 < ‖z‖ := by nlinarith [norm_nonneg z, sq_nonneg t]
  have hbound : ‖z‖ ≤ 1 + 4 * t ^ 2 := by
    have hsqBound : ‖z‖ ^ 2 ≤ (1 + 4 * t ^ 2) ^ 2 := by nlinarith only [hr, sq_nonneg (t ^ 2)]
    exact (sq_le_sq₀ (norm_nonneg z) (by positivity)).mp hsqBound
  have hImUpper : z.im ≤ 2 * t := by
    have hsqBound : z.im ^ 2 ≤ (2 * t) ^ 2 := by nlinarith only [hsq, sq_nonneg (t ^ 2)]
    exact (sq_le_sq₀ hi (by positivity)).mp hsqBound
  have hImLower : 2 * t * (1 - t ^ 2) ≤ z.im := by
    have hsqBound : (2 * t * (1 - t ^ 2)) ^ 2 ≤ z.im ^ 2 := by
      nlinarith only [hsq, mul_nonneg (sq_nonneg (t ^ 2)) hf₁]
    exact (sq_le_sq₀ (by positivity) hi).mp hsqBound
  have harg₀ : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hi
  have hx₀ : 0 < z.re := by rw [hx]; positivity
  have harg₁ : z.arg < Real.pi / 2 :=
    lt_of_abs_lt (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hx₀))
  constructor
  · have hfac : (1 - 5 * t ^ 2) * ‖z‖ ≤ 1 - t ^ 2 :=
      (mul_le_mul_of_nonneg_left hbound hf₅).trans (by nlinarith only [sq_nonneg (t ^ 2)])
    have hm := mul_le_mul_of_nonneg_left hfac (show 0 ≤ 2 * t by positivity)
    have hquot : 2 * t * (1 - 5 * t ^ 2) ≤ z.im / ‖z‖ :=
      (le_div_iff₀ hlarge).mpr (by nlinarith only [hm, hImLower])
    rw [← Complex.sin_arg] at hquot
    exact hquot.trans (Real.sin_le harg₀)
  · apply (Real.le_tan harg₀ harg₁).trans
    rw [Complex.tan_arg, div_le_iff₀ hx₀]
    exact hImUpper.trans (by rw [hx]; nlinarith only [mul_nonneg ht (sq_nonneg t)])

private theorem power_chord (z : ℂ) (n : ℕ) (hr : 1 ≤ ‖z‖)
    (hs : 0 ≤ Real.sin ((n : ℝ) * z.arg / 2)) :
    2 * Real.sin ((n : ℝ) * z.arg / 2) ≤ ‖z ^ n - 1‖ := by
  let v : ℝ := (n : ℝ) * z.arg / 2
  have hre : (z ^ n).re = ‖z‖ ^ n * Real.cos (2 * v) := by
    have hv : 2 * v = (n : ℝ) * z.arg := by dsimp [v]; ring
    have hpower : z ^ n = ((‖z‖ ^ n : ℝ) : ℂ) * Complex.exp (((2 * v : ℝ) : ℂ) * Complex.I) := by
      calc
        z ^ n = (((‖z‖ : ℝ) : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) ^ n := by
          rw [Complex.norm_mul_exp_arg_mul_I]
        _ = _ := by
          rw [mul_pow, ← Complex.exp_nat_mul, hv]
          push_cast
          congr 2 <;> ring
    rw [hpower, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_re]
    simp [Complex.mul_re, Complex.mul_im]
  have hR : 1 ≤ ‖z‖ ^ n := one_le_pow₀ hr
  have hcos : Real.cos (2 * v) = 1 - 2 * (Real.sin v) ^ 2 := by
    rw [Real.cos_two_mul]
    nlinarith only [Real.sin_sq_add_cos_sq v]
  have hnorm : ‖z ^ n - 1‖ ^ 2 = (‖z‖ ^ n - 1) ^ 2 +
      4 * ‖z‖ ^ n * (Real.sin v) ^ 2 := by
    rw [Complex.sq_norm, normSq_sub_one, ← Complex.sq_norm, norm_pow, hre, hcos]
    ring
  have hh : (2 * Real.sin v) ^ 2 ≤ ‖z ^ n - 1‖ ^ 2 := by
    nlinarith only [hnorm, sq_nonneg (‖z‖ ^ n - 1), mul_nonneg (sub_nonneg.mpr hR) (sq_nonneg (Real.sin v))]
  exact (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp hh

private theorem large_boundary_upper {z : ℂ} (hz : ‖z - 2‖ = 1) (hi : 0 ≤ z.im)
    {n : ℕ} (hn : 42 ≤ n) : (11 / 2 : ℝ) ≤ ‖geom n z‖ := by
  by_cases hz₁ : z = 1
  · subst z
    have hn' : (42 : ℝ) ≤ n := by exact_mod_cast hn
    simp [geom]
    linarith
  let t : ℝ := ‖z - 1‖ / 2
  have ht : 0 < t := by dsimp [t]; exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁)) (by norm_num)
  have hu : Complex.normSq (z - 1) / 4 = t ^ 2 := by rw [← Complex.sq_norm]; dsimp [t]; ring
  obtain ⟨_, _, hRe, hSq⟩ := boundary_parameters hz
  rw [hu] at hRe hSq
  rw [← Complex.sq_norm] at hSq
  have hR : 1 ≤ ‖z‖ := (sq_le_sq₀ (by norm_num) (norm_nonneg z)).mp (by nlinarith only [hSq, sq_nonneg t])
  have hN : (42 : ℝ) ≤ n := by exact_mod_cast hn
  have hgeom : ‖geom n z‖ * (2 * t) = ‖z ^ n - 1‖ := by
    have ht' : 2 * t = ‖z - 1‖ := by dsimp [t]; ring
    rw [ht', ← norm_mul, geom_mul_sub_one]
  by_cases hlarge : (11 / 2 : ℝ) ≤ 2 * (n : ℝ) * t
  · have hrad := radial_power hR n (by omega)
    rw [hSq] at hrad
    have hr := norm_sub_norm_le (z ^ n) (1 : ℂ)
    rw [norm_pow, norm_one, ← hgeom] at hr
    have hge : 2 * (n : ℝ) * t ≤ ‖geom n z‖ := by
      by_contra hb
      have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge hb) (show 0 < 2 * t by positivity)
      nlinarith only [hrad, hr, hbad]
    exact hlarge.trans hge
  · have ht' : t ≤ 11 / 168 := by
      nlinarith only [lt_of_not_ge hlarge, mul_le_mul_of_nonneg_right hN ht.le]
    obtain ⟨harg₁, harg₂⟩ := angle_bounds ht.le ht' hRe hSq hi
    let v : ℝ := (n : ℝ) * z.arg / 2
    have harg₀ : 0 ≤ z.arg := Complex.arg_nonneg_iff.mpr hi
    have hv₀ : 0 ≤ v := by dsimp [v]; positivity
    have hv₁ : v ≤ 11 / 4 := by
      dsimp [v]
      nlinarith only [mul_le_mul_of_nonneg_left harg₂ (show 0 ≤ (n : ℝ) by positivity), lt_of_not_ge hlarge]
    have hs := sin_chord hv₀ hv₁
    have hchord := power_chord z n hR (le_trans (by positivity : 0 ≤ (3 / 22 : ℝ) * v) hs)
    rw [← hgeom] at hchord
    have hfactor : (97 / 100 : ℝ) ≤ 1 - 5 * t ^ 2 := by
      nlinarith only [pow_le_pow_left₀ ht.le ht' 2]
    have hnv : (n : ℝ) * t * (97 / 100) ≤ v := by
      dsimp [v]
      nlinarith only [mul_le_mul_of_nonneg_left harg₁ (show 0 ≤ (n : ℝ) by positivity),
        mul_le_mul_of_nonneg_left hfactor (show 0 ≤ (n : ℝ) * t by positivity)]
    have hNeed : (11 / 2 : ℝ) * (2 * t) ≤ ‖geom n z‖ * (2 * t) := by
      nlinarith only [hchord, hs, hnv, mul_le_mul_of_nonneg_right hN ht.le, ht.le]
    by_contra hb
    have hbad := mul_lt_mul_of_pos_right (lt_of_not_ge hb) (show 0 < 2 * t by positivity)
    exact (not_lt_of_ge hNeed) hbad

theorem large_boundary {z : ℂ} (hz : ‖z - 2‖ = 1) {n : ℕ} (hn : 42 ≤ n) :
    (11 / 2 : ℝ) ≤ ‖geom n z‖ := by
  by_cases hi : 0 ≤ z.im
  · exact large_boundary_upper hz hi hn
  · have he : star z - (2 : ℂ) = star (z - 2) := by simp
    have hnorm : ‖star z - 2‖ = 1 := by rw [he, norm_star, hz]
    have hupper : 0 ≤ (star z).im := by simpa using le_of_lt (lt_of_not_ge hi)
    have h := large_boundary_upper hnorm hupper hn
    have hgeom : geom n (star z) = star (geom n z) := by simp [geom]
    rwa [hgeom, norm_star] at h

private theorem geom_nonzero_disk (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    geom n z ≠ 0 := by
  by_cases hz₁ : z = 1
  · subst z
    simpa [geom] using hn.ne'
  have hnorm : Complex.normSq (z - 2) ≤ 1 := by
    rw [← Complex.sq_norm]
    exact (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).mpr hz |>.trans_eq (by norm_num)
  have hs : 0 < Complex.normSq (z - 1) := by
    rw [← Complex.sq_norm]
    exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz₁))
  have hnormz : 1 < ‖z‖ := by
    apply (sq_lt_sq₀ (by norm_num) (norm_nonneg z)).mp
    rw [Complex.sq_norm]
    simp [Complex.normSq_apply, Complex.sub_re, Complex.sub_im] at hnorm hs ⊢
    nlinarith only [hnorm, hs]
  intro hzero
  have hzpow := geom_mul_sub_one n z
  rw [hzero, zero_mul] at hzpow
  have h := congrArg norm (sub_eq_zero.mp hzpow.symm)
  rw [norm_pow, norm_one] at h
  exact (ne_of_gt (one_lt_pow₀ hnormz hn.ne')) h

private theorem extend_from_boundary (n : ℕ) (hn : 0 < n) (p : ℂ → ℂ) (hp : Differentiable ℂ p)
    (c : ℝ) (hc : 0 < c) (hboundary : ∀ z : ℂ, ‖z - 2‖ = 1 → c * ‖p z‖ ≤ ‖geom n z‖)
    {z : ℂ} (hz : ‖z - 2‖ ≤ 1) : c * ‖p z‖ ≤ ‖geom n z‖ := by
  have hgeom : Differentiable ℂ (geom n) := by unfold geom; fun_prop
  have hclosure : closure (Metric.closedBall (2 : ℂ) 1) = Metric.closedBall 2 1 := Metric.isClosed_closedBall.closure_eq
  have hnz : ∀ w ∈ Metric.closedBall (2 : ℂ) 1, geom n w ≠ 0 := fun _ hw =>
    geom_nonzero_disk n hn (by simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw)
  have hd : DiffContOnCl ℂ (fun w => p w / geom n w) (Metric.closedBall (2 : ℂ) 1) := by
    refine ⟨hp.differentiableOn.div hgeom.differentiableOn hnz, ?_⟩
    rw [hclosure]
    exact hp.continuous.continuousOn.div hgeom.continuous.continuousOn hnz
  have hb : ∀ w ∈ frontier (Metric.closedBall (2 : ℂ) 1), ‖p w / geom n w‖ ≤ 1 / c := by
    intro w hw
    have hw' : ‖w - 2‖ = 1 := by
      simpa only [dist_eq_norm] using Metric.mem_sphere.mp (Metric.frontier_closedBall_subset_sphere hw)
    have hpos := norm_pos_iff.mpr (geom_nonzero_disk n hn hw'.le)
    rw [norm_div, div_le_div_iff₀ hpos hc, one_mul]
    simpa [mul_comm] using hboundary w hw'
  have hz' : z ∈ closure (Metric.closedBall (2 : ℂ) 1) := by
    rw [hclosure]
    exact Metric.mem_closedBall.mpr (by simpa only [dist_eq_norm] using hz)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall hd hb hz'
  rw [norm_div, div_le_div_iff₀ (norm_pos_iff.mpr (geom_nonzero_disk n hn hz)) hc, one_mul] at h
  simpa [mul_comm] using h

theorem geom_lower (n : ℕ) (hn : 0 < n) {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    min (n : ℝ) (11 / 2) ≤ ‖geom n z‖ := by
  have hpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmin : (0 : ℝ) < min (n : ℝ) (11 / 2) := lt_min hpos (by norm_num)
  simpa using extend_from_boundary n hn (fun _ => 1) (differentiable_const (1 : ℂ)) _ hmin (by
    intro w hw
    simp only [norm_one, mul_one]
    by_cases h : n < 42
    · exact finite_boundary hw hn h
    · exact (min_le_right (n : ℝ) (11 / 2)).trans (large_boundary hw (by omega : 42 ≤ n))) hz

theorem geom_five_six_lower {n : ℕ} (hn : n = 5 ∨ n = 6) {z : ℂ} (hz : ‖z - 2‖ ≤ 1) :
    (n : ℝ) * ‖z‖ ≤ ‖geom n z‖ := by
  have hn' : 0 < n := by omega
  exact extend_from_boundary n hn' id differentiable_id _ (by exact_mod_cast hn')
    (fun _ hw => five_six_boundary hw hn) hz


end OMA.SternGeometricFinite

/-!
Small-run coefficient estimates from Altizio, *Zeros of Stern polynomials in
the complex plane*, arXiv:2511.03847v1, §5. The analytic input is isolated in
the sign and real-part assumptions on the first few powers of `z`.
-/

open scoped BigOperators

namespace SternSmallRuns

theorem reciprocal_expansion (z : ℂ) (hz : z ≠ 0) (a b : ℕ) :
    (z ^ a / (SternRuns.geom z a * SternRuns.geom z b))⁻¹ =
      ∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, z ^ ((i : ℤ) + (j : ℤ) - (a : ℤ)) := by
  rw [inv_div, div_eq_mul_inv]
  unfold SternRuns.geom
  rw [Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  rw [zpow_sub₀ hz, zpow_add₀ hz, zpow_natCast, zpow_natCast, zpow_natCast, div_eq_mul_inv]

private theorem inverse_in_upper_disk (c : ℂ)
    (hre : (1 / 3 : ℝ) ≤ c⁻¹.re) (him : c⁻¹.im ≤ 0) :
    ‖c - ((3 / 2 : ℝ) : ℂ)‖ ≤ 3 / 2 ∧ 0 ≤ c.im := by
  have hc : c ≠ 0 := by
    intro h
    norm_num [h] at hre
  have hn := Complex.normSq_pos.mpr hc
  rw [Complex.inv_re] at hre
  rw [Complex.inv_im] at him
  have hr := (le_div_iff₀ hn).mp hre
  have hi := (div_le_iff₀ hn).mp him
  refine ⟨?_, by linarith⟩
  apply (sq_le_sq₀ (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 3 / 2)).mp
  rw [← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.ofReal_re, Complex.sub_im,
    Complex.ofReal_im, sub_zero] at hr ⊢
  nlinarith

theorem reciprocal_b_one (z : ℂ) (hz : z ≠ 0) (a : ℕ) (ha : 0 < a) (ha₄ : a ≤ 4)
    (hr₁ : (1 / 3 : ℝ) ≤ z⁻¹.re) (hr₂ : 0 ≤ ((z ^ 2)⁻¹).re)
    (hr₃ : 0 ≤ ((z ^ 3)⁻¹).re) (hr₄ : |((z ^ 4)⁻¹).re| ≤ ((z ^ 2)⁻¹).re)
    (hi₁ : z⁻¹.im ≤ 0) (hi₂ : ((z ^ 2)⁻¹).im ≤ 0)
    (hi₃ : ((z ^ 3)⁻¹).im ≤ 0) (hi₄ : ((z ^ 4)⁻¹).im ≤ 0) :
    let c := z ^ a / (SternRuns.geom z a * SternRuns.geom z 1)
    (1 / 3 : ℝ) ≤ c⁻¹.re ∧ c⁻¹.im ≤ 0 := by
  dsimp only
  rw [reciprocal_expansion z hz]
  have hr₄' : -((z ^ 2)⁻¹).re ≤ ((z ^ 4)⁻¹).re := (abs_le.mp hr₄).1
  interval_cases a <;>
    norm_num [Finset.sum_range_succ, zpow_negSucc, Complex.add_re, Complex.add_im,
      -Complex.inv_re, -Complex.inv_im] <;>
    constructor <;> linarith

theorem b_one_upperDisk (z : ℂ) (hz : z ≠ 0) (a : ℕ) (ha : 0 < a) (ha₄ : a ≤ 4)
    (hr₁ : (1 / 3 : ℝ) ≤ z⁻¹.re) (hr₂ : 0 ≤ ((z ^ 2)⁻¹).re)
    (hr₃ : 0 ≤ ((z ^ 3)⁻¹).re) (hr₄ : |((z ^ 4)⁻¹).re| ≤ ((z ^ 2)⁻¹).re)
    (hi₁ : z⁻¹.im ≤ 0) (hi₂ : ((z ^ 2)⁻¹).im ≤ 0)
    (hi₃ : ((z ^ 3)⁻¹).im ≤ 0) (hi₄ : ((z ^ 4)⁻¹).im ≤ 0) :
    let c := z ^ a / (SternRuns.geom z a * SternRuns.geom z 1)
    ‖c - ((3 / 2 : ℝ) : ℂ)‖ ≤ 3 / 2 ∧ 0 ≤ c.im := by
  have h := reciprocal_b_one z hz a ha ha₄ hr₁ hr₂ hr₃ hr₄ hi₁ hi₂ hi₃ hi₄
  exact inverse_in_upper_disk _ h.1 h.2

theorem reciprocal_b_two_to_four (z : ℂ) (hz : z ≠ 0) (a b : ℕ)
    (ha : 0 < a) (ha₄ : a ≤ 4) (hb : 2 ≤ b) (hb₄ : b ≤ 4)
    (hr₁ : (1 / 3 : ℝ) ≤ z⁻¹.re) (hr₂ : 0 ≤ ((z ^ 2)⁻¹).re)
    (hr₃ : 0 ≤ ((z ^ 3)⁻¹).re) (hr₄ : |((z ^ 4)⁻¹).re| ≤ ((z ^ 2)⁻¹).re)
    (hp₁ : 0 ≤ z.re) (hp₂ : 0 ≤ (z ^ 2).re) :
    (4 / 3 : ℝ) ≤ (z ^ a / (SternRuns.geom z a * SternRuns.geom z b))⁻¹.re := by
  rw [reciprocal_expansion z hz]
  have hr₄' : -((z ^ 2)⁻¹).re ≤ ((z ^ 4)⁻¹).re := (abs_le.mp hr₄).1
  interval_cases a <;> interval_cases b <;>
    norm_num [Finset.sum_range_succ, zpow_negSucc, Complex.add_re, -Complex.inv_re] <;> linarith

end SternSmallRuns

/-!
Altizio's zero-free disk for the Stern polynomials implies irreducibility
at prime indices. The formal proof combines a finite continued-fraction
argument, exact polynomial certificates and a geometric-series estimate.

David Altizio, *Zeros of Stern polynomials in the complex plane*
https://arxiv.org/abs/2511.03847
-/

namespace SternProof

open OMA.S_oeis_a389917

private theorem allBounds (z : ℂ) (hD : ‖z - 2‖ ≤ 1) : SternCoeff.Bounds z := by
  constructor
  · intro n hn
    simpa [SternRuns.geom, OMA.SternGeometricFinite.geom] using
      OMA.SternGeometricFinite.geom_lower n hn hD
  · simpa [SternRuns.geom, OMA.SternGeometricFinite.geom] using
      OMA.SternGeometricFinite.geom_five_six_lower (n := 5) (Or.inl rfl) hD
  · simpa [SternRuns.geom, OMA.SternGeometricFinite.geom] using
      OMA.SternGeometricFinite.geom_five_six_lower (n := 6) (Or.inr rfl) hD

private theorem smallCoefficients (z : ℂ) (hD : ‖z - 2‖ ≤ 1) (hi : 0 ≤ z.im)
    (a b : ℕ) (ha : 0 < a) (ha₄ : a ≤ 4) (hb : 0 < b) (hb₄ : b ≤ 4) :
    SternRegion.region (SternCoeff.coeff z a b) := by
  have hz : z ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le zero_lt_one (OMA.SternDisk.norm_lower hD))
  have h₁ := OMA.SternDisk.inv_re_lower hD
  have h₂ : 0 ≤ ((z ^ 2)⁻¹).re := by
    simpa only [inv_pow] using OMA.SternDisk.inverse_sq_re_nonneg hD
  have h₃ : 0 ≤ ((z ^ 3)⁻¹).re := by
    simpa only [inv_pow] using OMA.SternDisk.inverse_cube_re_nonneg hD
  have h₄ : |((z ^ 4)⁻¹).re| ≤ ((z ^ 2)⁻¹).re := by
    simpa only [inv_pow] using OMA.SternDisk.inverse_four_re_abs_le hD
  by_cases hb₁ : b = 1
  · subst b
    obtain ⟨hi₁, hi₂, hi₃, hi₄⟩ := OMA.SternDisk.inverse_powers_im_nonpos hD hi
    rw [inv_pow] at hi₂ hi₃ hi₄
    have h := SternSmallRuns.b_one_upperDisk z hz a ha ha₄ h₁ h₂ h₃ h₄ hi₁ hi₂ hi₃ hi₄
    exact SternRegion.upper_disk_three_halves _ h.2 h.1
  · have hre := SternSmallRuns.reciprocal_b_two_to_four z hz a b ha ha₄ (by omega) hb₄
      h₁ h₂ h₃ h₄ ((by norm_num : (0 : ℝ) ≤ 1).trans (OMA.SternDisk.re_bounds hD).1)
      (OMA.SternDisk.re_sq_nonneg hD)
    change (4 / 3 : ℝ) ≤ (SternCoeff.coeff z a b)⁻¹.re at hre
    have h : 1 ≤ 2 * (3 / 8 : ℝ) * (SternCoeff.coeff z a b)⁻¹.re := by linarith
    apply SternRegion.disk_three_eighths
    simpa only [inv_inv] using OMA.SternDisk.inverse_in_disk (by norm_num) h

end SternProof

theorem OMA.solution : type_of% @OMA.S_oeis_a389917.main :=
  SternProof.irreducibleFromEstimates SternProof.allBounds SternProof.smallCoefficients
