import OMAStatements.S_mo_468782

open MeasureTheory Set Finset
open scoped Interval

open OMA.S_mo_468782

namespace OscillatoryQuadrature

private theorem affine_left (f : ℝ → ℝ) (u v : ℝ) : affine f u v u = f u := by simp [affine]

private theorem affine_right (f : ℝ → ℝ) {u v : ℝ} (h : u < v) : affine f u v v = f v := by
  unfold affine slopeOf
  rw [div_mul_cancel₀ _ (sub_ne_zero.mpr h.ne')]
  ring

private theorem affine_derivative (f : ℝ → ℝ) (u v x : ℝ) :
    HasDerivAt (affine f u v) (slopeOf f u v) x := by
  unfold affine
  simpa only [id_eq,mul_one] using! (((hasDerivAt_id x).sub_const u).const_mul (slopeOf f u v)).const_add (f u)

private theorem two_rolle {w : ℝ → ℝ} (hw : ContDiff ℝ 2 w) {a b c : ℝ}
    (hab : a < b) (hbc : b < c) (ha : w a = 0) (hb : w b = 0) (hc : w c = 0) :
    ∃ x ∈ Ioo a c, deriv (deriv w) x = 0 := by
  obtain ⟨p,hp,hp'⟩ := exists_deriv_eq_zero hab hw.continuous.continuousOn (ha.trans hb.symm)
  obtain ⟨q,hq,hq'⟩ := exists_deriv_eq_zero hbc hw.continuous.continuousOn (hb.trans hc.symm)
  have hd : Continuous (deriv w) := (hw.deriv' (n := 1)).continuous
  obtain ⟨x,hx,hx'⟩ := exists_deriv_eq_zero (hp.2.trans hq.1) hd.continuousOn (hp'.trans hq'.symm)
  exact ⟨x, ⟨hp.1.trans hx.1,hx.2.trans hq.2⟩, hx'⟩

private theorem second_affine_remainder {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {u v K x : ℝ} :
    deriv (deriv (fun y => f y-affine f u v y-K*((y-u)*(y-v)))) x = deriv (deriv f) x-2*K := by
  have hw (t : ℝ) : HasDerivAt (fun y => K*((y-u)*(y-v))) (K*(2*t-u-v)) t := by
    have H := (((hasDerivAt_id t).sub_const u).mul ((hasDerivAt_id t).sub_const v)).const_mul K
    refine H.congr_deriv ?_
    simp only [id_eq,one_mul,mul_one]
    ring
  have hd : deriv (fun y => f y-affine f u v y-K*((y-u)*(y-v))) =
      fun y => deriv f y-slopeOf f u v-K*(2*y-u-v) := by
    funext y
    exact (((hf.differentiable (by norm_num) y).hasDerivAt.sub (affine_derivative f u v y)).sub (hw y)).deriv
  have hb : HasDerivAt (fun y : ℝ => K*(2*y-u-v)) (2*K) x := by
    have H := ((((hasDerivAt_id x).const_mul (2:ℝ)).sub_const u).sub_const v).const_mul K
    refine H.congr_deriv ?_
    ring
  rw [hd]
  exact ((((hf.deriv' (n := 1)).differentiable (by norm_num) x).hasDerivAt).sub_const
    (slopeOf f u v) |>.sub hb).deriv

private theorem affine_remainder_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {A B M u v x : ℝ}
    (hD : ∀ t ∈ Icc A B, |deriv (deriv f) t| ≤ M)
    (hu : u ∈ Icc A B) (hv : v ∈ Icc A B) (hx : x ∈ Icc A B) (huv : u < v) :
    |f x-affine f u v x| ≤ M/2*|(x-u)*(x-v)| := by
  by_cases hxu : x=u
  · subst x
    simp [affine_left]
  by_cases hxv : x=v
  · subst x
    simp [affine_right f huv]
  let K := (f x-affine f u v x)/((x-u)*(x-v))
  let w := fun y => f y-affine f u v y-K*((y-u)*(y-v))
  have hK : K*((x-u)*(x-v)) = f x-affine f u v x :=
    div_mul_cancel₀ _ (mul_ne_zero (sub_ne_zero.mpr hxu) (sub_ne_zero.mpr hxv))
  have hwu : w u = 0 := by simp [w,affine_left]
  have hwv : w v = 0 := by simp [w,affine_right f huv]
  have hwx : w x = 0 := by simp [w,hK]
  have hw : ContDiff ℝ 2 w := by unfold w affine; fun_prop
  have H : ∃ t ∈ Icc A B, deriv (deriv w) t = 0 := by
    rcases lt_or_gt_of_ne hxu with h | h
    · obtain ⟨t,ht,ht'⟩ := two_rolle hw h huv hwx hwu hwv
      exact ⟨t,⟨hx.1.trans ht.1.le,ht.2.le.trans hv.2⟩,ht'⟩
    · rcases lt_or_gt_of_ne hxv with h' | h'
      · obtain ⟨t,ht,ht'⟩ := two_rolle hw h h' hwu hwx hwv
        exact ⟨t,⟨hu.1.trans ht.1.le,ht.2.le.trans hv.2⟩,ht'⟩
      · obtain ⟨t,ht,ht'⟩ := two_rolle hw huv h' hwu hwv hwx
        exact ⟨t,⟨hu.1.trans ht.1.le,ht.2.le.trans hx.2⟩,ht'⟩
  obtain ⟨t,ht,ht'⟩ := H
  have he := second_affine_remainder (u := u) (v := v) (K := K) (x := t) hf
  change deriv (deriv w) t = _ at he
  rw [ht'] at he
  have hk : |K| ≤ M/2 := by
    have h := abs_le.mp (hD t ht)
    exact abs_le.mpr ⟨by linarith only [h.1,he],by linarith only [h.2,he]⟩
  rw [←hK,abs_mul]
  exact mul_le_mul_of_nonneg_right hk (abs_nonneg _)

end OscillatoryQuadrature

namespace OscillatoryQuadrature

private theorem grid_strict {a : ℝ} (ha : 0 < a) : StrictMono (grid a) := by
  intro i j h
  exact mul_lt_mul_of_pos_right (by exact_mod_cast h) ha

private theorem grid_zero (a : ℝ) : grid a 0 = 0 := by simp [grid]

private theorem endpoint_geometry {a : ℝ} (ha : 0 < a) {N j : ℕ} (hN : 2 ≤ N) (hj : j < N) :
    firstNode a j ∈ Icc 0 (grid a N) ∧ secondNode a j ∈ Icc 0 (grid a N) ∧
      firstNode a j < secondNode a j ∧ Icc (grid a j) (grid a (j+1)) ⊆ Icc 0 (grid a N) := by
  have H := (grid_strict ha).monotone
  have hmax : max 1 j+1 ≤ N := by omega
  have h1 : firstNode a j ∈ Icc 0 (grid a N) := by
    change 0 ≤ grid a (max 1 j) ∧ grid a (max 1 j) ≤ grid a N
    exact ⟨by simpa only [grid_zero] using H (Nat.zero_le (max 1 j)), H (by omega)⟩
  have h2 : secondNode a j ∈ Icc 0 (grid a N) := by
    change 0 ≤ grid a (max 1 j+1) ∧ grid a (max 1 j+1) ≤ grid a N
    exact ⟨by simpa only [grid_zero] using H (Nat.zero_le (max 1 j+1)), H hmax⟩
  refine ⟨h1,h2,grid_strict ha (Nat.lt_succ_self _),?_⟩
  intro x hx
  have h0 : 0 ≤ grid a j := by simpa only [grid_zero] using H (Nat.zero_le j)
  exact ⟨h0.trans hx.1,hx.2.trans (H (Nat.succ_le_of_lt hj))⟩

private theorem continuous_affine (f : ℝ → ℝ) (u v : ℝ) : Continuous (affine f u v) := by
  unfold affine
  fun_prop

private theorem error_sum {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) (a : ℝ) (N : ℕ) :
    (∫ x in (0:ℝ)..grid a N, g x*f x)-rule f g a N =
      ∑ j ∈ range N, ∫ x in grid a j..grid a (j+1),
        g x * (f x-affine f (firstNode a j) (secondNode a j) x) := by
  have ht := intervalIntegral.sum_integral_adjacent_intervals (a := grid a) (n := N)
    (μ := (volume : Measure ℝ)) (f := fun x => g x*f x) (fun k _ => (hg.mul hf).intervalIntegrable _ _)
  rw [grid_zero] at ht
  rw [←ht, rule,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have Hf : Continuous (fun x : ℝ => g x*f x) := hg.mul hf
  have Hg : Continuous (fun x : ℝ => g x*affine f (firstNode a j) (secondNode a j) x) :=
    hg.mul (continuous_affine f _ _)
  rw [← intervalIntegral.integral_sub (Hf.intervalIntegrable _ _) (Hg.intervalIntegrable _ _)]
  simp_rw [mul_sub]

private theorem quadrature_bound (f g : ℝ → ℝ) {a M : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : 2 ≤ N) (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hD : ∀ t ∈ Icc 0 (grid a N), |deriv (deriv f) t| ≤ M) :
    |(∫ x in (0:ℝ)..grid a N, g x*f x)-rule f g a N| ≤ M/2*errorWeight g a N := by
  rw [error_sum hf.continuous hg, errorWeight,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  obtain ⟨hu,hv,huv,hmesh⟩ := endpoint_geometry ha hN (mem_range.mp hj)
  have hcell := (grid_strict ha (Nat.lt_succ_self j)).le
  let u := firstNode a j
  let v := secondNode a j
  have he : Continuous (fun x : ℝ => f x-affine f u v x) := hf.continuous.sub (continuous_affine f u v)
  have hc : Continuous (fun x : ℝ => M/2*(abs (g x) * abs ((x-u)*(x-v)))) := by fun_prop
  rw [← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hcell).trans ?_
  apply intervalIntegral.integral_mono_on hcell ((hg.mul he).abs.intervalIntegrable _ _) (hc.intervalIntegrable _ _)
  intro x hx
  change abs (g x * (f x-affine f u v x)) ≤ M/2*(abs (g x)*abs ((x-u)*(x-v)))
  rw [abs_mul]
  have h := mul_le_mul_of_nonneg_left (affine_remainder_bound hf hD hu hv (hmesh hx) huv) (abs_nonneg (g x))
  exact h.trans_eq (mul_left_comm _ _ _)

end OscillatoryQuadrature

namespace OscillatoryQuadrature

private theorem cell_derivative_bound {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) {a M : ℝ} {N j : ℕ}
    (ha : 0 < a) (hN : 2 ≤ N) (hj : j < N) (hM : 0 ≤ M)
    (hD : ∀ t ∈ Icc 0 (grid a N), |deriv (deriv f) t| ≤ M) {x : ℝ}
    (hx : x ∈ Icc (grid a j) (grid a (j+1))) :
    |deriv f x-slopeOf f (firstNode a j) (secondNode a j)| ≤
      (M*a)*(if j=0 then (2:ℝ) else 1) := by
  obtain ⟨hu,hv,huv,hmesh⟩ := endpoint_geometry ha hN hj
  obtain ⟨p,hp,hp'⟩ := exists_deriv_eq_slope f huv hf.continuous.continuousOn
    ((hf.differentiable (by norm_num)).differentiableOn)
  have hp0 : p ∈ Icc 0 (grid a N) := ⟨hu.1.trans hp.1.le,hp.2.le.trans hv.2⟩
  have hd := (hf.deriv' (n := 1)).differentiable (by norm_num)
  have H := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv f)
    (fun z _ => hd z) (fun z hz => by simpa only [Real.norm_eq_abs] using hD z hz)
    (convex_Icc 0 (grid a N)) hp0 (hmesh hx)
  simp only [Real.norm_eq_abs] at H
  change deriv f p = slopeOf f (firstNode a j) (secondNode a j) at hp'
  rw [hp'] at H
  have hm := (grid_strict ha).monotone
  have hau : grid a j ≤ firstNode a j := hm (le_max_right _ _)
  have hbv : grid a (j+1) ≤ secondNode a j := hm (Nat.succ_le_succ (le_max_right _ _))
  have hpx : |x-p| ≤ secondNode a j-grid a j := by
    have H₁ := hau.trans hp.1.le
    have H₂ := hx.2.trans hbv
    exact abs_le.mpr ⟨by linarith only [hx.1,hp.2.le],by linarith only [H₁,H₂]⟩
  have hwidth : secondNode a j-grid a j = a*(if j=0 then (2:ℝ) else 1) := by
    cases j with
    | zero => norm_num [secondNode,grid,mul_comm]
    | succ k =>
      have hm' : max 1 (k+1) = k+1 := max_eq_right (by omega)
      simp only [secondNode,grid,hm',Nat.cast_succ,Nat.succ_ne_zero,if_false,mul_one]
      ring
  refine H.trans ((mul_le_mul_of_nonneg_left hpx hM).trans_eq ?_)
  rw [hwidth,mul_assoc]

private theorem oscillatory_bound (f g G : ℝ → ℝ) {a M : ℝ} {N : ℕ}
    (ha : 0 < a) (hN : 2 ≤ N) (hM : 0 ≤ M) (hf : ContDiff ℝ 2 f) (hg : Continuous g)
    (hG : ∀ x : ℝ, HasDerivAt G (g x) x)
    (hD : ∀ t ∈ Icc 0 (grid a N), |deriv (deriv f) t| ≤ M) :
    |(∫ x in (0:ℝ)..grid a N, g x*f x)-rule f g a N| ≤ M*a*cancellationWeight G a N := by
  rw [error_sum hf.continuous hg,cancellationWeight,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro j hj
  have hcell := (grid_strict ha (Nat.lt_succ_self j)).le
  let u := firstNode a j
  let v := secondNode a j
  let e := fun x => f x-affine f u v x
  let D := fun x => deriv f x-slopeOf f u v
  let W := fun x => G x-G (grid a j)
  let C := (M*a)*(if j=0 then (2:ℝ) else 1)
  have he : Continuous e := hf.continuous.sub (continuous_affine f u v)
  have hd : Continuous D := (hf.deriv' (n := 1)).continuous.sub continuous_const
  have hw : Continuous W := (continuous_iff_continuousAt.mpr fun x => (hG x).continuousAt).sub continuous_const
  have he' (x : ℝ) : HasDerivAt e (D x) x :=
    (hf.differentiable (by norm_num) x).hasDerivAt.sub (affine_derivative f u v x)
  have hw' (x : ℝ) : HasDerivAt W (g x) x := (hG x).sub_const _
  have ha0 : W (grid a j) = 0 := sub_self _
  have hb0 : e (grid a (j+1)) = 0 := by
    obtain ⟨_,_,huv,_⟩ := endpoint_geometry ha hN (mem_range.mp hj)
    cases j with
    | zero =>
      have hex : firstNode a 0 = grid a (0+1) := by rfl
      have H := affine_left f (firstNode a 0) (secondNode a 0)
      change f (grid a (0+1))-affine f (firstNode a 0) (secondNode a 0) (grid a (0+1)) = 0
      rw [←hex,H,sub_self]
    | succ k =>
      have hex : secondNode a (k+1) = grid a (k+1+1) := by
        unfold secondNode
        rw [max_eq_right (by omega : 1 ≤ k+1)]
      have H := affine_right f huv
      change f (grid a (k+1+1))-affine f (firstNode a (k+1)) (secondNode a (k+1)) (grid a (k+1+1)) = 0
      rw [←hex,H,sub_self]
  rw [← mul_assoc]
  change |∫ x in grid a j..grid a (j+1), g x*e x| ≤ C * ∫ x in grid a j..grid a (j+1), |W x|
  have hparts := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
    (u := e) (u' := D) (v := W) (v' := g) (a := grid a j) (b := grid a (j+1))
    he.continuousOn hw.continuousOn (fun x _ => he' x) (fun x _ => hw' x)
    (hd.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
  simp only [ha0,hb0,zero_mul,mul_zero,sub_zero,zero_sub] at hparts
  have hflip : (∫ x in grid a j..grid a (j+1), g x*e x) =
      ∫ x in grid a j..grid a (j+1), e x*g x := by
    apply intervalIntegral.integral_congr
    intro x _
    exact mul_comm _ _
  rw [hflip,hparts,abs_neg,← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs hcell).trans ?_
  apply intervalIntegral.integral_mono_on hcell ((hd.mul hw).abs.intervalIntegrable _ _)
    ((hw.abs.const_mul C).intervalIntegrable _ _)
  intro x hx
  change |D x*W x| ≤ C * |W x|
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (cell_derivative_bound hf ha hN (mem_range.mp hj) hM hD hx) (abs_nonneg _)


private theorem samples_only (f f' g : ℝ → ℝ) (a : ℝ) {N : ℕ} (hN : 2 ≤ N)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ N → f' (grid a i)=f (grid a i)) : rule f' g a N = rule f g a N := by
  unfold rule
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have h1 := h (max 1 j) (le_max_left _ _) (by omega)
  have h2 := h (max 1 j+1) (by omega) (by omega)
  simp only [affine,slopeOf,firstNode,secondNode,h1,h2]

end OscillatoryQuadrature


theorem OMA.solution : type_of% @OMA.S_mo_468782.main := by
  intro f g a M N ha hN hM hf hg hD
  exact ⟨fun f' => OscillatoryQuadrature.samples_only f f' g a hN,
    OscillatoryQuadrature.quadrature_bound f g ha hN hf hg hD,
    fun G hG => OscillatoryQuadrature.oscillatory_bound f g G ha hN hM hf hg hG hD⟩
