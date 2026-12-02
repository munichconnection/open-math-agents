import OMAStatements.S_mo_359592

namespace OMA.S_mo_359592
open Finset

set_option maxHeartbeats 65000 in
private theorem prod_finite (n : ℕ) : {z | ProductAt n z}.Finite := by
  let S := (range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1)) ×ˢ (range (n+1))
  let f : ℕ × ℕ × ℕ × ℕ → ℝ := fun v => ((v.1:ℝ) / v.2.1) * ((v.2.2.1:ℝ) / v.2.2.2)
  exact (S.finite_toSet.image f).subset (by
    rintro z ⟨p,q,r,s,hp,hq,hr,hs,rfl⟩
    refine ⟨(p,q,r,s), ?_, rfl⟩
    simp only [S, Finset.mem_coe, mem_product, mem_range]
    omega)

set_option maxHeartbeats 65000 in
private theorem best (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 ≤ a) :
    ∃ z, IsGreatest {x | ProductAt n x ∧ x ≤ a} z := by
  have hf : {x | ProductAt n x ∧ x ≤ a}.Finite := (prod_finite n).subset fun _ hx => hx.1
  classical
  have h0 : (0:ℝ) ∈ {x | ProductAt n x ∧ x ≤ a} :=
    ⟨⟨0,1,0,1,by decide,by omega,by decide,by omega,by norm_num⟩, ha⟩
  have ht : hf.toFinset.Nonempty := ⟨0, by simpa using h0⟩
  exact ⟨hf.toFinset.max' ht, by simpa using hf.toFinset.max'_mem ht,
    fun _ hx => hf.toFinset.le_max' _ (by simpa using hx)⟩

set_option maxHeartbeats 65000 in
private theorem fraction_bound {p q n : ℕ} (hp : p < q) (hq : q ≤ n) :
    0 ≤ (p:ℝ)/q ∧ (p:ℝ)/q ≤ ((n:ℝ)-1)/n := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h₁ : (p:ℝ) + 1 ≤ q := by exact_mod_cast hp
  have h₂ : (q:ℝ) ≤ n := by exact_mod_cast hq
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ ((q:ℝ)-1)/q := div_le_div_of_nonneg_right (by linarith) hq0.le
    _ = 1 - (q:ℝ)⁻¹ := by field_simp <;> ring
    _ ≤ 1 - (n:ℝ)⁻¹ := sub_le_sub_left (inv_anti₀ hq0 h₂) _
    _ = _ := by field_simp <;> ring

set_option maxHeartbeats 65000 in
private theorem extreme (n : ℕ) (hn : 0 < n) :
    IsGreatest {z | ProductAt n z} ((((n:ℝ)-1)/n)^2) := by
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hncast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hnon : 0 ≤ ((n:ℝ)-1)/n := div_nonneg (by linarith) (by positivity)
  refine ⟨⟨n-1,n,n-1,n,by omega,le_rfl,by omega,le_rfl,by rw [hncast,pow_two]⟩, ?_⟩
  rintro z ⟨p,q,r,s,hp,hq,hr,hs,rfl⟩
  rw [pow_two]
  exact mul_le_mul (fraction_bound hp hq).2 (fraction_bound hr hs).2 (fraction_bound hr hs).1 hnon

set_option maxHeartbeats 65000 in
private theorem upper (n : ℕ) (hn : 0 < n) (a : ℝ) (ha : 0 < a) (ha' : a < 1)
    (z : ℝ) (hz : IsGreatest {x | ProductAt n x ∧ x ≤ a} z) :
    a-z ≤ 1 - (((n:ℝ)-1)/n)^2 := by
  let u := ((n:ℝ)-1)/n
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hx : IsGreatest {z | ProductAt n z} (u^2) := extreme n hn
  change a-z ≤ 1-u^2
  by_cases h : u^2 ≤ a
  · have hz' := hz.2 (show u^2 ∈ {x | ProductAt n x ∧ x ≤ a} from ⟨hx.1,h⟩)
    linarith only [hz', ha']
  have hn2 : 1 < n := by
    by_contra! hn'
    have e : n = 1 := by omega
    subst n
    norm_num [u] at h
    exact (not_lt_of_ge ha.le) h
  have hnR : (1:ℝ) < n := by exact_mod_cast hn2
  have hu0 : 0 < u := div_pos (by linarith) hN
  have hu1 : u < 1 := (div_lt_one hN).2 (by linarith)
  let d := u / n
  have hd : 0 < d := div_pos hu0 hN
  have hnM : (n:ℝ) * d = u := by dsimp [d]; field_simp
  have hlim : a/d < n := by
    apply (div_lt_iff₀ hd).2
    rw [hnM]
    have h' : u^2 < u := by nlinarith only [mul_pos hu0 (sub_pos.mpr hu1)]
    exact (lt_of_not_ge h).trans h'
  let p := ⌊a/d⌋₊
  have hp : p < n := by exact_mod_cast (Nat.floor_le (div_nonneg ha.le hd.le)).trans_lt hlim
  have hple : (p:ℝ)*d ≤ a := (le_div_iff₀ hd).1 (Nat.floor_le (div_nonneg ha.le hd.le))
  have hpa : a < ((p:ℝ)+1)*d := (div_lt_iff₀ hd).1 (Nat.lt_floor_add_one _)
  have hc : ProductAt n ((p:ℝ)*d) := by
    refine ⟨p,n,n-1,n,hp,le_rfl,by omega,le_rfl,?_⟩
    have hncast : ((n-1:ℕ):ℝ) = (n:ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
    rw [hncast]
    dsimp [d,u]
    ring
  have hz' := hz.2 (show (p:ℝ)*d ∈ {x | ProductAt n x ∧ x ≤ a} from ⟨hc,hple⟩)
  have hde : d ≤ 1-u^2 := by
    have he : u + 1/(n:ℝ) = 1 := by dsimp [u]; field_simp; ring
    have hd' : d = u * (1-u) := by
      have hh : 1-u = 1/(n:ℝ) := by linarith only [he]
      rw [hh]; unfold d; ring
    rw [hd']
    linarith only [hu1]
  linarith only [hz',hpa,hde]

end OMA.S_mo_359592

set_option maxHeartbeats 65000 in
open OMA.S_mo_359592 in
theorem OMA.solution : type_of% @OMA.S_mo_359592.main := by
  intro n hn
  refine ⟨fun a ha _ => best n hn a ha.le, ?_⟩
  let u := ((n:ℝ)-1)/n
  change IsLUB (Errors n) (1-u^2)
  refine ⟨?_, ?_⟩
  · rintro e ⟨a,ha,ha',z,hz,rfl⟩
    exact upper n hn a ha ha' z hz
  intro b hb
  by_contra! h
  have hN : (0:ℝ) < n := by exact_mod_cast hn
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hu0 : 0 ≤ u := div_nonneg (by linarith) hN.le
  have hu1 : u < 1 := (div_lt_one hN).2 (by linarith)
  have hu2 : u^2 < 1 := by nlinarith only [mul_pos (show 0 < 1+u by linarith) (sub_pos.mpr hu1)]
  let a := (max (u^2) (b+u^2) + 1)/2
  have hmx : max (u^2) (b+u^2) < 1 := max_lt hu2 (by linarith only [h])
  have ha : u^2 < a := by dsimp [a]; linarith only [hmx, le_max_left (u^2) (b+u^2)]
  have ha0 : 0 < a := lt_of_le_of_lt (sq_nonneg _) ha
  have ha1 : a < 1 := by dsimp [a]; linarith only [hmx]
  have hb' : b+u^2 < a := by dsimp [a]; linarith only [hmx, le_max_right (u^2) (b+u^2)]
  have hx := extreme n hn
  have hgreat : IsGreatest {x | ProductAt n x ∧ x ≤ a} (u^2) :=
    ⟨⟨hx.1, ha.le⟩, fun z hz => hx.2 hz.1⟩
  have herr : a-u^2 ∈ Errors n := ⟨a,ha0,ha1,u^2,hgreat,rfl⟩
  exact (not_le_of_gt (show b < a-u^2 by linarith only [hb'])) (hb herr)
