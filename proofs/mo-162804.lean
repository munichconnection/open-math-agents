import OMAStatements.S_mo_162804

/-!
# Proof of mo-162804

We construct a 3-generated group `G = Multiplicative ℤ × E` whose automorphism group
`MulAut G` surjects onto `Multiplicative (ℕ →₀ ZMod 2)` and hence is not finitely generated.

Here `E` is the 2-generated central extension of `ZMod 2 ≀ ℤ` on carrier
`(ℤ →₀ ZMod 2) × (ℕ →₀ ZMod 2) × ℤ` with multiplication
`(f₁, z₁, n₁) * (f₂, z₂, n₂) = (f₁ + sh n₁ f₂, z₁ + z₂ + β f₁ (sh n₁ f₂), n₁ + n₂)`,
where `(sh n f) i = f (i - n)` and `(β f g) k = ∑ i, f i * g (i + k + 1)`.
Every `φ ∈ MulAut G` fixes `{1} × Z(E)` pointwise, inducing a surjective homomorphism
`MulAut G →* Multiplicative (ℕ →₀ ZMod 2)` via the `Z(E)`-component of `φ (ofAdd 1, 1)`.
-/

namespace OMA.Mo162804

abbrev B := ℤ →₀ ZMod 2
abbrev Z := ℕ →₀ ZMod 2

private def sh (n : ℤ) : B →+ B where
  toFun f := Finsupp.equivMapDomain (Equiv.addRight n) f
  map_zero' := by ext i; simp
  map_add' f g := by ext i; simp

@[simp]
private lemma sh_apply (n : ℤ) (f : B) (i : ℤ) : sh n f i = f (i - n) := by
  rw [sh, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Finsupp.equivMapDomain_apply]
  simp [sub_eq_add_neg]

@[simp]
private lemma sh_zero (f : B) : sh 0 f = f := by
  ext i; simp

@[simp]
private lemma sh_add (m n : ℤ) (f : B) : sh (m + n) f = sh m (sh n f) := by
  ext i; simp [sub_sub]

@[simp]
private lemma sh_single (n j : ℤ) (c : ZMod 2) :
    sh n (Finsupp.single j c) = Finsupp.single (j + n) c := by
  ext i
  simp only [sh_apply, Finsupp.single_apply]
  have hiff : j = i - n ↔ j + n = i := eq_sub_iff_add_eq
  simp only [hiff]

private noncomputable def β (f g : B) : Z :=
  f.sum fun i fi =>
    g.sum fun j gj =>
      if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (fi * gj) else 0

@[simp]
private lemma β_zero_left (g : B) : β 0 g = 0 := by simp [β]

@[simp]
private lemma β_zero_right (f : B) : β f 0 = 0 := by simp [β]

private lemma β_add_left (f₁ f₂ g : B) : β (f₁ + f₂) g = β f₁ g + β f₂ g := by
  unfold β
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro i a b
    have hsplit : ∀ j gj,
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat ((a + b) * gj) else 0) =
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (a * gj) else 0) +
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (b * gj) else 0) :=
      fun j gj => by split_ifs <;> simp [add_mul, Finsupp.single_add]
    simp_rw [hsplit]
    exact Finsupp.sum_add

private lemma β_add_right (f g₁ g₂ : B) : β f (g₁ + g₂) = β f g₁ + β f g₂ := by
  unfold β
  have hterm : ∀ (i : ℤ) (fi : ZMod 2),
      (g₁ + g₂).sum (fun j gj =>
        if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (fi * gj) else 0) =
      g₁.sum (fun j gj =>
        if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (fi * gj) else 0) +
      g₂.sum (fun j gj =>
        if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (fi * gj) else 0) := by
    intro i fi
    rw [Finsupp.sum_add_index']
    · intro _; split_ifs <;> simp
    · intro j a b; split_ifs <;> simp [mul_add, Finsupp.single_add]
  simp_rw [hterm]
  rw [Finsupp.sum_add]

private lemma sh_eq_mapDomain (n : ℤ) (f : B) : sh n f = f.mapDomain (· + n) := by
  ext i
  rw [← sub_add_cancel i n, sh_apply, add_sub_cancel_right,
    Finsupp.mapDomain_apply (add_left_injective n)]

private lemma β_sh (n : ℤ) (f g : B) : β (sh n f) (sh n g) = β f g := by
  unfold β
  rw [sh_eq_mapDomain, sh_eq_mapDomain, Finsupp.sum_mapDomain_index]
  · refine Finsupp.sum_congr fun i _ => ?_
    rw [Finsupp.sum_mapDomain_index]
    · refine Finsupp.sum_congr fun j _ => ?_
      have hsub : (j + n) - (i + n) = j - i := by ring
      simp only [hsub]
    · intro _; split_ifs <;> simp
    · intro j a b; split_ifs <;> simp [mul_add, Finsupp.single_add]
  · intro _; simp
  · intro i a b
    have hsplit : ∀ j gj,
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat ((a + b) * gj) else 0) =
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (a * gj) else 0) +
        (if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat (b * gj) else 0) :=
      fun j gj => by split_ifs <;> simp [add_mul, Finsupp.single_add]
    simp_rw [hsplit]
    exact Finsupp.sum_add

@[simp]
private lemma β_single_single (i j : ℤ) :
    β (Finsupp.single i 1) (Finsupp.single j 1) =
      if (0 : ℤ) < j - i then Finsupp.single (j - i - 1).toNat 1 else 0 := by
  simp only [β]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by split_ifs <;> simp)]
  simp only [one_mul]

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma b_add_self (f : B) : f + f = 0 := by
  ext i; simp [zmod2_add_self]

private lemma z_add_self (z : Z) : z + z = 0 := by
  ext k; simp [zmod2_add_self]

private structure E where
  f : B
  z : Z
  n : ℤ

private lemma E.ext {x y : E} (hf : x.f = y.f) (hz : x.z = y.z) (hn : x.n = y.n) : x = y := by
  cases x; cases y; subst hf; subst hz; subst hn; rfl

private noncomputable instance : Group E where
  one := ⟨0, 0, 0⟩
  mul x y := ⟨x.f + sh x.n y.f, x.z + y.z + β x.f (sh x.n y.f), x.n + y.n⟩
  inv x := ⟨sh (-x.n) x.f, x.z + β x.f x.f, -x.n⟩
  mul_assoc x y z := by
    apply E.ext
    · show (x.f + sh x.n y.f) + sh (x.n + y.n) z.f = x.f + sh x.n (y.f + sh y.n z.f)
      simp [add_assoc]
    · show (x.z + y.z + β x.f (sh x.n y.f)) + z.z + β (x.f + sh x.n y.f) (sh (x.n + y.n) z.f) =
        x.z + (y.z + z.z + β y.f (sh y.n z.f)) + β x.f (sh x.n (y.f + sh y.n z.f))
      simp only [β_add_left, β_add_right, sh_add, map_add, β_sh]
      abel
    · exact add_assoc _ _ _
  one_mul x := by
    apply E.ext
    · show 0 + sh 0 x.f = x.f; simp
    · show 0 + x.z + β 0 (sh 0 x.f) = x.z; simp
    · exact zero_add _
  mul_one x := by
    apply E.ext
    · show x.f + sh x.n 0 = x.f; simp
    · show x.z + 0 + β x.f (sh x.n 0) = x.z; simp
    · exact add_zero _
  inv_mul_cancel x := by
    apply E.ext
    · show sh (-x.n) x.f + sh (-x.n) x.f = 0
      exact b_add_self _
    · show (x.z + β x.f x.f) + x.z + β (sh (-x.n) x.f) (sh (-x.n) x.f) = 0
      rw [β_sh]
      ext k
      simp only [Finsupp.coe_add, Finsupp.coe_zero, Pi.add_apply, Pi.zero_apply]
      have h2 : (2 : ZMod 2) = 0 := rfl
      ring_nf
      simp [h2]
    · exact neg_add_cancel _

@[simp] private lemma E.one_f : (1 : E).f = 0 := rfl
@[simp] private lemma E.one_z : (1 : E).z = 0 := rfl
@[simp] private lemma E.one_n : (1 : E).n = 0 := rfl
@[simp] private lemma E.mul_f (x y : E) : (x * y).f = x.f + sh x.n y.f := rfl
@[simp] private lemma E.mul_z (x y : E) : (x * y).z = x.z + y.z + β x.f (sh x.n y.f) := rfl
@[simp] private lemma E.mul_n (x y : E) : (x * y).n = x.n + y.n := rfl
@[simp] private lemma E.inv_f (x : E) : x⁻¹.f = sh (-x.n) x.f := rfl
@[simp] private lemma E.inv_z (x : E) : x⁻¹.z = x.z + β x.f x.f := rfl
@[simp] private lemma E.inv_n (x : E) : x⁻¹.n = -x.n := rfl

private lemma E.zpow_n (x : E) (m : ℤ) : (x ^ m).n = m * x.n := by
  induction m using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, E.mul_n, ih]; ring
  | pred k ih => rw [zpow_sub, zpow_one, E.mul_n, E.inv_n, ih]; ring

private noncomputable def aE : E := ⟨Finsupp.single 0 1, 0, 0⟩
private noncomputable def tE : E := ⟨0, 0, 1⟩

private lemma tE_zpow (m : ℤ) : tE ^ m = ⟨0, 0, m⟩ := by
  induction m using Int.induction_on with
  | zero => rfl
  | succ k ih => rw [zpow_add, zpow_one, ih]; apply E.ext <;> dsimp <;> simp [tE]
  | pred k ih => rw [zpow_sub, zpow_one, ih]; apply E.ext <;> dsimp <;> simp [tE, sub_eq_add_neg]

private lemma conj_n0 (x y : E) (hy : y.n = 0) :
    (x * y * x⁻¹).f = sh x.n y.f ∧ (x * y * x⁻¹).n = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [E.mul_f, E.inv_f, E.mul_n, hy, add_zero, ← sh_add, add_neg_cancel, sh_zero]
    calc
      x.f + sh x.n y.f + x.f = (x.f + x.f) + sh x.n y.f := by abel
      _ = sh x.n y.f := by rw [b_add_self, zero_add]
  · simp [hy]

private lemma comm_n0 (x y : E) (hx : x.n = 0) (hy : y.n = 0) :
    x * y * x⁻¹ * y⁻¹ = ⟨0, β x.f y.f + β y.f x.f, 0⟩ := by
  have hxyf : (x * y * x⁻¹).f = y.f := by simpa [hx] using (conj_n0 x y hy).1
  have hxy_n : (x * y * x⁻¹).n = 0 := (conj_n0 x y hy).2
  apply E.ext
  · simp [hxyf, hxy_n, hy, b_add_self]
  · simp only [E.mul_z, E.mul_f, E.inv_z, E.inv_f, E.mul_n, hxyf, hxy_n, hx, hy,
      neg_zero, sh_zero, β_add_left, add_zero]
    ext k
    simp only [Finsupp.coe_add, Pi.add_apply]
    have h2 : (2 : ZMod 2) = 0 := rfl
    ring_nf
    simp [h2]
  · simp [hxy_n, hy]

open Classical in
private lemma E_fg : Group.FG E := by
  refine ⟨⟨({aE, tE} : Finset E), ?_⟩⟩
  set S := Subgroup.closure (({aE, tE} : Finset E) : Set E)
  have haS : aE ∈ S := Subgroup.subset_closure (by simp)
  have htS : tE ∈ S := Subgroup.subset_closure (by simp)
  have ht_pow : ∀ m : ℤ, (⟨0, 0, m⟩ : E) ∈ S := fun m => by
    rw [← tE_zpow m]; exact S.zpow_mem htS m
  have hsingle_f : ∀ m : ℤ, (⟨Finsupp.single m 1, 0, 0⟩ : E) ∈ S := fun m => by
    have heq : (⟨Finsupp.single m 1, 0, 0⟩ : E) = tE ^ m * aE * (tE ^ m)⁻¹ := by
      rw [tE_zpow]
      apply E.ext <;> simp [aE]
    rw [heq]
    exact S.mul_mem (S.mul_mem (S.zpow_mem htS m) haS) (S.inv_mem (S.zpow_mem htS m))
  have hsingle_z : ∀ k : ℕ, (⟨0, Finsupp.single k 1, 0⟩ : E) ∈ S := fun k => by
    let u : E := ⟨Finsupp.single ((k : ℤ) + 1) 1, 0, 0⟩
    have huS : u ∈ S := hsingle_f ((k : ℤ) + 1)
    have heq : (⟨0, Finsupp.single k 1, 0⟩ : E) = u * aE * u⁻¹ * aE⁻¹ := by
      rw [comm_n0 u aE rfl rfl]
      apply E.ext
      · rfl
      · dsimp [u, aE]
        rw [β_single_single, β_single_single]
        simp
      · rfl
    rw [heq]
    exact S.mul_mem (S.mul_mem (S.mul_mem huS haS) (S.inv_mem huS)) (S.inv_mem haS)
  have hZ : ∀ z : Z, (⟨0, z, 0⟩ : E) ∈ S := fun z => by
    induction z using Finsupp.induction with
    | zero => exact S.one_mem
    | single_add k c g _ hc ih =>
      have hc1 : c = 1 := by fin_cases c <;> first | exact (hc rfl).elim | rfl
      subst hc1
      have heq : (⟨0, Finsupp.single k 1 + g, 0⟩ : E) =
          (⟨0, Finsupp.single k 1, 0⟩ : E) * ⟨0, g, 0⟩ := by
        apply E.ext <;> simp
      rw [heq]
      exact S.mul_mem (hsingle_z k) ih
  have hB : ∀ f : B, (⟨f, 0, 0⟩ : E) ∈ S := fun f => by
    induction f using Finsupp.induction with
    | zero => exact S.one_mem
    | single_add m c g _ hc ih =>
      have hc1 : c = 1 := by fin_cases c <;> first | exact (hc rfl).elim | rfl
      subst hc1
      have heq : (⟨Finsupp.single m 1 + g, 0, 0⟩ : E) =
          (⟨Finsupp.single m 1, 0, 0⟩ : E) * ⟨g, 0, 0⟩ * ⟨0, β (Finsupp.single m 1) g, 0⟩ := by
        apply E.ext
        · simp
        · simp [z_add_self]
        · simp
      rw [heq]
      exact S.mul_mem (S.mul_mem (hsingle_f m) ih) (hZ _)
  rw [eq_top_iff]
  rintro ⟨f, z, n⟩ -
  have heq : (⟨f, z, n⟩ : E) = ⟨f, 0, 0⟩ * ⟨0, z, 0⟩ * ⟨0, 0, n⟩ := by
    apply E.ext <;> simp
  rw [heq]
  exact S.mul_mem (S.mul_mem (hB f) (hZ z)) (ht_pow n)

abbrev G := Multiplicative ℤ × E

@[simp] private lemma prod_fst_zpow (x : G) (m : ℤ) : (x ^ m).1 = x.1 ^ m := rfl
@[simp] private lemma prod_snd_zpow (x : G) (m : ℤ) : (x ^ m).2 = x.2 ^ m := rfl

private lemma sh_one_eq_self_imp_zero {f : B} (h : sh 1 f = f) : f = 0 := by
  by_contra hne
  have hsupp : f.support.Nonempty := Finsupp.support_nonempty_iff.mpr hne
  set M := f.support.max' hsupp
  have hM : M ∈ f.support := Finset.max'_mem f.support hsupp
  have hmem : M + 1 ∈ (sh 1 f).support := by
    rw [Finsupp.mem_support_iff, sh_apply]
    simpa using Finsupp.mem_support_iff.mp hM
  rw [h] at hmem
  have hle := Finset.le_max' f.support (M + 1) hmem
  omega

private lemma center_G_iff (u : G) :
    u ∈ Subgroup.center G ↔ u.2.f = 0 ∧ u.2.n = 0 := by
  rw [Subgroup.mem_center_iff]
  constructor
  · intro h
    have ht := h (1, tE)
    have htf : ((1, tE) * u).2.f = (u * (1, tE)).2.f := congr_arg (fun x : G => x.2.f) ht
    simp only [Prod.snd_mul, E.mul_f, tE, zero_add, map_zero, add_zero] at htf
    have hf0 : u.2.f = 0 := sh_one_eq_self_imp_zero htf
    have ha := h (1, aE)
    have haf : ((1, aE) * u).2.f = (u * (1, aE)).2.f := congr_arg (fun x : G => x.2.f) ha
    simp only [Prod.snd_mul, E.mul_f, aE, hf0, sh_zero, zero_add, add_zero, sh_single] at haf
    have hmem : (0 : ℤ) ∈ (Finsupp.single u.2.n (1 : ZMod 2)).support := by
      rw [← haf]; simp
    simp only [Finsupp.mem_support_iff, Finsupp.single_apply] at hmem
    have hn0 : u.2.n = 0 := by by_contra hne; simp [hne] at hmem
    exact ⟨hf0, hn0⟩
  · rintro ⟨hf0, hn0⟩ ⟨m, e⟩
    apply Prod.ext
    · exact mul_comm _ _
    · apply E.ext
      · simp [hf0, hn0]
      · simp [hf0, hn0, add_comm]
      · simp [hn0, add_comm]

private lemma center_map (φ : MulAut G) (u : G) (hu : u ∈ Subgroup.center G) :
    φ u ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro y
  obtain ⟨x, rfl⟩ := φ.surjective y
  rw [← map_mul, ← map_mul]
  congr 1
  exact Subgroup.mem_center_iff.mp hu x

private lemma ker_pi_iff_sq_center (u : G) :
    u.2.n = 0 ↔ u ^ 2 ∈ Subgroup.center G := by
  rw [sq, center_G_iff]
  simp only [Prod.snd_mul, E.mul_f, E.mul_n]
  constructor
  · intro hn
    simp [hn, b_add_self]
  · rintro ⟨_, hn⟩
    omega

private lemma ker_pi_map (φ : MulAut G) (u : G) (hu : u.2.n = 0) : (φ u).2.n = 0 := by
  rw [ker_pi_iff_sq_center, ← map_pow]
  exact center_map φ (u ^ 2) ((ker_pi_iff_sq_center u).mp hu)

private lemma z2_iff (u : G) :
    (u.1 = 1 ∧ u.2.f = 0 ∧ u.2.n = 0) ↔ u ∈ Subgroup.center G ∧ u ^ 2 = 1 := by
  rw [center_G_iff, sq]
  constructor
  · rintro ⟨h1, hf, hn⟩
    refine ⟨⟨hf, hn⟩, Prod.ext ?_ (E.ext ?_ ?_ ?_)⟩
    · simp [h1]
    · simp [hf]
    · simp [hf, z_add_self]
    · simp [hn]
  · rintro ⟨⟨hf, hn⟩, hsq⟩
    have h1 : u.1 * u.1 = 1 := congr_arg Prod.fst hsq
    have hadd : (Multiplicative.toAdd u.1) + (Multiplicative.toAdd u.1) = 0 := by
      simpa [← toAdd_mul] using congr_arg Multiplicative.toAdd h1
    have hu1 : u.1 = 1 := by
      have : Multiplicative.toAdd u.1 = 0 := by omega
      exact Multiplicative.toAdd.injective this
    exact ⟨hu1, hf, hn⟩

private noncomputable def tG : G := (1, tE)
private noncomputable def aG : G := (1, aE)

private lemma aut_tG_n (φ : MulAut G) : (φ tG).2.n = 1 ∨ (φ tG).2.n = -1 := by
  obtain ⟨u, hu⟩ := φ.surjective tG
  let u₀ : G := (u.1, ⟨u.2.f, u.2.z, 0⟩)
  have hu_eq : u = u₀ * tG ^ u.2.n := by
    apply Prod.ext
    · simp [u₀, tG]
    · rw [Prod.snd_mul, prod_snd_zpow, tG, tE_zpow]
      apply E.ext <;> simp [u₀]
  have h1 : (1 : ℤ) = tG.2.n := rfl
  rw [← hu, hu_eq, map_mul, map_zpow, Prod.snd_mul, E.mul_n, ker_pi_map φ u₀ rfl,
    zero_add, prod_snd_zpow, E.zpow_n] at h1
  exact (Int.eq_one_or_neg_one_of_mul_eq_one' h1.symm).imp And.right And.right

private lemma G_ker_f_eq_psi (φ : MulAut G) (u : G) (hu : u.2.n = 0) :
    (φ u).2.f = (φ (1, ⟨u.2.f, 0, 0⟩)).2.f := by
  have heq : u = (u.1, ⟨0, u.2.z, 0⟩) * (1, ⟨u.2.f, 0, 0⟩) := by
    apply Prod.ext
    · simp
    · apply E.ext <;> simp [hu]
  have hc : (u.1, ⟨0, u.2.z, 0⟩) ∈ Subgroup.center G := (center_G_iff _).mpr ⟨rfl, rfl⟩
  have hcf : (φ (u.1, ⟨0, u.2.z, 0⟩)).2.f = 0 := ((center_G_iff _).mp (center_map φ _ hc)).1
  have hcn : (φ (u.1, ⟨0, u.2.z, 0⟩)).2.n = 0 := ((center_G_iff _).mp (center_map φ _ hc)).2
  conv_lhs => rw [heq, map_mul, Prod.snd_mul, E.mul_f, hcf, hcn, sh_zero, zero_add]

private noncomputable def psi (φ : MulAut G) : B →+ B where
  toFun f := (φ (1, ⟨f, 0, 0⟩)).2.f
  map_zero' := by
    have heq : ((1, ⟨0, 0, 0⟩) : G) = 1 := Prod.ext rfl (E.ext rfl rfl rfl)
    rw [heq, map_one]; rfl
  map_add' f₁ f₂ := by
    have heq : ((1, ⟨f₁ + f₂, 0, 0⟩) : G) =
        (1, ⟨f₁, 0, 0⟩) * (1, ⟨f₂, 0, 0⟩) * (1, ⟨0, β f₁ f₂, 0⟩) := by
      apply Prod.ext
      · simp
      · apply E.ext <;> simp [z_add_self]
    have hc : ((1, ⟨0, β f₁ f₂, 0⟩) : G) ∈ Subgroup.center G := (center_G_iff _).mpr ⟨rfl, rfl⟩
    have hcf : (φ (1, ⟨0, β f₁ f₂, 0⟩)).2.f = 0 := ((center_G_iff _).mp (center_map φ _ hc)).1
    have hn₂ : (φ (1, ⟨f₂, 0, 0⟩)).2.n = 0 := ker_pi_map φ _ rfl
    have hn₁ : (φ (1, ⟨f₁, 0, 0⟩)).2.n = 0 := ker_pi_map φ _ rfl
    rw [heq, map_mul, map_mul, Prod.snd_mul, Prod.snd_mul, E.mul_f, E.mul_f,
      E.mul_n, hn₁, hn₂, add_zero, sh_zero, sh_zero, hcf, add_zero]

private lemma psi_inv (φ : MulAut G) (f : B) : psi φ⁻¹ (psi φ f) = f := by
  have hn : (φ (1, ⟨f, 0, 0⟩)).2.n = 0 := ker_pi_map φ _ rfl
  dsimp [psi]
  have h : (φ.symm (1, ⟨(φ (1, ⟨f, 0, 0⟩)).2.f, 0, 0⟩)).2.f =
      (φ.symm (φ (1, ⟨f, 0, 0⟩))).2.f :=
    (G_ker_f_eq_psi φ.symm (φ (1, ⟨f, 0, 0⟩)) hn).symm
  change (φ.symm (1, ⟨(φ (1, ⟨f, 0, 0⟩)).2.f, 0, 0⟩)).2.f = f
  rw [h, φ.symm_apply_apply]

private lemma psi_sh (φ : MulAut G) (k : ℤ) (f : B) :
    psi φ (sh k f) = sh (k * (φ tG).2.n) (psi φ f) := by
  have h1 : ∀ g : B, psi φ (sh 1 g) = sh (φ tG).2.n (psi φ g) := fun g => by
    have hconj : tG * (1, ⟨g, 0, 0⟩) * tG⁻¹ = (1, ⟨sh 1 g, 0, 0⟩) := by
      apply Prod.ext
      · simp [tG]
      · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv]
        apply E.ext
        · simp [tG, tE]
        · simp [tG, tE]
        · simp [tG, tE]
    have h := congr_arg (fun x : G => x.2.f) (congr_arg φ hconj)
    rw [map_mul, map_mul, map_inv] at h
    have hn : (φ (1, ⟨g, 0, 0⟩)).2.n = 0 := ker_pi_map φ _ rfl
    have hc := (conj_n0 (φ tG).2 (φ (1, ⟨g, 0, 0⟩)).2 hn).1
    rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_inv] at h
    dsimp [psi]
    rw [← h, hc]
  induction k using Int.induction_on with
  | zero => simp
  | succ m ih =>
    have hadd : (m : ℤ) + 1 = 1 + m := add_comm _ _
    rw [hadd, sh_add, h1, ih, ← sh_add]
    congr 1
    ring
  | pred m ih =>
    have hsub : -(m : ℤ) - 1 = -1 + (-m) := by ring
    have hinv : ∀ g : B, psi φ (sh (-1) g) = sh (-(φ tG).2.n) (psi φ g) := fun g => by
      have hg := h1 (sh (-1) g)
      rw [← sh_add, add_neg_cancel, sh_zero] at hg
      have hsh := congr_arg (sh (-(φ tG).2.n)) hg
      rw [← sh_add, neg_add_cancel, sh_zero] at hsh
      exact hsh.symm
    rw [hsub, sh_add, hinv, ih, ← sh_add]
    congr 1
    ring

private lemma psi_single_zero (φ : MulAut G) :
    ∃ m : ℤ, psi φ (Finsupp.single 0 1) = Finsupp.single m 1 := by
  have hε := aut_tG_n φ
  set ε := (φ tG).2.n
  set p := psi φ (Finsupp.single 0 1)
  set q := psi φ⁻¹ (Finsupp.single 0 1)
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> simp [h]
  have hinv_id : ∀ x : B, psi φ (psi φ⁻¹ x) = x := fun x => by
    have := psi_inv φ⁻¹ x
    rwa [inv_inv] at this
  have hpsi2_sh : ∀ (k : ℤ) (g : B), psi φ⁻¹ (sh k g) = sh (k * ε) (psi φ⁻¹ g) := fun k g => by
    have h := psi_sh φ (k * ε) (psi φ⁻¹ g)
    rw [hinv_id g, mul_assoc, hε2, mul_one] at h
    have h' := congr_arg (psi φ⁻¹) h
    rw [psi_inv φ] at h'
    exact h'.symm
  have hdecomp : ∀ g : B, g = ∑ k ∈ g.support, sh k (Finsupp.single 0 1) := fun g => by
    ext i
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, sh_single, zero_add,
      Finsupp.single_apply, Finset.sum_ite_eq', Finsupp.mem_support_iff]
    split_ifs with hi
    · generalize hv : g i = v at hi ⊢
      fin_cases v
      · exact (hi rfl).elim
      · rfl
    · exact not_not.mp hi
  have hconv : Finsupp.single (0 : ℤ) (1 : ZMod 2) =
      ∑ k ∈ p.support, sh (k * ε) q := by
    calc
      Finsupp.single (0 : ℤ) 1 = psi φ⁻¹ p := (psi_inv φ _).symm
      _ = psi φ⁻¹ (∑ k ∈ p.support, sh k (Finsupp.single 0 1)) := by rw [← hdecomp p]
      _ = ∑ k ∈ p.support, psi φ⁻¹ (sh k (Finsupp.single 0 1)) := map_sum (psi φ⁻¹) _ _
      _ = ∑ k ∈ p.support, sh (k * ε) q := Finset.sum_congr rfl fun k _ => hpsi2_sh k _
  have hp0 : p ≠ 0 := by
    intro h
    rw [h, Finsupp.support_zero, Finset.sum_empty] at hconv
    have h0 := congr_arg (fun f : B => f 0) hconv
    simp at h0
  have hq0 : q ≠ 0 := by
    intro h
    simp [h] at hconv
  have hA : (p.support.image (· * ε)).Nonempty :=
    (Finsupp.support_nonempty_iff.mpr hp0).image _
  have hQ : q.support.Nonempty := Finsupp.support_nonempty_iff.mpr hq0
  let A := p.support.image (· * ε)
  set a₁ := A.min' hA
  set a₂ := A.max' hA
  set b₁ := q.support.min' hQ
  set b₂ := q.support.max' hQ
  have hconv_A : Finsupp.single (0 : ℤ) (1 : ZMod 2) = ∑ a ∈ A, sh a q := by
    rw [hconv]
    symm
    refine Finset.sum_image fun x _ y _ hxy => ?_
    have h := congr_arg (· * ε) hxy
    simpa [mul_assoc, hε2] using h
  have hmin_val : (∑ a ∈ A, sh a q) (a₁ + b₁) = q b₁ := by
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, sh_apply]
    rw [Finset.sum_eq_single a₁ _ _, add_sub_cancel_left]
    · intro a ha hne
      by_contra hnz
      have ha_ge : a₁ ≤ a := Finset.min'_le A a ha
      have hb_ge : b₁ ≤ a₁ + b₁ - a := Finset.min'_le q.support _ (Finsupp.mem_support_iff.mpr hnz)
      exact hne (by omega)
    · intro hnot; exact (hnot (Finset.min'_mem A hA)).elim
  have hmax_val : (∑ a ∈ A, sh a q) (a₂ + b₂) = q b₂ := by
    simp only [Finsupp.coe_finsetSum, Finset.sum_apply, sh_apply]
    rw [Finset.sum_eq_single a₂ _ _, add_sub_cancel_left]
    · intro a ha hne
      by_contra hnz
      have ha_le : a ≤ a₂ := Finset.le_max' A a ha
      have hb_le : a₂ + b₂ - a ≤ b₂ := Finset.le_max' q.support _ (Finsupp.mem_support_iff.mpr hnz)
      exact hne (by omega)
    · intro hnot; exact (hnot (Finset.max'_mem A hA)).elim
  have hmin0 : a₁ + b₁ = 0 := by
    have hm : a₁ + b₁ ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support := by
      rw [hconv_A, Finsupp.mem_support_iff, hmin_val]
      exact Finsupp.mem_support_iff.mp (Finset.min'_mem q.support hQ)
    simpa using hm
  have hmax0 : a₂ + b₂ = 0 := by
    have hm : a₂ + b₂ ∈ (Finsupp.single (0 : ℤ) (1 : ZMod 2)).support := by
      rw [hconv_A, Finsupp.mem_support_iff, hmax_val]
      exact Finsupp.mem_support_iff.mp (Finset.max'_mem q.support hQ)
    simpa using hm
  have ha_le : a₁ ≤ a₂ := Finset.min'_le A a₂ (Finset.max'_mem A hA)
  have hb_le : b₁ ≤ b₂ := Finset.min'_le q.support b₂ (Finset.max'_mem q.support hQ)
  have ha_eq : a₁ = a₂ := by omega
  refine ⟨a₁ * ε, ?_⟩
  ext k
  by_cases hk : k = a₁ * ε
  · subst hk
    have hmem : a₁ * ε ∈ p.support := by
      have ha1 : a₁ ∈ A := Finset.min'_mem A hA
      rcases Finset.mem_image.mp ha1 with ⟨x, hx, hxa⟩
      have hxeq : a₁ * ε = x := by rw [← hxa, mul_assoc, hε2, mul_one]
      rwa [hxeq]
    have hpk := Finsupp.mem_support_iff.mp hmem
    have hp1 : p (a₁ * ε) = 1 := by
      generalize hv : p (a₁ * ε) = v at hpk ⊢
      fin_cases v
      · exact (hpk rfl).elim
      · rfl
    simp [hp1]
  · have hnot : k ∉ p.support := by
      intro hmem
      have hka : k * ε ∈ A := Finset.mem_image_of_mem _ hmem
      have h1 : a₁ ≤ k * ε := Finset.min'_le A _ hka
      have h2 : k * ε ≤ a₂ := Finset.le_max' A _ hka
      have hkε : k * ε = a₁ := by omega
      exact hk (by simpa [mul_assoc, hε2] using congr_arg (· * ε) hkε)
    have hpk0 : p k = 0 := by
      by_contra hnz
      exact hnot (Finsupp.mem_support_iff.mpr hnz)
    simp [hpk0, hk]

private lemma fixes_Z2 (φ : MulAut G) (z : Z) :
    φ (1, ⟨0, z, 0⟩) = (1, ⟨0, z, 0⟩) := by
  have hsingle : ∀ k : ℕ, φ (1, ⟨0, Finsupp.single k 1, 0⟩) = (1, ⟨0, Finsupp.single k 1, 0⟩) :=
    fun k => by
      obtain ⟨m, hm⟩ := psi_single_zero φ
      have hε := aut_tG_n φ
      let u : G := tG ^ ((k : ℤ) + 1) * aG * (tG ^ ((k : ℤ) + 1))⁻¹
      have huE : u.2 = ⟨Finsupp.single ((k : ℤ) + 1) 1, 0, 0⟩ := by
        simp only [u, Prod.snd_mul, Prod.snd_inv, prod_snd_zpow, tG, tE_zpow, aG, aE]
        apply E.ext <;> simp
      have hcomm : (1, ⟨0, Finsupp.single k 1, 0⟩) = u * aG * u⁻¹ * aG⁻¹ := by
        apply Prod.ext
        · simp [u, tG, aG]
        · rw [Prod.snd_mul, Prod.snd_mul, Prod.snd_mul, Prod.snd_inv, Prod.snd_inv, huE]
          have hun : (⟨Finsupp.single ((k : ℤ) + 1) 1, 0, 0⟩ : E).n = 0 := rfl
          change ⟨0, Finsupp.single k 1, 0⟩ =
            ⟨Finsupp.single ((k : ℤ) + 1) 1, 0, 0⟩ * aE *
              (⟨Finsupp.single ((k : ℤ) + 1) 1, 0, 0⟩ : E)⁻¹ * aE⁻¹
          rw [comm_n0 _ aE hun rfl]
          apply E.ext
          · rfl
          · dsimp [aE]
            rw [β_single_single, β_single_single]
            simp
          · rfl
      conv_lhs => rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv]
      apply Prod.ext
      · simp [mul_comm]
      · simp only [Prod.snd_mul, Prod.snd_inv]
        have ha_n : (φ aG).2.n = 0 := ker_pi_map φ aG rfl
        have ha_f : (φ aG).2.f = Finsupp.single m 1 := hm
        have hu_conj : (φ u).2 = ((φ tG).2 ^ ((k : ℤ) + 1)) * (φ aG).2 *
            ((φ tG).2 ^ ((k : ℤ) + 1))⁻¹ := by
          simp [u, map_mul, map_inv, map_zpow]
        have hu_n : (φ u).2.n = 0 := by
          rw [hu_conj]; exact (conj_n0 _ _ ha_n).2
        have hu_f : (φ u).2.f = Finsupp.single (m + ((k : ℤ) + 1) * (φ tG).2.n) 1 := by
          rw [hu_conj, (conj_n0 _ _ ha_n).1, E.zpow_n, ha_f, sh_single, add_comm m]
        rw [comm_n0 (φ u).2 (φ aG).2 hu_n ha_n, hu_f, ha_f, β_single_single, β_single_single]
        apply E.ext
        · rfl
        · rcases hε with h1 | h1
          · rw [h1]
            have hlt1 : ¬ (0 : ℤ) < m - (m + ((k : ℤ) + 1) * 1) := by omega
            have hlt2 : (0 : ℤ) < (m + ((k : ℤ) + 1) * 1) - m := by omega
            rw [if_neg hlt1, if_pos hlt2]
            simp
          · rw [h1]
            have hlt1 : (0 : ℤ) < m - (m + ((k : ℤ) + 1) * (-1)) := by omega
            have hlt2 : ¬ (0 : ℤ) < (m + ((k : ℤ) + 1) * (-1)) - m := by omega
            rw [if_pos hlt1, if_neg hlt2]
            simp
        · rfl
  induction z using Finsupp.induction with
  | zero =>
    have heq : ((1, ⟨0, 0, 0⟩) : G) = 1 := Prod.ext rfl (E.ext rfl rfl rfl)
    rw [heq, map_one]
  | single_add k c g _ hc ih =>
    have hc1 : c = 1 := by fin_cases c <;> first | exact (hc rfl).elim | rfl
    subst hc1
    have heq : ((1, ⟨0, Finsupp.single k 1 + g, 0⟩) : G) =
        (1, ⟨0, Finsupp.single k 1, 0⟩) * (1, ⟨0, g, 0⟩) := by
      apply Prod.ext
      · rfl
      · apply E.ext <;> simp
    rw [heq, map_mul, hsingle k, ih]

private noncomputable def g₀ : G := (Multiplicative.ofAdd 1, 1)

private noncomputable def cHom : MulAut G →* Multiplicative Z where
  toFun φ := Multiplicative.ofAdd (φ g₀).2.z
  map_one' := rfl
  map_mul' φ₁ φ₂ := by
    have hg0 : g₀ ∈ Subgroup.center G := (center_G_iff g₀).mpr ⟨rfl, rfl⟩
    have hc2 := (center_G_iff (φ₂ g₀)).mp (center_map φ₂ g₀ hg0)
    set m₂ : ℤ := Multiplicative.toAdd (φ₂ g₀).1
    have heq : φ₂ g₀ = g₀ ^ m₂ * (1, ⟨0, (φ₂ g₀).2.z, 0⟩) := by
      apply Prod.ext
      · simp [g₀, m₂, ← ofAdd_zsmul]
      · rw [Prod.snd_mul, prod_snd_zpow]
        apply E.ext
        · rw [hc2.1]; simp [g₀]
        · simp [g₀]
        · rw [hc2.2]; simp [g₀]
    have hc1 := (center_G_iff (φ₁ g₀)).mp (center_map φ₁ g₀ hg0)
    have hc1pow' : ∀ m : ℤ, (φ₁ (g₀ ^ m)).2.f = 0 ∧ (φ₁ (g₀ ^ m)).2.n = 0 := fun m =>
      (center_G_iff _).mp (center_map φ₁ _ (Subgroup.zpow_mem (Subgroup.center G) hg0 m))
    have hc1pow'' : ∀ m : ℤ, (φ₁ g₀ ^ m).2.f = 0 ∧ (φ₁ g₀ ^ m).2.n = 0 := fun m => by
      rw [← map_zpow]; exact hc1pow' m
    have hmult : (φ₁ (g₀ ^ m₂)).2.z = m₂ • (φ₁ g₀).2.z := by
      rw [map_zpow]
      induction m₂ using Int.induction_on with
      | zero => simp
      | succ k ih =>
        rw [zpow_add, zpow_one, Prod.snd_mul, E.mul_z,
          (hc1pow'' k).1, (hc1pow'' k).2, ih, add_zsmul, one_zsmul]
        simp
      | pred k ih =>
        rw [zpow_sub, zpow_one, Prod.snd_mul, Prod.snd_inv, E.mul_z, E.inv_z,
          (hc1pow'' (-k)).1, (hc1pow'' (-k)).2, hc1.1, ih, sub_eq_add_neg, add_zsmul,
          neg_one_zsmul]
        simp [neg_eq_iff_add_eq_zero.mpr (z_add_self _)]
    have hm2 : m₂ = 1 ∨ m₂ = -1 := by
      have hcinv := (center_G_iff (φ₂⁻¹ g₀)).mp (center_map φ₂⁻¹ g₀ hg0)
      set r : ℤ := Multiplicative.toAdd (φ₂⁻¹ g₀).1
      have hinv_eq : φ₂⁻¹ g₀ = g₀ ^ r * (1, ⟨0, (φ₂⁻¹ g₀).2.z, 0⟩) := by
        apply Prod.ext
        · simp [g₀, r, ← ofAdd_zsmul]
        · rw [Prod.snd_mul, prod_snd_zpow]
          apply E.ext
          · rw [hcinv.1]; simp [g₀]
          · simp [g₀]
          · rw [hcinv.2]; simp [g₀]
      have hg_app : g₀ = φ₂ (φ₂⁻¹ g₀) := (φ₂.apply_symm_apply g₀).symm
      rw [hinv_eq, map_mul, map_zpow, fixes_Z2] at hg_app
      have hfst := congr_arg (fun x : G => Multiplicative.toAdd x.1) hg_app
      simp only [Prod.fst_mul, prod_fst_zpow, toAdd_mul, toAdd_one, add_zero] at hfst
      have hpow_fst : Multiplicative.toAdd ((φ₂ g₀).1 ^ r) = r * m₂ := by
        rw [toAdd_zpow, smul_eq_mul]
      have hg0_fst : Multiplicative.toAdd g₀.1 = 1 := rfl
      rw [hg0_fst, hpow_fst] at hfst
      exact (Int.eq_one_or_neg_one_of_mul_eq_one' hfst.symm).imp And.right And.right
    have hm_smul : m₂ • (φ₁ g₀).2.z = (φ₁ g₀).2.z := by
      rcases hm2 with hm | hm <;> rw [hm]
      · exact one_zsmul _
      · rw [neg_one_zsmul, neg_eq_iff_add_eq_zero.mpr (z_add_self _)]
    change Multiplicative.ofAdd (φ₁ (φ₂ g₀)).2.z =
      Multiplicative.ofAdd (φ₁ g₀).2.z * Multiplicative.ofAdd (φ₂ g₀).2.z
    conv_lhs =>
      rw [heq, map_mul, fixes_Z2, Prod.snd_mul, E.mul_z, (hc1pow' m₂).1, (hc1pow' m₂).2,
        sh_zero, β_zero_left, add_zero, hmult, hm_smul]
    rfl

private noncomputable def tau (z : Z) : MulAut G where
  toFun u := (u.1, ⟨u.2.f, u.2.z + (Multiplicative.toAdd u.1) • z, u.2.n⟩)
  invFun u := (u.1, ⟨u.2.f, u.2.z + (Multiplicative.toAdd u.1) • z, u.2.n⟩)
  left_inv u := by
    dsimp
    apply Prod.ext
    · rfl
    · apply E.ext
      · rfl
      · have hsm : (Multiplicative.toAdd u.1) • z + (Multiplicative.toAdd u.1) • z = 0 := z_add_self _
        dsimp
        rw [add_assoc, hsm, add_zero]
      · rfl
  right_inv u := by
    dsimp
    apply Prod.ext
    · rfl
    · apply E.ext
      · rfl
      · have hsm : (Multiplicative.toAdd u.1) • z + (Multiplicative.toAdd u.1) • z = 0 := z_add_self _
        dsimp
        rw [add_assoc, hsm, add_zero]
      · rfl
  map_mul' u v := by
    dsimp
    apply Prod.ext
    · rfl
    · apply E.ext
      · rfl
      · dsimp
        rw [add_zsmul]
        abel
      · rfl

private lemma cHom_surjective : Function.Surjective cHom := fun w => by
  refine ⟨tau (Multiplicative.toAdd w), ?_⟩
  change Multiplicative.ofAdd (tau (Multiplicative.toAdd w) g₀).2.z = w
  simp [tau, g₀]

private lemma not_fg_Z : ¬ Group.FG (Multiplicative Z) := by
  intro hfg
  obtain ⟨S, hS⟩ := hfg
  let S' : Finset Z := S.image Multiplicative.toAdd
  let M : ℕ := S'.sup fun z => z.support.sup id
  have hbdd : ∀ w ∈ Subgroup.closure (S : Set (Multiplicative Z)),
      ∀ k ∈ (Multiplicative.toAdd w).support, k ≤ M := by
    intro w hw
    induction hw using Subgroup.closure_induction with
    | mem x hx =>
      intro k hk
      exact (Finset.le_sup hk).trans (Finset.le_sup (f := fun z : Z => z.support.sup id)
        (Finset.mem_image_of_mem _ hx))
    | one => simp
    | mul x y _ _ hx hy =>
      intro k hk
      rw [toAdd_mul] at hk
      rcases Finset.mem_union.mp (Finsupp.support_add hk) with h | h
      · exact hx k h
      · exact hy k h
    | inv x _ hx =>
      intro k hk
      rw [toAdd_inv, Finsupp.support_neg] at hk
      exact hx k hk
  have hmem : Multiplicative.ofAdd (Finsupp.single (M + 1) (1 : ZMod 2)) ∈
      Subgroup.closure (S : Set (Multiplicative Z)) := by
    rw [hS]; trivial
  have hk := hbdd _ hmem (M + 1) (by simp)
  omega

end OMA.Mo162804

open OMA.Mo162804 in
theorem OMA.solution : type_of% @OMA.S_mo_162804.main := by
  refine ⟨G, inferInstance, ?_, ?_⟩
  · have : Group.FG E := E_fg
    infer_instance
  · intro hfg
    exact not_fg_Z (Group.fg_of_surjective cHom_surjective)
