import OMAStatements.S_mo_405065

namespace OMA.P_mo_405065

open Classical

private lemma exists_mul_modEq_one {a b : ℕ} (hab : Nat.Coprime a b) :
    ∃ A : ℕ, (A * b) ≡ 1 [MOD a] := by
  rcases le_or_gt a 1 with ha | ha
  · refine ⟨1, ?_⟩
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ha with rfl | rfl
    · simp_all
    · exact Nat.modEq_one
  · obtain ⟨A, -, hA⟩ := Nat.exists_mul_mod_eq_one_of_coprime hab.symm ha
    refine ⟨A, ?_⟩
    rw [Nat.ModEq, mul_comm, hA, Nat.mod_eq_of_lt ha]

private lemma pow_eq_of_pow_eq_one {G : Type*} [Group G] {x : G} {m k : ℕ}
    (hm : x ^ m = 1) (hk : k ≡ 1 [MOD m]) : x ^ k = x := by
  have hk' : k % m = 1 % m := hk
  calc
    x ^ k = x ^ (m * (k / m) + k % m) := by rw [Nat.div_add_mod]
    _ = (x ^ m) ^ (k / m) * x ^ (k % m) := by rw [pow_add, pow_mul]
    _ = x ^ (1 % m) := by simp [hm, hk']
    _ = (x ^ m) ^ (1 / m) * x ^ (1 % m) := by simp [hm]
    _ = x ^ (m * (1 / m) + 1 % m) := by rw [← pow_mul, ← pow_add]
    _ = x := by rw [Nat.div_add_mod, pow_one]

private lemma centralizer_heq {G : Type*} [Group G] {a : ℕ} {z z' : G} (hz : z' = z)
    {y' : Subgroup.centralizer ({z'} : Set G)} {hy' : (y' : G) ^ a = 1}
    {y : Subgroup.centralizer ({z} : Set G)} {hy : (y : G) ^ a = 1}
    (he : (y' : G) = (y : G)) :
    HEq (⟨y', hy'⟩ : {u : Subgroup.centralizer ({z'} : Set G) // (u : G) ^ a = 1})
        (⟨y, hy⟩ : {u : Subgroup.centralizer ({z} : Set G) // (u : G) ^ a = 1}) := by
  subst hz
  exact heq_of_eq (Subtype.ext (Subtype.ext he))

private noncomputable def powMulEquiv (G : Type*) [Group G] {a b : ℕ} (hab : Nat.Coprime a b) :
    {x : G // x ^ (a * b) = 1} ≃
      Σ z : {z : G // z ^ b = 1},
        {y : Subgroup.centralizer ({z.1} : Set G) // (y : G) ^ a = 1} := by
  let A := Classical.choose (exists_mul_modEq_one hab)
  have hA : A * b ≡ 1 [MOD a] := Classical.choose_spec (exists_mul_modEq_one hab)
  let B := Classical.choose (exists_mul_modEq_one hab.symm)
  have hB : B * a ≡ 1 [MOD b] := Classical.choose_spec (exists_mul_modEq_one hab.symm)
  have hAB : A * b + B * a ≡ 1 [MOD a * b] := by
    refine (Nat.modEq_and_modEq_iff_modEq_mul hab).mp ⟨?_, ?_⟩
    · calc
        A * b + B * a ≡ 1 + 0 [MOD a] := hA.add (Nat.modEq_zero_iff_dvd.mpr ⟨B, by ring⟩)
        _ = 1 := rfl
    · calc
        A * b + B * a ≡ 0 + 1 [MOD b] := (Nat.modEq_zero_iff_dvd.mpr ⟨A, by ring⟩).add hB
        _ = 1 := rfl
  refine
    { toFun := fun x =>
        ⟨⟨x.1 ^ (B * a), by
            rw [← pow_mul, show B * a * b = a * b * B by ring, pow_mul, x.2, one_pow]⟩,
         ⟨⟨x.1 ^ (A * b), Subgroup.mem_centralizer_singleton_iff.mpr (by
            rw [← pow_add, ← pow_add, add_comm])⟩, by
            rw [← pow_mul, show A * b * a = a * b * A by ring, pow_mul, x.2, one_pow]⟩⟩
      invFun := fun p =>
        ⟨(p.2.1 : G) * p.1.1, by
          have hcomm : Commute (p.2.1 : G) p.1.1 :=
            Subgroup.mem_centralizer_singleton_iff.mp p.2.1.2
          rw [hcomm.mul_pow, pow_mul _ a b, p.2.2, one_pow, one_mul,
            mul_comm a b, pow_mul _ b a, p.1.2, one_pow]⟩
      left_inv := fun x => Subtype.ext <| by
        simp only [← pow_add]
        exact pow_eq_of_pow_eq_one x.2 hAB
      right_inv := fun p => by
        rcases p with ⟨⟨z, hz⟩, ⟨⟨y, hyc⟩, hy⟩⟩
        have hcomm : Commute y z := Subgroup.mem_centralizer_singleton_iff.mp hyc
        have hz1 : (y * z) ^ (B * a) = z := by
          rw [hcomm.mul_pow, mul_comm B a, pow_mul y a B, hy, one_pow, one_mul, mul_comm a B]
          exact pow_eq_of_pow_eq_one hz hB
        have hy1 : (y * z) ^ (A * b) = y := by
          rw [hcomm.mul_pow, mul_comm A b, pow_mul z b A, hz, one_pow, mul_one, mul_comm b A]
          exact pow_eq_of_pow_eq_one hy hA
        have h1 :
            (⟨(y * z) ^ (B * a), by
              rw [← pow_mul, show B * a * b = a * b * B by ring, pow_mul, hcomm.mul_pow,
                pow_mul y a b, hy, one_pow, one_mul, mul_comm a b, pow_mul z b a, hz, one_pow,
                one_pow]⟩ : {z : G // z ^ b = 1}) = ⟨z, hz⟩ := Subtype.ext hz1
        exact Sigma.ext h1 (centralizer_heq hz1 hy1) }

private def centralizerConjEquiv {G : Type*} [Group G] (g z : G) :
    Subgroup.centralizer ({z} : Set G) ≃* Subgroup.centralizer ({g * z * g⁻¹} : Set G) where
  toFun u := ⟨g * u.1 * g⁻¹, Subgroup.mem_centralizer_singleton_iff.mpr <| by
    have hu : u.1 * z = z * u.1 := Subgroup.mem_centralizer_singleton_iff.mp u.2
    calc
      (g * u.1 * g⁻¹) * (g * z * g⁻¹) = g * (u.1 * z) * g⁻¹ := by group
      _ = g * (z * u.1) * g⁻¹ := by rw [hu]
      _ = (g * z * g⁻¹) * (g * u.1 * g⁻¹) := by group⟩
  invFun v := ⟨g⁻¹ * v.1 * g, Subgroup.mem_centralizer_singleton_iff.mpr <| by
    have hv : v.1 * (g * z * g⁻¹) = (g * z * g⁻¹) * v.1 :=
      Subgroup.mem_centralizer_singleton_iff.mp v.2
    have h1 := congrArg (fun t => g⁻¹ * t * g) hv
    simpa [mul_assoc] using h1⟩
  left_inv u := Subtype.ext (by group)
  right_inv v := Subtype.ext (by group)
  map_mul' u₁ u₂ := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

private lemma card_pow_eq_one_conj {G : Type*} [Group G] [Fintype G] {z z' : G}
    (h : IsConj z z') (a : ℕ) :
    Fintype.card {y : Subgroup.centralizer ({z'} : Set G) // (y : G) ^ a = 1} =
      Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ a = 1} := by
  rw [isConj_iff] at h
  rcases h with ⟨g, rfl⟩
  refine Fintype.card_congr ?_
  let e := centralizerConjEquiv g z
  refine
    { toFun := fun y => ⟨e.symm y.1, by
        have hy := y.2
        have he : ((e.symm y.1 : Subgroup.centralizer ({z} : Set G)) : G) =
            g⁻¹ * (y.1 : G) * g := rfl
        rw [he, show g⁻¹ * (y.1 : G) * g = g⁻¹ * (y.1 : G) * (g⁻¹)⁻¹ by rw [inv_inv], conj_pow,
          hy, mul_one]
        group⟩
      invFun := fun y => ⟨e y.1, by
        have hy := y.2
        have he : ((e y.1 : Subgroup.centralizer ({g * z * g⁻¹} : Set G)) : G) =
            g * (y.1 : G) * g⁻¹ := rfl
        rw [he, conj_pow]
        simp [hy]⟩
      left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
      right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1) }

private lemma card_pow_eq_one_centralizer_eq {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) (p e : ℕ) (hp : p.Prime)
    (he : (Fintype.card H).factorization p ≤ e) :
    Fintype.card {y : H // (y : G) ^ (p ^ e) = 1} =
      Fintype.card {y : H // y ^ (p ^ ((Fintype.card H).factorization p)) = 1} := by
  refine Fintype.card_congr
    { toFun := fun y => ⟨y.1, ?_⟩
      invFun := fun y => ⟨y.1, ?_⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun ⟨_, _⟩ => rfl }
  · have h1 : orderOf y.1 ∣ p ^ e := by
      rw [orderOf_dvd_iff_pow_eq_one, Subtype.ext_iff]
      simpa using y.2
    have h2 : orderOf y.1 ∣ Fintype.card H := orderOf_dvd_card
    have h3 : orderOf y.1 ∣ p ^ ((Fintype.card H).factorization p) := by
      rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨k, -, hk⟩
      rw [hk] at h2 ⊢
      exact pow_dvd_pow p ((hp.pow_dvd_iff_le_factorization Fintype.card_ne_zero).mp h2)
    exact orderOf_dvd_iff_pow_eq_one.mp h3
  · have hy : y.1 ^ (p ^ ((Fintype.card H).factorization p)) = 1 := y.2
    have hdvd : p ^ ((Fintype.card H).factorization p) ∣ p ^ e := pow_dvd_pow p he
    rcases hdvd with ⟨t, ht⟩
    calc
      (y.1 : G) ^ (p ^ e) = ((y.1 ^ (p ^ ((Fintype.card H).factorization p)) : H) : G) ^ t := by
        simp [ht, pow_mul]
      _ = 1 := by simp [hy]

private lemma frob_prime_full (p : ℕ) (hp : p.Prime) :
    ∀ n : ℕ, ∀ (G : Type*) [Group G] [Fintype G], Fintype.card G = n →
      p ^ (n.factorization p) ∣ Fintype.card {y : G // y ^ (p ^ (n.factorization p)) = 1} := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro G _ _ hcard
    by_cases hn0 : n = 0
    · exfalso; exact Fintype.card_ne_zero (hcard.trans hn0)
    let e := n.factorization p
    by_cases he0 : e = 0
    · simp [e, he0]
    let r := n / p ^ e
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    have hn_eq : p ^ e * r = n := Nat.mul_div_cancel' hpe_dvd
    have hr0 : r ≠ 0 := fun h => by simp [h] at hn_eq; exact hn0 hn_eq.symm
    have hpr : ¬ p ∣ r := by
      intro hdvd
      have h1 : p ^ (e + 1) ∣ n := by
        rcases hdvd with ⟨t, ht⟩
        exact ⟨t, by rw [← hn_eq, ht]; ring⟩
      have h2 : e + 1 ≤ n.factorization p :=
        (hp.pow_dvd_iff_le_factorization hn0).mp h1
      exact Nat.not_succ_le_self e h2
    have hcop : Nat.Coprime (p ^ e) r :=
      (hp.coprime_iff_not_dvd.mpr hpr).pow_left e
    have huniv :
        Fintype.card G =
          Fintype.card
            (Σ z : {z : G // z ^ r = 1},
              {y : Subgroup.centralizer ({z.1} : Set G) // (y : G) ^ (p ^ e) = 1}) := by
      refine Fintype.card_congr ?_
      refine Equiv.trans ?_ (powMulEquiv G hcop)
      exact
        { toFun := fun x => ⟨x, by rw [hn_eq, ← hcard]; exact pow_card_eq_one⟩
          invFun := fun x => x.1
          left_inv := fun _ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_sigma] at huniv
    let R : Finset G := Finset.univ.filter (fun z : G => z ^ r = 1)
    have hsum_R :
        n = ∑ z ∈ R, Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ e) = 1} := by
      rw [← hcard, huniv]
      symm
      refine Finset.sum_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab
        exact congrArg Subtype.val hab
      · intro z _
        exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩
    let Rc := R.filter (fun z => z ∈ Subgroup.center G)
    let Rnc := R.filter (fun z => z ∉ Subgroup.center G)
    have hsplit : R = Rc ∪ Rnc := by
      ext z; simp only [Rc, Rnc, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Rc Rnc := by
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      exact (Finset.mem_filter.mp hz2).2 (Finset.mem_filter.mp hz1).2
    rw [hsplit, Finset.sum_union hdisj] at hsum_R
    have hcenter_sum :
        (∑ z ∈ Rc, Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ e) = 1}) =
          Rc.card * Fintype.card {y : G // y ^ (p ^ e) = 1} := by
      rw [Finset.sum_congr rfl fun z hz => ?_, Finset.sum_const, smul_eq_mul]
      have hzc : z ∈ Subgroup.center G := (Finset.mem_filter.mp hz).2
      have htop : Subgroup.centralizer ({z} : Set G) = ⊤ :=
        Subgroup.centralizer_eq_top_iff_subset.mpr (Set.singleton_subset_iff.mpr hzc)
      refine Fintype.card_congr
        { toFun := fun y => ⟨y.1.1, y.2⟩
          invFun := fun y => ⟨⟨y.1, htop.symm ▸ Subgroup.mem_top _⟩, y.2⟩
          left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    have hRc_not_dvd : ¬ p ∣ Rc.card := by
      let K : Subgroup G :=
        { carrier := {z : G | z ∈ Subgroup.center G ∧ z ^ r = 1}
          one_mem' := ⟨Subgroup.one_mem _, one_pow _⟩
          mul_mem' := fun {a b} ha hb => ⟨Subgroup.mul_mem _ ha.1 hb.1, by
            have hcomm : Commute a b := (Subgroup.mem_center_iff.mp ha.1 b).symm
            rw [hcomm.mul_pow, ha.2, hb.2, one_mul]⟩
          inv_mem' := fun {a} ha => ⟨Subgroup.inv_mem _ ha.1, by
            rw [inv_pow, ha.2, inv_one]⟩ }
      have hK_card : Fintype.card K = Rc.card := by
        rw [← Fintype.card_coe Rc]
        refine Fintype.card_congr
          { toFun := fun x => ⟨x.1, Finset.mem_filter.mpr
              ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.2⟩, x.2.1⟩⟩
            invFun := fun x => ⟨x.1, (Finset.mem_filter.mp x.2).2,
              (Finset.mem_filter.mp (Finset.mem_filter.mp x.2).1).2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      intro hdvd
      rw [← hK_card] at hdvd
      have : Fact p.Prime := ⟨hp⟩
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card p hdvd
      have hzr : (z : G) ^ r = 1 := z.2.2
      have hord : orderOf z ∣ r := by
        rw [orderOf_dvd_iff_pow_eq_one, Subtype.ext_iff]
        simpa using hzr
      rw [hz] at hord
      exact hpr hord
    have hnoncenter_dvd :
        p ^ e ∣
          ∑ z ∈ Rnc, Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ e) = 1} := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Rnc) (t := Rnc.image ConjClasses.mk)
        (fun z hz => Finset.mem_image_of_mem _ hz)]
      refine Finset.dvd_sum fun c hc => ?_
      obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hc
      have hz₀R : z₀ ^ r = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hz₀).1).2
      have hz₀nc : z₀ ∉ Subgroup.center G := (Finset.mem_filter.mp hz₀).2
      have hfib : Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀) =
          Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀) := by
        ext z
        simp only [Rnc, R, Finset.mem_filter, Finset.mem_univ, true_and,
          ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.mem_carrier_iff_mk_eq,
          ConjClasses.mk_eq_mk_iff_isConj]
        constructor
        · rintro ⟨_, his⟩; exact his
        · intro his
          refine ⟨⟨?_, ?_⟩, his⟩
          · rcases his with ⟨c, hc⟩
            have hcr := hc.pow_right r
            rw [hz₀R, SemiconjBy, one_mul] at hcr
            calc
              z ^ r = (c : G)⁻¹ * ((c : G) * z ^ r) := by group
              _ = (c : G)⁻¹ * (c : G) := by rw [hcr]
              _ = 1 := inv_mul_cancel _
          · intro hcm
            rcases his with ⟨c, hc⟩
            have h1 : z * (c : G) = z₀ * (c : G) := by
              calc
                z * (c : G) = (c : G) * z := (Subgroup.mem_center_iff.mp hcm (c : G)).symm
                _ = z₀ * (c : G) := hc
            exact hz₀nc ((mul_right_cancel h1) ▸ hcm)
      have hconst :
          (∑ z ∈ Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀),
              Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ e) = 1}) =
            (Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card *
              Fintype.card {y : Subgroup.centralizer ({z₀} : Set G) // (y : G) ^ (p ^ e) = 1} := by
        rw [Finset.sum_congr rfl fun z hz => ?_, Finset.sum_const, smul_eq_mul]
        exact card_pow_eq_one_conj (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hz).2).symm (p ^ e)
      rw [hconst]
      let H := Subgroup.centralizer ({z₀} : Set G)
      have hH_ne : H ≠ ⊤ := fun htop =>
        hz₀nc ((Subgroup.centralizer_eq_top_iff_subset.mp htop) rfl)
      have hH_lt : Fintype.card H < n := by
        rw [← hcard]
        obtain ⟨g, hg⟩ : ∃ g : G, g ∉ H := by
          by_contra hall
          push Not at hall
          exact hH_ne (Subgroup.ext fun x => ⟨fun _ => Subgroup.mem_top x, fun _ => hall x⟩)
        exact Fintype.card_lt_of_injective_of_notMem (Subtype.val : H → G) Subtype.coe_injective
          (show g ∉ Set.range (Subtype.val : H → G) from fun hmem => by
            rcases Set.mem_range.mp hmem with ⟨y, hy⟩
            rw [← hy] at hg
            exact hg y.2)
      have hH_dvd : Fintype.card H ∣ n := by
        simpa [Nat.card_eq_fintype_card, hcard] using Subgroup.card_subgroup_dvd_card H
      let b := (Fintype.card H).factorization p
      have hb_le : b ≤ e :=
        (hp.pow_dvd_iff_le_factorization hn0).mp ((Nat.ordProj_dvd (Fintype.card H) p).trans hH_dvd)
      have hfib_mul :
          (Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card * Fintype.card H = n := by
        rw [hfib]
        have h1 : (Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀)).card =
            Fintype.card (MulAction.orbit (ConjAct G) z₀) :=
          (Fintype.card_of_subtype (Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀))
            (fun _ => by simp)).symm
        have h2 : Fintype.card H = Fintype.card (MulAction.stabilizer (ConjAct G) z₀) := by
          change Fintype.card (Subgroup.centralizer ({z₀} : Set G)) = _
          rw [Subgroup.centralizer_eq_comap_stabilizer]
          refine Fintype.card_congr
            { toFun := fun u => ⟨ConjAct.toConjAct u.1, u.2⟩
              invFun := fun u => ⟨ConjAct.ofConjAct u.1, u.2⟩
              left_inv := fun ⟨_, _⟩ => rfl
              right_inv := fun ⟨_, _⟩ => rfl }
        rw [h1, h2, MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) z₀,
          ← Fintype.card_congr (ConjAct.toConjAct (G := G)).toEquiv, hcard]
      have hIH := ih (Fintype.card H) hH_lt H rfl
      rw [card_pow_eq_one_centralizer_eq H p e hp hb_le]
      have hpeb : p ^ (e - b) ∣
          (Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card := by
        have hH0 : Fintype.card H ≠ 0 := Fintype.card_ne_zero
        have hcop_rem : Nat.Coprime (p ^ (e - b)) (Fintype.card H / p ^ b) := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
          intro hdvd
          have : p ^ (b + 1) ∣ Fintype.card H := by
            rcases hdvd with ⟨t, ht⟩
            have hbc : p ^ b * (Fintype.card H / p ^ b) = Fintype.card H :=
              Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)
            exact ⟨t, by rw [← hbc, ht]; ring⟩
          exact Nat.not_succ_le_self b ((hp.pow_dvd_iff_le_factorization hH0).mp this)
        refine hcop_rem.dvd_of_dvd_mul_right ?_
        have hdiv : p ^ e ∣ (Rnc.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card * Fintype.card H :=
          hfib_mul ▸ hpe_dvd
        have hbc := Nat.mul_div_cancel' (Nat.ordProj_dvd (Fintype.card H) p)
        have hpow : p ^ b * p ^ (e - b) = p ^ e := by rw [← pow_add, Nat.add_sub_of_le hb_le]
        rw [← hbc, ← hpow] at hdiv
        rcases hdiv with ⟨t, ht⟩
        refine ⟨t, Nat.mul_left_cancel (pow_pos hp.pos b) ?_⟩
        linarith
      have hmul := Nat.mul_dvd_mul hpeb hIH
      rw [← pow_add, Nat.sub_add_cancel hb_le] at hmul
      simpa only [← Nat.card_eq_fintype_card] using hmul
    rw [hcenter_sum] at hsum_R
    have hprod_dvd : p ^ e ∣ Rc.card * Fintype.card {y : G // y ^ (p ^ e) = 1} := by
      have h1 : p ^ e ∣ Rc.card * Fintype.card {y : G // y ^ (p ^ e) = 1} +
          ∑ z ∈ Rnc, Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ e) = 1} :=
        hsum_R ▸ hpe_dvd
      exact (Nat.dvd_add_left hnoncenter_dvd).mp h1
    exact ((hp.coprime_iff_not_dvd.mpr hRc_not_dvd).pow_left e).dvd_of_dvd_mul_left hprod_dvd

private lemma card_generators_cyclic {G : Type*} [Group G] [Fintype G]
    (H : Subgroup G) [IsCyclic H] :
    Fintype.card {x : G // Subgroup.zpowers x = H} = Nat.totient (Fintype.card H) := by
  have h1 :
      Fintype.card {x : G // Subgroup.zpowers x = H} =
        Fintype.card {h : H // orderOf h = Fintype.card H} := by
    refine Fintype.card_congr
      { toFun := fun x => ⟨⟨x.1, by
          have hx : x.1 ∈ Subgroup.zpowers x.1 := Subgroup.mem_zpowers x.1
          rwa [x.2] at hx⟩, ?_⟩
        invFun := fun h => ⟨h.1.1, ?_⟩
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun ⟨⟨_, _⟩, _⟩ => rfl }
    · have hcard : Nat.card (Subgroup.zpowers x.1) = orderOf x.1 := Nat.card_zpowers x.1
      rw [← Subgroup.orderOf_coe, ← hcard, x.2, Nat.card_eq_fintype_card]
    · refine Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr h.1.2) ?_
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, h.2, Nat.card_eq_fintype_card]
  rw [h1]
  have h2 :
      Fintype.card {h : H // orderOf h = Fintype.card H} =
        (Finset.univ.filter (fun h : H => orderOf h = Fintype.card H)).card := by
    rw [Fintype.card_of_subtype (Finset.univ.filter (fun h : H => orderOf h = Fintype.card H))
      (fun _ => by simp)]
  rw [h2, IsCyclic.card_orderOf_eq_totient dvd_rfl]

private lemma frob_prime_pow {G : Type*} [Group G] [Fintype G] {p a : ℕ}
    (hp : p.Prime) (hpa : p ^ a ∣ Fintype.card G) :
    p ^ a ∣ Fintype.card {y : G // y ^ (p ^ a) = 1} := by
  let e := (Fintype.card G).factorization p
  have hae : a ≤ e := (hp.pow_dvd_iff_le_factorization Fintype.card_ne_zero).mp hpa
  have hfull := frob_prime_full p hp (Fintype.card G) G rfl
  have hpa_full : p ^ a ∣ Fintype.card {y : G // y ^ (p ^ e) = 1} :=
    (pow_dvd_pow p hae).trans hfull
  let Se : Finset G := Finset.univ.filter (fun y : G => y ^ (p ^ e) = 1)
  let Sa : Finset G := Finset.univ.filter (fun y : G => y ^ (p ^ a) = 1)
  let R : Finset G := Se.filter (fun y : G => y ^ (p ^ a) ≠ 1)
  have hsub : Sa ⊆ Se := by
    intro y hy
    simp only [Sa, Se, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    rcases pow_dvd_pow p hae with ⟨t, ht⟩
    rw [ht, pow_mul, hy, one_pow]
  have hR_eq : R = Se \ Sa := by
    ext y; simp [R, Se, Sa]
  have hcard_R :
      R.card = (∑ H ∈ R.image Subgroup.zpowers,
        (R.filter (fun y => Subgroup.zpowers y = H)).card) := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (s := R)
      (t := R.image Subgroup.zpowers) (fun y hy => Finset.mem_image_of_mem _ hy)]
    refine Finset.sum_congr rfl fun H _ => ?_
    rw [Finset.card_eq_sum_ones]
  have hR_dvd : p ^ a ∣ R.card := by
    rw [hcard_R]
    refine Finset.dvd_sum fun H hH => ?_
    obtain ⟨y₀, hy₀R, rfl⟩ := Finset.mem_image.mp hH
    have hy₀e : y₀ ^ (p ^ e) = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hy₀R).1).2
    have hy₀a : y₀ ^ (p ^ a) ≠ 1 := (Finset.mem_filter.mp hy₀R).2
    have hfib_eq :
        R.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀) =
          Finset.univ.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀) := by
      ext y
      simp only [R, Se, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
      intro hyz
      have hord : orderOf y = orderOf y₀ := by
        rw [← Nat.card_zpowers y, hyz, Nat.card_zpowers]
      refine ⟨?_, ?_⟩
      · rw [← orderOf_dvd_iff_pow_eq_one, hord, orderOf_dvd_iff_pow_eq_one]; exact hy₀e
      · intro h
        apply hy₀a
        rw [← orderOf_dvd_iff_pow_eq_one, ← hord, orderOf_dvd_iff_pow_eq_one]
        exact h
    have hcard_fib :
        (R.filter (fun y => Subgroup.zpowers y = Subgroup.zpowers y₀)).card =
          Nat.totient (orderOf y₀) := by
      rw [hfib_eq]
      have h1 :
          (Finset.univ.filter (fun y : G => Subgroup.zpowers y = Subgroup.zpowers y₀)).card =
            Fintype.card {y : G // Subgroup.zpowers y = Subgroup.zpowers y₀} :=
        (Fintype.card_of_subtype
          (Finset.univ.filter (fun y : G => Subgroup.zpowers y = Subgroup.zpowers y₀))
          (fun _ => by simp)).symm
      rw [h1, card_generators_cyclic (Subgroup.zpowers y₀)]
      congr 1
      rw [← Nat.card_eq_fintype_card, Nat.card_zpowers]
    have hord_dvd : orderOf y₀ ∣ p ^ e := orderOf_dvd_iff_pow_eq_one.mpr hy₀e
    obtain ⟨j, _, hj⟩ := (Nat.dvd_prime_pow hp).mp hord_dvd
    have haj : a < j := by
      by_contra hle
      push Not at hle
      apply hy₀a
      rw [← orderOf_dvd_iff_pow_eq_one, hj]
      exact pow_dvd_pow p hle
    rw [hcard_fib, hj]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt haj
    rw [show j = k + 1 + a by omega, add_assoc]
    rw [Nat.totient_prime_pow hp (by omega)]
    have hpow : p ^ a ∣ p ^ (k + a) := pow_dvd_pow p (by omega)
    rw [show k + (1 + a) - 1 = k + a by omega]
    exact dvd_mul_of_dvd_left hpow _
  have hSe_eq : Fintype.card {y : G // y ^ (p ^ e) = 1} = Se.card := by
    rw [Fintype.card_of_subtype Se (fun _ => by simp [Se])]
  have hSa_eq : Fintype.card {y : G // y ^ (p ^ a) = 1} = Sa.card := by
    rw [Fintype.card_of_subtype Sa (fun _ => by simp [Sa])]
  rw [hSe_eq] at hpa_full
  rw [hSa_eq]
  have hsum_card : Sa.card + R.card = Se.card := by
    rw [hR_eq, Finset.card_sdiff_of_subset hsub, Nat.add_sub_cancel' (Finset.card_le_card hsub)]
  exact (Nat.dvd_add_left hR_dvd).mp (hsum_card ▸ hpa_full)

private lemma frob_dvd {G : Type*} [Group G] [Fintype G] {m : ℕ}
    (hm : m ∣ Fintype.card G) : m ≤ Fintype.card {x : G // x ^ m = 1} := by
  have hm0 : m ≠ 0 := fun h => by simp [h] at hm
  have hprime_dvd :
      ∀ p ∈ m.primeFactors,
        p ^ (m.factorization p) ∣ Fintype.card {x : G // x ^ m = 1} := by
    intro p hp_mem
    have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    let a := m.factorization p
    let r := m / p ^ a
    have hpa_dvd : p ^ a ∣ m := Nat.ordProj_dvd m p
    have hm_eq : p ^ a * r = m := Nat.mul_div_cancel' hpa_dvd
    have hpr : ¬ p ∣ r := by
      intro hdvd
      have h1 : p ^ (a + 1) ∣ m := by
        rcases hdvd with ⟨t, ht⟩
        exact ⟨t, by rw [← hm_eq, ht]; ring⟩
      exact Nat.not_succ_le_self a ((hp.pow_dvd_iff_le_factorization hm0).mp h1)
    have hcop : Nat.Coprime (p ^ a) r := (hp.coprime_iff_not_dvd.mpr hpr).pow_left a
    have hcard_eq :
        Fintype.card {x : G // x ^ m = 1} =
          Fintype.card
            (Σ z : {z : G // z ^ r = 1},
              {y : Subgroup.centralizer ({z.1} : Set G) // (y : G) ^ (p ^ a) = 1}) := by
      refine Fintype.card_congr (Equiv.trans ?_ (powMulEquiv G hcop))
      exact
        { toFun := fun x => ⟨x.1, by rw [hm_eq]; exact x.2⟩
          invFun := fun x => ⟨x.1, by rw [← hm_eq]; exact x.2⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.card_sigma] at hcard_eq
    let R : Finset G := Finset.univ.filter (fun z : G => z ^ r = 1)
    have hsum :
        Fintype.card {x : G // x ^ m = 1} =
          ∑ z ∈ R, Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ a) = 1} := by
      rw [hcard_eq]
      symm
      refine Finset.sum_bij (fun z hz => ⟨z, (Finset.mem_filter.mp hz).2⟩)
        (fun _ _ => Finset.mem_univ _) ?_ ?_ (fun _ _ => rfl)
      · intro a _ b _ hab; exact congrArg Subtype.val hab
      · intro z _; exact ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩, rfl⟩
    rw [hsum, ← Finset.sum_fiberwise_of_maps_to (s := R) (t := R.image ConjClasses.mk)
      (fun z hz => Finset.mem_image_of_mem _ hz)]
    refine Finset.dvd_sum fun c hc => ?_
    obtain ⟨z₀, hz₀, rfl⟩ := Finset.mem_image.mp hc
    have hz₀R : z₀ ^ r = 1 := (Finset.mem_filter.mp hz₀).2
    have hfib : R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀) =
        Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀) := by
      ext z
      simp only [R, Finset.mem_filter, Finset.mem_univ, true_and,
        ConjAct.orbit_eq_carrier_conjClasses, ConjClasses.mem_carrier_iff_mk_eq,
        ConjClasses.mk_eq_mk_iff_isConj]
      constructor
      · rintro ⟨_, his⟩; exact his
      · intro his
        refine ⟨?_, his⟩
        rcases his with ⟨c, hc⟩
        have hcr := hc.pow_right r
        rw [hz₀R, SemiconjBy, one_mul] at hcr
        calc
          z ^ r = (c : G)⁻¹ * ((c : G) * z ^ r) := by group
          _ = (c : G)⁻¹ * (c : G) := by rw [hcr]
          _ = 1 := inv_mul_cancel _
    have hconst :
        (∑ z ∈ R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀),
            Fintype.card {y : Subgroup.centralizer ({z} : Set G) // (y : G) ^ (p ^ a) = 1}) =
          (R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card *
            Fintype.card {y : Subgroup.centralizer ({z₀} : Set G) // (y : G) ^ (p ^ a) = 1} := by
      rw [Finset.sum_congr rfl fun z hz => ?_, Finset.sum_const, smul_eq_mul]
      exact card_pow_eq_one_conj (ConjClasses.mk_eq_mk_iff_isConj.mp (Finset.mem_filter.mp hz).2).symm (p ^ a)
    rw [hconst]
    let H := Subgroup.centralizer ({z₀} : Set G)
    let b := min a ((Fintype.card H).factorization p)
    have hba : b ≤ a := min_le_left _ _
    have hbH : b ≤ (Fintype.card H).factorization p := min_le_right _ _
    have hpb_dvd : p ^ b ∣ Fintype.card H :=
      (pow_dvd_pow p hbH).trans (Nat.ordProj_dvd _ _)
    have hfrobH := frob_prime_pow hp hpb_dvd
    have heqv_sub :
        Fintype.card {y : H // (y : G) ^ (p ^ a) = 1} =
          Fintype.card {y : H // y ^ (p ^ b) = 1} := by
      refine Fintype.card_congr
        { toFun := fun y => ⟨y.1, ?_⟩
          invFun := fun y => ⟨y.1, ?_⟩
          left_inv := fun ⟨_, _⟩ => rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      · have h1 : orderOf y.1 ∣ p ^ a := by
          rw [orderOf_dvd_iff_pow_eq_one, Subtype.ext_iff]; simpa using y.2
        have h2 : orderOf y.1 ∣ Fintype.card H := orderOf_dvd_card
        rcases (Nat.dvd_prime_pow hp).mp h1 with ⟨k, hka, hk⟩
        have hkH : k ≤ (Fintype.card H).factorization p :=
          (hp.pow_dvd_iff_le_factorization Fintype.card_ne_zero).mp (hk ▸ h2)
        rw [← orderOf_dvd_iff_pow_eq_one, hk]
        exact pow_dvd_pow p (le_min hka hkH)
      · rcases pow_dvd_pow p hba with ⟨t, ht⟩
        have hy : y.1 ^ (p ^ b) = 1 := y.2
        calc
          (y.1 : G) ^ (p ^ a) = ((y.1 ^ (p ^ b) : H) : G) ^ t := by simp [ht, pow_mul]
          _ = 1 := by simp [hy]
    rw [heqv_sub]
    have hfib_mul :
        (R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card * Fintype.card H =
          Fintype.card G := by
      rw [hfib]
      have h1 : (Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀)).card =
          Fintype.card (MulAction.orbit (ConjAct G) z₀) :=
        (Fintype.card_of_subtype (Finset.univ.filter (fun z => z ∈ MulAction.orbit (ConjAct G) z₀))
          (fun _ => by simp)).symm
      have h2 : Fintype.card H = Fintype.card (MulAction.stabilizer (ConjAct G) z₀) := by
        change Fintype.card (Subgroup.centralizer ({z₀} : Set G)) = _
        rw [Subgroup.centralizer_eq_comap_stabilizer]
        refine Fintype.card_congr
          { toFun := fun u => ⟨ConjAct.toConjAct u.1, u.2⟩
            invFun := fun u => ⟨ConjAct.ofConjAct u.1, u.2⟩
            left_inv := fun ⟨_, _⟩ => rfl
            right_inv := fun ⟨_, _⟩ => rfl }
      rw [h1, h2, MulAction.card_orbit_mul_card_stabilizer_eq_card_group (ConjAct G) z₀,
        ← Fintype.card_congr (ConjAct.toConjAct (G := G)).toEquiv]
    have hpa_G : p ^ a ∣ Fintype.card G := hpa_dvd.trans hm
    have hpab : p ^ (a - b) ∣
        (R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card := by
      rcases le_or_gt a ((Fintype.card H).factorization p) with haH | haH
      · have : b = a := min_eq_left haH
        simp [this]
      · have hb_eq : b = (Fintype.card H).factorization p := min_eq_right haH.le
        have hcop_rem : Nat.Coprime (p ^ (a - b)) (Fintype.card H / p ^ b) := by
          refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left _
          intro hdvd
          have : p ^ (b + 1) ∣ Fintype.card H := by
            rcases hdvd with ⟨t, ht⟩
            have hbc := Nat.mul_div_cancel' hpb_dvd
            exact ⟨t, by rw [← hbc, ht]; ring⟩
          rw [hb_eq] at this
          exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization Fintype.card_ne_zero).mp this)
        refine hcop_rem.dvd_of_dvd_mul_right ?_
        have hdiv : p ^ a ∣ (R.filter (fun z => ConjClasses.mk z = ConjClasses.mk z₀)).card * Fintype.card H :=
          hfib_mul ▸ hpa_G
        have hbc := Nat.mul_div_cancel' hpb_dvd
        have hpow : p ^ b * p ^ (a - b) = p ^ a := by rw [← pow_add, Nat.add_sub_of_le hba]
        rw [← hbc, ← hpow] at hdiv
        rcases hdiv with ⟨t, ht⟩
        refine ⟨t, Nat.mul_left_cancel (pow_pos hp.pos b) ?_⟩
        linarith
    have hmul := Nat.mul_dvd_mul hpab hfrobH
    change p ^ a ∣ _
    rw [← pow_add, Nat.sub_add_cancel hba] at hmul
    simpa only [← Nat.card_eq_fintype_card] using hmul
  have hm_dvd : m ∣ Fintype.card {x : G // x ^ m = 1} := by
    let N := Fintype.card {x : G // x ^ m = 1}
    have hsub : ∀ s : Finset ℕ, s ⊆ m.primeFactors →
        (∏ p ∈ s, p ^ m.factorization p) ∣ N := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert p s hps ihs =>
        intro hs
        rw [Finset.prod_insert hps]
        have hp_mem : p ∈ m.primeFactors := hs (Finset.mem_insert_self _ _)
        have hcop_prod : Nat.Coprime (p ^ m.factorization p) (∏ q ∈ s, q ^ m.factorization q) := by
          refine Nat.Coprime.prod_right fun q hqs => ?_
          have hq_mem : q ∈ m.primeFactors := hs (Finset.mem_insert_of_mem hqs)
          have hpq : p ≠ q := fun h => hps (h ▸ hqs)
          exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp_mem)
            (Nat.prime_of_mem_primeFactors hq_mem)).mpr hpq)
        exact hcop_prod.mul_dvd_of_dvd_of_dvd (hprime_dvd p hp_mem)
          (ihs (fun q hq => hs (Finset.mem_insert_of_mem hq)))
    have hself : ∏ p ∈ m.primeFactors, p ^ m.factorization p = m := by
      rw [← Nat.support_factorization m]
      exact Nat.prod_factorization_pow_eq_self hm0
    have hfin := hsub m.primeFactors Finset.Subset.rfl
    rwa [hself] at hfin
  exact Nat.le_of_dvd (Fintype.card_pos_iff.mpr ⟨(⟨1, one_pow _⟩ : {x : G // x ^ m = 1})⟩) hm_dvd

private lemma exists_richards_weights :
    ∀ n : ℕ, 0 < n →
      ∃ w : ℕ → ℚ, (∀ m ∈ n.divisors, 0 ≤ w m) ∧
        ∀ d ∈ n.divisors, ∑ m ∈ n.divisors with d ∣ m, w m = 1 / (Nat.totient d : ℚ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn1
    · refine ⟨fun _ => 1, fun _ _ => zero_le_one, fun d hd => ?_⟩
      simp only [Nat.divisors_one, Finset.mem_singleton] at hd
      subst hd
      simp
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime hn1.ne'
    let e := n.factorization p
    have he0 : 0 < e :=
      (hp.dvd_iff_one_le_factorization hn.ne').mp (Nat.minFac_dvd n)
    have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
    let n' := n / p ^ e
    have hn_eq : p ^ e * n' = n := Nat.mul_div_cancel' hpe_dvd
    have hn'0 : 0 < n' := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
    have hn'_lt : n' < n := by
      have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he0.ne'
      nlinarith
    have hpr : ¬ p ∣ n' := by
      intro hdvd
      have h1 : p ^ (e + 1) ∣ n := by
        rcases hdvd with ⟨t, ht⟩
        exact ⟨t, by rw [← hn_eq, ht]; ring⟩
      exact Nat.not_succ_le_self e ((hp.pow_dvd_iff_le_factorization hn.ne').mp h1)
    obtain ⟨w', hw'_nonneg, hw'_sum⟩ := ih n' hn'_lt hn'0
    let wp : ℕ → ℚ := fun a =>
      if a = e then 1 / (Nat.totient (p ^ a) : ℚ)
      else 1 / (Nat.totient (p ^ a) : ℚ) - 1 / (Nat.totient (p ^ (a + 1)) : ℚ)
    have hwp_nonneg : ∀ a ≤ e, 0 ≤ wp a := by
      intro a ha
      by_cases hae : a = e
      · simp only [wp, if_pos hae]
        positivity
      · simp only [wp, if_neg hae]
        have hle : Nat.totient (p ^ a) ≤ Nat.totient (p ^ (a + 1)) := by
          rcases Nat.eq_zero_or_pos a with rfl | ha0
          · rw [pow_zero, Nat.totient_one, zero_add, pow_one, Nat.totient_prime hp]
            exact Nat.sub_pos_of_lt hp.one_lt
          · rw [Nat.totient_prime_pow hp ha0, Nat.totient_prime_pow hp (by omega)]
            exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
        have hpos1 : (0 : ℚ) < Nat.totient (p ^ a) := by
          exact_mod_cast Nat.totient_pos.mpr (pow_pos hp.pos a)
        have hle_q : (Nat.totient (p ^ a) : ℚ) ≤ Nat.totient (p ^ (a + 1)) := by
          exact_mod_cast hle
        rw [sub_nonneg, one_div, one_div]
        exact inv_anti₀ hpos1 hle_q
    have hwp_sum : ∀ b ≤ e, ∑ a ∈ Finset.Icc b e, wp a = 1 / (Nat.totient (p ^ b) : ℚ) := by
      intro b hb
      obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hb
      clear hb
      induction k generalizing b with
      | zero =>
        have hbe : e = b := by omega
        subst hbe
        simp [wp]
      | succ k ihk =>
        have hsp : Finset.Icc b e = insert b (Finset.Icc (b + 1) e) := by
          ext x
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsp, Finset.sum_insert (by simp)]
        have hne : b ≠ e := by omega
        have hwpb : wp b = 1 / (Nat.totient (p ^ b) : ℚ) - 1 / (Nat.totient (p ^ (b + 1)) : ℚ) := by
          simp [wp, hne]
        rw [hwpb, ihk (b + 1) (by omega)]
        ring
    let w : ℕ → ℚ := fun m => wp (m.factorization p) * w' (m / p ^ (m.factorization p))
    have hdiv_mem :
        ∀ m, m ∈ n.divisors ↔
          m.factorization p ≤ e ∧ m / p ^ (m.factorization p) ∈ n'.divisors ∧
            p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m := by
      intro m
      constructor
      · intro hm
        have hm_dvd : m ∣ n := (Nat.mem_divisors.mp hm).1
        have hm0 : m ≠ 0 := fun h0 => (Nat.mem_divisors.mp hm).2 (zero_dvd_iff.mp (h0 ▸ hm_dvd))
        have hae : m.factorization p ≤ e :=
          (Nat.factorization_le_iff_dvd hm0 hn.ne').mpr hm_dvd p
        have hpa : p ^ (m.factorization p) ∣ m := Nat.ordProj_dvd m p
        have hmul : p ^ (m.factorization p) * (m / p ^ (m.factorization p)) = m :=
          Nat.mul_div_cancel' hpa
        refine ⟨hae, Nat.mem_divisors.mpr ⟨?_, hn'0.ne'⟩, hmul⟩
        have h1 : m / p ^ (m.factorization p) ∣ n := (Nat.div_dvd_of_dvd hpa).trans hm_dvd
        rw [← hn_eq] at h1
        refine (Nat.Coprime.symm ?_).dvd_of_dvd_mul_left h1
        refine (hp.coprime_iff_not_dvd.mpr ?_).pow_left e
        intro hdvd
        have h2 : p ^ (m.factorization p + 1) ∣ m := by
          rcases hdvd with ⟨t, ht⟩
          have h3 : p ^ (m.factorization p + 1) ∣ p ^ m.factorization p * (m / p ^ m.factorization p) :=
            ⟨t, by rw [ht]; ring⟩
          rwa [hmul] at h3
        exact Nat.not_succ_le_self _ ((hp.pow_dvd_iff_le_factorization hm0).mp h2)
      · rintro ⟨hae, hm', hmul⟩
        refine Nat.mem_divisors.mpr ⟨?_, hn.ne'⟩
        rw [← hmul, ← hn_eq]
        exact Nat.mul_dvd_mul (pow_dvd_pow p hae) (Nat.mem_divisors.mp hm').1
    refine ⟨w, fun m hm => ?_, fun d hd => ?_⟩
    · obtain ⟨hae, hm', _⟩ := (hdiv_mem m).mp hm
      exact mul_nonneg (hwp_nonneg _ hae) (hw'_nonneg _ hm')
    · obtain ⟨hbe, hd', hdmul⟩ := (hdiv_mem d).mp hd
      let b := d.factorization p
      let d' := d / p ^ b
      have hsum_eq :
          (∑ m ∈ n.divisors with d ∣ m, w m) =
            ∑ x ∈ (Finset.Icc b e ×ˢ n'.divisors.filter (fun m' => d' ∣ m')),
              wp x.1 * w' x.2 := by
        refine Finset.sum_bij (fun m _ => (m.factorization p, m / p ^ (m.factorization p)))
          (fun m hm => ?_) ?_ ?_ (fun _ _ => rfl)
        · obtain ⟨hm_div, hdm⟩ := Finset.mem_filter.mp hm
          obtain ⟨hae, hm', hmmul⟩ := (hdiv_mem m).mp hm_div
          have hm0 : m ≠ 0 := (Nat.pos_of_mem_divisors hm_div).ne'
          have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
          have hba : b ≤ m.factorization p := (Nat.factorization_le_iff_dvd hd0 hm0).mpr hdm p
          have hd'm' : d' ∣ m / p ^ (m.factorization p) := by
            have h1 : d' ∣ p ^ (m.factorization p) * (m / p ^ (m.factorization p)) := by
              rw [hmmul]; exact (Nat.div_dvd_of_dvd (Nat.ordProj_dvd d p)).trans hdm
            have hcop_d' : Nat.Coprime d' (p ^ (m.factorization p)) := by
              refine ((hp.coprime_iff_not_dvd.mpr ?_).pow_left _).symm
              intro hdvd
              have h2 : p ^ (b + 1) ∣ d := by
                rcases hdvd with ⟨t, ht⟩
                refine ⟨t, ?_⟩
                rw [← hdmul]
                change p ^ b * d' = _
                rw [ht]
                ring
              exact Nat.not_succ_le_self b ((hp.pow_dvd_iff_le_factorization hd0).mp h2)
            exact hcop_d'.dvd_of_dvd_mul_left h1
          exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hba, hae⟩,
            Finset.mem_filter.mpr ⟨hm', hd'm'⟩⟩
        · intro m₁ hm₁ m₂ hm₂ heq
          have h1 := (hdiv_mem m₁).mp (Finset.mem_filter.mp hm₁).1 |>.2.2
          have h2 := (hdiv_mem m₂).mp (Finset.mem_filter.mp hm₂).1 |>.2.2
          have hfst : m₁.factorization p = m₂.factorization p := congrArg Prod.fst heq
          have hsnd : m₁ / p ^ m₁.factorization p = m₂ / p ^ m₂.factorization p :=
            congrArg Prod.snd heq
          calc
            m₁ = p ^ m₁.factorization p * (m₁ / p ^ m₁.factorization p) := h1.symm
            _ = p ^ m₂.factorization p * (m₂ / p ^ m₂.factorization p) := by rw [hsnd, hfst]
            _ = m₂ := h2
        · rintro ⟨a, m'⟩ hx
          rcases Finset.mem_product.mp hx with ⟨ha_mem, hm'_mem⟩
          obtain ⟨hba, hae⟩ := Finset.mem_Icc.mp ha_mem
          obtain ⟨hm'_div, hd'm'⟩ := Finset.mem_filter.mp hm'_mem
          have hm'_dvd : m' ∣ n' := (Nat.mem_divisors.mp hm'_div).1
          have hm'_not_dvd : ¬ p ∣ m' := fun hdvd => hpr (hdvd.trans hm'_dvd)
          have hfac : (p ^ a * m').factorization p = a := by
            rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero)
              (Nat.pos_of_mem_divisors hm'_div).ne']
            simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow]
            rw [Nat.factorization_eq_zero_of_not_dvd hm'_not_dvd, add_zero]
            simp
          have hdiv_p : p ^ a * m' / p ^ a = m' := Nat.mul_div_cancel_left _ (pow_pos hp.pos a)
          have hmem : p ^ a * m' ∈ n.divisors := by
            rw [← hn_eq, Nat.mem_divisors]
            exact ⟨Nat.mul_dvd_mul (pow_dvd_pow p hae) hm'_dvd, hn_eq ▸ hn.ne'⟩
          have hd_dvd : d ∣ p ^ a * m' := by
            rw [← hdmul]
            exact Nat.mul_dvd_mul (pow_dvd_pow p hba) hd'm'
          refine ⟨p ^ a * m', Finset.mem_filter.mpr ⟨hmem, hd_dvd⟩, ?_⟩
          exact Prod.ext hfac (by rw [hfac]; exact hdiv_p)
      rw [hsum_eq, Finset.sum_product, ← Finset.sum_mul_sum]
      rw [hwp_sum b hbe, hw'_sum d' hd']
      have hcop_d : Nat.Coprime (p ^ b) d' :=
        ((hp.coprime_iff_not_dvd.mpr fun hdvd => hpr (hdvd.trans (Nat.mem_divisors.mp hd').1)).pow_left b)
      have htot : Nat.totient d = Nat.totient (p ^ b) * Nat.totient d' := by
        conv_lhs => rw [← hdmul]
        exact Nat.totient_mul hcop_d
      rw [htot]
      push_cast
      ring

end OMA.P_mo_405065

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_405065.main := by
  intro G _ _
  let _ : Fintype G := Fintype.ofFinite G
  let n := Fintype.card G
  have hn0 : 0 < n := Fintype.card_pos
  obtain ⟨w, hw_nonneg, hw_sum⟩ := OMA.P_mo_405065.exists_richards_weights n hn0
  let C : Finset (Subgroup G) := Finset.univ.filter (fun H : Subgroup G => IsCyclic H)
  let c : ℕ → ℕ := fun d => (C.filter (fun H : Subgroup G => Nat.card ↥H = d)).card
  have hC_card : (C.card : ℚ) = ∑ d ∈ n.divisors, (c d : ℚ) := by
    norm_cast
    rw [Finset.card_eq_sum_ones C, ← Finset.sum_fiberwise_of_maps_to (s := C) (t := n.divisors)
      (g := fun H : Subgroup G => Nat.card ↥H)
      (fun H _ => Nat.mem_divisors.mpr ⟨by
        simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H, hn0.ne'⟩)
      (fun _ => 1)]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_const, smul_eq_mul, mul_one]
  have hpow_count :
      ∀ m ∈ n.divisors,
        (Fintype.card {x : G // x ^ m = 1} : ℚ) =
          ∑ d ∈ n.divisors with d ∣ m, (c d : ℚ) * (Nat.totient d : ℚ) := by
    intro m hm
    norm_cast
    let Sm : Finset G := Finset.univ.filter (fun x : G => x ^ m = 1)
    have hSm_card : Fintype.card {x : G // x ^ m = 1} = Sm.card :=
      Fintype.card_of_subtype Sm (fun _ => by simp [Sm])
    rw [hSm_card, Finset.card_eq_sum_ones Sm, ← Finset.sum_fiberwise_of_maps_to (s := Sm)
      (t := C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m))
      (fun x hx => Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Subgroup.isCyclic_zpowers x⟩, by
          rw [Nat.card_zpowers, orderOf_dvd_iff_pow_eq_one]
          exact (Finset.mem_filter.mp hx).2⟩) (fun _ => 1)]
    have hinner :
        ∀ H ∈ C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m),
          (Sm.filter (fun x => Subgroup.zpowers x = H)).card = Nat.totient (Nat.card ↥H) := by
      intro H hH
      have hHC : IsCyclic H := (Finset.mem_filter.mp (Finset.mem_filter.mp hH).1).2
      have hHm : Nat.card ↥H ∣ m := (Finset.mem_filter.mp hH).2
      have hfib :
          Sm.filter (fun x => Subgroup.zpowers x = H) =
            Finset.univ.filter (fun x => Subgroup.zpowers x = H) := by
        ext x
        simp only [Sm, Finset.mem_filter, Finset.mem_univ, true_and, and_iff_right_iff_imp]
        intro hzx
        rw [← orderOf_dvd_iff_pow_eq_one, ← Nat.card_zpowers, hzx]
        exact hHm
      have h1 :
          (Finset.univ.filter (fun x : G => Subgroup.zpowers x = H)).card =
            Fintype.card {x : G // Subgroup.zpowers x = H} :=
        (Fintype.card_of_subtype
          (Finset.univ.filter (fun x : G => Subgroup.zpowers x = H)) (fun _ => by simp)).symm
      rw [hfib, h1, Nat.card_eq_fintype_card]
      exact OMA.P_mo_405065.card_generators_cyclic H
    simp_rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl hinner]
    rw [← Finset.sum_fiberwise_of_maps_to
      (s := C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m))
      (t := n.divisors.filter (fun d => d ∣ m))
      (g := fun H : Subgroup G => Nat.card ↥H)
      (fun H hH => Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨by simpa [Nat.card_eq_fintype_card] using Subgroup.card_subgroup_dvd_card H, hn0.ne'⟩,
        (Finset.mem_filter.mp hH).2⟩)
      (fun H : Subgroup G => Nat.totient (Nat.card ↥H))]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hfib_c :
        ((C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m)).filter
          (fun H : Subgroup G => Nat.card ↥H = d)).card = c d := by
      congr 1
      ext H
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨⟨hHC, _⟩, rfl⟩; exact ⟨hHC, rfl⟩
      · rintro ⟨hHC, rfl⟩; exact ⟨⟨hHC, (Finset.mem_filter.mp hd).2⟩, rfl⟩
    have hsum_eq :
        (∑ H ∈ (C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m)).filter
            (fun H : Subgroup G => Nat.card ↥H = d),
            Nat.totient (Nat.card ↥H)) =
          ((C.filter (fun H : Subgroup G => Nat.card ↥H ∣ m)).filter
            (fun H : Subgroup G => Nat.card ↥H = d)).card *
            Nat.totient d := by
      rw [Finset.sum_congr rfl fun H hH => by rw [(Finset.mem_filter.mp hH).2],
        Finset.sum_const, smul_eq_mul]
    rw [hsum_eq, hfib_c]
  have hmain_q : (n.divisors.card : ℚ) ≤ (C.card : ℚ) := by
    calc
      (n.divisors.card : ℚ)
          = ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * (1 / (Nat.totient d : ℚ)) := by
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            refine Finset.sum_congr rfl fun d hd => ?_
            have hpos : (Nat.totient d : ℚ) ≠ 0 := by
              exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
            rw [Nat.cast_one]
            field_simp
      _ = ∑ d ∈ n.divisors, (Nat.totient d : ℚ) * ∑ m ∈ n.divisors with d ∣ m, w m := by
            refine Finset.sum_congr rfl fun d hd => by rw [hw_sum d hd]
      _ = ∑ d ∈ n.divisors, ∑ m ∈ n.divisors with d ∣ m, (Nat.totient d : ℚ) * w m := by
            refine Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
      _ = ∑ m ∈ n.divisors, w m * ∑ d ∈ n.divisors with d ∣ m, (Nat.totient d : ℚ) := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun d _ => ?_
            split_ifs <;> ring
      _ = ∑ m ∈ n.divisors, w m * (m : ℚ) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            congr 1
            have hm_div : m.divisors = n.divisors.filter (fun d => d ∣ m) := by
              ext d
              simp only [Finset.mem_filter, Nat.mem_divisors]
              exact ⟨fun ⟨hdm, hm0⟩ => ⟨⟨hdm.trans (Nat.mem_divisors.mp hm).1, hn0.ne'⟩, hdm⟩,
                fun ⟨⟨_, _⟩, hdm⟩ => ⟨hdm, (Nat.pos_of_mem_divisors hm).ne'⟩⟩
            rw [← hm_div]
            norm_cast
            exact Nat.sum_totient m
      _ ≤ ∑ m ∈ n.divisors, w m * (Fintype.card {x : G // x ^ m = 1} : ℚ) := by
            refine Finset.sum_le_sum fun m hm => ?_
            refine mul_le_mul_of_nonneg_left ?_ (hw_nonneg m hm)
            exact_mod_cast OMA.P_mo_405065.frob_dvd (Nat.mem_divisors.mp hm).1
      _ = ∑ m ∈ n.divisors, w m * ∑ d ∈ n.divisors with d ∣ m, (c d : ℚ) * (Nat.totient d : ℚ) := by
            refine Finset.sum_congr rfl fun m hm => by rw [hpow_count m hm]
      _ = ∑ d ∈ n.divisors, (c d : ℚ) * (Nat.totient d : ℚ) * ∑ m ∈ n.divisors with d ∣ m, w m := by
            simp_rw [Finset.mul_sum, Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => ?_
            refine Finset.sum_congr rfl fun m _ => ?_
            split_ifs <;> ring
      _ = ∑ d ∈ n.divisors, (c d : ℚ) := by
            refine Finset.sum_congr rfl fun d hd => ?_
            rw [hw_sum d hd]
            have hpos : (Nat.totient d : ℚ) ≠ 0 := by
              exact_mod_cast (Nat.totient_pos.mpr (Nat.pos_of_mem_divisors hd)).ne'
            field_simp
      _ = (C.card : ℚ) := hC_card.symm
  have hmain_nat : n.divisors.card ≤ C.card := by exact_mod_cast hmain_q
  rw [Nat.card_eq_fintype_card]
  change n.divisors.card ≤ Nat.card (Subgroup G)
  rw [Nat.card_eq_fintype_card]
  exact hmain_nat.trans (Finset.card_le_univ C)
