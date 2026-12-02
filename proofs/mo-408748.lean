import OMAStatements.S_mo_408748

open OMA.S_mo_408748

private lemma reduction_surjective (p n : ℕ) (hn : 1 < n) :
    Function.Surjective (reduction p n hn) := by
  have hcast : Function.Surjective
      (ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)) :=
    ZMod.ringHom_surjective _
  obtain ⟨s, hs⟩ := hcast.hasRightInverse
  intro y
  let x : Series (p ^ n) := fun d => s (MvPowerSeries.coeff d y)
  refine ⟨x, ?_⟩
  ext d
  rw [reduction, MvPowerSeries.coeff_map]
  exact hs (MvPowerSeries.coeff d y)

private lemma reduction_ker_pow_eq_zero (p n : ℕ) [Fact p.Prime] (hn : 1 < n)
    {a : Series (p ^ n)} (ha : reduction p n hn a = 0) : a ^ n = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  let b : Series (p ^ n) := fun d => (((MvPowerSeries.coeff d a).val / p : ℕ) : ZMod (p ^ n))
  have hab : a = (p : Series (p ^ n)) * b := by
    ext d
    have h0 : ZMod.castHom (dvd_pow_self p (by omega : n ≠ 0)) (ZMod p)
        (MvPowerSeries.coeff d a) = 0 := by
      simpa [reduction, MvPowerSeries.coeff_map] using congr_arg (MvPowerSeries.coeff d) ha
    have hdvd : p ∣ (MvPowerSeries.coeff d a).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      rw [← ZMod.natCast_zmod_val (MvPowerSeries.coeff d a)] at h0
      simpa using h0
    rw [(map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod (p ^ n))) p).symm,
      MvPowerSeries.coeff_C_mul]
    change MvPowerSeries.coeff d a =
      (p : ZMod (p ^ n)) * (((MvPowerSeries.coeff d a).val / p : ℕ) : ZMod (p ^ n))
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd, ZMod.natCast_zmod_val]
  rw [hab, mul_pow, ← Nat.cast_pow,
    ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod (p ^ n))),
    ZMod.natCast_self, map_zero, zero_mul]

private lemma exists_prime_map_reduction (p n : ℕ) [Fact p.Prime] (hn : 1 < n)
    {P : Ideal (Series (p ^ n))} (hP : P.IsPrime) :
    ∃ q : Ideal (Series p), q.IsPrime ∧ ∀ a, a ∈ P ↔ reduction p n hn a ∈ q := by
  let ρ := reduction p n hn
  have hsurj : Function.Surjective ρ := reduction_surjective p n hn
  have hker : ∀ a, ρ a = 0 → a ∈ P := fun a ha =>
    hP.mem_of_pow_mem n (by rw [reduction_ker_pow_eq_zero p n hn ha]; exact P.zero_mem)
  have hiff : ∀ a, a ∈ P ↔ ρ a ∈ Ideal.map ρ P := fun a =>
    ⟨Ideal.mem_map_of_mem ρ, fun ha => by
      rw [Ideal.mem_map_iff_of_surjective ρ hsurj] at ha
      obtain ⟨b, hbP, hba⟩ := ha
      simpa using P.add_mem (hker (a - b) (by rw [map_sub, hba, sub_self])) hbP⟩
  refine ⟨Ideal.map ρ P, ⟨?_, ?_⟩, hiff⟩
  · intro htop
    exact hP.ne_top (Ideal.eq_top_of_isUnit_mem P ((hiff 1).2 (by rw [htop]; trivial)) isUnit_one)
  · intro x y hxy
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    rw [← map_mul, ← hiff] at hxy
    exact (hP.mem_or_mem hxy).imp (hiff a).1 (hiff b).1

private lemma prime_filtration (p n : ℕ) [Fact p.Prime] (hn : 1 < n)
    (M : Type*) [AddCommGroup M] [Module (Series (p ^ n)) M]
    [Module.Finite (Series (p ^ n)) M] :
    Relation.ReflTransGen (PrimeStep (reduction p n hn))
      (⊥ : Submodule (Series (p ^ n)) M) ⊤ := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : IsNoetherianRing (Series (p ^ n)) := inferInstance
  have : IsNoetherian (Series (p ^ n)) M := inferInstance
  let ρ := reduction p n hn
  let S : Set (Submodule (Series (p ^ n)) M) :=
    {N | Relation.ReflTransGen (PrimeStep ρ) ⊥ N}
  obtain ⟨N₀, hN₀S, hN₀max⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherian (Series (p ^ n)) M) S ⟨⊥, Relation.ReflTransGen.refl⟩
  suffices htop : N₀ = ⊤ by rwa [← htop]
  by_contra hne
  have hxne : ∃ x : M, x ∉ N₀ := by
    by_contra hall; push Not at hall; exact hne (eq_top_iff.2 fun x _ => hall x)
  let ann : M → Ideal (Series (p ^ n)) := fun x =>
    N₀.comap (LinearMap.toSpanSingleton (Series (p ^ n)) M x)
  let T : Set (Ideal (Series (p ^ n))) := {I | ∃ x ∉ N₀, I = ann x}
  have hTne : T.Nonempty := let ⟨x₀, hx₀⟩ := hxne; ⟨ann x₀, x₀, hx₀, rfl⟩
  obtain ⟨P, ⟨x, hxN₀, rfl⟩, hPmax⟩ := set_has_maximal_iff_noetherian.2
    (inferInstance : IsNoetherianRing (Series (p ^ n))) T hTne
  have hPprime : (ann x).IsPrime := by
    refine ⟨?_, ?_⟩
    · intro htop
      have h1 : (1 : Series (p ^ n)) ∈ ann x := by rw [htop]; trivial
      exact hxN₀ (by simpa [ann] using h1)
    · intro a b hab
      by_cases hb : b ∈ ann x
      · exact Or.inr hb
      · left
        have hbx : b • x ∉ N₀ := by simpa [ann] using hb
        have hle : ann x ≤ ann (b • x) := fun c hc => by
          simp only [ann, Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hc ⊢
          rw [smul_comm]; exact N₀.smul_mem b hc
        have heq : ann x = ann (b • x) := by
          by_contra hne'
          exact hPmax (ann (b • x)) ⟨b • x, hbx, rfl⟩ (lt_of_le_of_ne hle hne')
        rw [heq]
        simp only [ann, Submodule.mem_comap, LinearMap.toSpanSingleton_apply] at hab ⊢
        rwa [← mul_smul]
  obtain ⟨q, hq, hqiff⟩ := exists_prime_map_reduction p n hn hPprime
  let L := N₀ ⊔ Submodule.span (Series (p ^ n)) {x}
  have hstep : PrimeStep ρ N₀ L := ⟨x, q, hq, rfl, fun a => by simpa [ann] using hqiff a⟩
  have hlt : N₀ < L := lt_of_le_of_ne le_sup_left fun heq => hxN₀ <| by
    rw [heq]; exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton x))
  exact hN₀max L (Relation.ReflTransGen.tail hN₀S hstep) hlt

private lemma not_hasElementaryForm (p n : ℕ) [Fact p.Prime] (hn : 1 < n) :
    letI := (reduction p n hn).toAlgebra
    ¬ HasElementaryForm (Series (p ^ n)) (Series p) := by
  let := (reduction p n hn).toAlgebra
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ n) := ⟨pow_ne_zero n hp.ne_zero⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let R := Series (p ^ n)
  let D := Series p
  let ρ := reduction p n hn
  rintro ⟨r, s, P, e, hPe, f, hker, hcoker⟩
  have hp_smul_D : ∀ d : D, (p : R) • d = 0 := fun d => by
    change ρ (p : R) * d = 0
    rw [map_natCast, ← map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod p)),
      ZMod.natCast_self, map_zero, zero_mul]
  have hr0 : r = 0 := by
    by_contra hr
    let i₀ : Fin r := ⟨0, Nat.pos_of_ne_zero hr⟩
    let ψ : ((Fin r → R) × ((i : Fin s) → R ⧸ (P i) ^ (e i))) →ₗ[R] R :=
      { toFun := fun y => (p : R) * y.1 i₀
        map_add' := fun y z => by simp [mul_add]
        map_smul' := fun c y => by simp [mul_left_comm] }
    have hψker : LinearMap.range f ≤ LinearMap.ker ψ := by
      rintro y ⟨d, rfl⟩
      rw [LinearMap.mem_ker]
      have hpf : (p : R) • f d = 0 := by rw [← map_smul, hp_smul_D, map_zero]
      simpa [ψ, smul_eq_mul] using show ((p : R) • f d).1 i₀ = 0 by rw [hpf]; rfl
    let φ := Submodule.liftQ (LinearMap.range f) ψ hψker
    let α : ℕ → ((Fin r → R) × ((i : Fin s) → R ⧸ (P i) ^ (e i))) ⧸ LinearMap.range f :=
      fun k => Submodule.Quotient.mk (Pi.single i₀ (MvPowerSeries.X (0 : Fin 2) ^ k), 0)
    have hα_inj : Function.Injective α := by
      intro k m hkm
      have hval : (p : R) * MvPowerSeries.X (0 : Fin 2) ^ k =
          (p : R) * MvPowerSeries.X (0 : Fin 2) ^ m := by simpa [φ, α, ψ] using congr_arg φ hkm
      have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k)) hval
      rw [(map_natCast (MvPowerSeries.C (σ := Fin 2) (R := ZMod (p ^ n))) p).symm,
        MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_C_mul,
        MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow, if_pos rfl] at hc
      have hpne : (p : ZMod (p ^ n)) ≠ 0 := fun h0 => by
        have hle : p ^ n ≤ p := Nat.le_of_dvd hp.pos ((ZMod.natCast_eq_zero_iff p (p ^ n)).1 h0)
        have hlt : p < p ^ n := by simpa using Nat.pow_lt_pow_right hp.one_lt hn
        omega
      by_contra hne
      have hfs : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) m := fun heq =>
        hne (by simpa using congr_arg (fun u => u 0) heq)
      rw [if_neg hfs, mul_zero, mul_one] at hc
      exact hpne hc
    have : Finite ℕ := Finite.of_injective α hα_inj
    exact not_finite ℕ
  have ha_ex : ∀ i : Fin s, ∃ a : R, a ∈ P i ∧ ρ a ≠ 0 := by
    intro i
    have : (P i).IsPrime := (hPe i).1
    have hnotmin : P i ∉ minimalPrimes R := by
      rw [← Ideal.height_eq_zero_iff, (hPe i).2.1]; exact one_ne_zero
    have hnot : ¬ ∀ Q : Ideal R, Q.IsPrime → Q ≤ P i → P i ≤ Q := fun hall =>
      hnotmin ⟨⟨(hPe i).1, bot_le⟩, fun Q hQp hQle => hall Q hQp.1 hQle⟩
    push Not at hnot
    obtain ⟨Q, hQp, _, hnotle⟩ := hnot
    obtain ⟨a, haP, haQ⟩ : ∃ a ∈ P i, a ∉ Q := Set.not_subset.1 hnotle
    exact ⟨a, haP, fun h0 => haQ <|
      hQp.mem_of_pow_mem n (by rw [reduction_ker_pow_eq_zero p n hn h0]; exact Q.zero_mem)⟩
  choose a haP haρ using ha_ex
  let g : R := ∏ i : Fin s, (a i) ^ (e i)
  have hρg : ρ g ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.2 fun i _ => by rw [map_pow]; exact pow_ne_zero (e i) (haρ i)
  have hg_mem : ∀ x : D, g • x ∈ LinearMap.ker f := by
    intro x
    rw [LinearMap.mem_ker, map_smul]
    refine Prod.ext (funext fun j => Fin.elim0 (hr0 ▸ j)) (funext fun i => ?_)
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem (fun j => (a j) ^ (e j)) (Finset.mem_univ i)
    have hgi : g ∈ (P i) ^ (e i) := by
      show ∏ j : Fin s, a j ^ e j ∈ (P i) ^ (e i)
      rw [hc]
      exact Ideal.mul_mem_right c _ (Ideal.pow_mem_pow (haP i) (e i))
    change g • (f x).2 i = 0
    obtain ⟨z, hz⟩ := Ideal.Quotient.mk_surjective ((f x).2 i)
    rw [← hz]
    change Ideal.Quotient.mk ((P i) ^ (e i)) (g * z) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right z _ hgi)
  let β : ℕ → LinearMap.ker f := fun k => ⟨g • (MvPowerSeries.X (0 : Fin 2) ^ k : D), hg_mem _⟩
  have hβ_inj : Function.Injective β := by
    intro k m hkm
    have hX : (MvPowerSeries.X (0 : Fin 2) ^ k : D) =
        (MvPowerSeries.X (0 : Fin 2) ^ m : D) :=
      mul_left_cancel₀ hρg (congr_arg Subtype.val hkm)
    have hc := congr_arg (MvPowerSeries.coeff (Finsupp.single (0 : Fin 2) k)) hX
    rw [MvPowerSeries.coeff_X_pow, MvPowerSeries.coeff_X_pow, if_pos rfl] at hc
    by_contra hne
    have hfs : Finsupp.single (0 : Fin 2) k ≠ Finsupp.single (0 : Fin 2) m := fun heq =>
      hne (by simpa using congr_arg (fun u => u 0) heq)
    rw [if_neg hfs] at hc
    exact one_ne_zero hc
  have : Finite ℕ := Finite.of_injective β hβ_inj
  exact not_finite ℕ

theorem OMA.solution : type_of% @OMA.S_mo_408748.main := by
  intro p n _ hn
  refine ⟨fun M _ _ _ => prime_filtration p n hn M, ?_⟩
  let := (reduction p n hn).toAlgebra
  refine ⟨?_, not_hasElementaryForm p n hn⟩
  exact Module.Finite.of_surjective (Algebra.linearMap (Series (p ^ n)) (Series p))
    (reduction_surjective p n hn)
