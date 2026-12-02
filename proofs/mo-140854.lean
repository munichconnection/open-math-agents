import OMAStatements.S_mo_140854

/-!
Proof of MO 140854:
1. From an `ω₁`-incomplete ultrafilter `F : Ultrafilter X`, construct a decreasing chain
   `B : ℕ → Set X` with `B 0 = Set.univ`, `B k ∈ F`, and `⋂ k, B k = ∅`, yielding `n : X → ℕ`
   such that `x ∈ B (n x)` and `x ∉ B (n x + 1)`.
2. For any prime chain `P₀ < P₁` in `R` and `a ∈ P₁ \ P₀`, form `x₀ = ↑(fun i => a ^ n i)` in
   `Filter.Germ (F : Filter X) R`, show `germPrime P₀ ⊔ Ideal.span {x₀}` is disjoint from the
   submonoid `M = {u * a_F ^ k | u ∉ germPrime P₁}`, and localize at `M` to produce a prime
   `Q` strictly between `germPrime P₀` and `germPrime P₁`.
3. Applying this to the longest prime chain in `R` increases Krull dimension by at least `1`.
   When `R` is a `1`-dimensional local integral domain, `Filter.Germ (F : Filter X) R` is also a
   local integral domain of Krull dimension at least `2`.
-/

namespace OMA.P_mo_140854

open Filter Order

section Ultrapower

variable {X : Type*} (F : Ultrafilter X)

lemma isDomain_germ {R : Type*} [CommRing R] [IsDomain R] :
    IsDomain (Filter.Germ (F : Filter X) R) := by
  have hnt : Nontrivial (Filter.Germ (F : Filter X) R) := by
    refine ⟨1, 0, fun h => ?_⟩
    have heq : (fun _ : X => (1 : R)) =ᶠ[(F : Filter X)] (fun _ : X => (0 : R)) :=
      Filter.Germ.coe_eq.mp h
    obtain ⟨x, hx⟩ := F.nonempty_of_mem heq
    exact one_ne_zero hx
  have hnz : NoZeroDivisors (Filter.Germ (F : Filter X) R) := by
    refine ⟨fun {a b} hab => ?_⟩
    refine Filter.Germ.inductionOn₂ a b (fun f g h => ?_) hab
    have hfg : ∀ᶠ x in (F : Filter X), f x * g x = 0 := Filter.Germ.coe_eq.mp h
    have hunion : {x : X | f x = 0} ∪ {x : X | g x = 0} ∈ (F : Filter X) := by
      refine Filter.mem_of_superset hfg fun x hx => ?_
      exact mul_eq_zero.mp hx
    by_cases hf : {x : X | f x = 0} ∈ F
    · left
      exact Filter.Germ.coe_eq.mpr hf
    · right
      have hfc : ({x : X | f x = 0})ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.mpr hf
      have hg : {x : X | g x = 0} ∈ F := by
        refine Filter.mem_of_superset (Filter.inter_mem hunion hfc) fun x hx => ?_
        rcases hx.1 with hx1 | hx2
        · exact absurd hx1 hx.2
        · exact hx2
      exact Filter.Germ.coe_eq.mpr hg
  exact NoZeroDivisors.to_isDomain _

lemma isLocalRing_germ {R : Type*} [CommRing R] [IsLocalRing R] :
    IsLocalRing (Filter.Germ (F : Filter X) R) := by
  have hnt : Nontrivial (Filter.Germ (F : Filter X) R) := by
    refine ⟨1, 0, fun h => ?_⟩
    have heq : (fun _ : X => (1 : R)) =ᶠ[(F : Filter X)] (fun _ : X => (0 : R)) :=
      Filter.Germ.coe_eq.mp h
    obtain ⟨x, hx⟩ := F.nonempty_of_mem heq
    exact one_ne_zero hx
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  refine Filter.Germ.inductionOn a fun f => ?_
  have huniv : {x : X | IsUnit (f x)} ∪ {x : X | IsUnit (1 - f x)} ∈ (F : Filter X) := by
    have hall : {x : X | IsUnit (f x)} ∪ {x : X | IsUnit (1 - f x)} = Set.univ := by
      ext x
      simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact IsLocalRing.isUnit_or_isUnit_one_sub_self (f x)
    rw [hall]
    exact Filter.univ_mem
  have isUnit_of_eventually : ∀ h : X → R, (∀ᶠ x in (F : Filter X), IsUnit (h x)) →
      IsUnit (h : Filter.Germ (F : Filter X) R) := by
    intro h hh
    classical
    let inv_h : X → R := fun x => if hx : IsUnit (h x) then ((hx.unit⁻¹ : Rˣ) : R) else 0
    refine ⟨⟨(h : Filter.Germ (F : Filter X) R), (inv_h : Filter.Germ (F : Filter X) R), ?_, ?_⟩, rfl⟩
    · apply Filter.Germ.coe_eq.mpr
      refine hh.mono fun x hx => ?_
      simp [inv_h, hx]
    · apply Filter.Germ.coe_eq.mpr
      refine hh.mono fun x hx => ?_
      simp [inv_h, hx]
  by_cases hf : {x : X | IsUnit (f x)} ∈ F
  · left
    exact isUnit_of_eventually f hf
  · right
    have hfc : ({x : X | IsUnit (f x)})ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.mpr hf
    have hg : {x : X | IsUnit (1 - f x)} ∈ F := by
      refine Filter.mem_of_superset (Filter.inter_mem huniv hfc) fun x hx => ?_
      rcases hx.1 with hx1 | hx2
      · exact absurd hx1 hx.2
      · exact hx2
    exact isUnit_of_eventually (fun x => 1 - f x) hg

def germPrime {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] :
    Ideal (Filter.Germ (F : Filter X) R) where
  carrier := {g | Filter.Germ.liftOn g (fun f => ∀ᶠ x in (F : Filter X), f x ∈ P)
    fun _ _ h => propext (Filter.eventually_congr (h.mono fun _ hx => by rw [hx]))}
  zero_mem' := Filter.Eventually.of_forall fun _ => P.zero_mem
  add_mem' {a b} ha hb := by
    refine Filter.Germ.inductionOn₂ a b (fun f g hf hg => ?_) ha hb
    exact (hf.and hg).mono fun x hx => P.add_mem hx.1 hx.2
  smul_mem' c a ha := by
    refine Filter.Germ.inductionOn₂ c a (fun h f hf => ?_) ha
    exact hf.mono fun x hx => P.mul_mem_left (h x) hx

lemma mem_germPrime_coe {R : Type*} [CommRing R] (P : Ideal R) [P.IsPrime] (f : X → R) :
    (f : Filter.Germ (F : Filter X) R) ∈ germPrime F P ↔ ∀ᶠ x in (F : Filter X), f x ∈ P :=
  Iff.rfl

lemma germPrime_isPrime {R : Type*} [CommRing R] (P : Ideal R) [hP : P.IsPrime] :
    (germPrime F P).IsPrime := by
  refine ⟨fun htop => ?_, fun {a b} hab => ?_⟩
  · have h1 : (1 : Filter.Germ (F : Filter X) R) ∈ germPrime F P := htop ▸ Submodule.mem_top
    have h1' : ∀ᶠ _ in (F : Filter X), (1 : R) ∈ P := (mem_germPrime_coe F P (fun _ => 1)).mp h1
    obtain ⟨_, hx⟩ := F.nonempty_of_mem h1'
    exact hP.one_notMem hx
  · refine Filter.Germ.inductionOn₂ a b (fun f g hfg => ?_) hab
    have hmem : ∀ᶠ x in (F : Filter X), f x * g x ∈ P := (mem_germPrime_coe F P _).mp hfg
    have hunion : {x : X | f x ∈ P} ∪ {x : X | g x ∈ P} ∈ (F : Filter X) :=
      Filter.mem_of_superset hmem fun x hx => hP.mem_or_mem hx
    by_cases hf : {x : X | f x ∈ P} ∈ F
    · left
      exact (mem_germPrime_coe F P f).mpr hf
    · right
      have hfc : ({x : X | f x ∈ P})ᶜ ∈ F := Ultrafilter.compl_mem_iff_notMem.mpr hf
      have hg : {x : X | g x ∈ P} ∈ F := by
        refine Filter.mem_of_superset (Filter.inter_mem hunion hfc) fun x hx => ?_
        rcases hx.1 with hx1 | hx2
        · exact absurd hx1 hx.2
        · exact hx2
      exact (mem_germPrime_coe F P g).mpr hg

lemma germPrime_strictMono {R : Type*} [CommRing R] {P₁ P₂ : Ideal R}
    [P₁.IsPrime] [P₂.IsPrime] (hlt : P₁ < P₂) :
    germPrime F P₁ < germPrime F P₂ := by
  refine lt_of_le_of_ne ?_ ?_
  · intro g hg
    refine Filter.Germ.inductionOn g (fun f hf => ?_) hg
    exact ((mem_germPrime_coe F P₁ f).mp hf).mono fun x hx => hlt.le hx
  · obtain ⟨a, ha2, ha1⟩ := SetLike.exists_of_lt hlt
    intro heq
    have ha_mem2 : ((fun _ : X => a) : Filter.Germ (F : Filter X) R) ∈ germPrime F P₂ :=
      (mem_germPrime_coe F P₂ _).mpr (Filter.Eventually.of_forall fun _ => ha2)
    have ha_mem1 : ((fun _ : X => a) : Filter.Germ (F : Filter X) R) ∈ germPrime F P₁ := by
      rw [heq]; exact ha_mem2
    obtain ⟨_, hx⟩ := F.nonempty_of_mem ((mem_germPrime_coe F P₁ _).mp ha_mem1)
    exact ha1 hx

lemma exists_prime_between_of_incomplete
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
    {R : Type*} [CommRing R] {P₀ P₁ : Ideal R} [hP₀ : P₀.IsPrime] [hP₁ : P₁.IsPrime]
    (hlt : P₀ < P₁) :
    ∃ Q : Ideal (Filter.Germ (F : Filter X) R),
      Q.IsPrime ∧ germPrime F P₀ < Q ∧ Q < germPrime F P₁ := by
  classical
  obtain ⟨A, hAF, hA_empty⟩ := hF
  let B : ℕ → Set X := Nat.rec Set.univ (fun k s => s ∩ A k)
  have hB0 : B 0 = Set.univ := rfl
  have hB_succ : ∀ k : ℕ, B (k + 1) = B k ∩ A k := fun _ => rfl
  have hBF : ∀ k : ℕ, B k ∈ F := by
    intro k
    induction k with
    | zero => exact Filter.univ_mem
    | succ k ih => exact Filter.inter_mem ih (hAF k)
  have hB_anti : Antitone B := antitone_nat_of_succ_le fun k => by
    rw [hB_succ]; exact Set.inter_subset_left
  have hB_empty : (⋂ k : ℕ, B k) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
    have hxA : ¬ ∀ k : ℕ, x ∈ A k := by
      intro hall
      have : x ∈ ⋂ k : ℕ, A k := Set.mem_iInter.mpr hall
      rw [hA_empty] at this
      exact this
    obtain ⟨k, hk⟩ := not_forall.mp hxA
    refine ⟨k + 1, fun h => hk ?_⟩
    rw [hB_succ] at h
    exact h.2
  have hex_not : ∀ x : X, ∃ m : ℕ, x ∉ B (m + 1) := by
    intro x
    have hxB : ¬ ∀ k : ℕ, x ∈ B k := by
      intro hall
      have : x ∈ ⋂ k : ℕ, B k := Set.mem_iInter.mpr hall
      rw [hB_empty] at this
      exact this
    obtain ⟨k, hk⟩ := not_forall.mp hxB
    cases k with
    | zero => exact absurd (Set.mem_univ x) (hB0 ▸ hk)
    | succ m => exact ⟨m, hk⟩
  let n : X → ℕ := fun x => Classical.choose (hex_not x)
  have hn_out : ∀ x : X, x ∉ B (n x + 1) := fun x => Classical.choose_spec (hex_not x)
  have hn_le : ∀ {x : X} {k : ℕ}, x ∈ B k → k ≤ n x := by
    intro x k hxk
    by_contra hlt_k
    have hk_ge : n x + 1 ≤ k := by omega
    exact hn_out x (hB_anti hk_ge hxk)
  obtain ⟨a, ha1, ha0⟩ := SetLike.exists_of_lt hlt
  let aG : Filter.Germ (F : Filter X) R := (fun _ : X => a)
  let x₀ : Filter.Germ (F : Filter X) R := (fun i : X => a ^ n i)
  let I : Ideal (Filter.Germ (F : Filter X) R) := germPrime F P₀ ⊔ Ideal.span {x₀}
  let M : Submonoid (Filter.Germ (F : Filter X) R) :=
    { carrier := {z | ∃ (u : Filter.Germ (F : Filter X) R) (k : ℕ),
        u ∉ germPrime F P₁ ∧ z = u * aG ^ k}
      one_mem' := ⟨1, 0, (germPrime_isPrime F P₁).one_notMem, by simp⟩
      mul_mem' := by
        rintro z₁ z₂ ⟨u₁, k₁, hu₁, rfl⟩ ⟨u₂, k₂, hu₂, rfl⟩
        refine ⟨u₁ * u₂, k₁ + k₂, (germPrime_isPrime F P₁).mul_notMem hu₁ hu₂, ?_⟩
        rw [pow_add]
        ring }
  have hdisj : Disjoint (I : Set (Filter.Germ (F : Filter X) R)) (M : Set _) := by
    rw [Set.disjoint_left]
    rintro z hzI ⟨u, k, hu1, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_sup] at hzI
    obtain ⟨p, hp, y, hy, hpy⟩ := hzI
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    refine Filter.Germ.inductionOn₃ p c u (fun fp fc fu hp' hu1' hpy' => ?_) hp hu1 hpy
    have hfp : ∀ᶠ i in (F : Filter X), fp i ∈ P₀ := (mem_germPrime_coe F P₀ fp).mp hp'
    have hfu_not : {i : X | fu i ∉ P₁} ∈ (F : Filter X) := by
      have hnot : {i : X | fu i ∈ P₁} ∉ F := fun hm => hu1' ((mem_germPrime_coe F P₁ fu).mpr hm)
      exact Ultrafilter.compl_mem_iff_notMem.mpr hnot
    have hpy'' : ((fp + (fun i => a ^ n i) * fc : X → R) : Filter.Germ (F : Filter X) R) =
        ((fu * (fun _ : X => a) ^ k : X → R) : Filter.Germ (F : Filter X) R) := by
      simpa only [aG, x₀, ← Filter.Germ.coe_pow, ← Filter.Germ.coe_mul,
        ← Filter.Germ.coe_add] using hpy'
    have heq_f : (fun i : X => fp i + fc i * a ^ n i) =ᶠ[(F : Filter X)]
        (fun i : X => fu i * a ^ k) :=
      (Filter.Germ.coe_eq.mp hpy'').mono fun i hi => by
        simpa [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, mul_comm] using hi
    have hBk : B (k + 1) ∈ (F : Filter X) := hBF (k + 1)
    have hinter : ({i : X | fp i ∈ P₀} ∩ {i : X | fu i ∉ P₁} ∩
        {i : X | fp i + fc i * a ^ n i = fu i * a ^ k} ∩ B (k + 1)) ∈ (F : Filter X) :=
      Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hfp hfu_not) heq_f) hBk
    obtain ⟨i, ⟨⟨⟨hpi, hfui⟩, heqi⟩, hBi⟩⟩ := F.nonempty_of_mem hinter
    have hni : k + 1 ≤ n i := hn_le hBi
    have hsplit : n i = k + (n i - k) := by omega
    have hpow_split : a ^ n i = a ^ k * a ^ (n i - k) := by
      conv_lhs => rw [hsplit, pow_add]
    have hmul_P0 : (fu i - fc i * a ^ (n i - k)) * a ^ k ∈ P₀ := by
      have heq' : (fu i - fc i * a ^ (n i - k)) * a ^ k = fp i := by
        rw [sub_mul, mul_assoc, mul_comm (a ^ (n i - k)), ← hpow_split, ← heqi]
        ring
      rw [heq']
      exact hpi
    have hak_not : a ^ k ∉ P₀ := fun hmem => ha0 (hP₀.mem_of_pow_mem k hmem)
    have hdiff_P0 : fu i - fc i * a ^ (n i - k) ∈ P₀ :=
      (hP₀.mem_or_mem hmul_P0).resolve_right hak_not
    have hdiff_P1 : fu i - fc i * a ^ (n i - k) ∈ P₁ := hlt.le hdiff_P0
    have hterm_P1 : fc i * a ^ (n i - k) ∈ P₁ := by
      refine P₁.mul_mem_left (fc i) ?_
      exact P₁.pow_mem_of_mem ha1 (n i - k) (by omega)
    have hfui_mem : fu i ∈ P₁ := by
      have : fu i = (fu i - fc i * a ^ (n i - k)) + fc i * a ^ (n i - k) := by ring
      rw [this]
      exact P₁.add_mem hdiff_P1 hterm_P1
    exact hfui hfui_mem
  let S := Localization M
  let φ := algebraMap (Filter.Germ (F : Filter X) R) S
  have hmap_ne_top : Ideal.map φ I ≠ ⊤ := by
    intro htop
    have h1 : (1 : S) ∈ Ideal.map φ I := htop ▸ Submodule.mem_top
    rw [IsLocalization.mem_map_algebraMap_iff M S] at h1
    obtain ⟨⟨b, m⟩, hbm⟩ := h1
    have hbm' : φ (m * 1) = φ b := by
      rw [mul_one]
      simpa only [one_mul] using hbm
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M S).mp hbm'
    have hc_eq : (c : Filter.Germ (F : Filter X) R) * m = c * b := by
      simpa only [mul_one] using hc
    have hcm_M : (c : Filter.Germ (F : Filter X) R) * m ∈ (M : Set _) :=
      M.mul_mem c.2 m.2
    have hcb_I : (c : Filter.Germ (F : Filter X) R) * b ∈ (I : Set _) :=
      I.mul_mem_left c b.2
    rw [← hc_eq] at hcb_I
    exact (Set.disjoint_left.mp hdisj) hcb_I hcm_M
  obtain ⟨J, hJ_max, hIJ⟩ := Ideal.exists_le_maximal (Ideal.map φ I) hmap_ne_top
  have hJ_prime : J.IsPrime := hJ_max.isPrime
  let Q : Ideal (Filter.Germ (F : Filter X) R) := J.under (Filter.Germ (F : Filter X) R)
  have hQ_prime_disj := (IsLocalization.isPrime_iff_isPrime_disjoint M S J).mp hJ_prime
  have hIQ : I ≤ Q := Ideal.map_le_iff_le_comap.mp hIJ
  refine ⟨Q, hQ_prime_disj.1, ?_, ?_⟩
  · refine lt_of_le_of_ne (le_trans le_sup_left hIQ) ?_
    intro heq
    have hx₀_I : x₀ ∈ I := Submodule.mem_sup_right (Ideal.mem_span_singleton_self x₀)
    have hx₀_P0 : x₀ ∈ germPrime F P₀ := by rw [heq]; exact hIQ hx₀_I
    have hx₀_ev : ∀ᶠ i in (F : Filter X), a ^ n i ∈ P₀ :=
      (mem_germPrime_coe F P₀ (fun i => a ^ n i)).mp hx₀_P0
    obtain ⟨i, hi⟩ := F.nonempty_of_mem hx₀_ev
    exact ha0 (hP₀.mem_of_pow_mem (n i) hi)
  · refine lt_of_le_of_ne ?_ ?_
    · intro z hzQ
      by_contra hz1
      have hzM : z ∈ (M : Set _) := ⟨z, 0, hz1, by simp⟩
      exact (Set.disjoint_left.mp hQ_prime_disj.2) hzM hzQ
    · intro heq
      have haG_P1 : aG ∈ germPrime F P₁ :=
        (mem_germPrime_coe F P₁ _).mpr (Filter.Eventually.of_forall fun _ => ha1)
      have haG_Q : aG ∈ Q := by rw [heq]; exact haG_P1
      have haG_M : aG ∈ (M : Set _) := ⟨1, 1, (germPrime_isPrime F P₁).one_notMem, by simp⟩
      exact (Set.disjoint_left.mp hQ_prime_disj.2) haG_M haG_Q

lemma krullDim_germ_gt
    (hF : ∃ A : ℕ → Set X, (∀ k : ℕ, A k ∈ F) ∧ (⋂ k : ℕ, A k) = ∅)
    {R : Type*} [CommRing R] (h1 : 1 ≤ ringKrullDim R) (htop : ringKrullDim R < ⊤) :
    ringKrullDim R < ringKrullDim (Filter.Germ (F : Filter X) R) := by
  have hne_bot : ringKrullDim R ≠ ⊥ := by
    intro hbot
    rw [hbot] at h1
    exact not_le_of_gt (WithBot.bot_lt_coe 1) h1
  have hfin : FiniteRingKrullDim R :=
    finiteRingKrullDim_iff_ne_bot_and_top.mpr ⟨hne_bot, htop.ne⟩
  let p := LTSeries.longestOf (PrimeSpectrum R)
  have hdim_eq : ringKrullDim R = (p.length : WithBot ℕ∞) :=
    krullDim_eq_length_of_finiteDimensionalOrder
  have hp_pos : 1 ≤ p.length := by
    rw [hdim_eq] at h1
    exact_mod_cast h1
  let P₀ : Ideal R := (p ⟨0, Nat.zero_lt_succ _⟩).asIdeal
  let P₁ : Ideal R := (p ⟨1, Nat.succ_lt_succ hp_pos⟩).asIdeal
  have hP0_prime : P₀.IsPrime := (p ⟨0, Nat.zero_lt_succ _⟩).isPrime
  have hP1_prime : P₁.IsPrime := (p ⟨1, Nat.succ_lt_succ hp_pos⟩).isPrime
  have hP_lt : P₀ < P₁ := p.step ⟨0, hp_pos⟩
  obtain ⟨Q, hQ_prime, hQ0, hQ1⟩ := exists_prime_between_of_incomplete F hF hP_lt
  let qFun : Fin (p.length + 2) → PrimeSpectrum (Filter.Germ (F : Filter X) R) := fun i =>
    if h0 : (i : ℕ) = 0 then ⟨germPrime F P₀, germPrime_isPrime F P₀⟩
    else if h1i : (i : ℕ) = 1 then ⟨Q, hQ_prime⟩
    else
      let j : Fin (p.length + 1) := ⟨(i : ℕ) - 1, by omega⟩
      ⟨germPrime F (p j).asIdeal, @germPrime_isPrime X F R _ (p j).asIdeal (p j).isPrime⟩
  have hq_strict : ∀ i : Fin (p.length + 1), qFun i.castSucc < qFun i.succ := by
    intro i
    rcases Nat.eq_zero_or_pos (i : ℕ) with hi0 | hi_pos
    · have hi0' : (i.castSucc : ℕ) = 0 := hi0
      have hi1' : (i.succ : ℕ) = 1 := by simp [hi0]
      simp only [qFun, hi0', ↓reduceDIte, hi1', Nat.succ_ne_zero]
      exact hQ0
    · rcases eq_or_ne (i : ℕ) 1 with hi1 | hi_ge2
      · have hcast1 : (i.castSucc : ℕ) = 1 := hi1
        have hsucc2 : (i.succ : ℕ) = 2 := by simp [hi1]
        simp only [qFun, hcast1, Nat.one_ne_zero, ↓reduceDIte, hsucc2, OfNat.ofNat_ne_zero,
          OfNat.ofNat_ne_one]
        exact hQ1
      · have hi2 : 2 ≤ (i : ℕ) := by omega
        have hcast_ne0 : (i.castSucc : ℕ) ≠ 0 := by rw [Fin.val_castSucc]; omega
        have hcast_ne1 : (i.castSucc : ℕ) ≠ 1 := by rw [Fin.val_castSucc]; omega
        have hsucc_ne0 : (i.succ : ℕ) ≠ 0 := by rw [Fin.val_succ]; omega
        have hsucc_ne1 : (i.succ : ℕ) ≠ 1 := by rw [Fin.val_succ]; omega
        simp only [qFun, hcast_ne0, ↓reduceDIte, hcast_ne1, hsucc_ne0, hsucc_ne1]
        have := (p ⟨(i : ℕ) - 1, by omega⟩).isPrime
        have := (p ⟨(i : ℕ), by omega⟩).isPrime
        have hstep : p ⟨(i : ℕ) - 1, by omega⟩ < p ⟨(i : ℕ), by omega⟩ := by
          have hj : (⟨(i : ℕ) - 1, by omega⟩ : Fin p.length).castSucc =
              ⟨(i : ℕ) - 1, by omega⟩ := rfl
          have hj' : (⟨(i : ℕ) - 1, by omega⟩ : Fin p.length).succ =
              ⟨(i : ℕ), by omega⟩ := by ext; simp; omega
          simpa [hj, hj'] using p.step ⟨(i : ℕ) - 1, by omega⟩
        exact germPrime_strictMono F hstep
  let q : LTSeries (PrimeSpectrum (Filter.Germ (F : Filter X) R)) := ⟨p.length + 1, qFun, hq_strict⟩
  have hle_germ : ((p.length + 1 : ℕ) : WithBot ℕ∞) ≤
      ringKrullDim (Filter.Germ (F : Filter X) R) := by
    refine le_iSup (fun s : LTSeries (PrimeSpectrum (Filter.Germ (F : Filter X) R)) =>
      (s.length : WithBot ℕ∞)) q
  rw [hdim_eq]
  refine lt_of_lt_of_le ?_ hle_germ
  exact_mod_cast Nat.lt_succ_self p.length

end Ultrapower

end OMA.P_mo_140854

open OMA.P_mo_140854

theorem OMA.solution : type_of% @OMA.S_mo_140854.main := by
  refine ⟨?_, ?_⟩
  · intro X F hF R _ _ _ hdim
    refine ⟨isDomain_germ F, isLocalRing_germ F, ?_⟩
    have h1 : 1 ≤ ringKrullDim R := by rw [hdim]
    have htop : ringKrullDim R < ⊤ := by
      rw [hdim]
      refine lt_of_le_of_ne le_top fun h => ?_
      exact ENat.natCast_ne_top 1 (WithBot.coe_injective (by simpa using h))
    have hgt := krullDim_germ_gt F hF h1 htop
    rw [hdim] at hgt
    have h1_lt : (1 : WithBot ℕ∞) < ringKrullDim (Filter.Germ (F : Filter X) R) := hgt
    have hle := (ENat.WithBot.add_one_le_iff (n := (1 : ℕ))).mpr h1_lt
    simpa [one_add_one_eq_two] using hle
  · intro X F hF R _ h1 htop
    exact krullDim_germ_gt F hF h1 htop
