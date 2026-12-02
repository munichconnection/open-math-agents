import OMAStatements.S_mo_279793

namespace OMA
open S_mo_279793
open scoped commutatorElement

private abbrev K (n : ℕ) : Subgroup (FreeGroup (Fin 2)) :=
  derivedSeries (FreeGroup (Fin 2)) 2 ⊔
    Subgroup.normalClosure {w ^ n | w : FreeGroup (Fin 2)}

private noncomputable def q (n : ℕ) : FreeGroup (Fin 2) →* M n :=
  QuotientGroup.mk' (K n)

private lemma q_surjective (n : ℕ) : Function.Surjective (q n) :=
  QuotientGroup.mk'_surjective (K n)

private noncomputable def x (n : ℕ) : M n := q n (FreeGroup.of 0)
private noncomputable def y (n : ℕ) : M n := q n (FreeGroup.of 1)

private lemma pow_n_eq_one (n : ℕ) (g : M n) : g ^ n = 1 := by
  obtain ⟨w, rfl⟩ := q_surjective n g
  rw [← map_pow]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_right (Subgroup.subset_normalClosure ⟨w, rfl⟩))

private lemma derivedSeries_two_eq_bot (n : ℕ) : derivedSeries (M n) 2 = ⊥ := by
  rw [← map_derivedSeries_eq (q_surjective n) 2, eq_bot_iff]
  rintro _ ⟨w, hw, rfl⟩
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.mem_sup_left hw)

private lemma commutator_comm (n : ℕ) {a b : M n}
    (ha : a ∈ commutator (M n)) (hb : b ∈ commutator (M n)) : a * b = b * a := by
  have hmem : ⁅a, b⁆ ∈ derivedSeries (M n) 2 := by
    change ⁅a, b⁆ ∈ ⁅commutator (M n), commutator (M n)⁆
    exact Subgroup.commutator_mem_commutator ha hb
  rw [derivedSeries_two_eq_bot, Subgroup.mem_bot, commutatorElement_def] at hmem
  calc
    a * b = (a * b * a⁻¹ * b⁻¹) * (b * a) := by group
    _ = b * a := by rw [hmem, one_mul]

private lemma mem_closure_x_y (n : ℕ) (g : M n) : g ∈ Subgroup.closure {x n, y n} := by
  obtain ⟨w, rfl⟩ := q_surjective n g
  induction w using FreeGroup.induction_on with
  | C1 => simp only [map_one, one_mem]
  | of i =>
    fin_cases i
    · exact Subgroup.subset_closure (by simp [x])
    · exact Subgroup.subset_closure (by simp [y])
  | inv_of i =>
    rw [map_inv]
    refine (Subgroup.closure {x n, y n}).inv_mem ?_
    fin_cases i
    · exact Subgroup.subset_closure (by simp [x])
    · exact Subgroup.subset_closure (by simp [y])
  | mul a b ha hb =>
    rw [map_mul]
    exact (Subgroup.closure {x n, y n}).mul_mem ha hb

private lemma mem_center_of_comm_x_y (n : ℕ) {z : M n}
    (hx : z * x n = x n * z) (hy : z * y n = y n * z) : z ∈ Subgroup.center (M n) := by
  rw [Subgroup.mem_center_iff]
  intro g
  have hg := mem_closure_x_y n g
  induction hg using Subgroup.closure_induction with
  | mem u hu =>
    rcases hu with rfl | rfl
    · exact hx.symm
    · exact hy.symm
  | one => simp
  | mul a b _ _ ha hb => rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  | inv a _ ha =>
    calc
      a⁻¹ * z = a⁻¹ * (z * a) * a⁻¹ := by group
      _ = a⁻¹ * (a * z) * a⁻¹ := by rw [← ha]
      _ = z * a⁻¹ := by group

private noncomputable def liftM (n : ℕ) {H : Type*} [Group H] (f : Fin 2 → H)
    (hder : derivedSeries H 2 = ⊥) (hpow : ∀ h : H, h ^ n = 1) : M n →* H :=
  QuotientGroup.lift (K n) (FreeGroup.lift f) (by
    rw [sup_le_iff]
    constructor
    · intro w hw
      have h1 : FreeGroup.lift f w ∈ derivedSeries H 2 :=
        map_derivedSeries_le_derivedSeries (FreeGroup.lift f) 2 ⟨w, hw, rfl⟩
      rw [hder, Subgroup.mem_bot] at h1
      exact h1
    · exact Subgroup.normalClosure_le_normal fun _ hg => by
        rcases hg with ⟨w, rfl⟩
        simp [hpow])

private lemma liftM_x (n : ℕ) {H : Type*} [Group H] (f : Fin 2 → H)
    (hder : derivedSeries H 2 = ⊥) (hpow : ∀ h : H, h ^ n = 1) :
    liftM n f hder hpow (x n) = f 0 := by
  change QuotientGroup.lift (K n) (FreeGroup.lift f) _ (QuotientGroup.mk' (K n) (FreeGroup.of 0)) = _
  rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

private lemma liftM_y (n : ℕ) {H : Type*} [Group H] (f : Fin 2 → H)
    (hder : derivedSeries H 2 = ⊥) (hpow : ∀ h : H, h ^ n = 1) :
    liftM n f hder hpow (y n) = f 1 := by
  change QuotientGroup.lift (K n) (FreeGroup.lift f) _ (QuotientGroup.mk' (K n) (FreeGroup.of 1)) = _
  rw [QuotientGroup.mk'_apply, QuotientGroup.lift_mk, FreeGroup.lift_apply_of]

private lemma finite_M (n : ℕ) (hn : 1 ≤ n) : Finite (M n) := by
  let Q := M n ⧸ commutator (M n)
  let pi : M n →* Q := QuotientGroup.mk' (commutator (M n))
  have hpi_comm : ∀ a b : Q, a * b = b * a := by
    intro a b
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    obtain ⟨h, rfl⟩ := QuotientGroup.mk'_surjective _ b
    have hcomm : g * h * g⁻¹ * h⁻¹ ∈ commutator (M n) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have h1 : pi (g * h * g⁻¹ * h⁻¹) = 1 := (QuotientGroup.eq_one_iff _).mpr hcomm
    calc
      pi g * pi h = pi (g * h * g⁻¹ * h⁻¹) * (pi h * pi g) := by
        simp only [map_mul, map_inv]; group
      _ = pi h * pi g := by rw [h1, one_mul]
  have hpi_pow : ∀ a : Q, a ^ n = 1 := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    rw [← map_pow, pow_n_eq_one, map_one]
  let phi1 : Fin n × Fin n → Q := fun p => pi (x n) ^ (p.1 : ℕ) * pi (y n) ^ (p.2 : ℕ)
  have hphi1 : Function.Surjective phi1 := by
    intro a
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective _ a
    have hg := mem_closure_x_y n g
    have hnat : ∃ i j : ℕ, pi g = pi (x n) ^ i * pi (y n) ^ j := by
      induction hg using Subgroup.closure_induction with
      | mem u hu =>
        rcases hu with rfl | rfl
        · exact ⟨1, 0, by simp⟩
        · exact ⟨0, 1, by simp⟩
      | one => exact ⟨0, 0, by simp⟩
      | mul u v _ _ hu hv =>
        obtain ⟨i1, j1, h1⟩ := hu
        obtain ⟨i2, j2, h2⟩ := hv
        refine ⟨i1 + i2, j1 + j2, ?_⟩
        rw [map_mul, h1, h2, pow_add, pow_add]
        calc
          (pi (x n) ^ i1 * pi (y n) ^ j1) * (pi (x n) ^ i2 * pi (y n) ^ j2)
              = pi (x n) ^ i1 * (pi (y n) ^ j1 * pi (x n) ^ i2) * pi (y n) ^ j2 := by
                simp only [mul_assoc]
          _ = pi (x n) ^ i1 * (pi (x n) ^ i2 * pi (y n) ^ j1) * pi (y n) ^ j2 := by
            rw [hpi_comm (pi (y n) ^ j1) (pi (x n) ^ i2)]
          _ = (pi (x n) ^ i1 * pi (x n) ^ i2) * (pi (y n) ^ j1 * pi (y n) ^ j2) := by
            simp only [mul_assoc]
      | inv u _ hu =>
        obtain ⟨i1, j1, h1⟩ := hu
        refine ⟨i1 * (n - 1), j1 * (n - 1), ?_⟩
        rw [map_inv, h1]
        symm
        apply eq_inv_of_mul_eq_one_left
        have hn1 : n - 1 + 1 = n := by omega
        have hx1 : pi (x n) ^ (i1 * (n - 1)) * pi (x n) ^ i1 = 1 := by
          rw [← pow_add, show i1 * (n - 1) + i1 = i1 * n by
            calc i1 * (n - 1) + i1 = i1 * (n - 1 + 1) := by ring
            _ = i1 * n := by rw [hn1], mul_comm, pow_mul, hpi_pow, one_pow]
        have hy1 : pi (y n) ^ (j1 * (n - 1)) * pi (y n) ^ j1 = 1 := by
          rw [← pow_add, show j1 * (n - 1) + j1 = j1 * n by
            calc j1 * (n - 1) + j1 = j1 * (n - 1 + 1) := by ring
            _ = j1 * n := by rw [hn1], mul_comm, pow_mul, hpi_pow, one_pow]
        calc
          (pi (x n) ^ (i1 * (n - 1)) * pi (y n) ^ (j1 * (n - 1))) *
              (pi (x n) ^ i1 * pi (y n) ^ j1)
              = (pi (x n) ^ (i1 * (n - 1)) * pi (x n) ^ i1) *
                  (pi (y n) ^ (j1 * (n - 1)) * pi (y n) ^ j1) := by
                have hc := hpi_comm (pi (y n) ^ (j1 * (n - 1))) (pi (x n) ^ i1)
                calc
                  _ = pi (x n) ^ (i1 * (n - 1)) *
                        (pi (y n) ^ (j1 * (n - 1)) * pi (x n) ^ i1) * pi (y n) ^ j1 := by
                        simp only [mul_assoc]
                  _ = pi (x n) ^ (i1 * (n - 1)) *
                        (pi (x n) ^ i1 * pi (y n) ^ (j1 * (n - 1))) * pi (y n) ^ j1 := by rw [hc]
                  _ = _ := by simp only [mul_assoc]
          _ = 1 := by rw [hx1, hy1, one_mul]
    obtain ⟨i, j, hij⟩ := hnat
    refine ⟨(⟨i % n, Nat.mod_lt i hn⟩, ⟨j % n, Nat.mod_lt j hn⟩), ?_⟩
    dsimp only [phi1]
    have red : ∀ (z : Q) (k : ℕ), z ^ (k % n) = z ^ k := fun z k => by
      conv_rhs => rw [← Nat.div_add_mod k n, pow_add, pow_mul, hpi_pow, one_pow, one_mul]
    rw [red, red, hij]
  have : Finite Q := Finite.of_surjective phi1 hphi1
  let c0 : M n := x n * y n * (x n)⁻¹ * (y n)⁻¹
  have hc0 : c0 ∈ commutator (M n) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  let sec : Q → M n := Quotient.out
  have hconj_eq : ∀ g : M n, g * c0 * g⁻¹ = sec (pi g) * c0 * (sec (pi g))⁻¹ := by
    intro g
    have hq : pi (sec (pi g)) = pi g := Quotient.out_eq (pi g)
    have hd : (sec (pi g))⁻¹ * g ∈ commutator (M n) := by
      rw [← QuotientGroup.eq_one_iff]
      change pi ((sec (pi g))⁻¹ * g) = 1
      rw [map_mul, map_inv, hq, inv_mul_cancel]
    set d := (sec (pi g))⁻¹ * g
    have hg : g = sec (pi g) * d := by simp [d]
    have hdc : d * c0 * d⁻¹ = c0 := by
      rw [commutator_comm n hd hc0]
      group
    conv_lhs => rw [hg]
    calc
      sec (pi g) * d * c0 * (sec (pi g) * d)⁻¹
          = sec (pi g) * (d * c0 * d⁻¹) * (sec (pi g))⁻¹ := by group
      _ = sec (pi g) * c0 * (sec (pi g))⁻¹ := by rw [hdc]
  let S : Set (M n) := Set.range fun r : Q => sec r * c0 * (sec r)⁻¹
  have hcomm_eq : commutator (M n) = Subgroup.closure S := by
    apply le_antisymm
    · let N : Subgroup (M n) := Subgroup.closure S
      have hN_normal : N.Normal := by
        constructor
        intro z hz g
        induction hz using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with ⟨r, rfl⟩
          have h1 : g * (sec r * c0 * (sec r)⁻¹) * g⁻¹ = (g * sec r) * c0 * (g * sec r)⁻¹ := by
            group
          rw [h1, hconj_eq (g * sec r)]
          exact Subgroup.subset_closure ⟨pi (g * sec r), rfl⟩
        | one => simp
        | mul a b _ _ ha hb =>
          have h1 : g * (a * b) * g⁻¹ = (g * a * g⁻¹) * (g * b * g⁻¹) := by group
          rw [h1]
          exact N.mul_mem ha hb
        | inv a _ ha =>
          have h1 : g * a⁻¹ * g⁻¹ = (g * a * g⁻¹)⁻¹ := by group
          rw [h1]
          exact N.inv_mem ha
      have hcomm_quot : ∀ a b : M n ⧸ N, a * b = b * a := by
        let qN : M n →* M n ⧸ N := QuotientGroup.mk' N
        have hxy : qN (x n) * qN (y n) = qN (y n) * qN (x n) := by
          have hc0N : c0 ∈ N := by
            have hc0_eq : c0 = (1 : M n) * c0 * (1 : M n)⁻¹ := by group
            rw [hc0_eq, hconj_eq 1]
            exact Subgroup.subset_closure ⟨pi 1, rfl⟩
          have h1 : qN c0 = 1 := (QuotientGroup.eq_one_iff _).mpr hc0N
          calc
            qN (x n) * qN (y n) = qN c0 * (qN (y n) * qN (x n)) := by
              simp only [c0, map_mul, map_inv]; group
            _ = qN (y n) * qN (x n) := by rw [h1, one_mul]
        intro a b
        obtain ⟨ga, rfl⟩ := QuotientGroup.mk'_surjective _ a
        obtain ⟨gb, rfl⟩ := QuotientGroup.mk'_surjective _ b
        have hga := mem_closure_x_y n ga
        have hgb : ∀ w : M n, w ∈ Subgroup.closure {x n, y n} →
            qN (x n) * qN w = qN w * qN (x n) ∧ qN (y n) * qN w = qN w * qN (y n) := by
          intro w hw
          induction hw using Subgroup.closure_induction with
          | mem u hu =>
            rcases hu with rfl | rfl
            · exact ⟨rfl, hxy.symm⟩
            · exact ⟨hxy, rfl⟩
          | one => simp
          | mul u v _ _ hu hv =>
            constructor
            · calc
                qN (x n) * qN (u * v) = (qN (x n) * qN u) * qN v := by rw [map_mul, mul_assoc]
                _ = (qN u * qN (x n)) * qN v := by rw [hu.1]
                _ = qN u * (qN (x n) * qN v) := by rw [mul_assoc]
                _ = qN u * (qN v * qN (x n)) := by rw [hv.1]
                _ = qN (u * v) * qN (x n) := by rw [map_mul, mul_assoc]
            · calc
                qN (y n) * qN (u * v) = (qN (y n) * qN u) * qN v := by rw [map_mul, mul_assoc]
                _ = (qN u * qN (y n)) * qN v := by rw [hu.2]
                _ = qN u * (qN (y n) * qN v) := by rw [mul_assoc]
                _ = qN u * (qN v * qN (y n)) := by rw [hv.2]
                _ = qN (u * v) * qN (y n) := by rw [map_mul, mul_assoc]
          | inv u _ hu =>
            constructor
            · calc
                qN (x n) * qN u⁻¹ = (qN u)⁻¹ * (qN u * qN (x n)) * (qN u)⁻¹ := by
                  rw [map_inv]; group
                _ = (qN u)⁻¹ * (qN (x n) * qN u) * (qN u)⁻¹ := by rw [hu.1]
                _ = qN u⁻¹ * qN (x n) := by rw [map_inv]; group
            · calc
                qN (y n) * qN u⁻¹ = (qN u)⁻¹ * (qN u * qN (y n)) * (qN u)⁻¹ := by
                  rw [map_inv]; group
                _ = (qN u)⁻¹ * (qN (y n) * qN u) * (qN u)⁻¹ := by rw [hu.2]
                _ = qN u⁻¹ * qN (y n) := by rw [map_inv]; group
        induction hga using Subgroup.closure_induction with
        | mem u hu =>
          rcases hu with rfl | rfl
          · exact (hgb gb (mem_closure_x_y n gb)).1
          · exact (hgb gb (mem_closure_x_y n gb)).2
        | one => simp
        | mul u v _ _ hu hv =>
          calc
            qN (u * v) * qN gb = qN u * (qN v * qN gb) := by rw [map_mul, mul_assoc]
            _ = qN u * (qN gb * qN v) := by rw [hv]
            _ = (qN u * qN gb) * qN v := by rw [mul_assoc]
            _ = (qN gb * qN u) * qN v := by rw [hu]
            _ = qN gb * qN (u * v) := by rw [map_mul, mul_assoc]
        | inv u _ hu =>
          calc
            qN u⁻¹ * qN gb = (qN u)⁻¹ * (qN gb * qN u) * (qN u)⁻¹ := by rw [map_inv]; group
            _ = (qN u)⁻¹ * (qN u * qN gb) * (qN u)⁻¹ := by rw [hu]
            _ = qN gb * qN u⁻¹ := by rw [map_inv]; group
      rw [_root_.commutator_eq_closure, Subgroup.closure_le]
      rintro _ ⟨a, b, rfl⟩
      rw [commutatorElement_def]
      change a * b * a⁻¹ * b⁻¹ ∈ N
      rw [← QuotientGroup.eq_one_iff (N := N)]
      have hc := hcomm_quot (QuotientGroup.mk' N a) (QuotientGroup.mk' N b)
      calc
        QuotientGroup.mk' N (a * b * a⁻¹ * b⁻¹)
            = (QuotientGroup.mk' N a * QuotientGroup.mk' N b) *
                (QuotientGroup.mk' N a)⁻¹ * (QuotientGroup.mk' N b)⁻¹ := by
              simp [map_mul, map_inv]
        _ = (QuotientGroup.mk' N b * QuotientGroup.mk' N a) *
                (QuotientGroup.mk' N a)⁻¹ * (QuotientGroup.mk' N b)⁻¹ := by rw [hc]
        _ = 1 := by group
    · rw [Subgroup.closure_le]
      rintro _ ⟨r, rfl⟩
      exact (Subgroup.commutator_normal (⊤ : Subgroup (M n)) ⊤).conj_mem c0 hc0 (sec r)
  let : CommGroup (commutator (M n)) :=
    { (inferInstance : Group (commutator (M n))) with
      mul_comm := fun a b => Subtype.ext (commutator_comm n a.2 b.2) }
  let : Fintype Q := Fintype.ofFinite Q
  let gen : Q → commutator (M n) := fun r =>
    ⟨sec r * c0 * (sec r)⁻¹, (Subgroup.commutator_normal (⊤ : Subgroup (M n)) ⊤).conj_mem c0 hc0 (sec r)⟩
  let psi : (Q → Fin n) → commutator (M n) := fun f => ∏ r : Q, gen r ^ (f r : ℕ)
  have hgen_pow : ∀ r : Q, gen r ^ n = 1 := fun r => by
    ext; simp [gen, pow_n_eq_one]
  have hpsi : Function.Surjective psi := by
    intro ⟨c, hc⟩
    have hc' : c ∈ Subgroup.closure S := hcomm_eq ▸ hc
    have hmem : ∀ (u : M n) (hu : u ∈ Subgroup.closure S),
        ∃ f : Q → Fin n, psi f = ⟨u, hcomm_eq.symm ▸ hu⟩ := by
      intro u hu
      induction hu using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with ⟨r0, rfl⟩
        classical
        refine ⟨fun r => if r = r0 then ⟨1 % n, Nat.mod_lt 1 hn⟩ else ⟨0, hn⟩, ?_⟩
        dsimp only [psi]
        rw [Finset.prod_eq_single r0]
        · have h1 : (1 % n : ℕ) = 1 ∨ n = 1 := by
            by_cases hn1 : n = 1
            · exact Or.inr hn1
            · exact Or.inl (Nat.mod_eq_of_lt (by omega))
          rcases h1 with hmod | rfl
          · simp [hmod, gen]
          · ext
            have hz2 : sec r0 * c0 * (sec r0)⁻¹ = 1 := by
              simpa using pow_n_eq_one 1 (sec r0 * c0 * (sec r0)⁻¹)
            simp [hz2]
        · intro r _ hr
          simp [hr]
        · intro hr0
          exact False.elim (hr0 (Finset.mem_univ r0))
      | one =>
        exact ⟨fun _ => ⟨0, hn⟩, by ext; simp [psi]⟩
      | mul a b ha hb iha ihb =>
        obtain ⟨fa, hfa⟩ := iha
        obtain ⟨fb, hfb⟩ := ihb
        refine ⟨fun r => ⟨((fa r : ℕ) + (fb r : ℕ)) % n, Nat.mod_lt _ hn⟩, ?_⟩
        have hmul : (⟨a * b, hcomm_eq.symm ▸ (Subgroup.closure S).mul_mem ha hb⟩ : commutator (M n)) =
            ⟨a, hcomm_eq.symm ▸ ha⟩ * ⟨b, hcomm_eq.symm ▸ hb⟩ := rfl
        rw [hmul, ← hfa, ← hfb]
        dsimp only [psi]
        erw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun r _ => ?_
        rw [← pow_add]
        conv_rhs => rw [← Nat.div_add_mod ((fa r : ℕ) + (fb r : ℕ)) n, pow_add, pow_mul,
          hgen_pow, one_pow, one_mul]
      | inv a ha iha =>
        obtain ⟨fa, hfa⟩ := iha
        refine ⟨fun r => ⟨((fa r : ℕ) * (n - 1)) % n, Nat.mod_lt _ hn⟩, ?_⟩
        have hinv : (⟨a⁻¹, hcomm_eq.symm ▸ (Subgroup.closure S).inv_mem ha⟩ : commutator (M n)) =
            (⟨a, hcomm_eq.symm ▸ ha⟩ : commutator (M n))⁻¹ := rfl
        rw [hinv, ← hfa]
        have hmul1 : psi (fun r => ⟨((fa r : ℕ) * (n - 1)) % n, Nat.mod_lt _ hn⟩) * psi fa = 1 := by
          dsimp only [psi]
          erw [← Finset.prod_mul_distrib]
          refine Finset.prod_eq_one fun r _ => ?_
          have hmod : gen r ^ (((fa r : ℕ) * (n - 1)) % n) = gen r ^ ((fa r : ℕ) * (n - 1)) := by
            conv_rhs => rw [← Nat.div_add_mod ((fa r : ℕ) * (n - 1)) n, pow_add, pow_mul,
              hgen_pow, one_pow, one_mul]
          have hn1 : n - 1 + 1 = n := by omega
          rw [hmod, ← pow_add, show (fa r : ℕ) * (n - 1) + (fa r : ℕ) = (fa r : ℕ) * n by
            calc (fa r : ℕ) * (n - 1) + (fa r : ℕ) = (fa r : ℕ) * (n - 1 + 1) := by ring
            _ = (fa r : ℕ) * n := by rw [hn1],
            mul_comm, pow_mul, hgen_pow, one_pow]
        exact Subtype.ext (eq_inv_of_mul_eq_one_left (congrArg Subtype.val hmul1))
    exact hmem c hc'
  have : Finite (commutator (M n)) := Finite.of_surjective psi hpsi
  exact Finite.of_subgroup_quotient (commutator (M n))

private lemma nontrivial_M (n : ℕ) (hn : 2 ≤ n) : Nontrivial (M n) := by
  have : NeZero n := ⟨by omega⟩
  have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr (by omega)
  let phi : M n →* Multiplicative (ZMod n) :=
    liftM n (fun i => if i = 0 then Multiplicative.ofAdd 1 else Multiplicative.ofAdd 0)
      (by
        rw [derivedSeries_succ, derivedSeries_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
        intro a _ b _
        exact mul_comm b a)
      (fun h => by
        obtain ⟨a, rfl⟩ := Multiplicative.ofAdd.surjective h
        change Multiplicative.ofAdd (n • a) = 1
        rw [nsmul_eq_mul, (ZMod.natCast_eq_zero_iff n n).mpr dvd_rfl, zero_mul]
        rfl)
  refine ⟨⟨x n, 1, fun h => ?_⟩⟩
  have h1 : phi (x n) = phi 1 := congrArg phi h
  have h2 : phi (x n) = Multiplicative.ofAdd (1 : ZMod n) := by
    dsimp [phi]
    rw [liftM_x]
    rfl
  rw [map_one] at h1
  rw [h2] at h1
  exact one_ne_zero (Multiplicative.ofAdd.injective (h1.trans rfl))

private lemma center_ne_bot_of_prime_pow (n : ℕ) (hn : 2 ≤ n) (hpp : IsPrimePow n) :
    Subgroup.center (M n) ≠ ⊥ := by
  rw [isPrimePow_nat_iff] at hpp
  obtain ⟨p, k, hp, _, hpk⟩ := hpp
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (M n) := finite_M n (by omega)
  have : Nontrivial (M n) := nontrivial_M n hn
  have hpG : IsPGroup p (M n) :=
    IsPGroup.of_pow (n := k) (fun g => ⟨1, by simpa [hpk] using pow_n_eq_one n g⟩)
  have hnt := hpG.center_nontrivial
  exact (Subgroup.nontrivial_iff_ne_bot _).mp hnt

private structure Heis (p : ℕ) where
  a : ZMod p
  b : ZMod p
  c : ZMod p
  deriving DecidableEq

private lemma heis_ext {p : ℕ} {u v : Heis p}
    (ha : u.a = v.a) (hb : u.b = v.b) (hc : u.c = v.c) : u = v := by
  cases u; cases v; simp only at ha hb hc; subst ha hb hc; rfl

private instance (p : ℕ) : Group (Heis p) where
  one := ⟨0, 0, 0⟩
  mul u v := ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩
  inv u := ⟨-u.a, -u.b, u.a * u.b - u.c⟩
  mul_assoc u v w := heis_ext
    (by change u.a + v.a + w.a = u.a + (v.a + w.a); ring)
    (by change u.b + v.b + w.b = u.b + (v.b + w.b); ring)
    (by change u.c + v.c + u.a * v.b + w.c + (u.a + v.a) * w.b =
      u.c + (v.c + w.c + v.a * w.b) + u.a * (v.b + w.b); ring)
  one_mul u := heis_ext
    (by change 0 + u.a = u.a; ring)
    (by change 0 + u.b = u.b; ring)
    (by change 0 + u.c + 0 * u.b = u.c; ring)
  mul_one u := heis_ext
    (by change u.a + 0 = u.a; ring)
    (by change u.b + 0 = u.b; ring)
    (by change u.c + 0 + u.a * 0 = u.c; ring)
  inv_mul_cancel u := heis_ext
    (by change -u.a + u.a = 0; ring)
    (by change -u.b + u.b = 0; ring)
    (by change u.a * u.b - u.c + u.c + -u.a * u.b = 0; ring)

private lemma heis_one (p : ℕ) : (1 : Heis p) = ⟨0, 0, 0⟩ := rfl
private lemma heis_mul {p : ℕ} (u v : Heis p) :
    u * v = ⟨u.a + v.a, u.b + v.b, u.c + v.c + u.a * v.b⟩ := rfl
private lemma heis_inv {p : ℕ} (u : Heis p) : u⁻¹ = ⟨-u.a, -u.b, u.a * u.b - u.c⟩ := rfl

private lemma heis_pow (p : ℕ) (u : Heis p) (k : ℕ) :
    u ^ k = ⟨(k : ZMod p) * u.a, (k : ZMod p) * u.b,
      (k : ZMod p) * u.c + (Nat.choose k 2 : ZMod p) * u.a * u.b⟩ := by
  induction k with
  | zero => apply heis_ext <;> simp [heis_one]
  | succ k ih =>
    rw [pow_succ, ih, heis_mul]
    apply heis_ext
    · change (k : ZMod p) * u.a + u.a = ((k + 1 : ℕ) : ZMod p) * u.a
      push_cast; ring
    · change (k : ZMod p) * u.b + u.b = ((k + 1 : ℕ) : ZMod p) * u.b
      push_cast; ring
    · change ((k : ZMod p) * u.c + (Nat.choose k 2 : ZMod p) * u.a * u.b) + u.c +
          ((k : ZMod p) * u.a) * u.b =
          ((k + 1 : ℕ) : ZMod p) * u.c + (Nat.choose (k + 1) 2 : ZMod p) * u.a * u.b
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      push_cast; ring

private lemma heis_pow_p (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2) (u : Heis p) : u ^ p = 1 := by
  rw [heis_pow, heis_one]
  have hdvd : p ∣ Nat.choose p 2 := hp.dvd_choose_self (by omega) (by have := hp.two_le; omega)
  have hc : (Nat.choose p 2 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hdvd
  apply heis_ext <;> simp [hc]

private lemma heis_derived_two (p : ℕ) : derivedSeries (Heis p) 2 = ⊥ := by
  let proj : Heis p →* Multiplicative (ZMod p × ZMod p) :=
    { toFun := fun u => Multiplicative.ofAdd (u.a, u.b)
      map_one' := rfl
      map_mul' := fun u v => rfl }
  have hcomm_ker : commutator (Heis p) ≤ proj.ker := by
    rw [_root_.commutator_eq_closure, Subgroup.closure_le]
    rintro _ ⟨u, v, rfl⟩
    rw [commutatorElement_def]
    change proj (u * v * u⁻¹ * v⁻¹) = 1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (proj u) (proj v)]
    group
  rw [derivedSeries_succ, derivedSeries_one, Subgroup.commutator_eq_bot_iff_le_centralizer]
  intro u hu v hv
  have huv : u ∈ proj.ker := hcomm_ker hu
  have hua : u.a = 0 := congrArg Prod.fst (Multiplicative.ofAdd.injective huv)
  have hub : u.b = 0 := congrArg Prod.snd (Multiplicative.ofAdd.injective huv)
  rw [heis_mul, heis_mul]
  apply heis_ext
  · simp [hua]
  · simp [hub]
  · simp [hua, hub]; ring

private lemma odd_prime_factor_of_not_prime_pow (n : ℕ) (hn : 2 ≤ n) (hnpp : ¬IsPrimePow n) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ n := by
  by_contra h
  push Not at h
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  have hsub : ∀ p ∈ n.primeFactors, p = 2 := by
    intro p hp
    have hp' := Nat.mem_primeFactors.mp hp
    by_contra hp2
    exact h p hp'.1 hp2 hp'.2.1
  have h2mem : 2 ∈ n.primeFactors := by
    obtain ⟨p, hp⟩ := hne
    rwa [hsub p hp] at hp
  have hpf : n.primeFactors = {2} := by
    ext p
    exact ⟨fun hp => Finset.mem_singleton.mpr (hsub p hp), fun hp => by rw [Finset.mem_singleton.mp hp]; exact h2mem⟩
  have hprod : n = 2 ^ (n.factorization 2) := by
    have h1 := Nat.prod_factorization_pow_eq_self (by omega : n ≠ 0)
    rw [Finsupp.prod, Nat.support_factorization, hpf, Finset.prod_singleton] at h1
    exact h1.symm
  have he : 0 < n.factorization 2 := by
    by_contra he0
    have h0 : n.factorization 2 = 0 := by omega
    rw [h0, pow_zero] at hprod
    omega
  exact hnpp (hprod ▸ Nat.prime_two.isPrimePow.pow (by omega))

private noncomputable def sylowA (n p e : ℕ) : Subgroup (M n) where
  carrier := {a : M n | a ∈ commutator (M n) ∧ a ^ (p ^ e) = 1}
  one_mem' := ⟨one_mem _, one_pow _⟩
  mul_mem' {a b} ha hb := ⟨(commutator (M n)).mul_mem ha.1 hb.1, by
    rw [Commute.mul_pow (commutator_comm n ha.1 hb.1), ha.2, hb.2, one_mul]⟩
  inv_mem' {a} ha := ⟨(commutator (M n)).inv_mem ha.1, by
    rw [inv_pow, ha.2, inv_one]⟩

private lemma sylowA_normal (n p e : ℕ) : (sylowA n p e).Normal := by
  constructor
  intro a ha g
  refine ⟨(Subgroup.commutator_normal (⊤ : Subgroup (M n)) ⊤).conj_mem a ha.1 g, ?_⟩
  rw [conj_pow, ha.2, mul_one, mul_inv_cancel]

private noncomputable def conjA (n p e : ℕ) : M n →* MulAut (sylowA n p e) where
  toFun g :=
    { toFun := fun a => ⟨g * a.1 * g⁻¹, (sylowA_normal n p e).conj_mem a.1 a.2 g⟩
      invFun := fun a => ⟨g⁻¹ * a.1 * g, by simpa using (sylowA_normal n p e).conj_mem a.1 a.2 g⁻¹⟩
      left_inv := fun a => Subtype.ext (by simp [mul_assoc])
      right_inv := fun a => Subtype.ext (by simp [mul_assoc])
      map_mul' := fun a b => Subtype.ext (by simp [mul_assoc]) }
  map_one' := by ext a; simp
  map_mul' g h := by ext a; simp [mul_assoc]

private lemma center_ne_bot_of_not_prime_pow (n : ℕ) (hn : 2 ≤ n) (hnpp : ¬IsPrimePow n) :
    Subgroup.center (M n) ≠ ⊥ := by
  obtain ⟨p, hp, hp2, hpdvd⟩ := odd_prime_factor_of_not_prime_pow n hn hnpp
  have : Fact p.Prime := ⟨hp⟩
  have : Finite (M n) := finite_M n (by omega)
  let e : ℕ := n.factorization p
  let m : ℕ := n / p ^ e
  have he_pos : 0 < e := hp.factorization_pos_of_dvd (by omega) hpdvd
  have hnm : p ^ e * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have hm_pos : 0 < m := Nat.ordCompl_pos p (by omega)
  have : NeZero m := ⟨hm_pos.ne'⟩
  have hpm : ¬p ∣ m := Nat.not_dvd_ordCompl hp (by omega)
  let XH : Heis p := ⟨1, 0, 0⟩
  let YH : Heis p := ⟨0, 1, 0⟩
  let pi : M n →* Heis p :=
    liftM n (fun i => if i = 0 then XH else YH) (heis_derived_two p)
      (fun u => by
        obtain ⟨k, hk⟩ := hpdvd
        rw [hk, pow_mul, heis_pow_p p hp hp2, one_pow])
  have hpi_x : pi (x n) = XH := by
    dsimp [pi]; rw [liftM_x]; rfl
  have hpi_y : pi (y n) = YH := by
    dsimp [pi]; rw [liftM_y]; rfl
  let cxy : M n := x n * y n * (x n)⁻¹ * (y n)⁻¹
  have hcxy_comm : cxy ∈ commutator (M n) :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have hpi_cxy : pi cxy = ⟨0, 0, 1⟩ := by
    simp only [cxy, map_mul, map_inv, hpi_x, hpi_y, heis_mul, heis_inv, XH, YH]
    apply heis_ext <;> ring
  let A := sylowA n p e
  let : CommGroup A :=
    { (inferInstance : Group A) with
      mul_comm := fun a b => Subtype.ext (commutator_comm n a.2.1 b.2.1) }
  have : Finite A := Subtype.finite
  let c0 : A := ⟨cxy ^ m, (commutator (M n)).pow_mem hcxy_comm m, by
    rw [← pow_mul, mul_comm, hnm, pow_n_eq_one]⟩
  let cA := conjA n p e
  have hconjA_comm : ∀ g h : M n, ∀ a : A, cA (g * h) a = cA (h * g) a := by
    intro g h a
    have hd : g * h * g⁻¹ * h⁻¹ ∈ commutator (M n) :=
      Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top h)
    have hha : h * g * a.1 * (h * g)⁻¹ ∈ commutator (M n) :=
      (Subgroup.commutator_normal (⊤ : Subgroup (M n)) ⊤).conj_mem a.1 a.2.1 (h * g)
    ext
    dsimp [cA, conjA]
    have hcomm := commutator_comm n hd hha
    calc
      g * h * a.1 * (g * h)⁻¹
          = (g * h * g⁻¹ * h⁻¹) * (h * g * a.1 * (h * g)⁻¹) * (g * h * g⁻¹ * h⁻¹)⁻¹ := by group
      _ = (h * g * a.1 * (h * g)⁻¹) * (g * h * g⁻¹ * h⁻¹) * (g * h * g⁻¹ * h⁻¹)⁻¹ := by
        rw [hcomm]
      _ = h * g * a.1 * (h * g)⁻¹ := by group
  let u : M n := x n ^ (p ^ e)
  let v : M n := y n ^ (p ^ e)
  have hu_pow : u ^ m = 1 := by rw [← pow_mul, hnm, pow_n_eq_one]
  have hv_pow : v ^ m = 1 := by rw [← pow_mul, hnm, pow_n_eq_one]
  let b0 : A := ∏ i : Fin m, ∏ j : Fin m, cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0
  have hub0 : cA u b0 = b0 := by
    dsimp only [b0]
    change (cA u).toMonoidHom (∏ i : Fin m, ∏ j : Fin m, cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) = _
    rw [map_prod]
    have h1 : ∀ i : Fin m,
        (cA u).toMonoidHom (∏ j : Fin m, cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) =
        ∏ j : Fin m, cA (u ^ (((i + 1 : Fin m) : ℕ)) * v ^ (j : ℕ)) c0 := by
      intro i
      rw [map_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      change (cA u) (cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) = _
      rw [← MulAut.mul_apply, ← map_mul]
      have hpow_i : u * u ^ (i : ℕ) = u ^ ((i + 1 : Fin m) : ℕ) := by
        rw [Fin.val_add, Fin.val_one', ← pow_succ']
        conv_lhs => rw [← Nat.div_add_mod ((i : ℕ) + 1) m, pow_add, pow_mul, hu_pow, one_pow,
          one_mul]
        congr 1
        rw [Nat.add_mod_mod]
      rw [← mul_assoc, hpow_i]
    simp_rw [h1]
    exact Finset.prod_equiv (Equiv.addRight (1 : Fin m)) (by simp) (fun i _ => rfl)
  have hvb0 : cA v b0 = b0 := by
    dsimp only [b0]
    change (cA v).toMonoidHom (∏ i : Fin m, ∏ j : Fin m, cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) = _
    rw [map_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_prod]
    have h1 : ∀ j : Fin m,
        (cA v).toMonoidHom (cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) =
        cA (u ^ (i : ℕ) * v ^ ((j + 1 : Fin m) : ℕ)) c0 := by
      intro j
      change (cA v) (cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0) = _
      rw [← MulAut.mul_apply, ← map_mul, ← mul_assoc]
      rw [map_mul, MulAut.mul_apply, hconjA_comm v (u ^ (i : ℕ)),
        ← MulAut.mul_apply, ← map_mul, mul_assoc]
      have hpow_j : v * v ^ (j : ℕ) = v ^ ((j + 1 : Fin m) : ℕ) := by
        rw [Fin.val_add, Fin.val_one', ← pow_succ']
        conv_lhs => rw [← Nat.div_add_mod ((j : ℕ) + 1) m, pow_add, pow_mul, hv_pow, one_pow,
          one_mul]
        congr 1
        rw [Nat.add_mod_mod]
      rw [hpow_j]
    simp_rw [h1]
    exact Finset.prod_equiv (Equiv.addRight (1 : Fin m)) (by simp) (fun j _ => rfl)
  have hb0_ne : b0 ≠ 1 := by
    intro hb1
    have hpi_b0 : pi b0.1 = 1 := by rw [hb1]; exact pi.map_one
    have hpi_c0 : pi c0.1 = ⟨0, 0, (m : ZMod p)⟩ := by
      dsimp only [c0]
      rw [map_pow, hpi_cxy, heis_pow]
      exact heis_ext (by simp) (by simp) (by simp)
    have hpi_conj : ∀ g : M n, pi (cA g c0).1 = ⟨0, 0, (m : ZMod p)⟩ := by
      intro g
      change pi (g * c0.1 * g⁻¹) = ⟨0, 0, (m : ZMod p)⟩
      rw [map_mul, map_mul, map_inv, hpi_c0, heis_mul, heis_mul, heis_inv]
      exact heis_ext (by ring) (by ring) (by ring)
    have hpi_prod : ∀ {ι : Type} (s : Finset ι) (f : ι → A) (z : Heis p),
        (∀ k ∈ s, pi (f k).1 = z) → pi (∏ k ∈ s, f k).1 = z ^ s.card := by
      intro ι s f z hf
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha, Subgroup.coe_mul, map_mul, hf a (Finset.mem_insert_self a s),
          ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)), Finset.card_insert_of_notMem ha,
          pow_succ']
    have hprod : pi b0.1 = (⟨0, 0, (m : ZMod p)⟩ : Heis p) ^ (m * m) := by
      dsimp only [b0]
      refine (hpi_prod (Finset.univ : Finset (Fin m))
        (fun i : Fin m => ∏ j : Fin m, cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0)
        ((⟨0, 0, (m : ZMod p)⟩ : Heis p) ^ m) fun i _ => ?_).trans ?_
      · refine (hpi_prod (Finset.univ : Finset (Fin m))
          (fun j : Fin m => cA (u ^ (i : ℕ) * v ^ (j : ℕ)) c0)
          ⟨0, 0, (m : ZMod p)⟩ fun j _ => hpi_conj _).trans ?_
        rw [Finset.card_univ, Fintype.card_fin]
      · rw [Finset.card_univ, Fintype.card_fin, ← pow_mul]
    rw [hpi_b0, heis_pow, heis_one] at hprod
    have hc_zero : ((m * m : ℕ) : ZMod p) * (m : ZMod p) = 0 := by
      have := congrArg Heis.c hprod
      simpa using this.symm
    have hm_ne : (m : ZMod p) ≠ 0 := by
      rw [ne_eq, ZMod.natCast_eq_zero_iff]
      exact hpm
    push_cast at hc_zero
    exact pow_ne_zero 3 hm_ne (by linear_combination hc_zero)
  let B : Subgroup A :=
    (cA u).toMonoidHom.eqLocus (MonoidHom.id A) ⊓
      (cA v).toMonoidHom.eqLocus (MonoidHom.id A)
  have hb0_mem : b0 ∈ B := ⟨hub0, hvb0⟩
  have : Nontrivial B := ⟨⟨⟨b0, hb0_mem⟩, 1, fun h => hb0_ne (congrArg Subtype.val h)⟩⟩
  have : Finite B := Subtype.finite
  have hpA : IsPGroup p A :=
    IsPGroup.of_pow (n := e) (fun a => ⟨1, by ext; simpa using a.2.2⟩)
  have hpB : IsPGroup p B := hpA.to_subgroup B
  have hB_stab : ∀ g ∈ ({x n, y n} : Set (M n)), ∀ b : B, cA g b.1 ∈ B := by
    intro g hg b
    have hgu : cA g (cA u b.1) = cA u (cA g b.1) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, hconjA_comm g u]
    have hgv : cA g (cA v b.1) = cA v (cA g b.1) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, hconjA_comm g v]
    have hbu : cA u b.1 = b.1 := b.2.1
    have hbv : cA v b.1 = b.1 := b.2.2
    refine ⟨?_, ?_⟩
    · change cA u (cA g b.1) = cA g b.1
      rw [← hgu, hbu]
    · change cA v (cA g b.1) = cA g b.1
      rw [← hgv, hbv]
  have hB_stab_inv : ∀ g ∈ ({x n, y n} : Set (M n)), ∀ b : B, cA g⁻¹ b.1 ∈ B := by
    intro g hg b
    have hgu : cA g⁻¹ (cA u b.1) = cA u (cA g⁻¹ b.1) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, hconjA_comm g⁻¹ u]
    have hgv : cA g⁻¹ (cA v b.1) = cA v (cA g⁻¹ b.1) := by
      rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul, hconjA_comm g⁻¹ v]
    have hbu : cA u b.1 = b.1 := b.2.1
    have hbv : cA v b.1 = b.1 := b.2.2
    refine ⟨?_, ?_⟩
    · change cA u (cA g⁻¹ b.1) = cA g⁻¹ b.1
      rw [← hgu, hbu]
    · change cA v (cA g⁻¹ b.1) = cA g⁻¹ b.1
      rw [← hgv, hbv]
  let restrictB : ∀ g ∈ ({x n, y n} : Set (M n)), MulAut B := fun g hg =>
    { toFun := fun b => ⟨cA g b.1, hB_stab g hg b⟩
      invFun := fun b => ⟨cA g⁻¹ b.1, hB_stab_inv g hg b⟩
      left_inv := fun b => Subtype.ext (by
        change (cA g⁻¹) ((cA g) b.1) = b.1
        rw [← MulAut.mul_apply, ← map_mul, inv_mul_cancel, map_one, MulAut.one_apply])
      right_inv := fun b => Subtype.ext (by
        change (cA g) ((cA g⁻¹) b.1) = b.1
        rw [← MulAut.mul_apply, ← map_mul, mul_inv_cancel, map_one, MulAut.one_apply])
      map_mul' := fun b1 b2 => Subtype.ext (map_mul (cA g) b1.1 b2.1) }
  let sx : MulAut B := restrictB (x n) (by simp)
  let sy : MulAut B := restrictB (y n) (by simp)
  have hsxy : sx * sy = sy * sx := by
    ext b
    dsimp [sx, sy, restrictB]
    rw [← MulAut.mul_apply, ← map_mul, ← MulAut.mul_apply, ← map_mul]
    exact congrArg Subtype.val (hconjA_comm (x n) (y n) b.1)
  have hsx_pow : sx ^ (p ^ e) = 1 := by
    ext b
    have hpow : ∀ k : ℕ, ((sx ^ k) b).1 = cA (x n ^ k) b.1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, pow_succ', map_mul, MulAut.mul_apply]
        change cA (x n) ((sx ^ k) b).1 = cA (x n) (cA (x n ^ k) b.1)
        rw [ih]
    rw [hpow, MulAut.one_apply]
    exact congrArg Subtype.val b.2.1
  have hsy_pow : sy ^ (p ^ e) = 1 := by
    ext b
    have hpow : ∀ k : ℕ, ((sy ^ k) b).1 = cA (y n ^ k) b.1 := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', MulAut.mul_apply, pow_succ', map_mul, MulAut.mul_apply]
        change cA (y n) ((sy ^ k) b).1 = cA (y n) (cA (y n ^ k) b.1)
        rw [ih]
    rw [hpow, MulAut.one_apply]
    exact congrArg Subtype.val b.2.2
  let P : Subgroup (MulAut B) := Subgroup.closure {sx, sy}
  have hP_comm : ∀ α ∈ P, ∀ β ∈ P, α * β = β * α := by
    have hgen_comm : ∀ α ∈ P, α * sx = sx * α ∧ α * sy = sy * α := by
      intro α hα
      induction hα using Subgroup.closure_induction with
      | mem z hz =>
        rcases hz with rfl | rfl
        · exact ⟨rfl, hsxy⟩
        · exact ⟨hsxy.symm, rfl⟩
      | one => simp
      | mul a b _ _ ha hb =>
        exact ⟨by rw [mul_assoc, hb.1, ← mul_assoc, ha.1, mul_assoc],
          by rw [mul_assoc, hb.2, ← mul_assoc, ha.2, mul_assoc]⟩
      | inv a _ ha =>
        exact ⟨by calc a⁻¹ * sx = a⁻¹ * (sx * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * sx) * a⁻¹ := by rw [← ha.1]
            _ = sx * a⁻¹ := by group,
          by calc a⁻¹ * sy = a⁻¹ * (sy * a) * a⁻¹ := by group
            _ = a⁻¹ * (a * sy) * a⁻¹ := by rw [← ha.2]
            _ = sy * a⁻¹ := by group⟩
    intro α hα β hβ
    induction hβ using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact (hgen_comm α hα).1
      · exact (hgen_comm α hα).2
    | one => simp
    | mul a b _ _ ha hb => rw [← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
    | inv a _ ha =>
      calc
        α * a⁻¹ = a⁻¹ * (a * α) * a⁻¹ := by group
        _ = a⁻¹ * (α * a) * a⁻¹ := by rw [← ha]
        _ = a⁻¹ * α := by group
  have hpP : IsPGroup p P := by
    refine IsPGroup.of_pow (n := e) (fun ⟨σ, hσ⟩ => ⟨1, Subtype.ext ?_⟩)
    simp only [pow_one, Subgroup.coe_pow, OneMemClass.coe_one]
    induction hσ using Subgroup.closure_induction with
    | mem z hz =>
      rcases hz with rfl | rfl
      · exact hsx_pow
      · exact hsy_pow
    | one => simp
    | mul a b ha hb iha ihb =>
      rw [Commute.mul_pow (hP_comm a ha b hb), iha, ihb, one_mul]
    | inv a _ iha => rw [inv_pow, iha, inv_one]
  let : MulAction P B := MulAction.compHom B P.subtype
  have hdvdB : p ∣ Nat.card B := by
    obtain ⟨k, hk0, hk⟩ := hpB.nontrivial_iff_card.mp inferInstance
    rw [hk]
    exact dvd_pow_self p (by omega)
  obtain ⟨z, hz_fix, hz_ne⟩ :=
    hpP.exists_fixed_point_of_prime_dvd_card_of_fixed_point B hdvdB
      (a := (1 : B)) (fun (σ : P) => σ.1.map_one)
  have hzx : x n * z.1.1 * (x n)⁻¹ = z.1.1 := by
    have hfix := hz_fix ⟨sx, Subgroup.subset_closure (by simp)⟩
    exact congrArg (fun t : B => t.1.1) hfix
  have hzy : y n * z.1.1 * (y n)⁻¹ = z.1.1 := by
    have hfix := hz_fix ⟨sy, Subgroup.subset_closure (by simp)⟩
    exact congrArg (fun t : B => t.1.1) hfix
  have hz_center : z.1.1 ∈ Subgroup.center (M n) :=
    mem_center_of_comm_x_y n
      (by calc z.1.1 * x n = (x n * z.1.1 * (x n)⁻¹) * x n := by rw [hzx]
        _ = x n * z.1.1 := by group)
      (by calc z.1.1 * y n = (y n * z.1.1 * (y n)⁻¹) * y n := by rw [hzy]
        _ = y n * z.1.1 := by group)
  have hz_ne1 : z.1.1 ≠ 1 := fun h => hz_ne (by ext; exact h.symm)
  intro hbot
  rw [hbot, Subgroup.mem_bot] at hz_center
  exact hz_ne1 hz_center

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_279793.main := by
  intro n hn
  constructor
  · intro hcenter
    by_contra hn1
    have hn2 : 2 ≤ n := by omega
    by_cases hpp : IsPrimePow n
    · exact OMA.center_ne_bot_of_prime_pow n hn2 hpp hcenter
    · exact OMA.center_ne_bot_of_not_prime_pow n hn2 hpp hcenter
  · rintro rfl
    have hsub : Subsingleton (OMA.S_mo_279793.M 1) :=
      subsingleton_of_forall_eq 1 fun g => by simpa using OMA.pow_n_eq_one 1 g
    exact Subgroup.eq_bot_of_subsingleton _
