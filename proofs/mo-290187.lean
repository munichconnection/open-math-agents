import OMAStatements.S_mo_290187

namespace OMA.P_mo_290187

open OMA.S_mo_290187
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj

private abbrev C2 := SingleObj (Multiplicative (ZMod 2))
private abbrev J2 : GrothendieckTopology C2 := ⊥
private abbrev Sh2 := Sheaf J2 (Type 0)

private def star : C2 := SingleObj.star (Multiplicative (ZMod 2))

private def sMor : star ⟶ star := Multiplicative.ofAdd (1 : ZMod 2)

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private noncomputable def B : Sh2 where
  obj :=
    { obj := fun _ => ZMod 2
      map := fun f => TypeCat.ofHom (fun (b : ZMod 2) => b + Multiplicative.toAdd f.unop)
      map_id := fun _ => by
        ext b
        change b + Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = b
        simp
      map_comp := fun f g => by
        ext b
        dsimp
        let fa : Multiplicative (ZMod 2) := f.unop
        let ga : Multiplicative (ZMod 2) := g.unop
        have hcomp : (g.unop ≫ f.unop : Multiplicative (ZMod 2)) = fa * ga := rfl
        change b + Multiplicative.toAdd (g.unop ≫ f.unop : Multiplicative (ZMod 2)) =
          (b + Multiplicative.toAdd fa) + Multiplicative.toAdd ga
        rw [hcomp, toAdd_mul, add_assoc] }
  property := Presheaf.isSheaf_bot _

private lemma hasGlobalSupport_B : HasGlobalSupport B := by
  rw [HasGlobalSupport]
  refine ⟨fun {Z} g₁ g₂ hg => ?_⟩
  ext c u
  have hsub : Subsingleton ((𝟙_ Sh2).obj.obj c) := by
    refine ⟨fun a b => ?_⟩
    have ha : (yoneda.obj c.unop) ⟶ (𝟙_ Sh2).obj := yonedaEquiv.symm a
    have hb : (yoneda.obj c.unop) ⟶ (𝟙_ Sh2).obj := yonedaEquiv.symm b
    let y0 : Sh2 := ⟨yoneda.obj c.unop, Presheaf.isSheaf_bot _⟩
    let h1 : y0 ⟶ 𝟙_ Sh2 := ⟨ha⟩
    let h2 : y0 ⟶ 𝟙_ Sh2 := ⟨hb⟩
    have heq : h1 = h2 := toUnit_unique h1 h2
    have heq' : ha = hb := congrArg (fun (φ : y0 ⟶ 𝟙_ Sh2) => φ.hom) heq
    exact yonedaEquiv.symm.injective heq'
  have hu : (toUnit B).hom.app c (0 : ZMod 2) = u := Subsingleton.elim _ _
  rw [← hu]
  exact congrArg (fun φ : B ⟶ Z => φ.hom.app c (0 : ZMod 2)) hg

private noncomputable def GSheaf : Sh2 where
  obj :=
    { obj := fun _ => ℤ
      map := fun _ => 𝟙 ℤ
      map_id := fun _ => rfl
      map_comp := fun _ _ => rfl }
  property := Presheaf.isSheaf_bot _

private noncomputable def G'Sheaf : Sh2 where
  obj :=
    { obj := fun _ => ℤ
      map := fun f => TypeCat.ofHom (fun (x : ℤ) =>
        if Multiplicative.toAdd f.unop = 0 then x else -x)
      map_id := fun _ => by
        ext x
        change (if Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) = 0 then x else -x) = x
        simp
      map_comp := fun f g => by
        ext x
        dsimp
        let fa : Multiplicative (ZMod 2) := f.unop
        let ga : Multiplicative (ZMod 2) := g.unop
        have hcomp : (g.unop ≫ f.unop : Multiplicative (ZMod 2)) = fa * ga := rfl
        change (if Multiplicative.toAdd (g.unop ≫ f.unop : Multiplicative (ZMod 2)) = 0 then x
          else -x) =
          if Multiplicative.toAdd ga = 0 then
            (if Multiplicative.toAdd fa = 0 then x else -x)
          else -(if Multiplicative.toAdd fa = 0 then x else -x)
        rw [hcomp, toAdd_mul]
        have h11 : (1 : ZMod 2) + 1 = 0 := by decide
        rcases zmod2_cases (Multiplicative.toAdd fa) with h1 | h1 <;>
          rcases zmod2_cases (Multiplicative.toAdd ga) with h2 | h2 <;>
          simp [h1, h2, h11] }
  property := Presheaf.isSheaf_bot _

private noncomputable instance : GrpObj GSheaf where
  one := ⟨{ app := fun _ => TypeCat.ofHom (fun _ => (0 : ℤ)), naturality := fun _ _ _ => rfl }⟩
  mul := ⟨{ app := fun _ => TypeCat.ofHom (fun (p : ℤ × ℤ) => p.1 + p.2)
            naturality := fun _ _ _ => rfl }⟩
  mul_assoc := by
    ext c p
    dsimp [GSheaf] at p ⊢
    exact add_assoc p.1.1 p.1.2 p.2
  one_mul := by
    ext c p
    dsimp [GSheaf] at p ⊢
    exact zero_add p.2
  mul_one := by
    ext c p
    dsimp [GSheaf] at p ⊢
    exact add_zero p.1
  inv := ⟨{ app := fun _ => TypeCat.ofHom (fun x : ℤ => -x), naturality := fun _ _ _ => rfl }⟩
  left_inv := by
    ext c x
    dsimp [GSheaf] at x ⊢
    exact neg_add_cancel x
  right_inv := by
    ext c x
    dsimp [GSheaf] at x ⊢
    exact add_neg_cancel x

private noncomputable instance : GrpObj G'Sheaf where
  one :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun _ => (0 : ℤ))
       naturality := fun c d f => by
         ext _
         change (0 : ℤ) = if Multiplicative.toAdd f.unop = 0 then (0 : ℤ) else -(0 : ℤ)
         split_ifs <;> rfl }⟩
  mul :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun (p : ℤ × ℤ) => p.1 + p.2)
       naturality := fun c d f => by
         ext p
         dsimp [G'Sheaf] at p ⊢
         change (if Multiplicative.toAdd f.unop = 0 then p.1 else -p.1) +
             (if Multiplicative.toAdd f.unop = 0 then p.2 else -p.2) =
           if Multiplicative.toAdd f.unop = 0 then p.1 + p.2 else -(p.1 + p.2)
         split_ifs <;> ring }⟩
  mul_assoc := by
    ext c p
    dsimp [G'Sheaf] at p ⊢
    exact add_assoc p.1.1 p.1.2 p.2
  one_mul := by
    ext c p
    dsimp [G'Sheaf] at p ⊢
    exact zero_add p.2
  mul_one := by
    ext c p
    dsimp [G'Sheaf] at p ⊢
    exact add_zero p.1
  inv :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun x : ℤ => -x)
       naturality := fun c d f => by
         ext x
         dsimp [G'Sheaf] at x ⊢
         change -(if Multiplicative.toAdd f.unop = 0 then x else -x) =
           if Multiplicative.toAdd f.unop = 0 then -x else -(-x)
         split_ifs <;> ring }⟩
  left_inv := by
    ext c x
    dsimp [G'Sheaf] at x ⊢
    exact neg_add_cancel x
  right_inv := by
    ext c x
    dsimp [G'Sheaf] at x ⊢
    exact add_neg_cancel x

private noncomputable def G0 : Grp Sh2 := ⟨GSheaf⟩
private noncomputable def G1 : Grp Sh2 := ⟨G'Sheaf⟩

private lemma locallyIsoGroups_G0_G1 : LocallyIsoGroups G0 G1 := by
  refine ⟨B, hasGlobalSupport_B, ?_⟩
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  let φhom : B ⊗ G0.X ⟶ B ⊗ G1.X :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun (p : ZMod 2 × ℤ) =>
          (p.1, if p.1 = 0 then p.2 else -p.2))
       naturality := fun c d f => by
         ext p
         dsimp [B, G0, G1, GSheaf, G'Sheaf] at p ⊢
         change (p.1 + Multiplicative.toAdd f.unop,
             if p.1 + Multiplicative.toAdd f.unop = 0 then p.2 else -p.2) =
           (p.1 + Multiplicative.toAdd f.unop,
             if Multiplicative.toAdd f.unop = 0 then
               (if p.1 = 0 then p.2 else -p.2)
             else -(if p.1 = 0 then p.2 else -p.2))
         rcases zmod2_cases p.1 with hb | hb <;>
           rcases zmod2_cases (Multiplicative.toAdd f.unop) with ha | ha <;>
           simp [hb, ha, h11] }⟩
  let φinv : B ⊗ G1.X ⟶ B ⊗ G0.X :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun (p : ZMod 2 × ℤ) =>
          (p.1, if p.1 = 0 then p.2 else -p.2))
       naturality := fun c d f => by
         ext p
         dsimp [B, G0, G1, GSheaf, G'Sheaf] at p ⊢
         change (p.1 + Multiplicative.toAdd f.unop,
             if p.1 + Multiplicative.toAdd f.unop = 0 then
               (if Multiplicative.toAdd f.unop = 0 then p.2 else -p.2)
             else -(if Multiplicative.toAdd f.unop = 0 then p.2 else -p.2)) =
           (p.1 + Multiplicative.toAdd f.unop, if p.1 = 0 then p.2 else -p.2)
         rcases zmod2_cases p.1 with hb | hb <;>
           rcases zmod2_cases (Multiplicative.toAdd f.unop) with ha | ha <;>
           simp [hb, ha, h11] }⟩
  refine ⟨⟨φhom, φinv, ?_, ?_⟩, ?_, ?_, ?_⟩
  · ext c p
    · rfl
    · dsimp [B, G0, G1, GSheaf, G'Sheaf] at p ⊢
      change (if p.1 = 0 then (if p.1 = 0 then p.2 else -p.2)
        else -(if p.1 = 0 then p.2 else -p.2)) = p.2
      rcases zmod2_cases p.1 with hb | hb <;> simp [hb]
  · ext c p
    · rfl
    · dsimp [B, G0, G1, GSheaf, G'Sheaf] at p ⊢
      change (if p.1 = 0 then (if p.1 = 0 then p.2 else -p.2)
        else -(if p.1 = 0 then p.2 else -p.2)) = p.2
      rcases zmod2_cases p.1 with hb | hb <;> simp [hb]
  · ext c p
    rfl
  · ext c b
    · rfl
    · dsimp [B, G0, G1, GSheaf, G'Sheaf] at b ⊢
      change (if b = 0 then (0 : ℤ) else -(0 : ℤ)) = (0 : ℤ)
      split_ifs <;> rfl
  · ext c p
    · rfl
    · dsimp [B, G0, G1, GSheaf, G'Sheaf] at p ⊢
      change (if p.1.1 = 0 then p.1.2 + p.2 else -(p.1.2 + p.2)) =
        (if p.1.1 = 0 then p.1.2 else -p.1.2) +
          (if p.1.1 = 0 then p.2 else -p.2)
      split_ifs <;> ring

private noncomputable def BoolSheaf : Sh2 :=
  ⟨(Functor.const C2ᵒᵖ).obj Bool, Presheaf.isSheaf_bot _⟩

private lemma nonempty_of_hasGlobalSupport (P : Sh2) (hP : HasGlobalSupport P) :
    Nonempty (P.obj.obj (Opposite.op star)) := by
  by_contra hEmpty
  rw [not_nonempty_iff] at hEmpty
  let fTrue : 𝟙_ Sh2 ⟶ BoolSheaf :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun _ => true), naturality := fun _ _ _ => rfl }⟩
  let fFalse : 𝟙_ Sh2 ⟶ BoolSheaf :=
    ⟨{ app := fun _ => TypeCat.ofHom (fun _ => false), naturality := fun _ _ _ => rfl }⟩
  have heq : toUnit P ≫ fTrue = toUnit P ≫ fFalse := by
    ext c p
    have hc : c = Opposite.op star := rfl
    subst hc
    exact (hEmpty.false p).elim
  have hcancel : fTrue = fFalse := hP.left_cancellation fTrue fFalse heq
  have hu : (toUnit B).hom.app (Opposite.op star) (0 : ZMod 2) =
      (toUnit B).hom.app (Opposite.op star) (0 : ZMod 2) := rfl
  let u := (toUnit B).hom.app (Opposite.op star) (0 : ZMod 2)
  have htf := congrArg (fun φ : 𝟙_ Sh2 ⟶ BoolSheaf => φ.hom.app (Opposite.op star) u) hcancel
  change true = false at htf
  exact Bool.noConfusion htf

private lemma not_existsBitorsor_G0_G1 : ¬ ExistsBitorsor G0 G1 := by
  rintro ⟨P, actL, actR, hL, hR, hcomm⟩
  obtain ⟨p0⟩ := nonempty_of_hasGlobalSupport P hL.1
  let c0 : C2ᵒᵖ := Opposite.op star
  let σ : P.obj.obj c0 → P.obj.obj c0 := P.obj.map sMor.op
  let l : ℤ → P.obj.obj c0 → P.obj.obj c0 := fun m p => actL.hom.app c0 (m, p)
  let r : P.obj.obj c0 → ℤ → P.obj.obj c0 := fun p k => actR.hom.app c0 (p, k)
  have hl0 : ∀ p, l 0 p = p := by
    intro p
    exact congrArg (fun φ : P ⟶ P => φ.hom.app c0 p) hL.2.1.1
  have hl_add : ∀ m₁ m₂ p, l m₁ (l m₂ p) = l (m₁ + m₂) p := by
    intro m₁ m₂ p
    exact congrArg (fun φ : (G0.X ⊗ G0.X) ⊗ P ⟶ P => φ.hom.app c0 ((m₁, m₂), p)) hL.2.1.2
  have hr0 : ∀ p, r p 0 = p := by
    intro p
    exact congrArg (fun φ : P ⟶ P => φ.hom.app c0 p) hR.2.1.1
  have hr_add : ∀ p k₁ k₂, r (r p k₁) k₂ = r p (k₁ + k₂) := by
    intro p k₁ k₂
    exact congrArg (fun φ : P ⊗ (G1.X ⊗ G1.X) ⟶ P => φ.hom.app c0 (p, (k₁, k₂))) hR.2.1.2
  have hlr : ∀ m p k, l m (r p k) = r (l m p) k := by
    intro m p k
    have h := congrArg (fun φ : (G0.X ⊗ P) ⊗ G1.X ⟶ P => φ.hom.app c0 ((m, p), k)) hcomm
    exact h
  have hσ_l : ∀ m p, σ (l m p) = l m (σ p) := by
    intro m p
    have h := congrArg (fun φ : (G0.X ⊗ P).obj.obj c0 ⟶ P.obj.obj c0 => φ (m, p))
      (actL.hom.naturality sMor.op)
    exact h.symm
  have hσ_r : ∀ p k, σ (r p k) = r (σ p) (-k) := by
    intro p k
    have h := congrArg (fun φ : (P ⊗ G1.X).obj.obj c0 ⟶ P.obj.obj c0 => φ (p, k))
      (actR.hom.naturality sMor.op)
    change r (σ p) (if Multiplicative.toAdd sMor = 0 then k else -k) = σ (r p k) at h
    have hs : Multiplicative.toAdd sMor = (1 : ZMod 2) := rfl
    rw [hs] at h
    simp only [one_ne_zero, ↓reduceIte] at h
    exact h.symm
  have hL_bij : Function.Bijective (fun (gp : ℤ × P.obj.obj c0) => (l gp.1 gp.2, gp.2)) := by
    have := hL.2.2
    let e := asIso (lift actL (snd G0.X P))
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hx := congrArg (e.inv.hom.app c0) hxy
      have hlx : e.inv.hom.app c0 (e.hom.hom.app c0 x) = x :=
        congrArg (fun φ : G0.X ⊗ P ⟶ G0.X ⊗ P => φ.hom.app c0 x) e.hom_inv_id
      have hly : e.inv.hom.app c0 (e.hom.hom.app c0 y) = y :=
        congrArg (fun φ : G0.X ⊗ P ⟶ G0.X ⊗ P => φ.hom.app c0 y) e.hom_inv_id
      change e.inv.hom.app c0 (e.hom.hom.app c0 x) =
        e.inv.hom.app c0 (e.hom.hom.app c0 y) at hx
      rw [hlx, hly] at hx
      exact hx
    · refine ⟨e.inv.hom.app c0 y, ?_⟩
      have hry : e.hom.hom.app c0 (e.inv.hom.app c0 y) = y :=
        congrArg (fun φ : P ⊗ P ⟶ P ⊗ P => φ.hom.app c0 y) e.inv_hom_id
      exact hry
  have hR_bij : Function.Bijective (fun (pk : P.obj.obj c0 × ℤ) => (pk.1, r pk.1 pk.2)) := by
    have := hR.2.2
    let e := asIso (lift (fst P G1.X) actR)
    refine ⟨fun x y hxy => ?_, fun y => ?_⟩
    · have hx := congrArg (e.inv.hom.app c0) hxy
      have hlx : e.inv.hom.app c0 (e.hom.hom.app c0 x) = x :=
        congrArg (fun φ : P ⊗ G1.X ⟶ P ⊗ G1.X => φ.hom.app c0 x) e.hom_inv_id
      have hly : e.inv.hom.app c0 (e.hom.hom.app c0 y) = y :=
        congrArg (fun φ : P ⊗ G1.X ⟶ P ⊗ G1.X => φ.hom.app c0 y) e.hom_inv_id
      change e.inv.hom.app c0 (e.hom.hom.app c0 x) =
        e.inv.hom.app c0 (e.hom.hom.app c0 y) at hx
      rw [hlx, hly] at hx
      exact hx
    · refine ⟨e.inv.hom.app c0 y, ?_⟩
      have hry : e.hom.hom.app c0 (e.inv.hom.app c0 y) = y :=
        congrArg (fun φ : P ⊗ P ⟶ P ⊗ P => φ.hom.app c0 y) e.inv_hom_id
      exact hry
  have hl_surj : ∀ q, ∃ m, l m p0 = q := by
    intro q
    obtain ⟨⟨m, p⟩, hmp⟩ := hL_bij.2 (q, p0)
    have hp : p = p0 := (Prod.ext_iff.mp hmp).2
    subst hp
    exact ⟨m, (Prod.ext_iff.mp hmp).1⟩
  have hr_surj : ∀ q, ∃ k, r p0 k = q := by
    intro q
    obtain ⟨⟨p, k⟩, hpk⟩ := hR_bij.2 (p0, q)
    have hp : p = p0 := (Prod.ext_iff.mp hpk).1
    subst hp
    exact ⟨k, (Prod.ext_iff.mp hpk).2⟩
  have hr_inj : ∀ k₁ k₂, r p0 k₁ = r p0 k₂ → k₁ = k₂ := by
    intro k₁ k₂ hk
    have heq : (fun pk : P.obj.obj c0 × ℤ => (pk.1, r pk.1 pk.2)) (p0, k₁) =
        (fun pk : P.obj.obj c0 × ℤ => (pk.1, r pk.1 pk.2)) (p0, k₂) := Prod.ext rfl hk
    exact (Prod.ext_iff.mp (hR_bij.1 heq)).2
  obtain ⟨ε, hε⟩ := hr_surj (l 1 p0)
  have hε_mul : ∀ m : ℤ, l m p0 = r p0 (m * ε) := by
    have hnat : ∀ n : ℕ, l (n : ℤ) p0 = r p0 ((n : ℤ) * ε) := by
      intro n
      induction n with
      | zero => simp [hl0, hr0]
      | succ n ih =>
          calc l ((n + 1 : ℕ) : ℤ) p0
              = l (1 + (n : ℤ)) p0 := by push_cast; ring_nf
            _ = l 1 (l (n : ℤ) p0) := (hl_add 1 (n : ℤ) p0).symm
            _ = l 1 (r p0 ((n : ℤ) * ε)) := by rw [ih]
            _ = r (l 1 p0) ((n : ℤ) * ε) := hlr 1 p0 ((n : ℤ) * ε)
            _ = r (r p0 ε) ((n : ℤ) * ε) := by rw [← hε]
            _ = r p0 (ε + (n : ℤ) * ε) := hr_add p0 ε ((n : ℤ) * ε)
            _ = r p0 (((n + 1 : ℕ) : ℤ) * ε) := by push_cast; ring_nf
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · exact hnat n
    · have h1 : l (n : ℤ) (l (-(n : ℤ)) p0) = l (n : ℤ) (r p0 (-(n : ℤ) * ε)) := by
        rw [hl_add, add_neg_cancel, hl0, hlr, hnat, hr_add]
        have hring : (n : ℤ) * ε + -(n : ℤ) * ε = 0 := by ring
        rw [hring, hr0]
      have h2 := congrArg (l (-(n : ℤ))) h1
      simp only [hl_add, neg_add_cancel, add_neg_cancel, hl0] at h2
      exact h2
  obtain ⟨m, hm⟩ := hl_surj (r p0 1)
  rw [hε_mul m] at hm
  have hmε : m * ε = 1 := hr_inj _ _ hm
  have hε_ne : ε ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hmε
    exact zero_ne_one hmε
  obtain ⟨c, hc⟩ := hr_surj (σ p0)
  have hLside : σ (l 1 p0) = r p0 (ε + c) := by
    rw [hσ_l, ← hc, hlr, ← hε, hr_add]
  have hRside : σ (l 1 p0) = r p0 (c + -ε) := by
    rw [← hε, hσ_r, ← hc, hr_add]
  have heq_int : ε + c = c + -ε := hr_inj _ _ (hLside.symm.trans hRside)
  omega

theorem main_aux : ¬ (type_of% @OMA.S_mo_290187.main) := by
  intro h
  exact not_existsBitorsor_G0_G1 (h C2 J2 G0 G1 locallyIsoGroups_G0_G1)

end OMA.P_mo_290187

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_290187.main) :=
  OMA.P_mo_290187.main_aux
