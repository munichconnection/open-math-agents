import OMAStatements.S_mo_261908

open CategoryTheory CategoryTheory.Limits Simplicial Opposite
open scoped Topology

namespace OMA.P_mo_261908

private def StarPoset : Type := Option ℕ

private def starBase : StarPoset := none

private def starRay (n : ℕ) : StarPoset := some n

private lemma starRay_ne_starBase (n : ℕ) : starRay n ≠ starBase := by
  intro h
  cases h

private instance : PartialOrder StarPoset where
  le x y := x = starBase ∨ x = y
  le_refl x := Or.inr rfl
  le_trans a b c hab hbc := by
    rcases hab with rfl | rfl
    · exact Or.inl rfl
    · exact hbc
  le_antisymm a b hab hba := by
    rcases hab with rfl | rfl
    · rcases hba with rfl | hba
      · rfl
      · exact hba.symm
    · rfl

private lemma ray_le_star {k : ℕ} {x : StarPoset} (h : starRay k ≤ x) :
    x = starRay k := by
  rcases h with h | h
  · cases h
  · exact h.symm

private def starSSet : SSet.{0} where
  obj Δ := Fin (Δ.unop.len + 1) →o StarPoset
  map f := ↾fun σ => σ.comp f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl

private def edgeSimplex (n : ℕ) : Fin 2 →o StarPoset where
  toFun i := if i = 0 then starBase else starRay n
  monotone' i j hij := by
    fin_cases i <;> fin_cases j
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact absurd hij (by decide)
    · exact Or.inr rfl

private def edgeHom (n : ℕ) : (Δ[1] : SSet.{0}) ⟶ starSSet :=
  let e : starSSet.obj (op ⦋1⦌) := edgeSimplex n
  SSet.yonedaEquiv.symm e

private def baseSimplex : starSSet.obj (op ⦋0⦌) :=
  OrderHom.const _ starBase

private noncomputable def basePt : SSet.toTop.obj starSSet :=
  SSet.toTop.map (SSet.yonedaEquiv.symm baseSimplex) default

private noncomputable def rayMap (n : ℕ) : TopCat.I.{0} ⟶ SSet.toTop.obj starSSet :=
  SSet.stdSimplex.toTopObjIsoI.inv ≫ SSet.toTop.map (edgeHom n)

private lemma rayMap_zero (n : ℕ) : rayMap n (0 : TopCat.I.{0}) = basePt := by
  have hfac : SSet.stdSimplex.δ 1 ≫ edgeHom n =
      SSet.yonedaEquiv.symm baseSimplex := by
    have hδ : SSet.stdSimplex.δ (n := 0) 1 =
        SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ (n := 0) 1)) :=
      SSet.yonedaEquiv.injective (SSet.yonedaEquiv_map (SimplexCategory.δ (n := 0) 1))
    rw [hδ, edgeHom, SSet.yonedaEquiv_symm_comp]
    congr 1
    apply OrderHom.ext
    funext i
    fin_cases i
    rfl
  have h0 : SSet.stdSimplex.toTopObjIsoI.{0}.inv (0 : TopCat.I.{0}) =
      SSet.toTop.map (SSet.stdSimplex.δ 1) default := by
    have hHom : SSet.stdSimplex.toTopObjIsoI.{0}.hom
        (SSet.toTop.map (SSet.stdSimplex.δ 1) default) = (0 : TopCat.I.{0}) := by
      have h1 : ⦋1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.δ 1) default) =
          stdSimplex.vertex 0 := by
        refine (SimplexCategory.toTopHomeo_naturality_apply _ _).trans ?_
        rw [Subsingleton.elim (⦋0⦌.toTopHomeo default) (stdSimplex.vertex 0),
          stdSimplex.map_vertex]
        rfl
      change TopCat.stdSimplexHomeomorphI.{0}
        (⦋1⦌.toTopHomeo (SSet.toTop.map (SSet.stdSimplex.δ 1) default)) = 0
      rw [h1]
      exact TopCat.stdSimplexHomeomorphI_vertex_zero
    calc
      SSet.stdSimplex.toTopObjIsoI.{0}.inv (0 : TopCat.I.{0})
          = SSet.stdSimplex.toTopObjIsoI.{0}.inv
              (SSet.stdSimplex.toTopObjIsoI.{0}.hom
                (SSet.toTop.map (SSet.stdSimplex.δ 1) default)) := by
              rw [hHom]
      _ = SSet.toTop.map (SSet.stdSimplex.δ 1) default :=
            ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.{0}.hom_inv_id _
  change (SSet.toTop.map (edgeHom n)) (SSet.stdSimplex.toTopObjIsoI.{0}.inv 0) = basePt
  rw [h0]
  have hcomp := ConcreteCategory.congr_hom (SSet.toTop.map_comp (SSet.stdSimplex.δ 1) (edgeHom n))
    (default : SSet.toTop.obj Δ[0])
  rw [hfac] at hcomp
  simpa [basePt] using hcomp.symm

private noncomputable def evalSimplex (n : ℕ) (m : SimplexCategory)
    (σ : Fin (m.len + 1) →o StarPoset) :
    C(stdSimplex ℝ (Fin (m.len + 1)), TopCat.of ℝ) where
  toFun u :=
    letI := Classical.decEq StarPoset
    ∑ i : Fin (m.len + 1), if σ i = starRay n then u i else 0
  continuous_toFun := by
    classical
    refine continuous_finsetSum _ (fun i _ => ?_)
    by_cases h : σ i = starRay n
    · simp only [if_pos h]
      exact (continuous_apply i).comp continuous_subtype_val
    · simp only [if_neg h]
      exact continuous_const

private noncomputable def coordHom (n : ℕ) : starSSet ⟶ TopCat.toSSet.obj (TopCat.of ℝ) where
  app m := ↾fun (σ : Fin (m.unop.len + 1) →o StarPoset) =>
    ((TopCat.of ℝ).toSSetObjEquiv m).symm (evalSimplex n m.unop σ)
  naturality m m' f := by
    ext σ
    dsimp [starSSet] at σ
    trans ((TopCat.of ℝ).toSSetObjEquiv m').symm
      (evalSimplex n m'.unop (σ.comp f.unop.toOrderHom))
    · rfl
    have hnat : (TopCat.toSSet.obj (TopCat.of ℝ)).map f
        (((TopCat.of ℝ).toSSetObjEquiv m).symm (evalSimplex n m.unop σ)) =
      ((TopCat.of ℝ).toSSetObjEquiv m').symm
        ((evalSimplex n m.unop σ).comp ⟨stdSimplex.map f.unop, stdSimplex.continuous_map f.unop⟩) :=
      TopCat.toSSetObjEquiv_symm_naturality f.unop (evalSimplex n m.unop σ)
    trans (TopCat.toSSet.obj (TopCat.of ℝ)).map f
        (((TopCat.of ℝ).toSSetObjEquiv m).symm (evalSimplex n m.unop σ))
    · rw [hnat]
      congr 1
      ext u
      dsimp [evalSimplex]
      classical
      simp only [FunOnFinite.linearMap_apply_apply]
      have hcongr : ∀ i : Fin (m.unop.len + 1),
          (if σ i = starRay n then
              ∑ x ∈ Finset.univ.filter (fun x => f.unop x = i), u x
            else 0) =
            ∑ x ∈ Finset.univ.filter (fun x => f.unop x = i),
              if σ (f.unop x) = starRay n then u x else 0 := by
        intro i
        by_cases hi : σ i = starRay n
        · rw [if_pos hi]
          refine Finset.sum_congr rfl (fun x hx => ?_)
          rw [Finset.mem_filter] at hx
          rw [hx.2, if_pos hi]
        · rw [if_neg hi]
          symm
          refine Finset.sum_eq_zero (fun x hx => ?_)
          rw [Finset.mem_filter] at hx
          rw [hx.2, if_neg hi]
      symm
      trans ∑ i : Fin (m.unop.len + 1),
          ∑ x ∈ Finset.univ.filter (fun x => f.unop x = i),
            if σ (f.unop x) = starRay n then u x else 0
      · exact Finset.sum_congr rfl (fun i _ => hcongr i)
      · exact Finset.sum_fiberwise Finset.univ (fun x => f.unop x)
          (fun x => if σ (f.unop x) = starRay n then u x else 0)
    · rfl

private noncomputable def coordMap (n : ℕ) : SSet.toTop.obj starSSet ⟶ TopCat.of ℝ :=
  (sSetTopAdj.homEquiv starSSet (TopCat.of ℝ)).symm (coordHom n)

private def toHom {m : SimplexCategory} (σ : starSSet.obj (op m)) :
    Fin (m.len + 1) →o StarPoset := by
  dsimp [starSSet] at σ
  exact σ

private lemma coordMap_simplex (n : ℕ) {m : SimplexCategory}
    (σ : starSSet.obj (op m)) (u : SSet.toTop.obj (SSet.stdSimplex.obj m)) :
    coordMap n (SSet.toTop.map (SSet.yonedaEquiv.symm σ) u) =
      evalSimplex n m (toHom σ) (m.toTopHomeo u) := by
  have hadj : sSetTopAdj.homEquiv starSSet (TopCat.of ℝ) (coordMap n) = coordHom n :=
    (sSetTopAdj.homEquiv starSSet (TopCat.of ℝ)).apply_symm_apply (coordHom n)
  have hunit : ((sSetTopAdj.unit.app starSSet).app (op m) σ).down =
      SSet.toTopSimplex.inv.app m ≫ SSet.toTop.map (SSet.yonedaEquiv.symm σ) :=
    sSetTopAdj_unit_app_app_down starSSet (op m) σ
  have hhom : ((sSetTopAdj.homEquiv starSSet (TopCat.of ℝ) (coordMap n)).app (op m) σ) =
      (coordHom n).app (op m) σ := by
    rw [hadj]
  have heq := congr_arg ((TopCat.of ℝ).toSSetObjEquiv (op m)) hhom
  have heq_u := DFunLike.congr_fun heq (m.toTopHomeo u)
  have hright : ((TopCat.of ℝ).toSSetObjEquiv (op m) ((coordHom n).app (op m) σ))
      (m.toTopHomeo u) = evalSimplex n m (toHom σ) (m.toTopHomeo u) := by
    change (((TopCat.of ℝ).toSSetObjEquiv (op m))
      (((TopCat.of ℝ).toSSetObjEquiv (op m)).symm (evalSimplex n m (toHom σ)))) (m.toTopHomeo u) = _
    rw [Equiv.apply_symm_apply]
  have hu : (SSet.toTopSimplex.inv.app m) (ULift.up (m.toTopHomeo u)) = u := by
    change SSet.toTopSimplex.inv.app m (SSet.toTopSimplex.hom.app m u) = u
    exact ConcreteCategory.congr_hom (SSet.toTopSimplex.hom_inv_id_app m) u
  have hleft : ((TopCat.of ℝ).toSSetObjEquiv (op m)
      ((sSetTopAdj.homEquiv starSSet (TopCat.of ℝ) (coordMap n)).app (op m) σ))
      (m.toTopHomeo u) =
      coordMap n (SSet.toTop.map (SSet.yonedaEquiv.symm σ) u) := by
    rw [Adjunction.homEquiv_unit]
    have hact : ((TopCat.toSSet.map (coordMap n)).app (op m)
        ((sSetTopAdj.unit.app starSSet).app (op m) σ)).down =
        ((sSetTopAdj.unit.app starSSet).app (op m) σ).down ≫ coordMap n := rfl
    change ((((TopCat.toSSet.map (coordMap n)).app (op m)
      ((sSetTopAdj.unit.app starSSet).app (op m) σ)).down :
        SimplexCategory.toTop.{0}.obj m ⟶ TopCat.of ℝ).hom) (ULift.up (m.toTopHomeo u)) = _
    rw [hact, hunit]
    change coordMap n (SSet.toTop.map (SSet.yonedaEquiv.symm σ)
      ((SSet.toTopSimplex.inv.app m) (ULift.up (m.toTopHomeo u)))) = _
    rw [hu]
  rw [← hleft, heq_u, hright]

private lemma coordMap_rayMap (n k : ℕ) (t : TopCat.I.{0}) :
    coordMap n (rayMap k t) = if k = n then (t.down : ℝ) else 0 := by
  let e : starSSet.obj (op ⦋1⦌) := edgeSimplex k
  change coordMap n (SSet.toTop.map (SSet.yonedaEquiv.symm e)
    (SSet.stdSimplex.toTopObjIsoI.{0}.inv t)) = _
  rw [coordMap_simplex]
  have htop : ⦋1⦌.toTopHomeo (SSet.stdSimplex.toTopObjIsoI.{0}.inv t) =
      TopCat.stdSimplexHomeomorphI.{0}.symm t := by
    have h1 : SSet.stdSimplex.toTopObjIsoI.{0}.hom (SSet.stdSimplex.toTopObjIsoI.{0}.inv t) = t :=
      ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.{0}.inv_hom_id t
    change TopCat.stdSimplexHomeomorphI.{0}
      (⦋1⦌.toTopHomeo (SSet.stdSimplex.toTopObjIsoI.{0}.inv t)) = t at h1
    exact (TopCat.stdSimplexHomeomorphI.{0}.eq_symm_apply).mpr h1
  rw [htop]
  dsimp [evalSimplex]
  rw [Fin.sum_univ_two]
  have h0 : (toHom e) 0 = starBase := rfl
  have h1 : (toHom e) 1 = starRay k := by
    change (if (1 : Fin 2) = 0 then starBase else starRay k) = starRay k
    rw [if_neg (by decide : (1 : Fin 2) ≠ 0)]
  have heq_iff : (starRay k = starRay n) ↔ (k = n) := by
    constructor
    · intro h
      exact Option.some.inj h
    · intro h
      rw [h]
  have hcoord1 : (TopCat.stdSimplexHomeomorphI.{0}.symm t : stdSimplex ℝ (Fin 2)) 1 =
      (t.down : ℝ) := by
    have hsymm : TopCat.stdSimplexHomeomorphI.{0}.symm t =
        stdSimplexHomeomorphUnitInterval.symm t.down := rfl
    rw [hsymm]
    have ht : stdSimplexHomeomorphUnitInterval (stdSimplexHomeomorphUnitInterval.symm t.down) =
        t.down :=
      stdSimplexHomeomorphUnitInterval.apply_symm_apply t.down
    exact congr_arg Subtype.val ht
  rw [h0, h1, if_neg (starRay_ne_starBase n).symm, zero_add]
  by_cases hkn : k = n
  · rw [if_pos hkn, if_pos (heq_iff.mpr hkn), hcoord1]
  · rw [if_neg hkn, if_neg (fun h => hkn (heq_iff.mp h))]

private lemma simplex_factor {m : SimplexCategory} (σ : starSSet.obj (op m)) :
    ∃ (k : ℕ) (α : m ⟶ ⦋1⦌),
      SSet.yonedaEquiv.symm σ = SSet.stdSimplex.map α ≫ edgeHom k := by
  classical
  have hdecomp : ∃ k : ℕ, ∃ α : m ⟶ ⦋1⦌, toHom σ = (edgeSimplex k).comp α.toOrderHom := by
    by_cases hex : ∃ i : Fin (m.len + 1), toHom σ i ≠ starBase
    · rcases hex with ⟨i₀, hi₀⟩
      have hk_ex : ∃ k : ℕ, toHom σ i₀ = starRay k := by
        cases h0 : (toHom σ i₀ : Option ℕ) with
        | none => exact absurd h0 hi₀
        | some k => exact ⟨k, rfl⟩
      rcases hk_ex with ⟨k, hk⟩
      have hvals : ∀ i : Fin (m.len + 1), toHom σ i = starBase ∨ toHom σ i = starRay k := by
        intro i
        rcases le_total i i₀ with hle | hle
        · have hm := (toHom σ).monotone hle
          rw [hk] at hm
          exact hm
        · have hm := (toHom σ).monotone hle
          rw [hk] at hm
          exact Or.inr (ray_le_star hm)
      refine ⟨k, SimplexCategory.Hom.mk ⟨fun i => if toHom σ i = starBase then 0 else 1, ?_⟩, ?_⟩
      · intro i j hij
        by_cases hi : toHom σ i = starBase
        · simp [hi]
        · have hik : toHom σ i = starRay k := (hvals i).resolve_left hi
          have hm := (toHom σ).monotone hij
          rw [hik] at hm
          have hjk := ray_le_star hm
          simp [hi, hjk, starRay_ne_starBase k]
      · ext i
        rcases hvals i with hi | hi
        · change (toHom σ) i = edgeSimplex k (if toHom σ i = starBase then 0 else 1)
          rw [hi, if_pos rfl]
          rfl
        · change (toHom σ) i = edgeSimplex k (if toHom σ i = starBase then 0 else 1)
          rw [hi, if_neg (starRay_ne_starBase k)]
          rfl
    · push Not at hex
      refine ⟨0, SimplexCategory.Hom.mk ⟨fun _ => 0, fun _ _ _ => le_rfl⟩, ?_⟩
      ext i
      change (toHom σ) i = edgeSimplex 0 0
      rw [hex i]
      rfl
  rcases hdecomp with ⟨k, α, hσ⟩
  refine ⟨k, α, ?_⟩
  have hα : SSet.stdSimplex.map α =
      SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm α) :=
    SSet.yonedaEquiv.injective (by simp [SSet.yonedaEquiv_map])
  rw [hα, edgeHom, SSet.yonedaEquiv_symm_comp]
  congr 1

private lemma all_subsets_range_closed {t : ℕ → unitInterval} (ht : ∀ n, 0 < (t n : ℝ))
    (T : Set (SSet.toTop.obj starSSet))
    (hT : T ⊆ Set.range (fun n => rayMap n (ULift.up (t n)))) :
    IsClosed T := by
  classical
  let tI : ℕ → TopCat.I.{0} := fun n => ULift.up (t n)
  let p : ℕ → SSet.toTop.obj starSSet := fun n => rayMap n (tI n)
  have hc : IsColimit (SSet.toTop.{0}.mapCocone (Presheaf.coconeOfRepresentable starSSet)) :=
    isColimitOfPreserves SSet.toTop.{0} (Presheaf.colimitOfRepresentable starSSet)
  refine (TopCat.isClosed_iff_of_isColimit _ hc T).mpr (fun j => ?_)
  rcases simplex_factor j.unop.2 with ⟨k, α, hj⟩
  let ιj : SSet.toTop.obj (SSet.stdSimplex.obj j.unop.1.unop) ⟶ SSet.toTop.obj starSSet :=
    (SSet.toTop.{0}.mapCocone (Presheaf.coconeOfRepresentable starSSet)).ι.app j
  have hιj : ιj = SSet.toTop.map (SSet.yonedaEquiv.symm j.unop.2) := rfl
  have hpre : ιj ⁻¹' T =
      if p k ∈ T then (coordMap k ∘ ιj) ⁻¹' {(t k : ℝ)} else ∅ := by
    have hzero : ∀ (n : ℕ), n ≠ k → ∀ u, coordMap n (ιj u) = 0 := by
      intro n hnk u
      rw [hιj, hj, SSet.toTop.map_comp]
      change coordMap n
        (SSet.toTop.map (edgeHom k) (SSet.toTop.map (SSet.stdSimplex.map α) u)) = 0
      let τ : TopCat.I.{0} :=
        SSet.stdSimplex.toTopObjIsoI.{0}.hom (SSet.toTop.map (SSet.stdSimplex.map α) u)
      have hτ : SSet.toTop.map (SSet.stdSimplex.map α) u =
          SSet.stdSimplex.toTopObjIsoI.{0}.inv τ := by
        symm
        exact ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.{0}.hom_inv_id _
      rw [hτ]
      change coordMap n (rayMap k τ) = 0
      rw [coordMap_rayMap, if_neg hnk.symm]
    have hiff_pk : ∀ u, ιj u = p k ↔ coordMap k (ιj u) = (t k : ℝ) := by
      intro u
      constructor
      · intro hu
        rw [hu]
        change coordMap k (rayMap k (tI k)) = (t k : ℝ)
        rw [coordMap_rayMap, if_pos rfl]
      · intro hu
        rw [hιj, hj, SSet.toTop.map_comp] at hu ⊢
        change coordMap k
          (SSet.toTop.map (edgeHom k) (SSet.toTop.map (SSet.stdSimplex.map α) u)) = (t k : ℝ) at hu
        change SSet.toTop.map (edgeHom k) (SSet.toTop.map (SSet.stdSimplex.map α) u) = p k
        let τ : TopCat.I.{0} :=
          SSet.stdSimplex.toTopObjIsoI.{0}.hom (SSet.toTop.map (SSet.stdSimplex.map α) u)
        have hτ : SSet.toTop.map (SSet.stdSimplex.map α) u =
            SSet.stdSimplex.toTopObjIsoI.{0}.inv τ := by
          symm
          exact ConcreteCategory.congr_hom SSet.stdSimplex.toTopObjIsoI.{0}.hom_inv_id _
        rw [hτ] at hu ⊢
        change coordMap k (rayMap k τ) = (t k : ℝ) at hu
        rw [coordMap_rayMap, if_pos rfl] at hu
        have hτeq : τ = tI k := by
          ext
          exact hu
        change rayMap k τ = p k
        rw [hτeq]
    ext u
    by_cases hpk : p k ∈ T
    · rw [if_pos hpk]
      constructor
      · intro hu
        simp only [Set.mem_preimage] at hu
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply]
        obtain ⟨n, hn⟩ := hT hu
        change p n = ιj u at hn
        by_cases hnk : n = k
        · rw [hnk] at hn
          rw [← hn]
          change coordMap k (rayMap k (tI k)) = (t k : ℝ)
          rw [coordMap_rayMap, if_pos rfl]
        · exfalso
          have h1 := hzero n hnk u
          rw [← hn] at h1
          change coordMap n (rayMap n (tI n)) = 0 at h1
          rw [coordMap_rayMap, if_pos rfl] at h1
          exact (ht n).ne' h1
      · intro hu
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.comp_apply] at hu
        simp only [Set.mem_preimage]
        have hpk_u : ιj u = p k := (hiff_pk u).mpr hu
        rwa [hpk_u]
    · rw [if_neg hpk]
      simp only [Set.mem_preimage, Set.mem_empty_iff_false, iff_false]
      intro hu
      obtain ⟨n, hn⟩ := hT hu
      change p n = ιj u at hn
      by_cases hnk : n = k
      · rw [hnk] at hn
        rw [← hn] at hu
        exact hpk hu
      · have h1 := hzero n hnk u
        rw [← hn] at h1
        change coordMap n (rayMap n (tI n)) = 0 at h1
        rw [coordMap_rayMap, if_pos rfl] at h1
        exact (ht n).ne' h1
  change IsClosed (ιj ⁻¹' T)
  rw [hpre]
  by_cases hpk : p k ∈ T
  · rw [if_pos hpk]
    exact isClosed_singleton.preimage ((coordMap k).hom.continuous.comp ιj.hom.continuous)
  · rw [if_neg hpk]
    exact isClosed_empty

theorem main :
    ∃ K : SSet.{0},
      ¬ LocallyCompactSpace (SSet.toTop.obj K) ∧
      ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj K) := by
  have hnot : ¬ WeaklyLocallyCompactSpace (SSet.toTop.obj starSSet) := by
    intro hweak
    obtain ⟨C, hCcpt, hCnhds⟩ := hweak.exists_compact_mem_nhds basePt
    have hpt : ∀ n : ℕ, ∃ t : unitInterval, 0 < (t : ℝ) ∧
        rayMap n (ULift.up t) ∈ C := by
      intro n
      have hcont : Continuous (fun t : TopCat.I.{0} => rayMap n t) := (rayMap n).hom.continuous
      have hpre : (fun t : TopCat.I.{0} => rayMap n t) ⁻¹' C ∈ 𝓝 (0 : TopCat.I.{0}) :=
        hcont.continuousAt.preimage_mem_nhds (by rwa [rayMap_zero])
      have hpreI : (fun t : unitInterval =>
          rayMap n (ULift.up t)) ⁻¹' C ∈ 𝓝 (0 : unitInterval) := by
        have hup : Continuous (fun t : unitInterval => (ULift.up t : TopCat.I.{0})) :=
          continuous_uliftUp
        exact hup.continuousAt.preimage_mem_nhds hpre
      rw [Metric.mem_nhds_iff] at hpreI
      obtain ⟨ε, hε, hball⟩ := hpreI
      let tval : ℝ := min (ε / 2) (1 / 2)
      have ht0 : 0 < tval := lt_min (half_pos hε) (by norm_num)
      have ht1 : tval ≤ 1 := le_trans (min_le_right _ _) (by norm_num)
      let t : unitInterval := ⟨tval, ht0.le, ht1⟩
      have hdist : dist t (0 : unitInterval) < ε := by
        change abs (tval - 0) < ε
        rw [sub_zero, abs_of_pos ht0]
        exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
      exact ⟨t, ht0, hball hdist⟩
    choose t ht0 htC using hpt
    let tI : ℕ → TopCat.I.{0} := fun n => ULift.up (t n)
    let p : ℕ → SSet.toTop.obj starSSet := fun n => rayMap n (tI n)
    let S : Set (SSet.toTop.obj starSSet) := Set.range p
    let U : ℕ → Set (SSet.toTop.obj starSSet) := fun n => (S \ {p n})ᶜ
    have hUopen : ∀ n, IsOpen (U n) := by
      intro n
      rw [isOpen_compl_iff]
      exact all_subsets_range_closed ht0 (S \ {p n}) Set.sdiff_subset
    have hUcov : C ⊆ ⋃ n, U n := by
      intro y _
      by_cases hy0 : y ∈ U 0
      · exact Set.mem_iUnion.mpr ⟨0, hy0⟩
      · simp only [U, Set.mem_compl_iff, not_not, Set.mem_sdiff, Set.mem_singleton_iff] at hy0
        rcases hy0 with ⟨⟨n, rfl⟩, -⟩
        refine Set.mem_iUnion.mpr ⟨n, ?_⟩
        simp [U]
    obtain ⟨s, hs⟩ := hCcpt.elim_finite_subcover U hUopen hUcov
    obtain ⟨m, hm⟩ : ∃ m : ℕ, m ∉ s := Infinite.exists_notMem_finset s
    have hpin := hs (htC m)
    simp only [Set.mem_iUnion, exists_prop] at hpin
    rcases hpin with ⟨n, hns, hpn⟩
    have hmn : m ≠ n := fun heq => hm (heq ▸ hns)
    apply hpn
    refine ⟨⟨m, rfl⟩, ?_⟩
    intro heq
    have hcm : coordMap m (rayMap m (tI m)) = coordMap m (rayMap n (tI n)) :=
      congr_arg (coordMap m) heq
    rw [coordMap_rayMap, if_pos rfl, coordMap_rayMap, if_neg hmn.symm] at hcm
    exact (ht0 m).ne' hcm
  exact ⟨starSSet, fun hloc => hnot ⟨fun x =>
    let ⟨s, hs, _, hsc⟩ := hloc.local_compact_nhds x Set.univ Filter.univ_mem
    ⟨s, hsc, hs⟩⟩, hnot⟩

end OMA.P_mo_261908

theorem OMA.solution : type_of% @OMA.S_mo_261908.main :=
  OMA.P_mo_261908.main
