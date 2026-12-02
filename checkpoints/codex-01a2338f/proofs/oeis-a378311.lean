import OMAStatements.S_oeis_a378311
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

-- Credit: @munichconnection

open SimpleGraph

namespace LadderCut

variable {V L : Type*}

def pairEdge (p : V × V) : Sym2 V := s(p.1, p.2)

def graph (e : L → V × V) (K : Set L) : SimpleGraph V :=
  fromEdgeSet (pairEdge ∘ e '' K)

noncomputable def cyclicComponents (G : SimpleGraph V) : ℕ :=
  {C : G.ConnectedComponent | ¬ (G.induce C.supp).IsAcyclic}.ncard

theorem edge_adj {e : L → V × V} {K : Set L}
    (hne : ∀ l, (e l).1 ≠ (e l).2) {l : L} (hl : l ∈ K) :
    (graph e K).Adj (e l).1 (e l).2 := by
  exact ⟨⟨l, hl, rfl⟩, hne l⟩

theorem adj_has_label {e : L → V × V} {K : Set L} {a b : V}
    (h : (graph e K).Adj a b) :
    ∃ l ∈ K, ((e l).1 = a ∧ (e l).2 = b) ∨ ((e l).1 = b ∧ (e l).2 = a) := by
  obtain ⟨l, hl, he⟩ := h.1
  have ho : e l = (a, b) ∨ e l = (b, a) :=
    (@Sym2.mk_eq_mk_iff V (e l) (a, b)).mp he
  exact ⟨l, hl, by simpa only [Prod.ext_iff] using ho⟩

theorem sub_reach {G H : SimpleGraph V}
    (hadj : ∀ ⦃a b⦄, G.Adj a b → H.Reachable a b) {a b : V}
    (h : G.Reachable a b) : H.Reachable a b := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact Reachable.refl _
  | cons h _ ih => exact (hadj h).trans ih

def componentsEquiv {G H : SimpleGraph V}
    (h : ∀ a b, G.Reachable a b ↔ H.Reachable a b) : G.ConnectedComponent ≃ H.ConnectedComponent where
  toFun := Quot.map id fun a b hab => (h a b).mp hab
  invFun := Quot.map id fun a b hab => (h a b).mpr hab
  left_inv := fun C => C.ind fun _ => rfl
  right_inv := fun C => C.ind fun _ => rfl

theorem component_support_eq {G H : SimpleGraph V}
    (h : ∀ a b, G.Reachable a b ↔ H.Reachable a b) (C : G.ConnectedComponent) :
    C.supp = (componentsEquiv h C).supp := by
  induction C using ConnectedComponent.ind with
  | h v =>
    ext w
    change (w ∈ (G.connectedComponentMk v).supp) ↔ w ∈ (H.connectedComponentMk v).supp
    simpa only [ConnectedComponent.mem_supp_iff, ConnectedComponent.eq] using h w v

noncomputable def componentEdges {e : L → V × V} {K : Set L}
    (hne : ∀ l, (e l).1 ≠ (e l).2) (hinj : Function.Injective (pairEdge ∘ e))
    (C : (graph e K).ConnectedComponent) :
    {l : L // l ∈ K ∧ (e l).1 ∈ C.supp} ≃ (C.toSimpleGraph).edgeSet := by
  let f : {l : L // l ∈ K ∧ (e l).1 ∈ C.supp} → (C.toSimpleGraph).edgeSet := fun l =>
    let a : C := ⟨(e l).1, l.2.2⟩
    let b : C := ⟨(e l).2, C.mem_supp_of_adj_mem_supp l.2.2 (edge_adj hne l.2.1)⟩
    ⟨s(a, b), (mem_edgeSet _).mpr (edge_adj hne l.2.1)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro l m h
    apply Subtype.ext
    apply hinj
    exact congrArg (fun x : (C.toSimpleGraph).edgeSet => (x.val.map (fun v : C => v.val))) h
  · rintro ⟨x, hx⟩
    induction x using Sym2.ind with
    | h u v =>
      have ha : (graph e K).Adj u.val v.val := (mem_edgeSet _).mp hx
      obtain ⟨l, hl, h | h⟩ := adj_has_label ha
      · refine ⟨⟨l, hl, h.1.symm ▸ u.2⟩, Subtype.ext ?_⟩
        change s((⟨(e l).1, _⟩ : C), (⟨(e l).2, _⟩ : C)) = s(u, v)
        congr 1 <;> exact Subtype.ext (by first | exact h.1 | exact h.2)
      · refine ⟨⟨l, hl, h.1.symm ▸ v.2⟩, Subtype.ext ?_⟩
        change s((⟨(e l).1, _⟩ : C), (⟨(e l).2, _⟩ : C)) = s(u, v)
        rw [Sym2.eq_swap]
        congr 1 <;> exact Subtype.ext (by first | exact h.1 | exact h.2)

theorem cyclic_iff_card [Finite V] {G : SimpleGraph V} (C : G.ConnectedComponent) :
    (¬ (G.induce C.supp).IsAcyclic) ↔
      Nat.card (C.toSimpleGraph).edgeSet + 1 ≠ Nat.card C := by
  have hc : C.toSimpleGraph.Connected := C.connected_toSimpleGraph
  change (¬ C.toSimpleGraph.IsAcyclic) ↔ _
  have h : C.toSimpleGraph.IsAcyclic ↔
      Nat.card (C.toSimpleGraph).edgeSet + 1 = Nat.card C := by
    exact ⟨fun ha => (isTree_iff_connected_and_card.mp ⟨hc, ha⟩).2,
      fun hn => (isTree_iff_connected_and_card.mpr ⟨hc, hn⟩).isAcyclic⟩
  exact not_congr h

theorem edgeSwitch [Finite V] {e f : L → V × V} {K : Set L}
    (hne : ∀ l, (e l).1 ≠ (e l).2) (hnf : ∀ l, (f l).1 ≠ (f l).2)
    (hie : Function.Injective (pairEdge ∘ e)) (hif : Function.Injective (pairEdge ∘ f))
    (hfirst : ∀ l, (e l).1 = (f l).1)
    (he : ∀ l ∈ K, (graph e K).Reachable (e l).2 (f l).2)
    (hf : ∀ l ∈ K, (graph f K).Reachable (e l).2 (f l).2) :
    cyclicComponents (graph e K) = cyclicComponents (graph f K) := by
  let G := graph e K
  let H := graph f K
  have hes : ∀ ⦃a b⦄, G.Adj a b → H.Reachable a b := by
    intro a b hab
    obtain ⟨l, hl, h | h⟩ := adj_has_label hab
    · rw [← h.1, ← h.2, hfirst l]
      exact (edge_adj hnf hl).reachable.trans (hf l hl).symm
    · rw [← h.1, ← h.2, hfirst l]
      exact ((edge_adj hnf hl).reachable.trans (hf l hl).symm).symm
  have hfs : ∀ ⦃a b⦄, H.Adj a b → G.Reachable a b := by
    intro a b hab
    obtain ⟨l, hl, h | h⟩ := adj_has_label hab
    · rw [← h.1, ← h.2, ← hfirst l]
      exact (edge_adj hne hl).reachable.trans (he l hl)
    · rw [← h.1, ← h.2, ← hfirst l]
      exact ((edge_adj hne hl).reachable.trans (he l hl)).symm
  have hh (a b : V) : G.Reachable a b ↔ H.Reachable a b :=
    ⟨sub_reach hes, sub_reach hfs⟩
  let F : G.ConnectedComponent ≃ H.ConnectedComponent := componentsEquiv hh
  have hcyc (C : G.ConnectedComponent) :
      (¬ (G.induce C.supp).IsAcyclic) ↔ ¬ (H.induce (F C).supp).IsAcyclic := by
    have hs : C.supp = (F C).supp := component_support_eq hh C
    have hv : Nat.card C = Nat.card (F C) := by change Nat.card C.supp = Nat.card (F C).supp; rw [hs]
    have hlabels : {l : L | l ∈ K ∧ (e l).1 ∈ C.supp} =
        {l : L | l ∈ K ∧ (f l).1 ∈ (F C).supp} := by
      ext l
      simp only [Set.mem_ofPred_eq, hfirst l, hs]
    have hc : Nat.card C.toSimpleGraph.edgeSet = Nat.card (F C).toSimpleGraph.edgeSet := by
      rw [← Nat.card_congr (componentEdges hne hie C), ← Nat.card_congr (componentEdges hnf hif (F C))]
      change Nat.card {l : L | _} = Nat.card {l : L | _}
      rw [hlabels]
    rw [cyclic_iff_card, cyclic_iff_card, hv, hc]
  unfold cyclicComponents
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (F.subtypeEquiv hcyc)

theorem cyclicComponents_iso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (φ : G ≃g H) : cyclicComponents G = cyclicComponents H := by
  unfold cyclicComponents
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  apply Nat.card_congr (φ.connectedComponentEquiv.subtypeEquiv _)
  intro C
  let ψ : C.toSimpleGraph ≃g (φ.connectedComponentEquiv C).toSimpleGraph :=
    { toEquiv := C.isoEquivSupp φ, map_rel_iff' := fun {a b} => φ.map_rel_iff }
  exact not_congr ψ.isAcyclic_iff

def graphRelabel {W M : Type*} {e : L → V × V} {f : M → W × W}
    (P : V ≃ W) (Q : L ≃ M) (K : Set L)
    (hne : ∀ l, (e l).1 ≠ (e l).2) (hnf : ∀ l, (f l).1 ≠ (f l).2)
    (h : ∀ l, (P (e l).1, P (e l).2) = f (Q l)) :
    graph e K ≃g graph f (Q '' K) where
  toEquiv := P
  map_rel_iff' := by
    intro a b
    constructor
    · intro hab
      obtain ⟨_, ⟨l, hl, rfl⟩, hlab | hlab⟩ := adj_has_label hab
      · have ha : (e l).1 = a := P.injective ((congrArg Prod.fst (h l)).trans hlab.1)
        have hb : (e l).2 = b := P.injective ((congrArg Prod.snd (h l)).trans hlab.2)
        simpa only [ha, hb] using edge_adj hne hl
      · have ha : (e l).1 = b := P.injective ((congrArg Prod.fst (h l)).trans hlab.1)
        have hb : (e l).2 = a := P.injective ((congrArg Prod.snd (h l)).trans hlab.2)
        simpa only [ha, hb] using (edge_adj hne hl).symm
    · intro hab
      obtain ⟨l, hl, hlab | hlab⟩ := adj_has_label hab
      · have ha : (f (Q l)).1 = P a := (congrArg Prod.fst (h l)).symm.trans (congrArg P hlab.1)
        have hb : (f (Q l)).2 = P b := (congrArg Prod.snd (h l)).symm.trans (congrArg P hlab.2)
        simpa only [ha, hb] using edge_adj hnf (K := Q '' K) (l := Q l) ⟨l, hl, rfl⟩
      · have ha : (f (Q l)).1 = P b := (congrArg Prod.fst (h l)).symm.trans (congrArg P hlab.1)
        have hb : (f (Q l)).2 = P a := (congrArg Prod.snd (h l)).symm.trans (congrArg P hlab.2)
        simpa only [ha, hb] using (edge_adj hnf (K := Q '' K) (l := Q l) ⟨l, hl, rfl⟩).symm

end LadderCut


open SimpleGraph

namespace LadderCut

variable {V L : Type*}

noncomputable def cutCount (G : SimpleGraph V) : ℕ :=
  {F : Set (Sym2 V) | F ⊆ G.edgeSet ∧ 2 ≤ cyclicComponents (G.deleteEdges F)}.ncard

noncomputable def goodCount (e : L → V × V) : ℕ :=
  {K : Set L | 2 ≤ cyclicComponents (graph e K)}.ncard

theorem edgeSet_graph {e : L → V × V} {K : Set L}
    (hne : ∀ l, (e l).1 ≠ (e l).2) : (graph e K).edgeSet = (pairEdge ∘ e) '' K := by
  ext x
  induction x using Sym2.ind with
  | h u v =>
    rw [mem_edgeSet, graph, fromEdgeSet_adj]
    refine ⟨And.left, ?_⟩
    intro h
    refine ⟨h, ?_⟩
    obtain ⟨l, _, hl⟩ := h
    have hh := (@Sym2.mk_eq_mk_iff V (e l) (u, v)).mp hl
    rintro rfl
    rcases hh with hh | hh <;> exact hne l ((congrArg Prod.fst hh).trans (congrArg Prod.snd hh).symm)

theorem graph_deleteEdges {e : L → V × V} (hne : ∀ l, (e l).1 ≠ (e l).2)
    (F : Set (Sym2 V)) : (graph e Set.univ).deleteEdges F = graph e {l | pairEdge (e l) ∉ F} := by
  apply edgeSet_injective
  rw [edgeSet_deleteEdges, edgeSet_graph hne, edgeSet_graph hne]
  ext x
  constructor
  · rintro ⟨⟨l, _, rfl⟩, hl⟩
    exact ⟨l, hl, rfl⟩
  · rintro ⟨l, hl, rfl⟩
    exact ⟨⟨l, Set.mem_univ _, rfl⟩, hl⟩

noncomputable def cutsEquiv {e : L → V × V} (hne : ∀ l, (e l).1 ≠ (e l).2)
    (hi : Function.Injective (pairEdge ∘ e)) :
    {F : Set (Sym2 V) // F ⊆ (graph e Set.univ).edgeSet ∧
        2 ≤ cyclicComponents ((graph e Set.univ).deleteEdges F)} ≃
    {K : Set L // 2 ≤ cyclicComponents (graph e K)} where
  toFun F := ⟨{l | pairEdge (e l) ∉ F.val}, by simpa only [graph_deleteEdges hne] using F.prop.2⟩
  invFun K := ⟨(pairEdge ∘ e) '' K.valᶜ, by
    constructor
    · rw [edgeSet_graph hne]
      exact Set.image_mono (Set.subset_univ _)
    · rw [graph_deleteEdges hne]
      have he : {l | pairEdge (e l) ∉ (pairEdge ∘ e) '' K.valᶜ} = K.val := by
        classical
        ext l
        change ¬ (pairEdge ∘ e) l ∈ (pairEdge ∘ e) '' K.valᶜ ↔ l ∈ K.val
        rw [hi.mem_set_image, Set.mem_compl_iff, not_not]
      rw [he]
      exact K.prop⟩
  left_inv F := by
    classical
    apply Subtype.ext
    change (pairEdge ∘ e) '' {l | pairEdge (e l) ∉ F.val}ᶜ = F.val
    ext x
    constructor
    · rintro ⟨l, hl, rfl⟩
      exact not_not.mp hl
    · intro hx
      have hs := F.prop.1 hx
      rw [edgeSet_graph hne] at hs
      obtain ⟨l, _, rfl⟩ := hs
      exact ⟨l, fun h => h hx, rfl⟩
  right_inv K := by
    classical
    apply Subtype.ext
    ext l
    change ¬ (pairEdge ∘ e) l ∈ (pairEdge ∘ e) '' K.valᶜ ↔ l ∈ K.val
    rw [hi.mem_set_image, Set.mem_compl_iff, not_not]

theorem cutCount_eq_goodCount {e : L → V × V} (hne : ∀ l, (e l).1 ≠ (e l).2)
    (hi : Function.Injective (pairEdge ∘ e)) : cutCount (graph e Set.univ) = goodCount e := by
  unfold cutCount goodCount
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr (cutsEquiv hne hi)

def mapEndpoints {W : Type*} (P : V ≃ W) (e : L → V × V) (l : L) : W × W :=
  (P (e l).1, P (e l).2)

theorem mapEndpoints_ne {W : Type*} (P : V ≃ W) {e : L → V × V}
    (h : ∀ l, (e l).1 ≠ (e l).2) : ∀ l, (mapEndpoints P e l).1 ≠ (mapEndpoints P e l).2 :=
  fun l he => h l (P.injective he)

theorem mapEndpoints_injective {W : Type*} (P : V ≃ W) {e : L → V × V}
    (h : Function.Injective (pairEdge ∘ e)) : Function.Injective (pairEdge ∘ mapEndpoints P e) := by
  intro l m hm
  have he := congrArg (Sym2.map P.symm) hm
  apply h
  simpa [mapEndpoints, pairEdge, Function.comp_def] using he

theorem mapEndpoints_cyclic {W : Type*} (P : V ≃ W) {e : L → V × V}
    (hne : ∀ l, (e l).1 ≠ (e l).2) (K : Set L) :
      cyclicComponents (graph e K) = cyclicComponents (graph (mapEndpoints P e) K) := by
  have h := graphRelabel (e := e) (f := mapEndpoints P e) P (Equiv.refl L) K hne
    (mapEndpoints_ne P hne) (fun _ => rfl)
  exact cyclicComponents_iso (by simpa using h)

theorem mapEndpoints_goodCount {W : Type*} (P : V ≃ W) {e : L → V × V}
    (hne : ∀ l, (e l).1 ≠ (e l).2) : goodCount (mapEndpoints P e) = goodCount e := by
  unfold goodCount
  congr 1
  ext K
  change (2 ≤ cyclicComponents (graph (mapEndpoints P e) K)) ↔ 2 ≤ cyclicComponents (graph e K)
  rw [mapEndpoints_cyclic P hne K]

end LadderCut


open SimpleGraph

namespace LadderCut

variable {V : Type*} [Finite V] {G A : SimpleGraph V}

theorem cycle_neighborhood {a : V} {p : G.Walk a a} (hp : p.IsCycle)
    (hle : G ≤ A) (hcap : ∀ v, (A.neighborSet v).ncard ≤ 2) {u v : V}
    (hu : u ∈ p.support) (hv : A.Adj u v) : p.toSubgraph.Adj u v := by
  have hsub : p.toSubgraph.neighborSet u ⊆ A.neighborSet u :=
    fun _ h => hle h.adj_sub
  have hc : (p.toSubgraph.neighborSet u).ncard = 2 := hp.ncard_neighborSet_toSubgraph_eq_two hu
  have he := Set.eq_of_subset_of_ncard_le hsub (by rw [hc]; exact hcap u)
  change v ∈ p.toSubgraph.neighborSet u
  rw [he]
  exact hv

theorem ambient_of_cycle (hle : G ≤ A) (hcap : ∀ v, (A.neighborSet v).ncard ≤ 2)
    (C : G.ConnectedComponent) (hC : ¬ C.toSimpleGraph.IsAcyclic) :
    C.supp = (C.map (Hom.ofLE hle)).supp ∧
      ∀ ⦃u v : V⦄, u ∈ C.supp → A.Adj u v → G.Adj u v := by
  classical
  unfold IsAcyclic at hC
  push Not at hC
  obtain ⟨a, p, hp⟩ := hC
  let q := p.map C.toSimpleGraph_hom
  have hq : q.IsCycle := (Walk.isCycle_map_iff_of_injective Subtype.val_injective).mpr hp
  have hmem {u : V} (hu : u ∈ q.support) : u ∈ C.supp := by
    simp only [q, Walk.support_map] at hu
    obtain ⟨u', _, rfl⟩ := List.mem_map.mp hu
    exact u'.2
  have hstep {u v : V} (hu : u ∈ q.support) (hadj : A.Adj u v) : v ∈ q.support :=
    q.mem_verts_toSubgraph.mp (q.toSubgraph.edge_vert (cycle_neighborhood hq hle hcap hu hadj).symm)
  have hclosed {u v : V} (w : A.Walk u v) (hu : u ∈ q.support) : v ∈ q.support := by
    induction w with
    | nil => exact hu
    | cons h _ ih => exact ih (hstep hu h)
  have hCa : G.connectedComponentMk a.val = C := a.2
  have hAa : A.connectedComponentMk a.val = C.map (Hom.ofLE hle) := by
    exact congrArg (ConnectedComponent.map (Hom.ofLE hle)) hCa
  have hs : C.supp = (C.map (Hom.ofLE hle)).supp := by
    refine Set.Subset.antisymm ?_ ?_
    · intro u hu
      have hr := C.reachable_of_mem_supp hu a.2
      exact (ConnectedComponent.sound (hr.mono hle)).trans hAa
    · intro u hu
      have hr : A.Reachable a.val u := (C.map (Hom.ofLE hle)).reachable_of_mem_supp (by rw [← hAa]; rfl) hu
      obtain ⟨w⟩ := hr
      exact hmem (hclosed w q.start_mem_support)
  refine ⟨hs, ?_⟩
  intro u v hu huv
  rw [hs] at hu
  have hr : A.Reachable a.val u := (C.map (Hom.ofLE hle)).reachable_of_mem_supp (by rw [← hAa]; rfl) hu
  obtain ⟨w⟩ := hr
  exact (cycle_neighborhood hq hle hcap (hclosed w q.start_mem_support) huv).adj_sub

def cyclicEmbedding (hle : G ≤ A) (hcap : ∀ v, (A.neighborSet v).ncard ≤ 2) :
    {C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsAcyclic} ↪ A.ConnectedComponent where
  toFun C := C.val.map (Hom.ofLE hle)
  inj' := by
    intro C D h
    change C.val.map (Hom.ofLE hle) = D.val.map (Hom.ofLE hle) at h
    apply Subtype.ext
    apply ConnectedComponent.supp_injective
    rw [(ambient_of_cycle hle hcap C.val C.prop).1, (ambient_of_cycle hle hcap D.val D.prop).1, h]

theorem cyclic_le_ambient (hle : G ≤ A) (hcap : ∀ v, (A.neighborSet v).ncard ≤ 2) :
    cyclicComponents G ≤ Nat.card A.ConnectedComponent := by
  exact Nat.card_le_card_of_injective _ (cyclicEmbedding hle hcap).injective

theorem all_components_cyclic_forces_full (hle : G ≤ A) (hcap : ∀ v, (A.neighborSet v).ncard ≤ 2)
    (hcount : Nat.card A.ConnectedComponent ≤ cyclicComponents G) : G = A := by
  classical
  let e := cyclicEmbedding hle hcap
  have hs : Function.Surjective e := by
    letI := Fintype.ofFinite A.ConnectedComponent
    letI := Fintype.ofFinite {C : G.ConnectedComponent // ¬ C.toSimpleGraph.IsAcyclic}
    apply (Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective, ?_⟩ |>.surjective
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
    change cyclicComponents G = Nat.card A.ConnectedComponent
    exact le_antisymm (cyclic_le_ambient hle hcap) hcount
  apply le_antisymm hle
  intro u v h
  obtain ⟨C, hC⟩ := hs (A.connectedComponentMk u)
  have he := (ambient_of_cycle hle hcap C.val C.prop)
  exact he.2 (by rw [he.1, show C.val.map (Hom.ofLE hle) = A.connectedComponentMk u from hC]; rfl) h

end LadderCut


open SimpleGraph

namespace LadderCut

abbrev Vertex (n : ℕ) := ZMod n × ZMod 2
abbrev Label (n : ℕ) := ZMod n ⊕ Vertex n

def endpoints {n : ℕ} (twist : ZMod n → ZMod 2) : Label n → Vertex n × Vertex n
  | .inl i => ((i, 0), (i, 1))
  | .inr (i, b) => ((i, b), (i + 1, b + twist i))

def ladder {n : ℕ} (twist : ZMod n → ZMod 2) (K : Set (Label n)) : SimpleGraph (Vertex n) :=
  graph (endpoints twist) K

def seam {n : ℕ} (j i : ZMod n) : ZMod 2 := if i + 1 = j then 1 else 0

theorem smallCast_ne_zero {n k : ℕ} (hk : k ≠ 0) (hn : k < n) : (k : ZMod n) ≠ 0 := by
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hn, ZMod.val_zero] at hv
  exact hk hv

theorem step_ne {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 ≠ i := by
  intro h
  have hzero : (1 : ZMod n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  exact smallCast_ne_zero (n := n) (k := 1) (by decide) (by omega) (by simpa using hzero)

theorem step_two_ne {n : ℕ} (hn : 3 ≤ n) (i : ZMod n) : i + 1 + 1 ≠ i := by
  intro h
  have hh : i + (2 : ZMod n) = i := by simpa only [add_assoc, one_add_one_eq_two] using h
  have hzero : (2 : ZMod n) = 0 := add_left_cancel (hh.trans (add_zero i).symm)
  exact smallCast_ne_zero (n := n) (k := 2) (by decide) (by omega) (by simpa using hzero)

theorem endpoints_ne {n : ℕ} (hn : 3 ≤ n) (twist : ZMod n → ZMod 2) (l : Label n) :
    (endpoints twist l).1 ≠ (endpoints twist l).2 := by
  cases l with
  | inl i =>
    intro h
    exact zero_ne_one (congrArg Prod.snd h)
  | inr p =>
    exact fun h => step_ne hn p.1 (congrArg Prod.fst h).symm

theorem edge_injective {n : ℕ} (hn : 3 ≤ n) (twist : ZMod n → ZMod 2) :
    Function.Injective (pairEdge ∘ endpoints twist) := by
  intro l m h
  have hh := (@Sym2.mk_eq_mk_iff (Vertex n) (endpoints twist l) (endpoints twist m)).mp h
  rcases l with i | ⟨i, b⟩ <;> rcases m with j | ⟨j, c⟩ <;>
    rcases hh with hh | hh
  · exact congrArg Sum.inl (congrArg (fun p : Vertex n × Vertex n => p.1.1) hh)
  · exact False.elim (zero_ne_one (congrArg (fun p : Vertex n × Vertex n => p.1.2) hh))
  · have hi : i = j := congrArg (fun p : Vertex n × Vertex n => p.1.1) hh
    have hj : i = j + 1 := congrArg (fun p : Vertex n × Vertex n => p.2.1) hh
    exact False.elim (step_ne hn j (hj.symm.trans hi))
  · have hi : i = j + 1 := congrArg (fun p : Vertex n × Vertex n => p.1.1) hh
    have hj : i = j := congrArg (fun p : Vertex n × Vertex n => p.2.1) hh
    exact False.elim (step_ne hn j (hi.symm.trans hj))
  · have hi : i = j := congrArg (fun p : Vertex n × Vertex n => p.1.1) hh
    have hj : i + 1 = j := congrArg (fun p : Vertex n × Vertex n => p.2.1) hh
    exact False.elim (step_ne hn i (hj.trans hi.symm))
  · have hi : i = j := congrArg (fun p : Vertex n × Vertex n => p.1.1) hh
    have hj : i + 1 = j := congrArg (fun p : Vertex n × Vertex n => p.2.1) hh
    exact False.elim (step_ne hn i (hj.trans hi.symm))
  · exact congrArg Sum.inr (congrArg Prod.fst hh)
  · have hi : i = j + 1 := congrArg (fun p : Vertex n × Vertex n => p.1.1) hh
    have hj : i + 1 = j := congrArg (fun p : Vertex n × Vertex n => p.2.1) hh
    exact False.elim (step_two_ne hn i ((congrArg (· + 1) hj).trans hi.symm))

theorem rung_reachable {n : ℕ} (hn : 3 ≤ n) (t : ZMod n → ZMod 2)
    {K : Set (Label n)} {j : ZMod n} (hj : Sum.inl j ∈ K) (a b : ZMod 2) :
    (ladder t K).Reachable (j, a) (j, b) := by
  have e := (edge_adj (endpoints_ne hn t) hj).reachable
  fin_cases a <;> fin_cases b
  · exact Reachable.refl _
  · exact e
  · exact e.symm
  · exact Reachable.refl _

theorem switch_at_rung {n : ℕ} (hn : 3 ≤ n) {K : Set (Label n)}
    {j : ZMod n} (hj : Sum.inl j ∈ K) :
    cyclicComponents (ladder (fun _ => 0) K) = cyclicComponents (ladder (seam j) K) := by
  letI : NeZero n := ⟨by omega⟩
  apply edgeSwitch (endpoints_ne hn _) (endpoints_ne hn _) (edge_injective hn _) (edge_injective hn _)
  · intro l
    cases l with
    | inl i => rfl
    | inr p => cases p; rfl
  all_goals
    rintro (i | ⟨i, b⟩) _
    · exact Reachable.refl _
    rw [show (endpoints (fun _ => 0) (.inr (i, b))).2 = (i + 1, b) by simp [endpoints]]
    by_cases h : i + 1 = j
    · simp only [endpoints, seam, if_pos h, h]
      exact rung_reachable hn _ hj _ _
    · simp [endpoints, seam, h, Reachable.refl]

def phase {n : ℕ} (j i : ZMod n) : ZMod 2 := if i.val < j.val then 1 else 0

theorem two_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> decide

theorem two_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem phase_moves_seam {n : ℕ} (hn : 3 ≤ n) (j i : ZMod n) :
    seam j i + phase j i + phase j (i + 1) = seam 0 i := by
  letI : NeZero n := ⟨by omega⟩
  have ho : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
  have hi := ZMod.val_lt i
  have hj := ZMod.val_lt j
  by_cases hw : i + 1 = 0
  · have hh : n ≤ i.val + 1 := by
      by_contra! h
      have hv : (i + 1).val = i.val + 1 := by rw [ZMod.val_add, ho, Nat.mod_eq_of_lt h]
      rw [hw, ZMod.val_zero] at hv
      omega
    rcases eq_or_ne j 0 with rfl | hjz
    · simp [phase, hw, ZMod.val_zero]
    · have hp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hjz ((ZMod.val_eq_zero j).mp h))
      simp [phase, seam, hw, hjz.symm, show ¬ i.val < j.val by omega, ZMod.val_zero, hp]
  · have hl : i.val + 1 < n := by
      by_contra! h
      have he : i.val + 1 = n := by omega
      apply hw
      apply (ZMod.val_eq_zero _).mp
      rw [ZMod.val_add, ho, he, Nat.mod_self]
    have hv : (i + 1).val = i.val + 1 := by rw [ZMod.val_add, ho, Nat.mod_eq_of_lt hl]
    by_cases h : i + 1 = j
    · have hjv : j.val = i.val + 1 := (congrArg ZMod.val h).symm.trans hv
      have hjz : j ≠ 0 := fun h' => hw (h.trans h')
      simp [seam, h, hjz, phase, hjv, two_add_self]
    · have hne : i.val + 1 ≠ j.val := fun he => h (ZMod.val_injective n (hv.trans he))
      by_cases hp : i.val < j.val
      · have hp' : i.val + 1 < j.val := by omega
        simp [seam, hw, h, phase, hv, hp, hp', two_add_self]
      · have hp' : ¬ i.val + 1 < j.val := by omega
        simp [seam, hw, h, phase, hv, hp, hp']

def swapRows {n : ℕ} (s : ZMod n → ZMod 2) : Vertex n ≃ Vertex n where
  toFun p := (p.1, p.2 + s p.1)
  invFun p := (p.1, p.2 + s p.1)
  left_inv p := by simp [add_assoc, two_add_self]
  right_inv p := by simp [add_assoc, two_add_self]

def swapLabels {n : ℕ} (s : ZMod n → ZMod 2) : Label n ≃ Label n :=
  Equiv.sumCongr (Equiv.refl _) (swapRows s)

theorem reroute {n : ℕ} (hn : 3 ≤ n) (j : ZMod n) (K : Set (Label n)) :
    cyclicComponents (ladder (seam j) K) =
      cyclicComponents (ladder (seam 0) (swapLabels (phase j) '' K)) := by
  -- The rung labels are undirected. Reverse the chosen orientation of precisely the flipped rungs.
  let e : Label n → Vertex n × Vertex n := fun l =>
    match l with
    | .inl i => if phase j i = 0 then endpoints (seam j) l else (endpoints (seam j) l).swap
    | .inr _ => endpoints (seam j) l
  have he (l : Label n) : pairEdge (e l) = pairEdge (endpoints (seam j) l) := by
    cases l with
    | inl i => by_cases h : phase j i = 0 <;> simp [e, h, endpoints, pairEdge, Sym2.eq_swap]
    | inr p => rfl
  have hgraph : graph e K = ladder (seam j) K := by
    simp only [ladder, graph]
    rw [show pairEdge ∘ e = pairEdge ∘ endpoints (seam j) from funext he]
  rw [← hgraph]
  apply cyclicComponents_iso
  apply graphRelabel (swapRows (phase j)) (swapLabels (phase j)) K
  · intro l
    cases l with
    | inl i =>
      dsimp [e]
      by_cases h : phase j i = 0
      · simpa [h] using endpoints_ne hn (seam j) (.inl i)
      · simpa [h] using (endpoints_ne hn (seam j) (.inl i)).symm
    | inr p => exact endpoints_ne hn _ (.inr p)
  · exact endpoints_ne hn _
  · rintro (i | ⟨i, b⟩)
    · rcases two_cases (phase j i) with h | h <;>
        simp [swapLabels, swapRows, e, endpoints, h] <;> decide
    · have hphase := phase_moves_seam hn j i
      have hsum : b + seam j i + phase j (i + 1) = b + phase j i + seam 0 i := by
        rw [← hphase]
        calc
          _ = b + (phase j i + phase j i) + (seam j i + phase j (i + 1)) := by
            simp [two_add_self, add_assoc]
          _ = _ := by ac_rfl
      simp [swapRows, swapLabels, e, endpoints, hsum]

theorem reroute_mem_rung {n : ℕ} (s : ZMod n → ZMod 2) (K : Set (Label n)) (i : ZMod n) :
    Sum.inl i ∈ swapLabels s '' K ↔ Sum.inl i ∈ K := by
  have hfix : swapLabels s (Sum.inl i) = Sum.inl i := rfl
  rw [← hfix]
  exact (swapLabels s).injective.mem_set_image

theorem swapLabels_involutive {n : ℕ} (s : ZMod n → ZMod 2) :
    Function.Involutive (swapLabels s) := by
  rintro (i | p)
  · rfl
  · exact congrArg Sum.inr ((swapRows s).left_inv p)

def rungIndices {n : ℕ} (K : Set (Label n)) : Set (ZMod n) := Sum.inl ⁻¹' K

noncomputable def pivot {n : ℕ} (rungs : Set (ZMod n)) : ZMod n := by
  classical
  exact if h : rungs.Nonempty then h.choose else 0

theorem pivot_mem {n : ℕ} {S : Set (ZMod n)} (h : S.Nonempty) : pivot S ∈ S := by
  classical
  simpa only [pivot, dif_pos h] using h.choose_spec

noncomputable def transport {n : ℕ} (K : Set (Label n)) : Set (Label n) :=
  swapLabels (phase (pivot (rungIndices K))) '' K

theorem transport_rungIndices {n : ℕ} (K : Set (Label n)) :
    rungIndices (transport K) = rungIndices K := by
  ext i
  exact reroute_mem_rung _ _ i

theorem transport_involutive {n : ℕ} : Function.Involutive (@transport n) := by
  intro K
  have hr := transport_rungIndices K
  let s := phase (pivot (rungIndices K))
  have h : transport (transport K) = swapLabels s '' (swapLabels s '' K) := by
    calc
      transport (transport K) = swapLabels s '' transport K := by
        change swapLabels (phase (pivot (rungIndices (transport K)))) '' transport K = swapLabels s '' transport K
        rw [hr]
      _ = _ := rfl
  rw [h, Set.image_image]
  have hid : (fun x => swapLabels s (swapLabels s x)) = id := funext (swapLabels_involutive s)
  rw [hid, Set.image_id]

theorem transport_cyclic {n : ℕ} (hn : 3 ≤ n) {K : Set (Label n)} (h : (rungIndices K).Nonempty) :
    cyclicComponents (ladder (fun _ => 0) K) = cyclicComponents (ladder (seam 0) (transport K)) := by
  let j := pivot (rungIndices K)
  have hj : Sum.inl j ∈ K := pivot_mem h
  exact (switch_at_rung hn hj).trans (reroute hn j K)

theorem cuts_with_rungs_eq {n : ℕ} (hn : 3 ≤ n) :
    {K : Set (Label n) | (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (fun _ => 0) K)}.ncard =
    {K : Set (Label n) | (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (seam 0) K)}.ncard := by
  let T : Set (Label n) ≃ Set (Label n) :=
    ⟨transport, transport, transport_involutive, transport_involutive⟩
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  apply Nat.card_congr (T.subtypeEquiv _)
  intro K
  change ((rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (fun _ => 0) K)) ↔
    ((rungIndices (transport K)).Nonempty ∧ 2 ≤ cyclicComponents (ladder (seam 0) (transport K)))
  rw [transport_rungIndices]
  constructor
  · intro ⟨h, hc⟩
    exact ⟨h, (transport_cyclic hn h) ▸ hc⟩
  · intro ⟨h, hc⟩
    exact ⟨h, (transport_cyclic hn h).symm ▸ hc⟩

end LadderCut


open SimpleGraph

namespace LadderCut

def mobCoord (n : ℕ) [NeZero n] [NeZero (2 * n)] : Vertex n ≃ ZMod (2 * n) :=
  (Equiv.prodComm _ _).trans
    ((Equiv.prodCongr (ZMod.finEquiv 2).toEquiv.symm (ZMod.finEquiv n).toEquiv.symm).trans
      (finProdFinEquiv.trans (ZMod.finEquiv (2 * n)).toEquiv))

theorem val_mobCoord {n : ℕ} [NeZero n] [NeZero (2 * n)] (i : ZMod n) (b : ZMod 2) :
    (mobCoord n (i, b)).val = i.val + n * b.val := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => rfl

theorem val_step {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : ZMod n) :
    (i + 1).val = (i.val + 1) % n := by
  have ho : (1 : ZMod n).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n := n) (a := 1) (by omega)
  rw [ZMod.val_add, ho]

theorem mobCoord_rail {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) (i : ZMod n) (b : ZMod 2) :
    mobCoord n (i + 1, b + seam 0 i) = mobCoord n (i, b) + 1 := by
  apply ZMod.val_injective _
  have ho : (1 : ZMod (2 * n)).val = 1 := by
    simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (n := 2 * n) (a := 1) (by omega)
  have hb : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have hv := ZMod.val_lt i
  rw [ZMod.val_add, ho, val_mobCoord, val_mobCoord]
  by_cases hw : i + 1 = 0
  · have hn' : i.val + 1 = n := by
      have h := val_step hn i
      rw [hw, ZMod.val_zero] at h
      by_contra! hne
      rw [Nat.mod_eq_of_lt (show i.val + 1 < n by omega)] at h
      omega
    rw [seam, if_pos hw, hw, ZMod.val_zero]
    rcases two_cases b with rfl | rfl
    · simp only [zero_add, hb, h0, mul_zero]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · rw [two_add_self]
      simp only [h0, hb, mul_zero, mul_one, zero_add]
      rw [show i.val + n + 1 = 2 * n by omega, Nat.mod_self]
  · have hn' : i.val + 1 < n := by
      by_contra! hne
      apply hw
      apply (ZMod.val_eq_zero _).mp
      rw [val_step hn, show i.val + 1 = n by omega, Nat.mod_self]
    rw [seam, if_neg hw, add_zero, val_step hn, Nat.mod_eq_of_lt hn']
    rcases two_cases b with rfl | rfl <;> simp only [h0, hb, mul_zero, mul_one]
    all_goals rw [Nat.mod_eq_of_lt (by omega)] <;> omega

theorem mobCoord_rung {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) (i : ZMod n) (b : ZMod 2) :
    mobCoord n (i, b + 1) = mobCoord n (i, b) + (n : ZMod (2 * n)) := by
  apply ZMod.val_injective _
  have hnval := ZMod.val_natCast_of_lt (n := 2 * n) (a := n) (by omega)
  have hb : (1 : ZMod 2).val = 1 := rfl
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have hv := ZMod.val_lt i
  rw [ZMod.val_add, hnval, val_mobCoord, val_mobCoord]
  rcases two_cases b with rfl | rfl
  · simp only [zero_add, hb, h0, mul_one, mul_zero, add_zero]
    rw [Nat.mod_eq_of_lt (by omega)]
  · rw [two_add_self]
    simp only [h0, hb, mul_zero, mul_one, add_zero]
    rw [show i.val + n + n = i.val + (2 * n) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

def rails {n : ℕ} : Set (Label n) := Set.range Sum.inr

theorem no_rungs_iff_subset_rails {n : ℕ} (K : Set (Label n)) :
    ¬ (rungIndices K).Nonempty ↔ K ⊆ rails := by
  constructor
  · intro hn
    rintro (i | v) hv
    · exact (hn ⟨i, hv⟩).elim
    · exact ⟨v, rfl⟩
  · intro h ⟨i, hi⟩
    obtain ⟨v, hv⟩ := h hi
    cases hv

theorem rail_relation {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) :
    graph (mapEndpoints (mobCoord n) (endpoints (seam 0))) (rails : Set (Label n)) =
      fromRel (fun a b : ZMod (2 * n) => b = a + 1) := by
  apply edgeSet_injective
  rw [edgeSet_graph (mapEndpoints_ne _ (endpoints_ne hn _))]
  ext x
  induction x using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, fromRel_adj]
    constructor
    · rintro ⟨_, ⟨⟨i, c⟩, rfl⟩, h⟩
      have he := (@Sym2.mk_eq_mk_iff (ZMod (2 * n))
        (mapEndpoints (mobCoord n) (endpoints (seam 0)) (.inr (i, c))) (a, b)).mp h
      simp only [mapEndpoints, endpoints, Prod.ext_iff, Prod.swap_prod_mk, mobCoord_rail hn] at he
      rcases he with he | he
      · exact ⟨by rw [← he.1, ← he.2]; exact (step_ne (n := 2 * n) (by omega) _).symm,
          Or.inl (he.2.symm.trans (congrArg (· + 1) he.1))⟩
      · exact ⟨by rw [← he.1, ← he.2]; exact step_ne (n := 2 * n) (by omega) _,
          Or.inr (he.2.symm.trans (congrArg (· + 1) he.1))⟩
    · intro h
      rcases h.2 with he | he
      · obtain ⟨⟨i, c⟩, rfl⟩ := (mobCoord n).surjective a
        exact ⟨.inr (i, c), ⟨(i, c), rfl⟩, by simp [pairEdge, mapEndpoints, endpoints, mobCoord_rail hn, he]⟩
      · obtain ⟨⟨i, c⟩, rfl⟩ := (mobCoord n).surjective b
        exact ⟨.inr (i, c), ⟨(i, c), rfl⟩, by simp [pairEdge, mapEndpoints, endpoints, mobCoord_rail hn, he]⟩

theorem full_fromRel {V L : Type*} {e : L → V × V} {R : V → V → Prop}
    (_hne : ∀ l, (e l).1 ≠ (e l).2)
    (hforward : ∀ l, R (e l).1 (e l).2)
    (hbackward : ∀ a b, R a b → ∃ l, pairEdge (e l) = s(a, b)) :
    graph e Set.univ = fromRel R := by
  ext a b
  rw [fromRel_adj]
  constructor
  · intro h
    refine ⟨h.ne, ?_⟩
    obtain ⟨l, _, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ := adj_has_label h
    · exact Or.inl (ha ▸ hb ▸ hforward l)
    · exact Or.inr (ha ▸ hb ▸ hforward l)
  · intro ⟨hne', h⟩
    rcases h with h | h
    · obtain ⟨l, hl⟩ := hbackward a b h
      exact ⟨⟨l, Set.mem_univ _, hl⟩, hne'⟩
    · obtain ⟨l, hl⟩ := hbackward b a h
      exact (show (graph e Set.univ).Adj b a from ⟨⟨l, Set.mem_univ _, hl⟩, hne'.symm⟩).symm

theorem mobius_full {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) :
    graph (mapEndpoints (mobCoord n) (endpoints (seam 0))) Set.univ =
      fromRel (fun a b : ZMod (2 * n) => b = a + 1 ∨ b = a + (n : ZMod (2 * n))) := by
  apply full_fromRel (mapEndpoints_ne _ (endpoints_ne hn _))
  · rintro (i | ⟨i, b⟩)
    · exact Or.inr (by simpa [mapEndpoints, endpoints] using mobCoord_rung hn i 0)
    · exact Or.inl (mobCoord_rail hn i b)
  · intro a b h
    obtain ⟨⟨i, c⟩, rfl⟩ := (mobCoord n).surjective a
    rcases h with h | h
    · refine ⟨.inr (i, c), ?_⟩
      simp [mapEndpoints, endpoints, mobCoord_rail hn, pairEdge, h]
    · rcases two_cases c with rfl | rfl
      · refine ⟨.inl i, ?_⟩
        rw [← mobCoord_rung hn i 0, zero_add] at h
        rw [h]
        rfl
      · refine ⟨.inl i, ?_⟩
        rw [← mobCoord_rung hn i 1, two_add_self] at h
        rw [h]
        exact Sym2.eq_swap

theorem prism_full {n : ℕ} (hn : 3 ≤ n) :
    ladder (n := n) (fun _ => 0) Set.univ =
      fromRel (fun a b : Vertex n => (b.2 = a.2 ∧ b.1 = a.1 + 1) ∨ (b.1 = a.1 ∧ b.2 ≠ a.2)) := by
  apply full_fromRel (endpoints_ne hn _)
  · rintro (i | ⟨i, b⟩)
    · exact Or.inr ⟨rfl, one_ne_zero⟩
    · exact Or.inl ⟨by simp [endpoints], rfl⟩
  · rintro ⟨i, a⟩ ⟨j, b⟩ h
    change (b = a ∧ j = i + 1) ∨ (j = i ∧ b ≠ a) at h
    rcases h with ⟨hb, hj⟩ | ⟨hj, h⟩
    · subst b
      subst j
      exact ⟨.inr (i, a), by simp [endpoints, pairEdge]⟩
    · subst j
      rcases two_cases a with rfl | rfl <;> rcases two_cases b with rfl | rfl
      · exact (h rfl).elim
      · exact ⟨.inl i, rfl⟩
      · exact ⟨.inl i, Sym2.eq_swap⟩
      · exact (h rfl).elim

end LadderCut


open SimpleGraph

namespace LadderCut

theorem rails_adj {n : ℕ} (hn : 3 ≤ n) (t : ZMod n → ZMod 2) (i j : ZMod n) (a b : ZMod 2) :
    (ladder t rails).Adj (i, a) (j, b) ↔
      (j = i + 1 ∧ b = a + t i) ∨ (i = j + 1 ∧ a = b + t j) := by
  constructor
  · intro h
    obtain ⟨_, ⟨⟨k, c⟩, rfl⟩, h⟩ := adj_has_label h
    rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · change (k, c) = (i, a) at h₁
      cases h₁
      obtain ⟨hi, ha⟩ := Prod.mk.inj h₂
      exact Or.inl ⟨hi.symm, ha.symm⟩
    · change (k, c) = (j, b) at h₁
      cases h₁
      obtain ⟨hi, ha⟩ := Prod.mk.inj h₂
      exact Or.inr ⟨hi.symm, ha.symm⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact edge_adj (endpoints_ne hn t) (K := rails) (l := .inr (i, a)) ⟨_, rfl⟩
    · exact (edge_adj (endpoints_ne hn t) (K := rails) (l := .inr (j, b)) ⟨_, rfl⟩).symm

theorem rail_neighbors {n : ℕ} (hn : 3 ≤ n) (t : ZMod n → ZMod 2) (i : ZMod n) (a : ZMod 2) :
    (ladder t rails).neighborSet (i, a) = {(i + 1, a + t i), (i - 1, a - t (i - 1))} := by
  ext ⟨j, b⟩
  rw [mem_neighborSet, rails_adj hn, Set.mem_insert_iff, Set.mem_singleton_iff,
    Prod.ext_iff, Prod.ext_iff]
  constructor
  · rintro (h | ⟨hi, ha⟩)
    · exact Or.inl h
    · have he : j = i - 1 := eq_sub_of_add_eq hi.symm
      exact Or.inr ⟨he, he ▸ eq_sub_of_add_eq ha.symm⟩
  · rintro (h | ⟨rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(sub_add_cancel _ _).symm, (sub_add_cancel _ _).symm⟩

theorem rail_neighbor_count {n : ℕ} (hn : 3 ≤ n) (t : ZMod n → ZMod 2) (v : Vertex n) :
    ((ladder t rails).neighborSet v).ncard = 2 := by
  obtain ⟨i, a⟩ := v
  rw [rail_neighbors hn]
  have h : (i + 1, a + t i) ≠ (i - 1, a - t (i - 1)) := by
    intro he
    have hf := congrArg Prod.fst he
    exact step_two_ne hn i ((congrArg (· + 1) hf).trans (sub_add_cancel _ _))
  exact Set.ncard_eq_two.mpr ⟨_, _, h, rfl⟩

theorem straight_rails_reach {n : ℕ} (hn : 3 ≤ n) (i j : ZMod n) (a b : ZMod 2) :
    (ladder (fun _ => 0) rails).Reachable (i, a) (j, b) ↔ a = b := by
  letI : NeZero n := ⟨by omega⟩
  let A := ladder (n := n) (fun _ => 0) rails
  have hr {u v : Vertex n} (w : A.Walk u v) : u.2 = v.2 := by
    induction w with
    | nil => rfl
    | @cons u v w h _ ih =>
      have adj := (rails_adj hn (fun _ => 0) u.1 v.1 u.2 v.2).mp h
      rcases adj with ⟨_, he⟩ | ⟨_, he⟩
      · exact (by simpa using he.symm : u.2 = v.2).trans ih
      · exact (by simpa using he : u.2 = v.2).trans ih
  constructor
  · rintro ⟨w⟩
    exact hr w
  · rintro rfl
    have hp (k : ℕ) : A.Reachable (0, a) ((k : ZMod n), a) := by
      induction k with
      | zero => simpa only [Nat.cast_zero] using (Reachable.refl (G := A) (0, a))
      | succ k ih =>
        rw [Nat.cast_succ]
        apply ih.trans
        exact ((rails_adj hn (fun _ => 0) _ _ _ _).mpr (Or.inl ⟨rfl, by simp⟩)).reachable
    have hi := hp i.val
    have hj := hp j.val
    rw [ZMod.natCast_zmod_val] at hi hj
    exact hi.symm.trans hj

def straight_rail_components {n : ℕ} (hn : 3 ≤ n) :
    (ladder (n := n) (fun _ => 0) rails).ConnectedComponent ≃ ZMod 2 where
  toFun := Quot.lift (fun v : Vertex n => v.2) (fun u v h => (straight_rails_reach hn u.1 v.1 u.2 v.2).mp h)
  invFun a := (ladder (n := n) (fun _ => 0) rails).connectedComponentMk (0, a)
  left_inv C := C.ind fun v => ConnectedComponent.sound ((straight_rails_reach hn 0 v.1 v.2 v.2).mpr rfl)
  right_inv _ := rfl

theorem rail_cyclic_component {n : ℕ} [NeZero n] (hn : 3 ≤ n) (t : ZMod n → ZMod 2)
    (C : (ladder t rails).ConnectedComponent) : ¬ (C.toSimpleGraph).IsAcyclic := by
  let A := ladder t rails
  have hcycles : A.IsCycles := fun {_} _ => rail_neighbor_count hn t _
  obtain ⟨a, ha⟩ := C.nonempty_supp
  have hna : (A.neighborSet a).Nonempty := Set.nonempty_of_ncard_ne_zero (by rw [rail_neighbor_count hn]; decide)
  obtain ⟨p, hp, hs⟩ := hcycles.exists_cycle_toSubgraph_verts_eq_connectedComponentSupp ha hna
  have hps : ∀ x ∈ p.support, x ∈ C.supp := fun x hx => hs ▸ p.mem_verts_toSubgraph.mpr hx
  let q := p.induce C.supp hps
  let embed := SimpleGraph.Embedding.induce (G := A) C.supp
  have hmap : (q.map embed.toHom).IsCycle := by simpa [q, embed] using hp
  have hq : q.IsCycle := (Walk.isCycle_map_iff_of_injective embed.injective).mp hmap
  exact fun hc => hc q hq

theorem straight_rails_count {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    cyclicComponents (ladder (n := n) (fun _ => 0) rails) = 2 := by
  let A := ladder (n := n) (fun _ => 0) rails
  have h : {C : A.ConnectedComponent | ¬ (A.induce C.supp).IsAcyclic} = Set.univ := by
    ext C
    exact iff_of_true (rail_cyclic_component hn _ C) trivial
  unfold cyclicComponents
  change {C : A.ConnectedComponent | ¬ (A.induce C.supp).IsAcyclic}.ncard = 2
  rw [h, Set.ncard_univ, Nat.card_congr (straight_rail_components hn)]
  simp [Nat.card_eq_fintype_card]

theorem circle_preconnected {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    (fromRel (fun a b : ZMod n => b = a + 1)).Preconnected := by
  let G := fromRel (fun a b : ZMod n => b = a + 1)
  have h (k : ℕ) : G.Reachable 0 (k : ZMod n) := by
    induction k with
    | zero => simpa only [Nat.cast_zero] using (Reachable.refl (G := G) 0)
    | succ k ih =>
      rw [Nat.cast_succ]
      exact ih.trans ((show G.Adj (k : ZMod n) ((k : ZMod n) + 1) from
        ⟨(step_ne hn _).symm, Or.inl rfl⟩).reachable)
  intro a b
  have ha := h a.val
  have hb := h b.val
  rw [ZMod.natCast_zmod_val] at ha hb
  exact ha.symm.trans hb

theorem mobius_rails_components {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) :
    Nat.card (ladder (n := n) (seam 0) rails).ConnectedComponent ≤ 1 := by
  have h := graphRelabel (e := endpoints (n := n) (seam 0))
    (f := mapEndpoints (mobCoord n) (endpoints (seam 0)))
    (mobCoord n) (Equiv.refl _) rails (endpoints_ne hn _)
    (mapEndpoints_ne _ (endpoints_ne hn _)) (fun _ => rfl)
  have hh : (ladder (n := n) (seam 0) rails) ≃g
      fromRel (fun a b : ZMod (2 * n) => b = a + 1) := by
    simpa [ladder, rail_relation hn] using h
  rw [Nat.card_congr hh.connectedComponentEquiv]
  letI := (circle_preconnected (n := 2 * n) (by omega)).subsingleton_connectedComponent
  rw [← Set.ncard_univ]
  exact Set.ncard_le_one_of_subsingleton _

theorem ladder_mono {n : ℕ} (t : ZMod n → ZMod 2) {K K' : Set (Label n)} (h : K ⊆ K') :
    ladder t K ≤ ladder t K' := fromEdgeSet_mono (Set.image_mono h)

theorem ladder_eq_implies_labels_eq {n : ℕ} (hn : 3 ≤ n) (t : ZMod n → ZMod 2) {K K' : Set (Label n)}
    (h : ladder t K = ladder t K') : K = K' := by
  have he := congrArg SimpleGraph.edgeSet h
  change (graph (endpoints t) K).edgeSet = (graph (endpoints t) K').edgeSet at he
  rw [edgeSet_graph (endpoints_ne hn _), edgeSet_graph (endpoints_ne hn _)] at he
  exact (edge_injective hn t).image_injective he

theorem good_straight_no_rungs {n : ℕ} [NeZero n] (hn : 3 ≤ n) :
    {K : Set (Label n) | ¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (fun _ => 0) K)} = {rails} := by
  ext K
  change (¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (fun _ => 0) K)) ↔ K = rails
  constructor
  · intro ⟨h, hc⟩
    have hcard : Nat.card (ladder (n := n) (fun _ => 0) rails).ConnectedComponent = 2 := by
      rw [Nat.card_congr (straight_rail_components hn)]
      simp [Nat.card_eq_fintype_card]
    apply ladder_eq_implies_labels_eq hn (fun _ => 0)
    exact all_components_cyclic_forces_full (ladder_mono _ ((no_rungs_iff_subset_rails K).mp h))
      (fun v => (rail_neighbor_count hn _ v).le) (by rwa [hcard])
  · rintro rfl
    exact ⟨(no_rungs_iff_subset_rails _).mpr (Set.Subset.rfl), (straight_rails_count hn).ge⟩

theorem good_mobius_no_rungs {n : ℕ} [NeZero n] [NeZero (2 * n)] (hn : 3 ≤ n) :
    {K : Set (Label n) | ¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder (seam 0) K)} = ∅ := by
  ext K
  refine iff_false_intro ?_
  rintro ⟨h, hc⟩
  have hle := cyclic_le_ambient (ladder_mono (seam 0) ((no_rungs_iff_subset_rails K).mp h))
      (fun v => (rail_neighbor_count hn _ v).le)
  have := mobius_rails_components hn
  omega

end LadderCut


open SimpleGraph

namespace LadderCut

/-- Separate cyclic cuts by whether the remaining graph contains a rung. -/
theorem partition_count {n : ℕ} [NeZero n] (t : ZMod n → ZMod 2) :
    goodCount (endpoints t) =
      {K : Set (Label n) | (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K)}.ncard +
      {K : Set (Label n) | ¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K)}.ncard := by
  classical
  let A := {K : Set (Label n) | (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K)}
  let B := {K : Set (Label n) | ¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K)}
  change {K : Set (Label n) | 2 ≤ cyclicComponents (ladder t K)}.ncard = A.ncard + B.ncard
  have he : {K : Set (Label n) | 2 ≤ cyclicComponents (ladder t K)} = A ∪ B := by
    ext K
    change (2 ≤ cyclicComponents (ladder t K)) ↔
      ((rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K)) ∨
      (¬ (rungIndices K).Nonempty ∧ 2 ≤ cyclicComponents (ladder t K))
    tauto
  rw [he, Set.ncard_union_eq]
  exact Set.disjoint_left.mpr fun _ hA hB => hB.1 hA.1

theorem labeled_count_difference {n : ℕ} (hn : 3 ≤ n) :
    goodCount (endpoints (n := n) (fun _ => 0)) = goodCount (endpoints (n := n) (seam 0)) + 1 := by
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  rw [partition_count, partition_count, good_straight_no_rungs hn, good_mobius_no_rungs hn,
    Set.ncard_singleton, Set.ncard_empty, add_zero, cuts_with_rungs_eq hn]

end LadderCut

/-!
For each retained set of edges containing a rung, move the seam to that rung. Switching
the incoming rail endpoints there preserves each component and its numbers of vertices
and edges. Swapping rows before the chosen rung moves the seam back to column zero.
The chosen rung depends only on the rung set, which is preserved. The resulting map on
retained edges is an involution. Without rungs, the prism contributes one cyclic cut
(all rails retained), and the Möbius ladder contributes none.
-/

open LadderCut OMA.S_oeis_a378311

theorem OMA.solution : type_of% @OMA.S_oeis_a378311.main := by
  intro n hn
  letI : NeZero n := ⟨by omega⟩
  letI : NeZero (2 * n) := ⟨by omega⟩
  change cutCount (prism n) = cutCount (moebius n) + 1
  have hp : cutCount (prism n) = goodCount (endpoints (n := n) (fun _ => 0)) := by
    have h : ladder (n := n) (fun _ => 0) Set.univ = prism n := prism_full hn
    rw [← h]
    exact cutCount_eq_goodCount (endpoints_ne hn _) (edge_injective hn _)
  have hm : cutCount (moebius n) = goodCount (endpoints (n := n) (seam 0)) := by
    have h : graph (mapEndpoints (mobCoord n) (endpoints (seam 0))) Set.univ = moebius n := mobius_full hn
    rw [← h, cutCount_eq_goodCount (mapEndpoints_ne _ (endpoints_ne hn _))
      (mapEndpoints_injective _ (edge_injective hn _)), mapEndpoints_goodCount _ (endpoints_ne hn _)]
  rw [hp, hm]
  exact labeled_count_difference hn

