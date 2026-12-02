import OMAStatements.S_mo_308423

open OMA.S_mo_308423

namespace OMA.Mo308423

private def arc (u v : Fin 8) : Prop :=
  u ≠ v ∧ ((2 ≤ u.val ∧ u.val < 5 ∧ v.val < 5) ∨
           (2 ≤ v.val ∧ v.val < 5 ∧ u.val < 5) ∨
           (2 ≤ u.val ∧ u.val < 5 ∧ v.val = u.val + 3) ∨
           (2 ≤ v.val ∧ v.val < 5 ∧ u.val = v.val + 3))

private instance arcDec : DecidableRel arc := fun u v => by unfold arc; infer_instance

private def G : SimpleGraph (Fin 8) where
  Adj := arc
  symm := ⟨by intro u v h; unfold arc at *; exact ⟨Ne.symm h.1, by tauto⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private def A : Finset (Fin 8) := {0,1}
private def B : Finset (Fin 8) := {5,6,7}

private def Near (u v : Fin 8) : Prop := u = v ∨ arc u v
private instance nearDec : DecidableRel Near := fun u v => by unfold Near; infer_instance

private def smallConnected (U : Finset (Fin 8)) : Prop :=
  ∃ r ∈ U, ∀ u ∈ U, ∃ v ∈ U, Near u v ∧ Near v r

private instance smallConnectedDec (U : Finset (Fin 8)) : Decidable (smallConnected U) :=
  by unfold smallConnected; infer_instance

private theorem conn {U : Finset (Fin 8)} (h : smallConnected U) :
    (G.induce (↑U : Set (Fin 8))).Connected := by
  obtain ⟨r, hr, hh⟩ := h
  let root : {u // u ∈ U} := ⟨r, hr⟩
  have near_reach (x y : {u // u ∈ U}) (hxy : Near x y) :
      (G.induce (↑U : Set (Fin 8))).Reachable x y := by
    rcases hxy with e | h
    · exact (Subtype.ext e : x = y) ▸ SimpleGraph.Reachable.rfl
    · exact SimpleGraph.Adj.reachable h
  have reach (u : {u // u ∈ U}) : (G.induce (↑U : Set (Fin 8))).Reachable u root := by
    obtain ⟨v, hv, huv, hvr⟩ := hh u u.property
    exact (near_reach u ⟨v,hv⟩ huv).trans (near_reach ⟨v,hv⟩ root hvr)
  exact (SimpleGraph.connected_iff _).mpr ⟨fun u v => (reach u).trans (reach v).symm, ⟨root⟩⟩

private def opts : List (Finset (Fin 8) × Finset (Fin 8)) :=
  [({0,1,2},{3,4,6,7}), ({0,1,3},{2,4,5,7}), ({0,1,4},{2,3,5,6})]

private theorem cert : ∀ A' ∈ A.powerset, ∀ B' ∈ B.powerset, A'.card = B'.card →
    ∃ W ∈ opts, A' ⊆ W.1 ∧ B' ⊆ W.2 ∧ Disjoint W.1 W.2 ∧
      smallConnected W.1 ∧ smallConnected W.2 := by
  decide +kernel

private theorem leaf (b : Fin 8) (hb : b ∈ B) (x : Fin 8) (h : arc b x) :
    (2 ≤ x.val ∧ x.val < 5) ∧ b.val = x.val + 3 := by
  have : b = 5 ∨ b = 6 ∨ b = 7 := by simpa [B, Finset.mem_insert, Finset.mem_singleton] using hb
  rcases this with rfl | rfl | rfl <;> (unfold arc at h; simp at h ⊢; omega)

private theorem obstruct : ¬ independent G A B := by
  rintro ⟨U, V, hA, hB, hUV, ⟨_, hU, htU⟩, ⟨_, hV, htV⟩⟩
  have cU := SimpleGraph.Connected.mono hU htU.connected
  have cV := SimpleGraph.Connected.mono hV htV.connected
  have first {W : Finset (Fin 8)} (h : (G.induce (↑W : Set (Fin 8))).Connected)
      (a b : Fin 8) (ha : a ∈ W) (hb : b ∈ W) (hne : a ≠ b) : ∃ x ∈ W, arc a x := by
    have R := (SimpleGraph.reachable_iff_reflTransGen (G := G.induce (↑W : Set (Fin 8))) _ _).mp (h.preconnected ⟨b, hb⟩ ⟨a, ha⟩)
    cases R with
    | refl => exact (hne rfl).elim
    | tail _ e => exact ⟨_, Subtype.property _, e.symm⟩
  have h0 : (0 : Fin 8) ∈ U := hA (by decide)
  have h1 : (1 : Fin 8) ∈ U := hA (by decide)
  obtain ⟨x, hx, hx0⟩ := first cU 0 1 h0 h1 (by decide)
  have hxc : 2 ≤ x.val ∧ x.val < 5 := by unfold arc at hx0; simp at hx0; omega
  let b : Fin 8 := ⟨x.val + 3, by omega⟩
  have hb : b ∈ B := by
    have hb' : b = 5 ∨ b = 6 ∨ b = 7 := by simp [Fin.ext_iff, b]; omega
    simpa [B, Finset.mem_insert, Finset.mem_singleton] using hb'
  have hasV (z : Fin 8) (hz : z ∈ B) (hne : b ≠ z) : x ∈ V := by
    obtain ⟨y, hy, hey⟩ := first cV b z (hB hb) (hB hz) hne
    have he := (leaf b hb y hey).2
    have hxy : x = y := Fin.ext (by change x.val + 3 = y.val + 3 at he; omega)
    rwa [hxy]
  have hxV := if h5 : b = 5 then hasV 6 (by decide) (by rw [h5]; decide)
    else hasV 5 (by decide) h5
  exact (Finset.disjoint_left.mp hUV hx) hxV

end OMA.Mo308423

open OMA.Mo308423 in
/-- The obstruction is the triangular bipyramid with one leaf on each equator vertex.
The two poles are one terminal set and the three leaves are the other. -/
theorem OMA.solution : type_of% @OMA.S_mo_308423.main := by
  refine ⟨8, G, A, B, by decide +kernel, obstruct, ?_⟩
  intro A' ha B' hb he
  obtain ⟨⟨U,V⟩, _, hA, hB, hd, hu, hv⟩ := cert _ (Finset.mem_powerset.mpr ha) _
    (Finset.mem_powerset.mpr hb) he
  exact ⟨U, V, hA, hB, hd, (conn hu).exists_isTree_le, (conn hv).exists_isTree_le⟩
