import OMAStatements.S_oeis_a341743

namespace OEISA341743Proof

open Classical OMA.S_oeis_a341743

section Helpers

lemma T_eq_card_S (n : ℕ) :
    T n (n + 1) =
      (Finset.univ.filter (fun G : SimpleGraph (Fin n) =>
        G.Connected ∧ (∀ v, Even (G.degree v)) ∧ G.edgeFinset.card = n + 1)).card := by
  unfold T
  rw [← Set.ncard_coe_finset]
  congr 1
  ext G
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
  have hdeg : ∀ v : Fin n, (G.neighborSet v).ncard = G.degree v := fun v =>
    (congrArg Set.ncard (G.coe_neighborFinset v).symm).trans
      ((Set.ncard_coe_finset _).trans (G.card_neighborFinset_eq_degree v))
  have hedge : G.edgeSet.ncard = G.edgeFinset.card :=
    (congrArg Set.ncard G.coe_edgeFinset.symm).trans (Set.ncard_coe_finset _)
  simp_rw [hdeg, hedge]

lemma T_four : T 4 5 = 0 := by
  rw [T_eq_card_S, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro G hG
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hG
  rcases hG with ⟨_, heven, hedges⟩
  have hle : ∀ v : Fin 4, G.degree v ≤ 2 := by
    intro v
    have hlt : G.degree v < 4 := G.degree_lt_card_verts v
    rcases heven v with ⟨k, hk⟩
    omega
  have hsum : ∑ v : Fin 4, G.degree v ≤ 8 := by
    calc ∑ v : Fin 4, G.degree v ≤ ∑ _v : Fin 4, 2 := Finset.sum_le_sum (fun v _ => hle v)
      _ = 8 := by decide
  have hhand := G.sum_degrees_eq_twice_card_edges
  omega

lemma degree_pos_of_connected {n : ℕ} (hn : 2 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (v : Fin n) : 0 < G.degree v := by
  have : NeZero n := ⟨by omega⟩
  have ⟨w, hw⟩ : ∃ w : Fin n, w ≠ v := by
    by_cases hv : v = 0
    · exact ⟨⟨1, by omega⟩, fun h => by rw [hv, Fin.ext_iff] at h; simp at h⟩
    · exact ⟨0, Ne.symm hv⟩
  obtain ⟨walk⟩ := hconn v w
  cases walk with
  | nil => exact absurd rfl hw
  | @cons _ b _ hadj _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨b, (G.mem_neighborFinset _ _).mpr hadj⟩

lemma degree_structure {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) (hedges : G.edgeFinset.card = n + 1) :
    ∃ h : Fin n, G.degree h = 4 ∧ ∀ v, v ≠ h → G.degree v = 2 := by
  have hge2 : ∀ v : Fin n, 2 ≤ G.degree v := by
    intro v
    have hpos := degree_pos_of_connected (by omega) hconn v
    rcases heven v with ⟨k, hk⟩
    omega
  have hsum_sub : ∑ v : Fin n, (G.degree v - 2) = 2 := by
    have h1 : ∑ v : Fin n, (G.degree v - 2 + 2) = ∑ v : Fin n, G.degree v := by
      refine Finset.sum_congr rfl (fun v _ => Nat.sub_add_cancel (hge2 v))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin, smul_eq_mul,
      G.sum_degrees_eq_twice_card_edges, hedges] at h1
    omega
  have hgt : ∃ h : Fin n, 0 < G.degree h - 2 := by
    by_contra hnone
    push Not at hnone
    have hz : ∑ v : Fin n, (G.degree v - 2) = 0 :=
      Finset.sum_eq_zero (fun v _ => Nat.eq_zero_of_le_zero (hnone v))
    omega
  rcases hgt with ⟨h, hh⟩
  have hev_sub : ∀ v, Even (G.degree v - 2) := by
    intro v
    rcases heven v with ⟨k, hk⟩
    have := hge2 v
    exact ⟨k - 1, by omega⟩
  have hh2 : 2 ≤ G.degree h - 2 := by
    rcases hev_sub h with ⟨k, hk⟩
    omega
  have hsplit : ∑ v ∈ Finset.univ.erase h, (G.degree v - 2) + (G.degree h - 2) = 2 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ h)]
    exact hsum_sub
  have hrest0 : ∑ v ∈ Finset.univ.erase h, (G.degree v - 2) = 0 := by omega
  have hdeg_h : G.degree h = 4 := by omega
  refine ⟨h, hdeg_h, fun v hv => ?_⟩
  have hvmem : v ∈ Finset.univ.erase h := Finset.mem_erase.mpr ⟨hv, Finset.mem_univ v⟩
  have hv0 := Nat.eq_zero_of_le_zero ((Finset.sum_eq_zero_iff.mp hrest0 v hvmem).le)
  have := hge2 v
  omega

end Helpers

section BaseAndMap

def mapPerm {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) where
  Adj u v := G.Adj (π.symm u) (π.symm v)
  symm := ⟨fun _ _ h => SimpleGraph.Adj.symm h⟩
  loopless := ⟨fun _ h => G.ne_of_adj h rfl⟩

lemma mapPerm_adj {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (u v : Fin n) :
    (mapPerm π G).Adj (π u) (π v) ↔ G.Adj u v := by
  simp [mapPerm]

lemma mapPerm_one {n : ℕ} (G : SimpleGraph (Fin n)) : mapPerm (1 : Equiv.Perm (Fin n)) G = G := by
  ext u v
  simp [mapPerm]
  rfl

lemma mapPerm_mul {n : ℕ} (π₁ π₂ : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    mapPerm (π₁ * π₂) G = mapPerm π₁ (mapPerm π₂ G) := by
  ext u v
  simp [mapPerm]
  rfl

lemma mapPerm_neighborFinset {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n))
    (v : Fin n) :
    (mapPerm π G).neighborFinset (π v) = (G.neighborFinset v).map π.toEmbedding := by
  ext w
  rw [Finset.mem_map, SimpleGraph.mem_neighborFinset]
  constructor
  · intro hw
    refine ⟨π.symm w, (G.mem_neighborFinset _ _).mpr ?_, by simp⟩
    simpa [mapPerm] using hw
  · rintro ⟨x, hx, rfl⟩
    rw [G.mem_neighborFinset] at hx
    simpa [mapPerm] using hx

lemma mapPerm_degree {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) (v : Fin n) :
    (mapPerm π G).degree (π v) = G.degree v := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, mapPerm_neighborFinset, Finset.card_map,
    G.card_neighborFinset_eq_degree]

lemma mapPerm_connected {n : ℕ} (π : Equiv.Perm (Fin n)) {G : SimpleGraph (Fin n)}
    (hc : G.Connected) : (mapPerm π G).Connected := by
  have : Nonempty (Fin n) := hc.nonempty
  refine ⟨fun u v => ?_⟩
  obtain ⟨w⟩ := hc (π.symm u) (π.symm v)
  have hw : ∀ x y : Fin n, G.Walk x y → (mapPerm π G).Reachable (π x) (π y) := by
    intro x y w'
    induction w' with
    | nil => exact .refl _
    | cons hadj _ ih =>
      exact SimpleGraph.Adj.reachable ((mapPerm_adj π G _ _).mpr hadj) |>.trans ih
  simpa using hw (π.symm u) (π.symm v) w

lemma mapPerm_edges {n : ℕ} (π : Equiv.Perm (Fin n)) (G : SimpleGraph (Fin n)) :
    (mapPerm π G).edgeFinset.card = G.edgeFinset.card := by
  have h1 := (mapPerm π G).sum_degrees_eq_twice_card_edges
  have h2 := G.sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, (mapPerm π G).degree v = ∑ v : Fin n, G.degree v := by
    calc ∑ v : Fin n, (mapPerm π G).degree v
        = ∑ v : Fin n, (mapPerm π G).degree (π v) := by
          rw [← Equiv.sum_comp π]
      _ = ∑ v : Fin n, G.degree v := Finset.sum_congr rfl (fun v _ => mapPerm_degree π G v)
  omega

def baseDir (n a u v : ℕ) : Prop :=
  (u = 0 ∧ (v = 1 ∨ v = max 1 a ∨ v = a + 1 ∨ v = max 1 (n - 1))) ∨
  (1 ≤ u ∧ u < a ∧ v = u + 1) ∨
  (a + 1 ≤ u ∧ u + 1 < n ∧ v = u + 1)

def baseGraph (n a : ℕ) : SimpleGraph (Fin n) where
  Adj u v := baseDir n a u.1 v.1 ∨ baseDir n a v.1 u.1
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun u h => by
    rcases h with h | h <;> rcases h with ⟨h0, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h1⟩ <;> omega⟩

lemma baseGraph_adj_zero {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (v : Fin n) :
    (baseGraph n a).Adj 0 v ↔ v.1 = 1 ∨ v.1 = a ∨ v.1 = a + 1 ∨ v.1 = n - 1 := by
  simp only [baseGraph, baseDir, Fin.val_zero]
  constructor
  · rintro (⟨⟨_, hv⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩⟩ | ⟨⟨_, h0⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩)
    · rcases hv with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl (by omega))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (by omega)))
    · omega
    · omega
    · rcases h0 with h | h | h | h <;> omega
    · omega
    · omega
  · intro hv
    rcases hv with h | h | h | h
    · exact Or.inl (Or.inl ⟨trivial, Or.inl h⟩)
    · exact Or.inl (Or.inl ⟨trivial, Or.inr (Or.inl (by omega))⟩)
    · exact Or.inl (Or.inl ⟨trivial, Or.inr (Or.inr (Or.inl h))⟩)
    · exact Or.inl (Or.inl ⟨trivial, Or.inr (Or.inr (Or.inr (by omega)))⟩)

lemma baseGraph_adj_cyc1_mid {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) {k : ℕ}
    (hk1 : 1 < k) (hk2 : k < a) (v : Fin n) :
    (baseGraph n a).Adj ⟨k, by omega⟩ v ↔ v.1 = k - 1 ∨ v.1 = k + 1 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨h1, _, _⟩⟩ | ⟨⟨h0, hv⟩ | ⟨_, _, hv⟩ | ⟨h1, _, hv⟩⟩)
    · omega
    · exact Or.inr hv
    · omega
    · omega
    · exact Or.inl (by omega)
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · exact Or.inl (Or.inr (Or.inl ⟨by omega, hk2, h⟩))

lemma baseGraph_adj_one {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (v : Fin n) :
    (baseGraph n a).Adj ⟨1, by omega⟩ v ↔ v.1 = 0 ∨ v.1 = 2 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨h1, _, _⟩⟩ | ⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨h1, _, hv⟩⟩)
    · omega
    · exact Or.inr hv
    · omega
    · exact Or.inl h0
    · omega
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨h, Or.inl rfl⟩)
    · exact Or.inl (Or.inr (Or.inl ⟨le_rfl, by omega, h⟩))

lemma baseGraph_adj_a {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (v : Fin n) :
    (baseGraph n a).Adj ⟨a, by omega⟩ v ↔ v.1 = a - 1 ∨ v.1 = 0 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨h1, _, _⟩⟩ | ⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨h1, _, hv⟩⟩)
    · omega
    · omega
    · omega
    · exact Or.inr h0
    · exact Or.inl (by omega)
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inl (by omega))⟩)

lemma baseGraph_adj_a1 {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (v : Fin n) :
    (baseGraph n a).Adj ⟨a + 1, by omega⟩ v ↔ v.1 = 0 ∨ v.1 = a + 2 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ | ⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩)
    · omega
    · omega
    · exact Or.inr hv
    · exact Or.inl h0
    · omega
    · omega
  · rintro (h | h)
    · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inl rfl))⟩)
    · exact Or.inl (Or.inr (Or.inr ⟨le_rfl, by omega, h⟩))

lemma baseGraph_adj_cyc2_mid {n a : ℕ} (_ha1 : 2 ≤ a) (_ha2 : a ≤ n - 3) {k : ℕ}
    (hk1 : a + 1 < k) (hk2 : k + 1 < n) (v : Fin n) :
    (baseGraph n a).Adj ⟨k, by omega⟩ v ↔ v.1 = k - 1 ∨ v.1 = k + 1 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ | ⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩)
    · omega
    · omega
    · exact Or.inr hv
    · omega
    · omega
    · exact Or.inl (by omega)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · exact Or.inl (Or.inr (Or.inr ⟨by omega, hk2, h⟩))

lemma baseGraph_adj_last {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (v : Fin n) :
    (baseGraph n a).Adj ⟨n - 1, by omega⟩ v ↔ v.1 = n - 2 ∨ v.1 = 0 := by
  dsimp [baseGraph, baseDir]
  constructor
  · rintro (⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩ | ⟨⟨h0, _⟩ | ⟨_, _, hv⟩ | ⟨_, _, hv⟩⟩)
    · omega
    · omega
    · omega
    · exact Or.inr h0
    · omega
    · exact Or.inl (by omega)
  · rintro (h | h)
    · exact Or.inr (Or.inr (Or.inr ⟨by omega, by omega, by omega⟩))
    · exact Or.inr (Or.inl ⟨h, Or.inr (Or.inr (Or.inr (by omega)))⟩)

lemma baseGraph_deg_zero {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    (baseGraph n a).degree 0 = 4 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hset : (baseGraph n a).neighborFinset 0 =
      {⟨1, by omega⟩, ⟨a, by omega⟩, ⟨a + 1, by omega⟩, ⟨n - 1, by omega⟩} := by
    ext v
    rw [SimpleGraph.mem_neighborFinset, baseGraph_adj_zero ha1 ha2]
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
  rw [hset]
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨a, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h13 : (⟨1, by omega⟩ : Fin n) ≠ ⟨a + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h14 : (⟨1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h23 : (⟨a, by omega⟩ : Fin n) ≠ ⟨a + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h24 : (⟨a, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  have h34 : (⟨a + 1, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
  simp [Finset.card_insert_of_notMem, h12, h13, h14, h23, h24, h34]

lemma baseGraph_deg_pos {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) {v : Fin n} (hv : v ≠ 0) :
    (baseGraph n a).degree v = 2 := by
  have hv1 : 1 ≤ v.1 := by
    by_contra hlt
    apply hv
    ext
    simp only [Fin.val_zero]
    omega
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  rcases lt_trichotomy v.1 a with hlt | heq | hgt
  · by_cases hv_one : v.1 = 1
    · have hveq : v = ⟨1, by omega⟩ := Fin.ext hv_one
      rw [hveq]
      have hset : (baseGraph n a).neighborFinset ⟨1, by omega⟩ = {0, ⟨2, by omega⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, baseGraph_adj_one ha1 ha2]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
    · have hveq : v = ⟨v.1, v.2⟩ := rfl
      have hset : (baseGraph n a).neighborFinset v =
          {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset]
        have := baseGraph_adj_cyc1_mid ha1 ha2 (k := v.1) (by omega) hlt w
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
        exact this
      rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
  · have hveq : v = ⟨a, by omega⟩ := Fin.ext heq
    rw [hveq]
    have hset : (baseGraph n a).neighborFinset ⟨a, by omega⟩ = {⟨a - 1, by omega⟩, 0} := by
      ext w
      rw [SimpleGraph.mem_neighborFinset, baseGraph_adj_a ha1 ha2]
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
    rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
  · by_cases hv_a1 : v.1 = a + 1
    · have hveq : v = ⟨a + 1, by omega⟩ := Fin.ext hv_a1
      rw [hveq]
      have hset : (baseGraph n a).neighborFinset ⟨a + 1, by omega⟩ = {0, ⟨a + 2, by omega⟩} := by
        ext w
        rw [SimpleGraph.mem_neighborFinset, baseGraph_adj_a1 ha1 ha2]
        simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
      rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
    · by_cases hv_last : v.1 = n - 1
      · have hveq : v = ⟨n - 1, by omega⟩ := Fin.ext hv_last
        rw [hveq]
        have hset : (baseGraph n a).neighborFinset ⟨n - 1, by omega⟩ =
            {⟨n - 2, by omega⟩, 0} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset, baseGraph_adj_last ha1 ha2]
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, Fin.val_zero]
        rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]
      · have hset : (baseGraph n a).neighborFinset v =
            {⟨v.1 - 1, by omega⟩, ⟨v.1 + 1, by omega⟩} := by
          ext w
          rw [SimpleGraph.mem_neighborFinset]
          have := baseGraph_adj_cyc2_mid ha1 ha2 (k := v.1) (by omega) (by omega) w
          simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
          exact this
        rw [hset, Finset.card_pair (Fin.ne_of_val_ne (by dsimp; omega))]

lemma baseGraph_connected {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    (baseGraph n a).Connected := by
  have hreach0 : ∀ (k : ℕ) (hk : k < n), (baseGraph n a).Reachable ⟨k, hk⟩ 0 := by
    intro k hk
    by_cases hka : k ≤ a
    · induction k with
      | zero => exact .refl 0
      | succ k ih =>
        have hstep : (baseGraph n a).Adj ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
          by_cases hk0 : k = 0
          · subst hk0
            exact (baseGraph_adj_one ha1 ha2 0).mpr (Or.inl rfl)
          · dsimp [baseGraph, baseDir]
            exact Or.inr (Or.inr (Or.inl ⟨by omega, by omega, rfl⟩))
        exact hstep.reachable.trans (ih (by omega) (by omega))
    · have hkge : a + 1 ≤ k := by omega
      have hdown : ∀ (d m : ℕ) (hm1 : a + 1 ≤ m) (hm2 : m < n) (hd : n - 1 - m = d),
          (baseGraph n a).Reachable ⟨m, hm2⟩ ⟨n - 1, by omega⟩ := by
        intro d
        induction d with
        | zero =>
          intro m _ hm h0
          have hmn : m = n - 1 := by omega
          subst hmn
          exact .refl _
        | succ d ih =>
          intro m hm1 hm2 hd
          have hstep : (baseGraph n a).Adj ⟨m, hm2⟩ ⟨m + 1, by omega⟩ := by
            dsimp [baseGraph, baseDir]
            exact Or.inl (Or.inr (Or.inr ⟨hm1, by omega, rfl⟩))
          exact hstep.reachable.trans (ih (m + 1) (by omega) (by omega) (by omega))
      have hlast : (baseGraph n a).Adj ⟨n - 1, by omega⟩ 0 :=
        (baseGraph_adj_last ha1 ha2 0).mpr (Or.inr rfl)
      exact (hdown (n - 1 - k) k hkge hk rfl).trans hlast.reachable
  exact { preconnected := fun u v => (hreach0 u.1 u.2).trans (hreach0 v.1 v.2).symm, nonempty := ⟨0⟩ }

lemma baseGraph_edges {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    (baseGraph n a).edgeFinset.card = n + 1 := by
  have hhand := (baseGraph n a).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : Fin n, (baseGraph n a).degree v = 2 * n + 2 := by
    have hsplit := Finset.add_sum_erase Finset.univ (fun v : Fin n => (baseGraph n a).degree v)
      (Finset.mem_univ (0 : Fin n))
    have h0 : (baseGraph n a).degree 0 = 4 := baseGraph_deg_zero ha1 ha2
    have hrest : ∑ v ∈ Finset.univ.erase (0 : Fin n), (baseGraph n a).degree v =
        2 * (n - 1) := by
      have hconst : ∀ v ∈ Finset.univ.erase (0 : Fin n),
          (baseGraph n a).degree v = 2 := fun v hv =>
        baseGraph_deg_pos ha1 ha2 (Finset.mem_erase.mp hv).1
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_fin, smul_eq_mul]
      ring
    rw [← hsplit, h0, hrest]
    omega
  omega

end BaseAndMap

section Automorphisms

def rev1Perm (n a : ℕ) (ha2 : a ≤ n - 3) : Equiv.Perm (Fin n) where
  toFun k := if hk : 1 ≤ k.1 ∧ k.1 ≤ a then ⟨a + 1 - k.1, by omega⟩ else k
  invFun k := if hk : 1 ≤ k.1 ∧ k.1 ≤ a then ⟨a + 1 - k.1, by omega⟩ else k
  left_inv k := by
    dsimp
    by_cases hk : 1 ≤ k.1 ∧ k.1 ≤ a
    · rw [dif_pos hk, dif_pos (by simp; omega)]
      ext; simp; omega
    · rw [dif_neg hk, dif_neg hk]
  right_inv k := by
    dsimp
    by_cases hk : 1 ≤ k.1 ∧ k.1 ≤ a
    · rw [dif_pos hk, dif_pos (by simp; omega)]
      ext; simp; omega
    · rw [dif_neg hk, dif_neg hk]

lemma rev1Perm_val {n a : ℕ} (ha2 : a ≤ n - 3) (k : Fin n) :
    (rev1Perm n a ha2 k).1 = if 1 ≤ k.1 ∧ k.1 ≤ a then a + 1 - k.1 else k.1 := by
  dsimp [rev1Perm]; split_ifs <;> rfl

def rev2Perm (n a : ℕ) (_ha2 : a ≤ n - 3) : Equiv.Perm (Fin n) where
  toFun k := if hk : a + 1 ≤ k.1 then ⟨a + n - k.1, by omega⟩ else k
  invFun k := if hk : a + 1 ≤ k.1 then ⟨a + n - k.1, by omega⟩ else k
  left_inv k := by
    dsimp
    by_cases hk : a + 1 ≤ k.1
    · rw [dif_pos hk, dif_pos (by simp; omega)]
      ext; simp; omega
    · rw [dif_neg hk, dif_neg hk]
  right_inv k := by
    dsimp
    by_cases hk : a + 1 ≤ k.1
    · rw [dif_pos hk, dif_pos (by simp; omega)]
      ext; simp; omega
    · rw [dif_neg hk, dif_neg hk]

lemma rev2Perm_val {n a : ℕ} (ha2 : a ≤ n - 3) (k : Fin n) :
    (rev2Perm n a ha2 k).1 = if a + 1 ≤ k.1 then a + n - k.1 else k.1 := by
  dsimp [rev2Perm]; split_ifs <;> rfl

def swapPerm (n a : ℕ) (ha1 : 2 ≤ a) (_ha2 : a ≤ n - 3) : Equiv.Perm (Fin n) where
  toFun k :=
    if h0 : k.1 = 0 then k
    else if hle : k.1 ≤ n - 1 - a then ⟨a + k.1, by omega⟩
    else ⟨k.1 - (n - 1 - a), by omega⟩
  invFun k :=
    if h0 : k.1 = 0 then k
    else if hle : k.1 ≤ a then ⟨n - 1 - a + k.1, by omega⟩
    else ⟨k.1 - a, by omega⟩
  left_inv k := by
    dsimp
    by_cases h0 : k.1 = 0
    · simp [h0]
    · by_cases hle : k.1 ≤ n - 1 - a
      · simp [h0, hle]
      · simp [h0, hle]; split_ifs; all_goals (ext; dsimp; omega)
  right_inv k := by
    dsimp
    by_cases h0 : k.1 = 0
    · simp [h0]
    · by_cases hle : k.1 ≤ a
      · simp [h0, hle]
      · simp [h0, hle]; split_ifs; all_goals (ext; dsimp; omega)

lemma swapPerm_val {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (k : Fin n) :
    (swapPerm n a ha1 ha2 k).1 =
      if k.1 = 0 then k.1
      else if k.1 ≤ n - 1 - a then a + k.1
      else k.1 - (n - 1 - a) := by
  dsimp [swapPerm]; split_ifs <;> rfl

lemma mapPerm_eq_of_dir {n a₁ a₂ : ℕ} (σ : Equiv.Perm (Fin n))
    (h1 : ∀ x y : Fin n, baseDir n a₁ x.1 y.1 → (baseGraph n a₂).Adj (σ x) (σ y))
    (h2 : ∀ x y : Fin n, baseDir n a₂ x.1 y.1 → (baseGraph n a₁).Adj (σ.symm x) (σ.symm y)) :
    mapPerm σ (baseGraph n a₁) = baseGraph n a₂ := by
  ext u v
  simp only [mapPerm]
  constructor
  · intro h
    simp only [baseGraph] at h
    rcases h with h | h
    · have := h1 (σ.symm u) (σ.symm v) h
      simpa using this
    · have := (h1 (σ.symm v) (σ.symm u) h).symm
      simpa using this
  · intro h
    simp only [baseGraph] at h
    rcases h with h | h
    · exact h2 u v h
    · exact (h2 v u h).symm

lemma rev1_symm {n a : ℕ} (ha2 : a ≤ n - 3) : (rev1Perm n a ha2).symm = rev1Perm n a ha2 := by
  ext k
  rfl

lemma rev2_symm {n a : ℕ} (ha2 : a ≤ n - 3) : (rev2Perm n a ha2).symm = rev2Perm n a ha2 := by
  ext k
  rfl

lemma swap_symm {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    (swapPerm n a ha1 ha2).symm = swapPerm n (n - 1 - a) (by omega) (by omega) := by
  ext k
  simp only [swapPerm, Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk]
  by_cases h0 : k.1 = 0
  · simp [h0]
  · by_cases hle : k.1 ≤ a
    · rw [dif_neg h0, dif_pos hle, dif_neg h0, dif_pos (show k.1 ≤ n - 1 - (n - 1 - a) by omega)]
    · rw [dif_neg h0, dif_neg hle, dif_neg h0, dif_neg (show ¬ k.1 ≤ n - 1 - (n - 1 - a) by omega)]
      simp; omega

lemma rev1_dir {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (x y : Fin n)
    (h : baseDir n a x.1 y.1) :
    (baseGraph n a).Adj (rev1Perm n a ha2 x) (rev1Perm n a ha2 y) := by
  simp only [rev1Perm, Equiv.coe_fn_mk, baseGraph, baseDir]
  rcases h with ⟨hx0, hy⟩ | ⟨h1, ha, hy⟩ | ⟨h1, hn, hy⟩
  · have hnx : ¬ (1 ≤ x.1 ∧ x.1 ≤ a) := by omega
    rw [dif_neg hnx]
    rcases hy with hy | hy | hy | hy
    · rw [dif_pos (show 1 ≤ y.1 ∧ y.1 ≤ a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inl (by simp; omega))⟩)
    · rw [dif_pos (show 1 ≤ y.1 ∧ y.1 ≤ a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inl (by simp; omega)⟩)
    · rw [dif_neg (show ¬ (1 ≤ y.1 ∧ y.1 ≤ a) by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inl hy))⟩)
    · rw [dif_neg (show ¬ (1 ≤ y.1 ∧ y.1 ≤ a) by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inr hy))⟩)
  · rw [dif_pos (show 1 ≤ x.1 ∧ x.1 ≤ a by omega), dif_pos (show 1 ≤ y.1 ∧ y.1 ≤ a by omega)]
    exact Or.inr (Or.inr (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩))
  · rw [dif_neg (show ¬ (1 ≤ x.1 ∧ x.1 ≤ a) by omega), dif_neg (show ¬ (1 ≤ y.1 ∧ y.1 ≤ a) by omega)]
    exact Or.inl (Or.inr (Or.inr ⟨h1, hn, hy⟩))

lemma mapPerm_rev1 {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    mapPerm (rev1Perm n a ha2) (baseGraph n a) = baseGraph n a := by
  refine mapPerm_eq_of_dir (rev1Perm n a ha2) (rev1_dir ha1 ha2) (fun x y h => ?_)
  rw [rev1_symm ha2]
  exact rev1_dir ha1 ha2 x y h

lemma rev2_dir {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (x y : Fin n)
    (h : baseDir n a x.1 y.1) :
    (baseGraph n a).Adj (rev2Perm n a ha2 x) (rev2Perm n a ha2 y) := by
  simp only [rev2Perm, Equiv.coe_fn_mk, baseGraph, baseDir]
  rcases h with ⟨hx0, hy⟩ | ⟨h1, ha, hy⟩ | ⟨h1, hn, hy⟩
  · have hnx : ¬ (a + 1 ≤ x.1) := by omega
    rw [dif_neg hnx]
    rcases hy with hy | hy | hy | hy
    · rw [dif_neg (show ¬ (a + 1 ≤ y.1) by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inl hy⟩)
    · rw [dif_neg (show ¬ (a + 1 ≤ y.1) by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inl hy)⟩)
    · rw [dif_pos (show a + 1 ≤ y.1 by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inr (by simp; omega)))⟩)
    · rw [dif_pos (show a + 1 ≤ y.1 by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inl (by simp; omega)))⟩)
  · rw [dif_neg (show ¬ (a + 1 ≤ x.1) by omega), dif_neg (show ¬ (a + 1 ≤ y.1) by omega)]
    exact Or.inl (Or.inr (Or.inl ⟨h1, ha, hy⟩))
  · rw [dif_pos h1, dif_pos (show a + 1 ≤ y.1 by omega)]
    exact Or.inr (Or.inr (Or.inr ⟨by simp; omega, by simp; omega, by simp; omega⟩))

lemma mapPerm_rev2 {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    mapPerm (rev2Perm n a ha2) (baseGraph n a) = baseGraph n a := by
  refine mapPerm_eq_of_dir (rev2Perm n a ha2) (rev2_dir ha1 ha2) (fun x y h => ?_)
  rw [rev2_symm ha2]
  exact rev2_dir ha1 ha2 x y h

lemma swap_dir {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (x y : Fin n)
    (h : baseDir n (n - 1 - a) x.1 y.1) :
    (baseGraph n a).Adj (swapPerm n a ha1 ha2 x) (swapPerm n a ha1 ha2 y) := by
  simp only [swapPerm, Equiv.coe_fn_mk, baseGraph, baseDir]
  rcases h with ⟨hx0, hy⟩ | ⟨h1, ha, hy⟩ | ⟨h1, hn, hy⟩
  · rw [dif_pos hx0]
    rcases hy with hy | hy | hy | hy
    · rw [dif_neg (show ¬ y.1 = 0 by omega), dif_pos (show y.1 ≤ n - 1 - a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inl (by simp; omega)))⟩)
    · rw [dif_neg (show ¬ y.1 = 0 by omega), dif_pos (show y.1 ≤ n - 1 - a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inr (Or.inr (by simp; omega)))⟩)
    · rw [dif_neg (show ¬ y.1 = 0 by omega), dif_neg (show ¬ y.1 ≤ n - 1 - a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inl (by simp; omega)⟩)
    · rw [dif_neg (show ¬ y.1 = 0 by omega), dif_neg (show ¬ y.1 ≤ n - 1 - a by omega)]
      exact Or.inl (Or.inl ⟨hx0, Or.inr (Or.inl (by simp; omega))⟩)
  · rw [dif_neg (show ¬ x.1 = 0 by omega), dif_pos (show x.1 ≤ n - 1 - a by omega),
      dif_neg (show ¬ y.1 = 0 by omega), dif_pos (show y.1 ≤ n - 1 - a by omega)]
    exact Or.inl (Or.inr (Or.inr ⟨by simp; omega, by simp; omega, by simp; omega⟩))
  · rw [dif_neg (show ¬ x.1 = 0 by omega), dif_neg (show ¬ x.1 ≤ n - 1 - a by omega),
      dif_neg (show ¬ y.1 = 0 by omega), dif_neg (show ¬ y.1 ≤ n - 1 - a by omega)]
    exact Or.inl (Or.inr (Or.inl ⟨by simp; omega, by simp; omega, by simp; omega⟩))

lemma mapPerm_swap {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    mapPerm (swapPerm n a ha1 ha2) (baseGraph n (n - 1 - a)) = baseGraph n a := by
  refine mapPerm_eq_of_dir (swapPerm n a ha1 ha2) (swap_dir ha1 ha2) (fun x y h => ?_)
  rw [swap_symm ha1 ha2]
  have h1 : n - 1 - (n - 1 - a) = a := by omega
  have hdir := swap_dir (n := n) (a := n - 1 - a) (by omega) (by omega) x y
  rw [h1] at hdir
  exact hdir h

def autoPerm (n a : ℕ) (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (b₀ b₁ b₂ : Fin 2) : Equiv.Perm (Fin n) :=
  if b₀ = 0 then
    (if b₁ = 0 then 1 else rev1Perm n a ha2) *
    (if b₂ = 0 then 1 else rev2Perm n a ha2)
  else
    swapPerm n a ha1 ha2 *
    (if b₁ = 0 then 1 else rev1Perm n (n - 1 - a) (by omega)) *
    (if b₂ = 0 then 1 else rev2Perm n (n - 1 - a) (by omega))

lemma mapPerm_auto {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (b₀ b₁ b₂ : Fin 2) :
    mapPerm (autoPerm n a ha1 ha2 b₀ b₁ b₂) (baseGraph n (if b₀ = 0 then a else n - 1 - a)) =
      baseGraph n a := by
  unfold autoPerm
  have h2 : ∀ (c : Fin 2) (a' : ℕ) (ha1' : 2 ≤ a') (ha2' : a' ≤ n - 3),
      mapPerm (if c = 0 then 1 else rev2Perm n a' ha2') (baseGraph n a') = baseGraph n a' := by
    intro c a' ha1' ha2'
    by_cases hc : c = 0
    · simp [hc, mapPerm_one]
    · simp [hc, mapPerm_rev2 ha1' ha2']
  have h1 : ∀ (c : Fin 2) (a' : ℕ) (ha1' : 2 ≤ a') (ha2' : a' ≤ n - 3),
      mapPerm (if c = 0 then 1 else rev1Perm n a' ha2') (baseGraph n a') = baseGraph n a' := by
    intro c a' ha1' ha2'
    by_cases hc : c = 0
    · simp [hc, mapPerm_one]
    · simp [hc, mapPerm_rev1 ha1' ha2']
  by_cases hb0 : b₀ = 0
  · simp only [hb0, ↓reduceIte]
    rw [mapPerm_mul, h2 b₂ a ha1 ha2, h1 b₁ a ha1 ha2]
  · simp only [hb0, ↓reduceIte]
    rw [mapPerm_mul, mapPerm_mul, h2 b₂ (n - 1 - a) (by omega) (by omega),
      h1 b₁ (n - 1 - a) (by omega) (by omega), mapPerm_swap ha1 ha2]

lemma autoPerm_zero {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (b₀ b₁ b₂ : Fin 2) :
    autoPerm n a ha1 ha2 b₀ b₁ b₂ 0 = 0 := by
  have hrev1 : ∀ a' (ha2' : a' ≤ n - 3), rev1Perm n a' ha2' 0 = 0 := fun _ _ => by
    ext; simp [rev1Perm_val]
  have hrev2 : ∀ a' (ha2' : a' ≤ n - 3), rev2Perm n a' ha2' 0 = 0 := fun _ _ => by
    ext; simp [rev2Perm_val]
  have hswap : swapPerm n a ha1 ha2 0 = 0 := by
    ext; simp [swapPerm_val]
  unfold autoPerm
  by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;>
    simp [hb0, hb1, hb2, Equiv.Perm.mul_apply, hrev1, hrev2, hswap]

lemma autoPerm_one {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (b₀ b₁ b₂ : Fin 2) :
    (autoPerm n a ha1 ha2 b₀ b₁ b₂ ⟨1, by omega⟩).1 =
      if b₀ = 0 then (if b₁ = 0 then 1 else a)
      else (if b₁ = 0 then a + 1 else n - 1) := by
  unfold autoPerm
  by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;>
    simp only [hb0, hb1, hb2, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, rev1Perm_val, rev2Perm_val, swapPerm_val] <;>
    repeat (first | omega | split_ifs at *)

lemma autoPerm_mid {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) (b₀ b₁ b₂ : Fin 2) :
    (autoPerm n a ha1 ha2 b₀ b₁ b₂ ⟨(if b₀ = 0 then a else n - 1 - a) + 1, by split_ifs <;> omega⟩).1 =
      if b₀ = 0 then (if b₂ = 0 then a + 1 else n - 1)
      else (if b₂ = 0 then 1 else a) := by
  unfold autoPerm
  by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0 <;>
    simp only [hb0, hb1, hb2, ↓reduceIte, Equiv.Perm.mul_apply,
      Equiv.Perm.one_apply, rev1Perm_val, rev2Perm_val, swapPerm_val] <;>
    repeat (first | omega | split_ifs at *)

lemma auto_inj {n a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3) :
    Function.Injective (fun b : Fin 2 × Fin 2 × Fin 2 =>
      ((if b.1 = 0 then a else n - 1 - a), autoPerm n a ha1 ha2 b.1 b.2.1 b.2.2)) := by
  rintro ⟨b₀, b₁, b₂⟩ ⟨c₀, c₁, c₂⟩ h
  have hperm : autoPerm n a ha1 ha2 b₀ b₁ b₂ = autoPerm n a ha1 ha2 c₀ c₁ c₂ := congrArg Prod.snd h
  have h1 := congrArg (fun σ => (σ ⟨1, by omega⟩).1) hperm
  rw [autoPerm_one ha1 ha2, autoPerm_one ha1 ha2] at h1
  have hb0c0 : b₀ = c₀ := by
    fin_cases b₀ <;> fin_cases c₀ <;> fin_cases b₁ <;> fin_cases c₁ <;>
      simp at h1 <;> first | rfl | omega
  subst hb0c0
  have hb1c1 : b₁ = c₁ := by
    fin_cases b₀ <;> fin_cases b₁ <;> fin_cases c₁ <;>
      simp at h1 <;> first | rfl | omega
  subst hb1c1
  have h2 := congrArg
    (fun σ => (σ ⟨(if b₀ = 0 then a else n - 1 - a) + 1, by split_ifs <;> omega⟩).1) hperm
  rw [autoPerm_mid ha1 ha2, autoPerm_mid ha1 ha2] at h2
  have hb2c2 : b₂ = c₂ := by
    fin_cases b₀ <;> fin_cases b₂ <;> fin_cases c₂ <;>
      simp at h2 <;> first | rfl | omega
  subst hb2c2
  rfl

lemma cycle_pin {n a : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3)
    (x g : ℕ → Fin n) (M L : ℕ) (hM : 2 ≤ M) (hL : 2 ≤ L)
    (hx0 : x 0 = 0) (hg0 : g 0 = 0)
    (hx1 : x 1 = g 1)
    (hxadj : ∀ k, k < M → (baseGraph n a).Adj (x k) (x (k + 1)))
    (hgadj : ∀ k, k < L → (baseGraph n a).Adj (g k) (g (k + 1)))
    (hxlast : (baseGraph n a).Adj (x M) 0)
    (hglast : (baseGraph n a).Adj (g L) 0)
    (hxinj : ∀ i j, i ≤ M → j ≤ M → x i = x j → i = j)
    (hginj : ∀ i j, i ≤ L → j ≤ L → g i = g j → i = j) :
    M = L ∧ ∀ k, k ≤ L → x k = g k := by
  have hagree : ∀ k, k ≤ M → k ≤ L → x k = g k := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hkM hkL
      rcases k with _ | _ | k
      · exact hx0.trans hg0.symm
      · exact hx1
      · have hxk : x (k + 1) = g (k + 1) := ih (k + 1) (by omega) (by omega) (by omega)
        have hxk0 : x k = g k := ih k (by omega) (by omega) (by omega)
        have hgne0 : g (k + 1) ≠ 0 := by
          intro h0
          have := hginj (k + 1) 0 (by omega) (by omega) (h0.trans hg0.symm)
          omega
        have hdeg : (baseGraph n a).degree (g (k + 1)) = 2 := baseGraph_deg_pos ha1 ha2 hgne0
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
        have hmem1 : g k ∈ (baseGraph n a).neighborFinset (g (k + 1)) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hgadj k (by omega)).symm
        have hmem2 : g (k + 2) ∈ (baseGraph n a).neighborFinset (g (k + 1)) :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr (hgadj (k + 1) (by omega))
        have hne_g : g k ≠ g (k + 2) := fun h => by
          have := hginj k (k + 2) (by omega) (by omega) h
          omega
        have hset : (baseGraph n a).neighborFinset (g (k + 1)) = {g k, g (k + 2)} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl <;> assumption
          · rw [hdeg, Finset.card_pair hne_g]
        have hxmem : x (k + 2) ∈ (baseGraph n a).neighborFinset (g (k + 1)) := by
          rw [SimpleGraph.mem_neighborFinset, ← hxk]
          exact hxadj (k + 1) (by omega)
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at hxmem
        rcases hxmem with h | h
        · exfalso
          have := hxinj (k + 2) k (by omega) (by omega) (h.trans hxk0.symm)
          omega
        · exact h
  have hML : M = L := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hM_eq := hagree M le_rfl hlt.le
      have hgne0 : g M ≠ 0 := fun h0 => by
        have := hginj M 0 (by omega) (by omega) (h0.trans hg0.symm)
        omega
      have hdeg := baseGraph_deg_pos ha1 ha2 hgne0
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have hmem1 : g (M - 1) ∈ (baseGraph n a).neighborFinset (g M) := by
        rw [SimpleGraph.mem_neighborFinset]
        have := (hgadj (M - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hmem2 : g (M + 1) ∈ (baseGraph n a).neighborFinset (g M) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hgadj M hlt)
      have hne_g : g (M - 1) ≠ g (M + 1) := fun h => by
        have := hginj (M - 1) (M + 1) (by omega) (by omega) h
        omega
      have hset : (baseGraph n a).neighborFinset (g M) = {g (M - 1), g (M + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · rw [hdeg, Finset.card_pair hne_g]
      have h0mem : (0 : Fin n) ∈ (baseGraph n a).neighborFinset (g M) := by
        rw [SimpleGraph.mem_neighborFinset, ← hM_eq]
        exact hxlast
      rw [hset, Finset.mem_insert, Finset.mem_singleton, ← hg0] at h0mem
      rcases h0mem with h | h
      · have := hginj 0 (M - 1) (by omega) (by omega) h
        omega
      · have := hginj 0 (M + 1) (by omega) (by omega) h
        omega
    · have hL_eq := hagree L hgt.le le_rfl
      have hne0 : x L ≠ 0 := fun h0 => by
        have := hxinj L 0 (by omega) (by omega) (h0.trans hx0.symm)
        omega
      have hdeg := baseGraph_deg_pos ha1 ha2 hne0
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg
      have hmem1 : x (L - 1) ∈ (baseGraph n a).neighborFinset (x L) := by
        rw [SimpleGraph.mem_neighborFinset]
        have := (hxadj (L - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel (by omega)] at this
      have hmem2 : x (L + 1) ∈ (baseGraph n a).neighborFinset (x L) :=
        (SimpleGraph.mem_neighborFinset _ _ _).mpr (hxadj L hgt)
      have hne_x : x (L - 1) ≠ x (L + 1) := fun h => by
        have := hxinj (L - 1) (L + 1) (by omega) (by omega) h
        omega
      have hset : (baseGraph n a).neighborFinset (x L) = {x (L - 1), x (L + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> assumption
        · rw [hdeg, Finset.card_pair hne_x]
      have h0mem : (0 : Fin n) ∈ (baseGraph n a).neighborFinset (x L) := by
        rw [SimpleGraph.mem_neighborFinset, hL_eq]
        exact hglast
      rw [hset, Finset.mem_insert, Finset.mem_singleton, ← hx0] at h0mem
      rcases h0mem with h | h
      · have := hxinj 0 (L - 1) (by omega) (by omega) h
        omega
      · have := hxinj 0 (L + 1) (by omega) (by omega) h
        omega
  subst hML
  exact ⟨rfl, fun k hk => hagree k hk hk⟩

lemma baseGraph_cyc1_adj {n a' : ℕ} [NeZero n] (ha1' : 2 ≤ a') (ha2' : a' ≤ n - 3) :
    (∀ k (hk : k < a'), (baseGraph n a').Adj ⟨k, by omega⟩ ⟨k + 1, by omega⟩) ∧
    (baseGraph n a').Adj ⟨a', by omega⟩ 0 := by
  constructor
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      exact (baseGraph_adj_zero ha1' ha2' ⟨1, by omega⟩).mpr (Or.inl rfl)
    · dsimp [baseGraph, baseDir]
      exact Or.inl (Or.inr (Or.inl ⟨by omega, hk, rfl⟩))
  · exact (baseGraph_adj_a ha1' ha2' 0).mpr (Or.inr rfl)

lemma baseGraph_cyc2_adj {n a' : ℕ} [NeZero n] (ha1' : 2 ≤ a') (ha2' : a' ≤ n - 3) :
    (∀ k (hk : k < n - 1 - a'), (baseGraph n a').Adj
      (if k = 0 then 0 else ⟨a' + k, by omega⟩)
      ⟨a' + k + 1, by omega⟩) ∧
    (baseGraph n a').Adj ⟨n - 1, by omega⟩ 0 := by
  constructor
  · intro k hk
    by_cases hk0 : k = 0
    · subst hk0
      simpa using (baseGraph_adj_zero ha1' ha2' ⟨a' + 1, by omega⟩).mpr
        (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [hk0, ↓reduceIte]
      dsimp [baseGraph, baseDir]
      exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
  · exact (baseGraph_adj_last ha1' ha2' 0).mpr (Or.inr rfl)

lemma fiber_baseGraph_eq {n a a' : ℕ} [NeZero n] (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3)
    (ha1' : 2 ≤ a') (ha2' : a' ≤ n - 3) (σ : Equiv.Perm (Fin n))
    (hmap : mapPerm σ (baseGraph n a') = baseGraph n a) :
    ∃ b₀ b₁ b₂ : Fin 2,
      a' = (if b₀ = 0 then a else n - 1 - a) ∧ σ = autoPerm n a ha1 ha2 b₀ b₁ b₂ := by
  have hσ0 : σ 0 = 0 := by
    by_contra hne
    have h1 := mapPerm_degree σ (baseGraph n a') 0
    rw [hmap, baseGraph_deg_pos ha1 ha2 hne, baseGraph_deg_zero ha1' ha2'] at h1
    omega
  have hadj1 : (baseGraph n a).Adj 0 (σ ⟨1, by omega⟩) := by
    have : (baseGraph n a').Adj 0 ⟨1, by omega⟩ :=
      (baseGraph_adj_zero ha1' ha2' ⟨1, by omega⟩).mpr (Or.inl rfl)
    rw [← mapPerm_adj σ (baseGraph n a'), hmap, hσ0] at this
    exact this
  rw [baseGraph_adj_zero ha1 ha2] at hadj1
  have hauto_cyc1 : ∀ b₀ b₁ : Fin 2,
      let L := if b₀ = 0 then a else n - 1 - a
      let τ := autoPerm n a ha1 ha2 b₀ b₁ 0
      mapPerm τ (baseGraph n L) = baseGraph n a := by
    intro b₀ b₁
    exact mapPerm_auto ha1 ha2 b₀ b₁ 0
  have hchoose1 : ∃ b₀ b₁ : Fin 2,
      (σ ⟨1, by omega⟩).1 = (autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨1, by omega⟩).1 := by
    rcases hadj1 with h | h | h | h
    · exact ⟨0, 0, by rw [autoPerm_one ha1 ha2]; simp [h]⟩
    · exact ⟨0, 1, by rw [autoPerm_one ha1 ha2]; simp [h]⟩
    · exact ⟨1, 0, by rw [autoPerm_one ha1 ha2]; simp [h]⟩
    · exact ⟨1, 1, by rw [autoPerm_one ha1 ha2]; simp [h]⟩
  rcases hchoose1 with ⟨b₀, b₁, hb1_eq⟩
  let L := if b₀ = 0 then a else n - 1 - a
  have hL1 : 2 ≤ L := by dsimp [L]; split_ifs <;> omega
  have hL2 : L ≤ n - 3 := by dsimp [L]; split_ifs <;> omega
  let x : ℕ → Fin n := fun k => σ ⟨min k a', by omega⟩
  let g : ℕ → Fin n := fun k => autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨min k L, by omega⟩
  have hx0 : x 0 = 0 := by simpa [x] using hσ0
  have hg0 : g 0 = 0 := by simpa [g] using autoPerm_zero ha1 ha2 b₀ b₁ 0
  have hx1 : x 1 = g 1 := by
    ext
    dsimp [x, g]
    have hm1 : min 1 a' = 1 := min_eq_left (by omega)
    have hm2 : min 1 L = 1 := min_eq_left (by omega)
    simp only [hm1, hm2]
    exact hb1_eq
  have hxadj : ∀ k, k < a' → (baseGraph n a).Adj (x k) (x (k + 1)) := by
    intro k hk
    dsimp [x]
    simp only [min_eq_left hk.le, min_eq_left (by omega : k + 1 ≤ a')]
    rw [← hmap, mapPerm_adj]
    exact (baseGraph_cyc1_adj ha1' ha2').1 k hk
  have hgadj : ∀ k, k < L → (baseGraph n a).Adj (g k) (g (k + 1)) := by
    intro k hk
    dsimp [g]
    simp only [min_eq_left hk.le, min_eq_left (by omega : k + 1 ≤ L)]
    rw [← hauto_cyc1 b₀ b₁, mapPerm_adj]
    exact (baseGraph_cyc1_adj hL1 hL2).1 k hk
  have hxlast : (baseGraph n a).Adj (x a') 0 := by
    dsimp [x]
    simp only [min_eq_left le_rfl]
    rw [← hσ0, ← hmap, mapPerm_adj]
    exact (baseGraph_cyc1_adj ha1' ha2').2
  have hglast : (baseGraph n a).Adj (g L) 0 := by
    dsimp [g]
    simp only [min_eq_left le_rfl]
    rw [← autoPerm_zero ha1 ha2 b₀ b₁ 0, ← hauto_cyc1 b₀ b₁, mapPerm_adj]
    exact (baseGraph_cyc1_adj hL1 hL2).2
  have hxinj : ∀ i j, i ≤ a' → j ≤ a' → x i = x j → i = j := by
    intro i j hi hj heq
    dsimp [x] at heq
    have := congrArg Fin.val (σ.injective heq)
    simp only [min_eq_left hi, min_eq_left hj] at this
    exact this
  have hginj : ∀ i j, i ≤ L → j ≤ L → g i = g j → i = j := by
    intro i j hi hj heq
    dsimp [g] at heq
    have := congrArg Fin.val ((autoPerm n a ha1 ha2 b₀ b₁ 0).injective heq)
    simp only [min_eq_left hi, min_eq_left hj] at this
    exact this
  rcases cycle_pin ha1 ha2 x g a' L ha1' hL1 hx0 hg0 hx1 hxadj hgadj hxlast hglast hxinj hginj with
    ⟨ha'L, hpin1⟩
  subst ha'L
  have hadj2 : (baseGraph n a).Adj 0 (σ ⟨L + 1, by omega⟩) := by
    have : (baseGraph n L).Adj 0 ⟨L + 1, by omega⟩ :=
      (baseGraph_adj_zero hL1 hL2 ⟨L + 1, by omega⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
    rw [← mapPerm_adj σ (baseGraph n L), hmap, hσ0] at this
    exact this
  rw [baseGraph_adj_zero ha1 ha2] at hadj2
  have hne_1 : σ ⟨L + 1, by omega⟩ ≠ σ ⟨1, by omega⟩ := fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this
    omega
  have hne_L : σ ⟨L + 1, by omega⟩ ≠ σ ⟨L, by omega⟩ := fun h => by
    have := congrArg Fin.val (σ.injective h)
    simp at this
  have h1_val : (σ ⟨1, by omega⟩).1 = (autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨1, by omega⟩).1 := hb1_eq
  have hL_val : (σ ⟨L, by omega⟩).1 = (autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨L, by omega⟩).1 := by
    have := hpin1 L le_rfl
    dsimp [x, g] at this
    simp only [min_eq_left le_rfl] at this
    exact congrArg Fin.val this
  have hchoose2 : ∃ b₂ : Fin 2,
      (σ ⟨L + 1, by omega⟩).1 = (autoPerm n a ha1 ha2 b₀ b₁ b₂ ⟨L + 1, by omega⟩).1 := by
    have hmid_val : ∀ b₂ : Fin 2,
        (autoPerm n a ha1 ha2 b₀ b₁ b₂ ⟨L + 1, by omega⟩).1 =
        if b₀ = 0 then (if b₂ = 0 then a + 1 else n - 1) else (if b₂ = 0 then 1 else a) := by
      intro b₂
      simpa [L] using autoPerm_mid ha1 ha2 b₀ b₁ b₂
    have hL_auto : (autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨L, by omega⟩).1 =
        if b₀ = 0 then (if b₁ = 0 then a else 1) else (if b₁ = 0 then n - 1 else a + 1) := by
      unfold autoPerm
      by_cases hb0 : b₀ = 0 <;> by_cases hb1 : b₁ = 0 <;>
        simp [L, hb0, hb1, Equiv.Perm.mul_apply, rev1Perm_val, swapPerm_val] <;>
        repeat (first | omega | split_ifs at *)
    rw [autoPerm_one ha1 ha2] at h1_val
    rw [hL_auto] at hL_val
    fin_cases b₀ <;> fin_cases b₁
    · rcases hadj2 with h | h | h | h
      · exact absurd (Fin.ext (h.trans h1_val.symm)) hne_1
      · exact absurd (Fin.ext (h.trans hL_val.symm)) hne_L
      · exact ⟨0, by rw [hmid_val]; simp [h]⟩
      · exact ⟨1, by rw [hmid_val]; simp [h]⟩
    · rcases hadj2 with h | h | h | h
      · exact absurd (Fin.ext (h.trans hL_val.symm)) hne_L
      · exact absurd (Fin.ext (h.trans h1_val.symm)) hne_1
      · exact ⟨0, by rw [hmid_val]; simp [h]⟩
      · exact ⟨1, by rw [hmid_val]; simp [h]⟩
    · rcases hadj2 with h | h | h | h
      · exact ⟨0, by rw [hmid_val]; simp [h]⟩
      · exact ⟨1, by rw [hmid_val]; simp [h]⟩
      · exact absurd (Fin.ext (h.trans h1_val.symm)) hne_1
      · exact absurd (Fin.ext (h.trans hL_val.symm)) hne_L
    · rcases hadj2 with h | h | h | h
      · exact ⟨0, by rw [hmid_val]; simp [h]⟩
      · exact ⟨1, by rw [hmid_val]; simp [h]⟩
      · exact absurd (Fin.ext (h.trans hL_val.symm)) hne_L
      · exact absurd (Fin.ext (h.trans h1_val.symm)) hne_1
  rcases hchoose2 with ⟨b₂, hb2_eq⟩
  let τ := autoPerm n a ha1 ha2 b₀ b₁ b₂
  have hτ_map : mapPerm τ (baseGraph n L) = baseGraph n a := mapPerm_auto ha1 ha2 b₀ b₁ b₂
  let R := n - 1 - L
  have hR1 : 2 ≤ R := by dsimp [R, L]; split_ifs <;> omega
  let x2 : ℕ → Fin n := fun k => if k = 0 then 0 else σ ⟨min (L + k) (n - 1), by omega⟩
  let g2 : ℕ → Fin n := fun k => if k = 0 then 0 else τ ⟨min (L + k) (n - 1), by omega⟩
  have hx2_0 : x2 0 = 0 := rfl
  have hg2_0 : g2 0 = 0 := rfl
  have hx2_1 : x2 1 = g2 1 := by
    ext
    dsimp [x2, g2]
    have hm : min (L + 1) (n - 1) = L + 1 := min_eq_left (by omega)
    simp only [hm]
    exact hb2_eq
  have hx2_adj : ∀ k, k < R → (baseGraph n a).Adj (x2 k) (x2 (k + 1)) := by
    intro k hk
    dsimp [x2]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, min_eq_left (by omega : L + 1 ≤ n - 1)]
      rw [← hσ0, ← hmap, mapPerm_adj]
      exact (baseGraph_adj_zero hL1 hL2 ⟨L + 1, by omega⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [hk0, ↓reduceIte,
        min_eq_left (by omega : L + k ≤ n - 1), min_eq_left (by omega : L + (k + 1) ≤ n - 1)]
      rw [← hmap, mapPerm_adj]
      dsimp [baseGraph, baseDir]
      exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
  have hg2_adj : ∀ k, k < R → (baseGraph n a).Adj (g2 k) (g2 (k + 1)) := by
    intro k hk
    dsimp [g2]
    by_cases hk0 : k = 0
    · subst hk0
      simp only [↓reduceIte, min_eq_left (by omega : L + 1 ≤ n - 1)]
      rw [← autoPerm_zero ha1 ha2 b₀ b₁ b₂, ← hτ_map, mapPerm_adj]
      exact (baseGraph_adj_zero hL1 hL2 ⟨L + 1, by omega⟩).mpr (Or.inr (Or.inr (Or.inl rfl)))
    · simp only [hk0, ↓reduceIte,
        min_eq_left (by omega : L + k ≤ n - 1), min_eq_left (by omega : L + (k + 1) ≤ n - 1)]
      rw [← hτ_map, mapPerm_adj]
      dsimp [baseGraph, baseDir]
      exact Or.inl (Or.inr (Or.inr ⟨by omega, by omega, rfl⟩))
  have hx2_last : (baseGraph n a).Adj (x2 R) 0 := by
    dsimp [x2]
    have hR0 : R ≠ 0 := by omega
    have hm : min (L + R) (n - 1) = n - 1 := by simp [R]; omega
    simp only [hR0, ↓reduceIte, hm]
    rw [← hσ0, ← hmap, mapPerm_adj]
    exact (baseGraph_adj_last hL1 hL2 0).mpr (Or.inr rfl)
  have hg2_last : (baseGraph n a).Adj (g2 R) 0 := by
    dsimp [g2]
    have hR0 : R ≠ 0 := by omega
    have hm : min (L + R) (n - 1) = n - 1 := by simp [R]; omega
    simp only [hR0, ↓reduceIte, hm]
    rw [← autoPerm_zero ha1 ha2 b₀ b₁ b₂, ← hτ_map, mapPerm_adj]
    exact (baseGraph_adj_last hL1 hL2 0).mpr (Or.inr rfl)
  have hx2_inj : ∀ i j, i ≤ R → j ≤ R → x2 i = x2 j → i = j := by
    intro i j hi hj heq
    dsimp [x2] at heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      rw [← hσ0] at heq
      have := congrArg Fin.val (σ.injective heq)
      simp only [Fin.val_zero, min_eq_left (by omega : L + j ≤ n - 1)] at this
      omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      rw [← hσ0] at heq
      have := congrArg Fin.val (σ.injective heq)
      simp only [Fin.val_zero, min_eq_left (by omega : L + i ≤ n - 1)] at this
      omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      have := congrArg Fin.val (σ.injective heq)
      simp only [min_eq_left (by omega : L + i ≤ n - 1),
        min_eq_left (by omega : L + j ≤ n - 1)] at this
      omega
  have hg2_inj : ∀ i j, i ≤ R → j ≤ R → g2 i = g2 j → i = j := by
    intro i j hi hj heq
    dsimp [g2] at heq
    by_cases hi0 : i = 0 <;> by_cases hj0 : j = 0
    · omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      rw [← autoPerm_zero ha1 ha2 b₀ b₁ b₂] at heq
      have := congrArg Fin.val (τ.injective heq)
      simp only [Fin.val_zero, min_eq_left (by omega : L + j ≤ n - 1)] at this
      omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      rw [← autoPerm_zero ha1 ha2 b₀ b₁ b₂] at heq
      have := congrArg Fin.val (τ.injective heq)
      simp only [Fin.val_zero, min_eq_left (by omega : L + i ≤ n - 1)] at this
      omega
    · simp only [hi0, ↓reduceIte, hj0] at heq
      have := congrArg Fin.val (τ.injective heq)
      simp only [min_eq_left (by omega : L + i ≤ n - 1),
        min_eq_left (by omega : L + j ≤ n - 1)] at this
      omega
  have hpin2 := (cycle_pin ha1 ha2 x2 g2 R R hR1 hR1 hx2_0 hg2_0 hx2_1 hx2_adj hg2_adj
    hx2_last hg2_last hx2_inj hg2_inj).2
  refine ⟨b₀, b₁, b₂, rfl, ?_⟩
  ext k
  by_cases hkL : k.1 ≤ L
  · have := hpin1 k.1 hkL
    dsimp [x, g] at this
    simp only [min_eq_left hkL] at this
    have hτ1 : autoPerm n a ha1 ha2 b₀ b₁ 0 ⟨k.1, by omega⟩ =
        autoPerm n a ha1 ha2 b₀ b₁ b₂ ⟨k.1, by omega⟩ := by
      unfold autoPerm
      by_cases hb0 : b₀ = 0
      · simp only [hb0, ↓reduceIte, Equiv.Perm.mul_apply]
        by_cases hb2 : b₂ = 0
        · simp [hb2]
        · have hrev2 : rev2Perm n a ha2 ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
            ext
            simp only [rev2Perm_val]
            have : a = L := by simp [L, hb0]
            split_ifs <;> omega
          simp [hb2, hrev2]
      · simp only [hb0, ↓reduceIte, Equiv.Perm.mul_apply]
        by_cases hb2 : b₂ = 0
        · simp [hb2]
        · have hrev2 : rev2Perm n (n - 1 - a) (by omega) ⟨k.1, by omega⟩ = ⟨k.1, by omega⟩ := by
            ext
            simp only [rev2Perm_val]
            have : n - 1 - a = L := by simp [L, hb0]
            split_ifs <;> omega
          simp [hb2, hrev2]
    rw [this, hτ1]
  · have := hpin2 (k.1 - L) (by omega)
    have hknz : k.1 - L ≠ 0 := by omega
    have hmin : min (L + (k.1 - L)) (n - 1) = k.1 := by omega
    dsimp [x2, g2] at this
    simp only [hknz, ↓reduceIte, hmin] at this
    exact congrArg Fin.val this

lemma fiber_card_eight {n : ℕ} [NeZero n] (_hn : 5 ≤ n) {a : ℕ} (ha1 : 2 ≤ a) (ha2 : a ≤ n - 3)
    (π : Equiv.Perm (Fin n)) :
    (((Finset.Icc 2 (n - 3)) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))).filter
      (fun p => mapPerm p.2 (baseGraph n p.1) = mapPerm π (baseGraph n a))).card = 8 := by
  let f : Fin 2 × Fin 2 × Fin 2 → ℕ × Equiv.Perm (Fin n) :=
    fun b => ((if b.1 = 0 then a else n - 1 - a), π * autoPerm n a ha1 ha2 b.1 b.2.1 b.2.2)
  have hinj : Function.Injective f := by
    intro b c h
    change ((if b.1 = 0 then a else n - 1 - a), π * autoPerm n a ha1 ha2 b.1 b.2.1 b.2.2) =
        ((if c.1 = 0 then a else n - 1 - a), π * autoPerm n a ha1 ha2 c.1 c.2.1 c.2.2) at h
    have hfst : (if b.1 = 0 then a else n - 1 - a) = if c.1 = 0 then a else n - 1 - a :=
      congrArg Prod.fst h
    have hsnd : autoPerm n a ha1 ha2 b.1 b.2.1 b.2.2 = autoPerm n a ha1 ha2 c.1 c.2.1 c.2.2 :=
      mul_left_cancel (congrArg Prod.snd h)
    exact auto_inj ha1 ha2 (Prod.ext hfst hsnd)
  have hset :
      ((Finset.Icc 2 (n - 3)) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))).filter
        (fun p => mapPerm p.2 (baseGraph n p.1) = mapPerm π (baseGraph n a)) =
      Finset.univ.image f := by
    ext ⟨a', π'⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ,
      and_true, Finset.mem_image, true_and]
    constructor
    · rintro ⟨⟨ha1', ha2'⟩, hmap⟩
      have hmap' : mapPerm (π⁻¹ * π') (baseGraph n a') = baseGraph n a := by
        rw [mapPerm_mul, hmap, ← mapPerm_mul, inv_mul_cancel, mapPerm_one]
      rcases fiber_baseGraph_eq ha1 ha2 ha1' ha2' (π⁻¹ * π') hmap' with ⟨b₀, b₁, b₂, rfl, hσ⟩
      refine ⟨(b₀, b₁, b₂), Prod.ext rfl ?_⟩
      dsimp [f]
      rw [← hσ]
      group
    · rintro ⟨⟨b₀, b₁, b₂⟩, heq⟩
      have ha_eq : a' = if b₀ = 0 then a else n - 1 - a := (congrArg Prod.fst heq).symm
      have hπ_eq : π' = π * autoPerm n a ha1 ha2 b₀ b₁ b₂ := (congrArg Prod.snd heq).symm
      subst ha_eq hπ_eq
      refine ⟨⟨by split_ifs <;> omega, by split_ifs <;> omega⟩, ?_⟩
      rw [mapPerm_mul, mapPerm_auto ha1 ha2]
  rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  decide

end Automorphisms

section Surjectivity

lemma extract_cycle {n : ℕ} (_hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (h : Fin n) (hdeg_other : ∀ v, v ≠ h → G.degree v = 2)
    (v₁ : Fin n) (hadj1 : G.Adj h v₁) :
    ∃ (a : ℕ) (u : ℕ → Fin n), 2 ≤ a ∧ a < n ∧
      u 0 = h ∧ u 1 = v₁ ∧
      (∀ k, k < a → G.Adj (u k) (u (k + 1))) ∧
      G.Adj (u a) h ∧
      (∀ i j, i ≤ a → j ≤ a → u i = u j → i = j) := by
  classical
  let nextVert : Fin n × Fin n → Fin n := fun p =>
    if hcond : p.2 ≠ h ∧ G.Adj p.1 p.2 then
      have hdeg2 : G.degree p.2 = 2 := hdeg_other p.2 hcond.1
      have hcard1 : ((G.neighborFinset p.2).erase p.1).card = 1 := by
        rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hcond.2.symm),
          G.card_neighborFinset_eq_degree, hdeg2]
      Classical.choose (Finset.card_eq_one.mp hcard1)
    else h
  have hnext : ∀ prev curr : Fin n, curr ≠ h → G.Adj prev curr →
      G.Adj curr (nextVert (prev, curr)) ∧ nextVert (prev, curr) ≠ prev := by
    intro prev curr hne hadj
    dsimp [nextVert]
    rw [dif_pos ⟨hne, hadj⟩]
    set s := (G.neighborFinset curr).erase prev
    have hcard1 : s.card = 1 := by
      rw [Finset.card_erase_of_mem ((G.mem_neighborFinset _ _).mpr hadj.symm),
        G.card_neighborFinset_eq_degree, hdeg_other curr hne]
    have hmem : Classical.choose (Finset.card_eq_one.mp hcard1) ∈ s := by
      have : ∀ t : Finset (Fin n), t = {Classical.choose (Finset.card_eq_one.mp hcard1)} →
          Classical.choose (Finset.card_eq_one.mp hcard1) ∈ t :=
        fun _ ht => ht ▸ Finset.mem_singleton_self _
      exact this s (Classical.choose_spec (Finset.card_eq_one.mp hcard1))
    have hmem' := Finset.mem_erase.mp hmem
    exact ⟨(G.mem_neighborFinset _ _).mp hmem'.2, hmem'.1⟩
  let stepFn : Fin n × Fin n → Fin n × Fin n := fun p => (p.2, nextVert p)
  let seq : ℕ → Fin n × Fin n := fun k => stepFn^[k] (h, v₁)
  let u : ℕ → Fin n := fun k => if k = 0 then h else (seq (k - 1)).2
  have hu0 : u 0 = h := rfl
  have hu1 : u 1 = v₁ := rfl
  have hseq_pair : ∀ k, 1 ≤ k → seq (k - 1) = (u (k - 1), u k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ k ih =>
      rcases k with _ | k
      · rfl
      · have ih' := ih (by omega)
        have hstep_seq : seq (k + 1) = stepFn (seq k) :=
          Function.iterate_succ_apply' stepFn k (h, v₁)
        simp only [Nat.add_sub_cancel] at ih' ⊢
        rw [hstep_seq]
        refine Prod.ext (by dsimp [stepFn]; rw [ih']) ?_
        dsimp [u]
        rw [hstep_seq]
  have hu_step : ∀ k, 1 ≤ k → u k ≠ h → G.Adj (u (k - 1)) (u k) →
      G.Adj (u k) (u (k + 1)) ∧ u (k + 1) ≠ u (k - 1) := by
    intro k hk hne hadj
    have hsp := hseq_pair k hk
    have hu_next : u (k + 1) = nextVert (u (k - 1), u k) := by
      have h1 : seq k = stepFn (seq (k - 1)) := by
        have hk1 : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk1]
        exact Function.iterate_succ_apply' stepFn (k - 1) (h, v₁)
      change (seq k).2 = nextVert (u (k - 1), u k)
      rw [h1, hsp]
    rw [hu_next]
    exact hnext (u (k - 1)) (u k) hne hadj
  have hstop_ex : ∃ j : ℕ, 1 ≤ j ∧ (u j = h ∨ ∃ i, 1 ≤ i ∧ i < j ∧ u i = u j) := by
    by_contra hnone
    push Not at hnone
    have hinj : Set.InjOn u (Finset.range (n + 1)) := by
      intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      rcases lt_trichotomy i j with hlt | rfl | hgt
      · rcases i with _ | i
        · have := hnone j (by omega)
          exact absurd (hij.symm.trans hu0) this.1
        · exact absurd hij ((hnone j (by omega)).2 (i + 1) (by omega) hlt)
      · rfl
      · rcases j with _ | j
        · have := hnone i (by omega)
          exact absurd (hij.trans hu0) this.1
        · exact absurd hij.symm ((hnone i (by omega)).2 (j + 1) (by omega) hgt)
    have hcard := Finset.card_le_card_of_injOn u (fun _ _ => Finset.mem_univ _) hinj
    simp at hcard
  let j := Nat.find hstop_ex
  have hj_spec := Nat.find_spec hstop_ex
  have hj1 : 1 ≤ j := hj_spec.1
  have hlt_j : ∀ k, 1 ≤ k → k < j → u k ≠ h ∧ ∀ i, 1 ≤ i → i < k → u i ≠ u k := by
    intro k hk1 hkj
    have := Nat.find_min hstop_ex hkj
    push Not at this
    exact this hk1
  have h_adj_prefix : ∀ k, k < j → G.Adj (u k) (u (k + 1)) := by
    intro k hk
    induction k with
    | zero => simpa [hu0, hu1] using hadj1
    | succ k ih =>
      have hk1 : k + 1 < j := hk
      have hne := (hlt_j (k + 1) (by omega) hk1).1
      exact (hu_step (k + 1) (by omega) hne (ih (by omega))).1
  have hj_h : u j = h := by
    rcases hj_spec.2 with hEq | ⟨i, hi1, hij, huij⟩
    · exact hEq
    · exfalso
      have hji : i + 1 < j := by
        by_contra hle
        have hj_eq : j = i + 1 := by omega
        have hadj := h_adj_prefix i (by omega)
        rw [← hj_eq, huij] at hadj
        exact G.ne_of_adj hadj rfl
      have hui_ne : u i ≠ h := (hlt_j i hi1 (by omega)).1
      have hdeg2 : G.degree (u i) = 2 := hdeg_other (u i) hui_ne
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
      have hadj_prev : G.Adj (u i) (u (i - 1)) := by
        simpa [Nat.sub_add_cancel hi1] using (h_adj_prefix (i - 1) (by omega)).symm
      have hadj_next : G.Adj (u i) (u (i + 1)) := h_adj_prefix i (by omega)
      have hne_pn : u (i - 1) ≠ u (i + 1) := by
        rcases eq_or_lt_of_le hi1 with rfl | hi2
        · rw [hu0]
          exact Ne.symm (hlt_j 2 (by omega) (by omega)).1
        · exact (hlt_j (i + 1) (by omega) (by omega)).2 (i - 1) (by omega) (by omega)
      have hset : G.neighborFinset (u i) = {u (i - 1), u (i + 1)} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro w hw
          simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hadj_prev
          · exact (G.mem_neighborFinset _ _).mpr hadj_next
        · rw [hdeg2, Finset.card_pair hne_pn]
      have hadj_j1 : G.Adj (u i) (u (j - 1)) := by
        rw [huij]
        have := (h_adj_prefix (j - 1) (by omega)).symm
        rwa [Nat.sub_add_cancel hj1] at this
      have hmem_j1 : u (j - 1) ∈ G.neighborFinset (u i) := (G.mem_neighborFinset _ _).mpr hadj_j1
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem_j1
      rcases hmem_j1 with heq | heq
      · rcases eq_or_lt_of_le hi1 with rfl | hi2
        · rw [hu0] at heq
          exact (hlt_j (j - 1) (by omega) (by omega)).1 heq
        · exact (hlt_j (j - 1) (by omega) (by omega)).2 (i - 1) (by omega) (by omega) heq.symm
      · rcases eq_or_lt_of_le (by omega : i + 1 ≤ j - 1) with hEq2 | hlt2
        · have hj_eq : j = i + 2 := by omega
          have hstep2 := (hu_step (i + 1) (by omega)
            (hlt_j (i + 1) (by omega) (by omega)).1
            (h_adj_prefix i (by omega))).2
          rw [Nat.add_sub_cancel, ← hj_eq] at hstep2
          exact hstep2 huij.symm
        · exact (hlt_j (j - 1) (by omega) (by omega)).2 (i + 1) (by omega) hlt2 heq.symm
  have hj2 : 2 ≤ j := by
    by_contra hlt
    have hj_eq : j = 1 := by omega
    rw [hj_eq, hu1] at hj_h
    rw [hj_h] at hadj1
    exact G.ne_of_adj hadj1 rfl
  have hj3 : 3 ≤ j := by
    by_contra hlt
    have hj_eq : j = 2 := by omega
    have hstep1 := (hu_step 1 le_rfl (hlt_j 1 le_rfl (by omega)).1
      (by simpa [hu0, hu1] using hadj1)).2
    rw [show (1 + 1 : ℕ) = 2 from rfl, Nat.sub_self, hu0, ← hj_eq, hj_h] at hstep1
    exact hstep1 rfl
  let a := j - 1
  have ha_def : a = j - 1 := rfl
  have ha2 : 2 ≤ a := by omega
  have hinj_a : ∀ i k, i ≤ a → k ≤ a → u i = u k → i = k := by
    intro i k hi hk hik
    rcases lt_trichotomy i k with hlt | rfl | hgt
    · rcases i with _ | i
      · rw [hu0] at hik
        exact absurd hik.symm (hlt_j k (by omega) (by omega)).1
      · exact absurd hik ((hlt_j k (by omega) (by omega)).2 (i + 1) (by omega) hlt)
    · rfl
    · rcases k with _ | k
      · rw [hu0] at hik
        exact absurd hik (hlt_j i (by omega) (by omega)).1
      · exact absurd hik.symm ((hlt_j i (by omega) (by omega)).2 (k + 1) (by omega) hgt)
  have han : a < n := by
    have hinj_fin : Set.InjOn u (Finset.range (a + 1)) := fun i hi k hk hik =>
      hinj_a i k (by simpa [Finset.mem_range] using hi)
        (by simpa [Finset.mem_range] using hk) hik
    have hcard := Finset.card_le_card_of_injOn u (fun _ _ => Finset.mem_univ _) hinj_fin
    simp at hcard
    omega
  refine ⟨a, u, ha2, han, hu0, hu1, fun k hk => h_adj_prefix k (by omega), ?_, hinj_a⟩
  have := h_adj_prefix a (by omega)
  rwa [show a + 1 = j by omega, hj_h] at this

lemma surjective_to_S {n : ℕ} (hn : 5 ≤ n) {G : SimpleGraph (Fin n)}
    (hconn : G.Connected) (heven : ∀ v, Even (G.degree v)) (hedges : G.edgeFinset.card = n + 1) :
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ n - 3 ∧ ∃ π : Equiv.Perm (Fin n),
      mapPerm π (baseGraph n a) = G := by
  classical
  have : NeZero n := ⟨by omega⟩
  obtain ⟨h, hdeg_h, hdeg_other⟩ := degree_structure hn hconn heven hedges
  have hNh_pos : (G.neighborFinset h).Nonempty := by
    rw [← Finset.card_pos, G.card_neighborFinset_eq_degree, hdeg_h]
    omega
  rcases hNh_pos with ⟨v₁, hv₁⟩
  obtain ⟨a, u, ha2, _han, hu0, hu1, huadj, hulast, huinj⟩ :=
    extract_cycle hn h hdeg_other v₁ ((G.mem_neighborFinset _ _).mp hv₁)
  have hu1_mem : u 1 ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr (hu0 ▸ huadj 0 (by omega))
  have hua_mem : u a ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr hulast.symm
  have hu1a_ne : u 1 ≠ u a := fun heq => by
    have := huinj 1 a (by omega) le_rfl heq
    omega
  have hrem_card : (((G.neighborFinset h).erase (u 1)).erase (u a)).card = 2 := by
    rw [Finset.card_erase_of_mem, Finset.card_erase_of_mem hu1_mem,
      G.card_neighborFinset_eq_degree, hdeg_h]
    exact Finset.mem_erase.mpr ⟨hu1a_ne.symm, hua_mem⟩
  have hrem_ne : (((G.neighborFinset h).erase (u 1)).erase (u a)).Nonempty := by
    rw [← Finset.card_pos, hrem_card]
    omega
  rcases hrem_ne with ⟨w₁, hw₁⟩
  have hw₁_er := Finset.mem_erase.mp hw₁
  have hw₁_er2 := Finset.mem_erase.mp hw₁_er.2
  have hw₁_ne_ua : w₁ ≠ u a := hw₁_er.1
  have hw₁_ne_u1 : w₁ ≠ u 1 := hw₁_er2.1
  have hw₁_adj : G.Adj h w₁ := (G.mem_neighborFinset _ _).mp hw₁_er2.2
  obtain ⟨b, w, hb2, _hbn, hw0, hw1, hwadj, hwlast, hwinj⟩ :=
    extract_cycle hn h hdeg_other w₁ hw₁_adj
  have hdisj : ∀ i k, 1 ≤ i → i ≤ a → 1 ≤ k → k ≤ b → u i ≠ w k := by
    intro i k hi1 hia hk1 hkb heq
    have hex : ∃ k₀, 1 ≤ k₀ ∧ k₀ ≤ b ∧ ∃ i₀, 1 ≤ i₀ ∧ i₀ ≤ a ∧ w k₀ = u i₀ :=
      ⟨k, hk1, hkb, i, hi1, hia, heq.symm⟩
    let k₀ := Nat.find hex
    have hk₀ := Nat.find_spec hex
    rcases hk₀ with ⟨hk₀1, hk₀b, i₀, hi₀1, hi₀a, hwu⟩
    have hui₀_ne : u i₀ ≠ h := fun hh => by
      have := huinj i₀ 0 (by omega) (by omega) (hh.trans hu0.symm)
      omega
    have hdeg2 : G.degree (u i₀) = 2 := hdeg_other (u i₀) hui₀_ne
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
    let nxt := if i₀ < a then u (i₀ + 1) else h
    have hadj_prev : G.Adj (u i₀) (u (i₀ - 1)) := by
      simpa [Nat.sub_add_cancel hi₀1] using (huadj (i₀ - 1) (by omega)).symm
    have hadj_nxt : G.Adj (u i₀) nxt := by
      dsimp [nxt]
      split_ifs with hlt
      · exact huadj i₀ hlt
      · have : i₀ = a := by omega
        subst this
        exact hulast
    have hne_pn : u (i₀ - 1) ≠ nxt := by
      dsimp [nxt]
      split_ifs with hlt
      · intro hh
        have := huinj (i₀ - 1) (i₀ + 1) (by omega) (by omega) hh
        omega
      · intro hh
        have : i₀ = a := by omega
        have := huinj (i₀ - 1) 0 (by omega) (by omega) (hh.trans hu0.symm)
        omega
    have hset : G.neighborFinset (u i₀) = {u (i₀ - 1), nxt} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact (G.mem_neighborFinset _ _).mpr hadj_prev
        · exact (G.mem_neighborFinset _ _).mpr hadj_nxt
      · rw [hdeg2, Finset.card_pair hne_pn]
    have hadj_wk : G.Adj (u i₀) (w (k₀ - 1)) := by
      rw [← hwu]
      convert (hwadj (k₀ - 1) (by omega)).symm using 2
      exact (Nat.sub_add_cancel hk₀1).symm
    have hmem_wk : w (k₀ - 1) ∈ G.neighborFinset (u i₀) := (G.mem_neighborFinset _ _).mpr hadj_wk
    rw [hset, Finset.mem_insert, Finset.mem_singleton] at hmem_wk
    rcases eq_or_lt_of_le hk₀1 with hk1_eq | hk1_gt
    · have hk₀_def : k₀ = 1 := hk1_eq.symm
      rw [hk₀_def, Nat.sub_self, hw0] at hmem_wk
      rcases hmem_wk with hp | hn_eq
      · have hi₀_eq1 : i₀ = 1 := by
          by_contra hne1
          have := huinj (i₀ - 1) 0 (by omega) (by omega) (hp.symm.trans hu0.symm)
          omega
        subst hi₀_eq1
        have hw1' : w 1 = u 1 := by
          have : w 1 = w k₀ := congrArg w hk₀_def.symm
          exact this.trans hwu
        rw [hw1] at hw1'
        exact hw₁_ne_u1 hw1'
      · dsimp [nxt] at hn_eq
        split_ifs at hn_eq with hlt
        · have := huinj (i₀ + 1) 0 (by omega) (by omega) (hn_eq.symm.trans hu0.symm)
          omega
        · have hi₀_eqa : i₀ = a := by omega
          have hwa' : w 1 = u a := by
            have : w 1 = w k₀ := congrArg w hk₀_def.symm
            exact this.trans (hwu.trans (congrArg u hi₀_eqa))
          rw [hw1] at hwa'
          exact hw₁_ne_ua hwa'
    · have hmin : ¬ (∃ i', 1 ≤ i' ∧ i' ≤ a ∧ w (k₀ - 1) = u i') := by
        have := Nat.find_min hex (show k₀ - 1 < k₀ by omega)
        push Not at this
        rintro ⟨i', hi'1, hi'a, heq'⟩
        exact this (by omega) (by omega) i' hi'1 hi'a heq'
      rcases hmem_wk with hp | hn_eq
      · rcases eq_or_lt_of_le hi₀1 with rfl | hi2
        · rw [Nat.sub_self, hu0] at hp
          have := hwinj (k₀ - 1) 0 (by omega) (by omega) (hp.trans hw0.symm)
          omega
        · exact hmin ⟨i₀ - 1, by omega, by omega, hp⟩
      · dsimp [nxt] at hn_eq
        split_ifs at hn_eq with hlt
        · exact hmin ⟨i₀ + 1, by omega, by omega, hn_eq⟩
        · have := hwinj (k₀ - 1) 0 (by omega) (by omega) (hn_eq.trans hw0.symm)
          omega
  let U1 := (Finset.range (a + 1)).image u
  let U2 := (Finset.Icc 1 b).image w
  let U := U1 ∪ U2
  have hU_closed : ∀ x ∈ U, ∀ y, G.Adj x y → y ∈ U := by
    intro x hx y hadj
    have mem_U1 : ∀ i, i ≤ a → u i ∈ U := fun i hi =>
      Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)
    have mem_U2 : ∀ k, 1 ≤ k → k ≤ b → w k ∈ U := fun k hk1 hkb =>
      Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk1, hkb⟩, rfl⟩)
    have hhU : h ∈ U := hu0 ▸ mem_U1 0 (by omega)
    rcases Finset.mem_union.mp hx with hx1 | hx2
    · rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
      rw [Finset.mem_range] at hi
      rcases Nat.eq_zero_or_pos i with rfl | hi1
      · rw [hu0] at hadj
        have hw1_mem : w 1 ∈ G.neighborFinset h :=
          (G.mem_neighborFinset _ _).mpr (hw0 ▸ hwadj 0 (by omega))
        have hwb_mem : w b ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr hwlast.symm
        have hw1b_ne : w 1 ≠ w b := fun heq => by
          have := hwinj 1 b (by omega) le_rfl heq
          omega
        have h4 : G.neighborFinset h = {u 1, u a, w 1, w b} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl <;> assumption
          · rw [G.card_neighborFinset_eq_degree, hdeg_h]
            have h13 : u 1 ≠ w 1 := hdisj 1 1 (by omega) (by omega) (by omega) (by omega)
            have h14 : u 1 ≠ w b := hdisj 1 b (by omega) (by omega) (by omega) (by omega)
            have h23 : u a ≠ w 1 := hdisj a 1 (by omega) (by omega) (by omega) (by omega)
            have h24 : u a ≠ w b := hdisj a b (by omega) (by omega) (by omega) (by omega)
            rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
              Finset.card_insert_of_notMem, Finset.card_singleton] <;>
              simp [hu1a_ne, h13, h14, h23, h24, hw1b_ne]
        have hymem : y ∈ G.neighborFinset h := (G.mem_neighborFinset _ _).mpr hadj
        rw [h4, Finset.mem_insert, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl | rfl | rfl
        · exact mem_U1 1 (by omega)
        · exact mem_U1 a (by omega)
        · exact mem_U2 1 (by omega) (by omega)
        · exact mem_U2 b (by omega) (by omega)
      · have hui_ne : u i ≠ h := fun hh => by
          have := huinj i 0 (by omega) (by omega) (hh.trans hu0.symm)
          omega
        have hdeg2 := hdeg_other (u i) hui_ne
        rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
        let nxt := if i < a then u (i + 1) else h
        have hadj_prev : G.Adj (u i) (u (i - 1)) := by
          simpa [Nat.sub_add_cancel hi1] using (huadj (i - 1) (by omega)).symm
        have hadj_nxt : G.Adj (u i) nxt := by
          dsimp [nxt]
          split_ifs with hlt
          · exact huadj i hlt
          · have : i = a := by omega
            subst this
            exact hulast
        have hne_pn : u (i - 1) ≠ nxt := by
          dsimp [nxt]
          split_ifs with hlt
          · intro hh
            have := huinj (i - 1) (i + 1) (by omega) (by omega) hh
            omega
          · intro hh
            have : i = a := by omega
            have := huinj (i - 1) 0 (by omega) (by omega) (hh.trans hu0.symm)
            omega
        have hset : G.neighborFinset (u i) = {u (i - 1), nxt} := by
          refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
          · intro z hz
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl
            · exact (G.mem_neighborFinset _ _).mpr hadj_prev
            · exact (G.mem_neighborFinset _ _).mpr hadj_nxt
          · rw [hdeg2, Finset.card_pair hne_pn]
        have hymem : y ∈ G.neighborFinset (u i) := (G.mem_neighborFinset _ _).mpr hadj
        rw [hset, Finset.mem_insert, Finset.mem_singleton] at hymem
        rcases hymem with rfl | rfl
        · exact mem_U1 (i - 1) (by omega)
        · dsimp [nxt]
          split_ifs with hlt
          · exact mem_U1 (i + 1) (by omega)
          · exact hhU
    · rcases Finset.mem_image.mp hx2 with ⟨k, hk, rfl⟩
      rw [Finset.mem_Icc] at hk
      have hwk_ne : w k ≠ h := fun hh => by
        have := hwinj k 0 (by omega) (by omega) (hh.trans hw0.symm)
        omega
      have hdeg2 := hdeg_other (w k) hwk_ne
      rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdeg2
      let nxt := if k < b then w (k + 1) else h
      have hadj_prev : G.Adj (w k) (w (k - 1)) := by
        simpa [Nat.sub_add_cancel hk.1] using (hwadj (k - 1) (by omega)).symm
      have hadj_nxt : G.Adj (w k) nxt := by
        dsimp [nxt]
        split_ifs with hlt
        · exact hwadj k hlt
        · have : k = b := by omega
          subst this
          exact hwlast
      have hne_pn : w (k - 1) ≠ nxt := by
        dsimp [nxt]
        split_ifs with hlt
        · intro hh
          have := hwinj (k - 1) (k + 1) (by omega) (by omega) hh
          omega
        · intro hh
          have : k = b := by omega
          have := hwinj (k - 1) 0 (by omega) (by omega) (hh.trans hw0.symm)
          omega
      have hset : G.neighborFinset (w k) = {w (k - 1), nxt} := by
        refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl
          · exact (G.mem_neighborFinset _ _).mpr hadj_prev
          · exact (G.mem_neighborFinset _ _).mpr hadj_nxt
        · rw [hdeg2, Finset.card_pair hne_pn]
      have hymem : y ∈ G.neighborFinset (w k) := (G.mem_neighborFinset _ _).mpr hadj
      rw [hset, Finset.mem_insert, Finset.mem_singleton] at hymem
      rcases hymem with rfl | rfl
      · rcases eq_or_lt_of_le hk.1 with rfl | hk2
        · rw [Nat.sub_self, hw0]
          exact hhU
        · exact mem_U2 (k - 1) (by omega) (by omega)
      · dsimp [nxt]
        split_ifs with hlt
        · exact mem_U2 (k + 1) (by omega) (by omega)
        · exact hhU
  have hU_univ : U = Finset.univ := by
    rw [Finset.eq_univ_iff_forall]
    intro y
    obtain ⟨walk⟩ := hconn h y
    have hhU : h ∈ U := hu0 ▸ Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
    have hwalk : ∀ p q : Fin n, G.Walk p q → p ∈ U → q ∈ U := by
      intro p q walk'
      induction walk' with
      | nil => exact id
      | cons hadj' _ ih => exact fun hp => ih (hU_closed _ hp _ hadj')
    exact hwalk h y walk hhU
  have hU1_card : U1.card = a + 1 := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      rw [Finset.coe_range, Set.mem_Iio] at hi hj
      exact huinj i j (by omega) (by omega) hij
  have hU2_card : U2.card = b := by
    rw [Finset.card_image_of_injOn]
    · simp
    · intro i hi j hj hij
      rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
      exact hwinj i j hi.2 hj.2 hij
  have hdisjU : Disjoint U1 U2 := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨i, hi, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨k, hk, heq⟩
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Icc] at hk
    rcases Nat.eq_zero_or_pos i with rfl | hi1
    · rw [hu0] at heq
      have := hwinj 0 k (by omega) hk.2 (hw0.trans heq.symm)
      omega
    · exact hdisj i k hi1 (by omega) hk.1 hk.2 heq.symm
  have hcard_U : n = a + 1 + b := by
    have h1 := congrArg Finset.card hU_univ
    rw [Finset.card_univ, Fintype.card_fin, Finset.card_union_of_disjoint hdisjU,
      hU1_card, hU2_card] at h1
    exact h1.symm
  have ha_le : a ≤ n - 3 := by omega
  have hb_eq : b = n - 1 - a := by omega
  let π_fun : Fin n → Fin n := fun k => if k.1 ≤ a then u k.1 else w (k.1 - a)
  have hinj_π : Function.Injective π_fun := by
    intro k₁ k₂ heq
    dsimp [π_fun] at heq
    by_cases hk1 : k₁.1 ≤ a <;> by_cases hk2 : k₂.1 ≤ a
    · simp only [hk1, hk2, ↓reduceIte] at heq
      exact Fin.ext (huinj k₁.1 k₂.1 hk1 hk2 heq)
    · simp only [hk1, hk2, ↓reduceIte] at heq
      exfalso
      rcases Nat.eq_zero_or_pos k₁.1 with hk1_0 | hk1_pos
      · rw [hk1_0, hu0] at heq
        have := hwinj 0 (k₂.1 - a) (by omega) (by omega) (hw0.trans heq)
        omega
      · exact hdisj k₁.1 (k₂.1 - a) hk1_pos hk1 (by omega) (by omega) heq
    · simp only [hk1, hk2, ↓reduceIte] at heq
      exfalso
      rcases Nat.eq_zero_or_pos k₂.1 with hk2_0 | hk2_pos
      · rw [hk2_0, hu0] at heq
        have := hwinj 0 (k₁.1 - a) (by omega) (by omega) (hw0.trans heq.symm)
        omega
      · exact hdisj k₂.1 (k₁.1 - a) hk2_pos hk2 (by omega) (by omega) heq.symm
    · simp only [hk1, hk2, ↓reduceIte] at heq
      have hsub := hwinj (k₁.1 - a) (k₂.1 - a) (by omega) (by omega) heq
      exact Fin.ext (by omega)
  let π : Equiv.Perm (Fin n) := Equiv.ofBijective π_fun
    ((Fintype.bijective_iff_injective_and_card π_fun).mpr ⟨hinj_π, rfl⟩)
  have hπ_def : ∀ k : Fin n, π k = π_fun k := fun _ => rfl
  have hdir : ∀ x y : Fin n, baseDir n a x.1 y.1 → G.Adj (π x) (π y) := by
    intro x y hxy
    rw [hπ_def, hπ_def]
    dsimp [π_fun]
    rcases hxy with ⟨hx0, hy⟩ | ⟨h1, ha, hy⟩ | ⟨h1, hn', hy⟩
    · rw [if_pos (by omega), hx0, hu0]
      rcases hy with hy | hy | hy | hy
      · rw [if_pos (by omega), hy]
        simpa [hu0] using huadj 0 (by omega)
      · have hya : y.1 = a := by omega
        rw [if_pos (by omega), hya]
        exact hulast.symm
      · rw [if_neg (by omega), hy, show a + 1 - a = 1 by omega]
        simpa [hw0] using hwadj 0 (by omega)
      · have hyn : y.1 = n - 1 := by omega
        rw [if_neg (by omega), hyn, show n - 1 - a = b by omega]
        exact hwlast.symm
    · rw [if_pos (by omega), if_pos (by omega), hy]
      exact huadj x.1 ha
    · rw [if_neg (by omega), if_neg (by omega), hy, show x.1 + 1 - a = (x.1 - a) + 1 by omega]
      exact hwadj (x.1 - a) (by omega)
  have hadj_sub : ∀ v w : Fin n, (mapPerm π (baseGraph n a)).Adj v w → G.Adj v w := by
    intro v w hvw
    rw [← Equiv.apply_symm_apply π v, ← Equiv.apply_symm_apply π w] at hvw ⊢
    rw [mapPerm_adj] at hvw
    rcases hvw with h | h
    · exact hdir _ _ h
    · exact (hdir _ _ h).symm
  have hsub_nf : ∀ v : Fin n, (mapPerm π (baseGraph n a)).neighborFinset v ⊆ G.neighborFinset v := by
    intro v w hw
    rw [SimpleGraph.mem_neighborFinset] at hw ⊢
    exact hadj_sub v w hw
  have hdeg_le : ∀ v ∈ Finset.univ, (mapPerm π (baseGraph n a)).degree v ≤ G.degree v := by
    intro v _
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← G.card_neighborFinset_eq_degree]
    exact Finset.card_le_card (hsub_nf v)
  have hdeg_sum_eq : ∑ v ∈ Finset.univ, (mapPerm π (baseGraph n a)).degree v =
      ∑ v ∈ Finset.univ, G.degree v := by
    rw [(mapPerm π (baseGraph n a)).sum_degrees_eq_twice_card_edges,
      G.sum_degrees_eq_twice_card_edges, mapPerm_edges, baseGraph_edges ha2 ha_le, hedges]
  have hdeg_eq := (Finset.sum_eq_sum_iff_of_le hdeg_le).mp hdeg_sum_eq
  have hmap_eq : mapPerm π (baseGraph n a) = G := by
    ext v w
    rw [← SimpleGraph.mem_neighborFinset, ← G.mem_neighborFinset]
    have hnf_eq : (mapPerm π (baseGraph n a)).neighborFinset v = G.neighborFinset v := by
      apply Finset.eq_of_subset_of_card_le (hsub_nf v)
      rw [G.card_neighborFinset_eq_degree, SimpleGraph.card_neighborFinset_eq_degree,
        hdeg_eq v (Finset.mem_univ v)]
    rw [hnf_eq]
  exact ⟨a, ha2, ha_le, π, hmap_eq⟩

end Surjectivity

theorem main : ∀ n : ℕ, 4 ≤ n → (T n (n + 1) : ℚ) = (n.factorial : ℚ) * ((n : ℚ) - 4) / 8 := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hn5
  · rw [T_four]
    norm_num
  have hn5' : 5 ≤ n := hn5
  have : NeZero n := ⟨by omega⟩
  let S : Finset (SimpleGraph (Fin n)) := Finset.univ.filter (fun G =>
    G.Connected ∧ (∀ v, Even (G.degree v)) ∧ G.edgeFinset.card = n + 1)
  let P : Finset (ℕ × Equiv.Perm (Fin n)) :=
    (Finset.Icc 2 (n - 3)) ×ˢ (Finset.univ : Finset (Equiv.Perm (Fin n)))
  let Φ : ℕ × Equiv.Perm (Fin n) → SimpleGraph (Fin n) := fun p => mapPerm p.2 (baseGraph n p.1)
  have hmaps : ∀ p ∈ P, Φ p ∈ S := by
    rintro ⟨a, π⟩ hp
    simp only [P, Finset.mem_product, Finset.mem_Icc, Finset.mem_univ, and_true] at hp
    rcases hp with ⟨ha1, ha2⟩
    simp only [S, Φ, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨mapPerm_connected π (baseGraph_connected ha1 ha2), fun v => ?_, ?_⟩
    · rw [← Equiv.apply_symm_apply π v, mapPerm_degree]
      by_cases hv0 : π.symm v = 0
      · rw [hv0, baseGraph_deg_zero ha1 ha2]
        exact ⟨2, rfl⟩
      · rw [baseGraph_deg_pos ha1 ha2 hv0]
        exact ⟨1, rfl⟩
    · rw [mapPerm_edges, baseGraph_edges ha1 ha2]
  have hfiber : ∀ G ∈ S, (P.filter (fun p => Φ p = G)).card = 8 := by
    intro G hG
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hG
    rcases hG with ⟨hconn, heven, hedges⟩
    rcases surjective_to_S hn5' hconn heven hedges with ⟨a, ha1, ha2, π, rfl⟩
    exact fiber_card_eight hn5' ha1 ha2 π
  have hcount := Finset.card_eq_sum_card_fiberwise (f := Φ) (s := P) (t := S) hmaps
  have hsum8 : ∑ G ∈ S, (P.filter (fun p => Φ p = G)).card = ∑ _G ∈ S, 8 :=
    Finset.sum_congr rfl hfiber
  rw [hsum8, Finset.sum_const, smul_eq_mul] at hcount
  have hP_card : P.card = (n - 4) * n.factorial := by
    simp only [P, Finset.card_product, Nat.card_Icc, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin]
    congr 1
  have hnat : S.card * 8 = (n - 4) * n.factorial := by
    rw [← hcount, hP_card]
  have hTS : T n (n + 1) = S.card := T_eq_card_S n
  rw [hTS]
  have hQ : (S.card : ℚ) * 8 = ((n - 4 : ℕ) : ℚ) * (n.factorial : ℚ) := by exact_mod_cast hnat
  have hsub : ((n - 4 : ℕ) : ℚ) = (n : ℚ) - 4 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  rw [hsub] at hQ
  linarith

end OEISA341743Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a341743.main := @OEISA341743Proof.main
