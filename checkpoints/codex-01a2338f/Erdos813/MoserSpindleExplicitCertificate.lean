import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fintype

/-!
# A finite certificate for the Moser spindle lemma

This is the seven-vertex case of Lemma 3.6 of Bučić and Sudakov, *Large
Independent Sets from Local Considerations*. A graph without a four-clique,
an independent triple, or a Moser spindle would satisfy the clauses below.
A resolution certificate proves that those clauses are inconsistent.

https://people.math.ethz.ch/~sudakovb/local-to-global-independent-sets.pdf
-/

namespace MoserSpindle

private abbrev Edge := Fin 7 × Fin 7
private abbrev Literal := Edge × Bool
private abbrev Clause := List Literal
private abbrev Step := Nat × Nat × Edge

private def edge (a b : Fin 7) : Edge := if a ≤ b then (a, b) else (b, a)

private def edgeAdj (G : SimpleGraph (Fin 7)) (p : Edge) : Prop := G.Adj p.1 p.2

private theorem adj_edge (G : SimpleGraph (Fin 7)) (a b : Fin 7) :
    edgeAdj G (edge a b) ↔ G.Adj a b := by
  by_cases hab : a ≤ b
  · simp [edgeAdj, edge, hab]
  · simp [edgeAdj, edge, hab, G.adj_comm b a]

private theorem edge_distinct {a b : Fin 7} (h : a ≠ b) : (edge a b).1 ≠ (edge a b).2 := by
  by_cases hab : a ≤ b
  · simpa [edge, hab] using h
  · simpa [edge, hab] using h.symm

private def evalLit (p : Edge → Prop) (l : Literal) : Prop := if l.2 then p l.1 else ¬ p l.1

private def Sat (p : Edge → Prop) (c : Clause) : Prop := ∃ l ∈ c, evalLit p l

private abbrev PackedClause := Nat × Nat

private def edgeKey (e : Edge) : Nat := e.1.val * 7 + e.2.val

private theorem edgeKey_injective : Function.Injective edgeKey := by
  intro ⟨a, b⟩ ⟨c, d⟩ h
  have ha := a.isLt
  have hb := b.isLt
  have hc := c.isLt
  have hd := d.isLt
  change a.val * 7 + b.val = c.val * 7 + d.val at h
  apply Prod.ext
  · apply Fin.ext
    change a.val = c.val
    omega
  · apply Fin.ext
    change b.val = d.val
    omega

private def keyProp (p : Edge → Prop) (i : Nat) : Prop := ∃ e, edgeKey e = i ∧ p e

private theorem keyProp_iff {p : Edge → Prop} (e : Edge) : keyProp p (edgeKey e) ↔ p e := by
  constructor
  · rintro ⟨f, hf, hp⟩
    rwa [edgeKey_injective hf] at hp
  · exact fun hp => ⟨e, rfl, hp⟩

private def PackedSat (p : Nat → Prop) (c : PackedClause) : Prop :=
  (∃ i, c.1.testBit i = true ∧ p i) ∨ (∃ i, c.2.testBit i = true ∧ ¬ p i)

private def mergeBits (a b : PackedClause) : PackedClause := (a.1 ||| b.1, a.2 ||| b.2)

private def packLiteral (l : Literal) : PackedClause :=
  if l.2 then (2 ^ edgeKey l.1, 0) else (0, 2 ^ edgeKey l.1)

private def pack (c : Clause) : PackedClause := c.foldr (mergeBits ∘ packLiteral) (0, 0)

private theorem sat_merge_left {p : Nat → Prop} {a : PackedClause} (b : PackedClause)
    (ha : PackedSat p a) : PackedSat p (mergeBits a b) := by
  rcases ha with ⟨i, hi, hp⟩ | ⟨i, hi, hp⟩
  · exact Or.inl ⟨i, by simp [mergeBits, Nat.testBit_or, hi], hp⟩
  · exact Or.inr ⟨i, by simp [mergeBits, Nat.testBit_or, hi], hp⟩

private theorem sat_merge_right {p : Nat → Prop} (a : PackedClause) {b : PackedClause}
    (hb : PackedSat p b) : PackedSat p (mergeBits a b) := by
  have hab : mergeBits a b = mergeBits b a := by
    simp only [mergeBits, Nat.or_comm]
  rw [hab]
  exact sat_merge_left a hb

private theorem sat_packLiteral {p : Edge → Prop} {l : Literal} (hl : evalLit p l) :
    PackedSat (keyProp p) (packLiteral l) := by
  rcases l with ⟨e, b⟩
  cases b
  · refine Or.inr ⟨edgeKey e, by simp [packLiteral], ?_⟩
    exact fun h => (show ¬ p e from hl) ((keyProp_iff e).mp h)
  · refine Or.inl ⟨edgeKey e, by simp [packLiteral], ?_⟩
    exact (keyProp_iff e).mpr hl

private theorem sat_pack {p : Edge → Prop} {c : Clause} (h : Sat p c) :
    PackedSat (keyProp p) (pack c) := by
  induction c with
  | nil => simp [Sat] at h
  | cons l rest ih =>
      rcases h with ⟨a, ha, hp⟩
      change PackedSat (keyProp p) (mergeBits (packLiteral l) (pack rest))
      rcases List.mem_cons.mp ha with rfl | ha
      · exact sat_merge_left _ (sat_packLiteral hp)
      · exact sat_merge_right _ (ih ⟨a, ha, hp⟩)

private def clearBit (bits i : Nat) : Nat := bits ^^^ (bits &&& (2 ^ i))

private theorem testBit_clearBit_ne (bits : Nat) {i j : Nat} (h : i ≠ j) :
    (clearBit bits i).testBit j = bits.testBit j := by
  simp [clearBit, Nat.testBit_xor, Nat.testBit_and, h]

private def resolve (a b : PackedClause) (i : Nat) : PackedClause :=
  (clearBit a.1 i ||| b.1, a.2 ||| clearBit b.2 i)

private theorem sat_resolve {p : Nat → Prop} {a b : PackedClause} (i : Nat)
    (ha : PackedSat p a) (hb : PackedSat p b) : PackedSat p (resolve a b i) := by
  rcases ha with ⟨j, hj, hp⟩ | ⟨j, hj, hp⟩
  · by_cases hi : i = j
    · subst j
      rcases hb with ⟨k, hk, hp'⟩ | ⟨k, hk, hp'⟩
      · exact Or.inl ⟨k, by simp [resolve, Nat.testBit_or, hk], hp'⟩
      · by_cases h : i = k
        · subst k
          exact (hp' hp).elim
        · exact Or.inr ⟨k, by simp [resolve, Nat.testBit_or, testBit_clearBit_ne _ h, hk], hp'⟩
    · exact Or.inl ⟨j, by simp [resolve, Nat.testBit_or, testBit_clearBit_ne _ hi, hj], hp⟩
  · exact Or.inr ⟨j, by simp [resolve, Nat.testBit_or, hj], hp⟩

private def pairs : List (Fin 7) → List Edge
  | [] => []
  | a :: xs => xs.map (edge a) ++ pairs xs

private theorem clique_of_adj_pairs (G : SimpleGraph (Fin 7)) (xs : List (Fin 7))
    (h : ∀ p ∈ pairs xs, edgeAdj G p) : G.IsClique (↑xs.toFinset : Set (Fin 7)) := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
      have htail : G.IsClique (↑xs.toFinset : Set (Fin 7)) :=
        ih (fun p hp => h p (List.mem_append_right _ hp))
      intro u hu v hv huv
      simp only [Finset.mem_coe, List.mem_toFinset, List.mem_cons] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (huv rfl).elim
      · exact (adj_edge G _ _).mp
          (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hv, rfl⟩)))
      · exact G.adj_symm ((adj_edge G _ _).mp
          (h _ (List.mem_append_left _ (List.mem_map.mpr ⟨_, hu, rfl⟩))))
      · exact htail (by simpa using hu) (by simpa using hv) huv

private theorem pairs_distinct (xs : List (Fin 7)) (h : xs.Nodup) {p : Edge}
    (hp : p ∈ pairs xs) : p.1 ≠ p.2 := by
  induction xs with
  | nil => simp [pairs] at hp
  | cons a xs ih =>
      simp only [pairs, List.mem_append] at hp
      rcases hp with hp | hp
      · rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
        exact edge_distinct (fun hab => (List.nodup_cons.mp h).1 (hab ▸ hb))
      · exact ih h.of_cons hp

private def spindle (p : Fin 7 → Fin 7) : List Edge :=
  [edge (p 0) (p 1), edge (p 0) (p 2), edge (p 1) (p 2), edge (p 1) (p 3), edge (p 2) (p 3),
   edge (p 0) (p 4), edge (p 0) (p 5), edge (p 4) (p 5), edge (p 4) (p 6), edge (p 5) (p 6),
   edge (p 3) (p 6)]

private inductive Origin where
  | triple (a b c : Fin 7)
  | clique (a b c d : Fin 7)
  | shape (a b c d e f g : Fin 7)
  | row (a b : Fin 7)

private def Origin.vertices : Origin → List (Fin 7)
  | .triple a b c => [a, b, c]
  | .clique a b c d => [a, b, c, d]
  | .shape a b c d e f g => [a, b, c, d, e, f, g]
  | .row a b => [0, a, b]

private def Origin.valid (o : Origin) : Bool :=
  match o with
  | .row a b => decide (a ≠ 0 ∧ a ≤ b)
  | _ => decide o.vertices.Nodup

private def Origin.clause : Origin → Clause
  | .triple a b c => (pairs [a, b, c]).map (·, true)
  | .clique a b c d => (pairs [a, b, c, d]).map (·, false)
  | .shape a b c d e f g =>
      (spindle (fun i : Fin 7 => ([a, b, c, d, e, f, g] : List (Fin 7)).get i)).map (·, false)
  | .row a b => [(edge 0 a, true), (edge 0 b, false)]

private def SortedNeighbors (G : SimpleGraph (Fin 7)) : Prop :=
  ∀ a b : Fin 7, a ≠ 0 → a ≤ b → G.Adj 0 b → G.Adj 0 a

private theorem sat_of_cliqueFree (G : SimpleGraph (Fin 7)) (k : ℕ)
    (hcf : G.CliqueFree k) (xs : List (Fin 7)) (hn : xs.Nodup) (hlen : xs.length = k) :
    Sat (edgeAdj G) ((pairs xs).map (·, false)) := by
  classical
  by_contra h
  apply hcf xs.toFinset
  refine ⟨clique_of_adj_pairs G xs ?_, by simpa [List.toFinset_card_of_nodup hn] using hlen⟩
  intro p hp
  by_contra hfalse
  exact h ⟨(p, false), List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa [evalLit] using hfalse⟩

private theorem sat_of_complCliqueFree (G : SimpleGraph (Fin 7)) (k : ℕ)
    (hcf : Gᶜ.CliqueFree k) (xs : List (Fin 7)) (hn : xs.Nodup) (hlen : xs.length = k) :
    Sat (edgeAdj G) ((pairs xs).map (·, true)) := by
  classical
  by_contra h
  apply hcf xs.toFinset
  refine ⟨clique_of_adj_pairs Gᶜ xs ?_, by simpa [List.toFinset_card_of_nodup hn] using hlen⟩
  intro p hp
  exact (SimpleGraph.compl_adj G _ _).mpr ⟨pairs_distinct xs hn hp,
    fun hadj =>
      h ⟨(p, true), List.mem_map.mpr ⟨p, hp, rfl⟩, by simpa [evalLit, edgeAdj] using hadj⟩⟩

private theorem sat_origin (G : SimpleGraph (Fin 7))
    (h4 : G.CliqueFree 4) (h3 : Gᶜ.CliqueFree 3) (hs : SortedNeighbors G)
    (hsp : ∀ p : Equiv.Perm (Fin 7), ¬ ∀ e ∈ spindle p, edgeAdj G e)
    (o : Origin) (hv : o.valid = true) : Sat (edgeAdj G) o.clause := by
  classical
  cases o with
  | triple a b c => exact sat_of_complCliqueFree G 3 h3 _ (of_decide_eq_true hv) rfl
  | clique a b c d => exact sat_of_cliqueFree G 4 h4 _ (of_decide_eq_true hv) rfl
  | shape a b c d e f g =>
      let verts := [a, b, c, d, e, f, g]
      let eval (i : Fin 7) := verts.get i
      have hn : verts.Nodup := of_decide_eq_true hv
      have inj : Function.Injective eval := List.nodup_iff_injective_get.mp hn
      let p : Equiv.Perm (Fin 7) := Equiv.ofBijective eval ⟨inj, Finite.injective_iff_surjective.mp inj⟩
      by_contra h
      apply hsp p
      intro z hz
      by_contra hz'
      exact h ⟨(z, false), List.mem_map.mpr ⟨z, hz, rfl⟩, by simpa [evalLit] using hz'⟩
  | row a b =>
      have h : a ≠ 0 ∧ a ≤ b := of_decide_eq_true hv
      by_cases hb : G.Adj 0 b
      · exact ⟨(edge 0 a, true), by simp [Origin.clause],
          by simpa [evalLit, adj_edge] using hs a b h.1 h.2 hb⟩
      · exact ⟨(edge 0 b, false), by simp [Origin.clause],
          by simpa [evalLit, adj_edge] using hb⟩

set_option maxHeartbeats 0 in
private theorem certificateContradiction (G : SimpleGraph (Fin 7))
    (h4Free : G.CliqueFree 4) (h3Free : Gᶜ.CliqueFree 3) (hn : SortedNeighbors G)
    (hsp : ∀ p : Equiv.Perm (Fin 7), ¬ ∀ e ∈ spindle p, edgeAdj G e) : False := by
  let p := keyProp (edgeAdj G)
  have h0 : PackedSat p (518, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 1 2) (by decide))
  have h1 : PackedSat p (1034, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 1 3) (by decide))
  have h2 : PackedSat p (2066, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 1 4) (by decide))
  have h3 : PackedSat p (131084, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 2 3) (by decide))
  have h4 : PackedSat p (262164, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 2 4) (by decide))
  have h5 : PackedSat p (33554456, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 3 4) (by decide))
  have h6 : PackedSat p (67108904, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 3 5) (by decide))
  have h7 : PackedSat p (134217800, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 3 6) (by decide))
  have h8 : PackedSat p (8589934640, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 4 5) (by decide))
  have h9 : PackedSat p (17179869264, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 4 6) (by decide))
  have h10 : PackedSat p (2199023255648, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 0 5 6) (by decide))
  have h11 : PackedSat p (132608, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 2 3) (by decide))
  have h12 : PackedSat p (264704, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 2 4) (by decide))
  have h13 : PackedSat p (528896, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 2 5) (by decide))
  have h14 : PackedSat p (1057280, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 2 6) (by decide))
  have h15 : PackedSat p (33557504, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 3 4) (by decide))
  have h16 : PackedSat p (67113984, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 3 5) (by decide))
  have h17 : PackedSat p (134226944, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 3 6) (by decide))
  have h18 : PackedSat p (8589940736, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 4 5) (by decide))
  have h19 : PackedSat p (17179879424, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 4 6) (by decide))
  have h20 : PackedSat p (2199023267840, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 1 5 6) (by decide))
  have h21 : PackedSat p (33947648, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 3 4) (by decide))
  have h22 : PackedSat p (67764224, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 3 5) (by decide))
  have h23 : PackedSat p (135397376, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 3 6) (by decide))
  have h24 : PackedSat p (8590721024, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 4 5) (by decide))
  have h25 : PackedSat p (17181179904, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 4 6) (by decide))
  have h26 : PackedSat p (2199024828416, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 2 5 6) (by decide))
  have h27 : PackedSat p (8690597888, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 3 4 5) (by decide))
  have h28 : PackedSat p (17347641344, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 3 4 6) (by decide))
  have h29 : PackedSat p (2199224582144, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 3 5 6) (by decide))
  have h30 : PackedSat p (2224793059328, 0) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.triple 4 5 6) (by decide))
  have h31 : PackedSat p (0, 132622) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 2 3) (by decide))
  have h32 : PackedSat p (0, 264726) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 2 4) (by decide))
  have h33 : PackedSat p (0, 528934) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 2 5) (by decide))
  have h34 : PackedSat p (0, 33557530) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 3 4) (by decide))
  have h35 : PackedSat p (0, 67114026) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 3 5) (by decide))
  have h36 : PackedSat p (0, 8589940786) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 1 4 5) (by decide))
  have h37 : PackedSat p (0, 33947676) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 2 3 4) (by decide))
  have h38 : PackedSat p (0, 67764268) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 2 3 5) (by decide))
  have h39 : PackedSat p (0, 8590721076) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 2 4 5) (by decide))
  have h40 : PackedSat p (0, 8690597944) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 0 3 4 5) (by decide))
  have h41 : PackedSat p (0, 33951232) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 2 3 4) (by decide))
  have h42 : PackedSat p (0, 8590727680) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 2 4 5) (by decide))
  have h43 : PackedSat p (0, 17181190656) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 2 4 6) (by decide))
  have h44 : PackedSat p (0, 2199024841216) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 2 5 6) (by decide))
  have h45 : PackedSat p (0, 8690605056) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 3 4 5) (by decide))
  have h46 : PackedSat p (0, 17347652608) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 3 4 6) (by decide))
  have h47 : PackedSat p (0, 2199224595456) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 3 5 6) (by decide))
  have h48 : PackedSat p (0, 2224793073664) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 1 4 5 6) (by decide))
  have h49 : PackedSat p (0, 8691515392) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 2 3 4 5) (by decide))
  have h50 : PackedSat p (0, 17349083136) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 2 3 4 6) (by decide))
  have h51 : PackedSat p (0, 2199226286080) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 2 3 5 6) (by decide))
  have h52 : PackedSat p (0, 2224794894336) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 2 4 5 6) (by decide))
  have h53 : PackedSat p (0, 2225027940352) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.clique 3 4 5 6) (by decide))
  have h54 : PackedSat p (0, 2216371425822) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 2 5 3 4 6) (by decide))
  have h55 : PackedSat p (0, 2207714910750) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 2 6 3 4 5) (by decide))
  have h56 : PackedSat p (0, 2216271549470) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 3 5 2 4 6) (by decide))
  have h57 : PackedSat p (0, 2207748203550) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 3 6 2 4 5) (by decide))
  have h58 : PackedSat p (0, 2207748593694) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 4 5 2 3 6) (by decide))
  have h59 : PackedSat p (0, 2216270899230) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 0 1 4 6 2 3 5) (by decide))
  have h60 : PackedSat p (0, 2224927414798) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 3 4 5 6) (by decide))
  have h61 : PackedSat p (0, 2224860310030) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 3 4 6 5) (by decide))
  have h62 : PackedSat p (0, 2224826757646) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 3 5 6 4) (by decide))
  have h63 : PackedSat p (0, 2216404719126) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 4 3 5 6) (by decide))
  have h64 : PackedSat p (0, 2207814788630) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 4 3 6 5) (by decide))
  have h65 : PackedSat p (0, 2199258411542) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 4 5 6 3) (by decide))
  have h66 : PackedSat p (0, 25938109990) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 5 3 6 4) (by decide))
  have h67 : PackedSat p (0, 17415285286) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 2 5 4 6 3) (by decide))
  have h68 : PackedSat p (0, 2224794246158) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 2 4 5 6) (by decide))
  have h69 : PackedSat p (0, 2224793725966) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 2 4 6 5) (by decide))
  have h70 : PackedSat p (0, 2224793465870) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 2 5 6 4) (by decide))
  have h71 : PackedSat p (0, 2216238257690) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 4 2 5 6) (by decide))
  have h72 : PackedSat p (0, 2207648327194) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 4 2 6 5) (by decide))
  have h73 : PackedSat p (0, 2199058658330) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 4 5 6 2) (by decide))
  have h74 : PackedSat p (0, 25838233130) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 5 2 6 4) (by decide))
  have h75 : PackedSat p (0, 17248824362) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 3 5 4 6 2) (by decide))
  have h76 : PackedSat p (0, 2199225900054) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 2 3 5 6) (by decide))
  have h77 : PackedSat p (0, 2199225379862) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 2 3 6 5) (by decide))
  have h78 : PackedSat p (0, 2199224989718) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 2 5 6 3) (by decide))
  have h79 : PackedSat p (0, 2199192607258) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 3 2 5 6) (by decide))
  have h80 : PackedSat p (0, 2199125502490) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 3 2 6 5) (by decide))
  have h81 : PackedSat p (0, 2199058528282) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 3 5 6 2) (by decide))
  have h82 : PackedSat p (0, 8792451634) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 5 2 6 3) (by decide))
  have h83 : PackedSat p (0, 8725867570) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 4 5 3 6 2) (by decide))
  have h84 : PackedSat p (0, 17348441126) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 2 3 6 4) (by decide))
  have h85 : PackedSat p (0, 17348311078) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 2 4 6 3) (by decide))
  have h86 : PackedSat p (0, 17281856042) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 3 2 6 4) (by decide))
  have h87 : PackedSat p (0, 17248434218) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 3 4 6 2) (by decide))
  have h88 : PackedSat p (0, 8758899250) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 4 2 6 3) (by decide))
  have h89 : PackedSat p (0, 8725607474) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 1 0 5 4 3 6 2) (by decide))
  have h90 : PackedSat p (0, 2224928065038) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 3 4 5 6) (by decide))
  have h91 : PackedSat p (0, 2224861480462) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 3 4 6 5) (by decide))
  have h92 : PackedSat p (0, 2224828188174) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 3 5 6 4) (by decide))
  have h93 : PackedSat p (0, 2216405109270) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 4 3 5 6) (by decide))
  have h94 : PackedSat p (0, 2207815698966) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 4 3 6 5) (by decide))
  have h95 : PackedSat p (0, 2199259712022) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 4 5 6 3) (by decide))
  have h96 : PackedSat p (0, 25938760230) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 5 3 6 4) (by decide))
  have h97 : PackedSat p (0, 17416065574) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 1 5 4 6 3) (by decide))
  have h98 : PackedSat p (0, 2224793986062) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 1 4 5 6) (by decide))
  have h99 : PackedSat p (0, 2224794506254) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 1 4 6 5) (by decide))
  have h100 : PackedSat p (0, 2224794766350) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 1 5 6 4) (by decide))
  have h101 : PackedSat p (0, 2216237347356) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 4 1 5 6) (by decide))
  have h102 : PackedSat p (0, 2207647937052) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 4 1 6 5) (by decide))
  have h103 : PackedSat p (0, 25838103084) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 3 5 1 6 4) (by decide))
  have h104 : PackedSat p (0, 2199225509910) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 1 3 5 6) (by decide))
  have h105 : PackedSat p (0, 2199226030102) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 1 3 6 5) (by decide))
  have h106 : PackedSat p (0, 2199226420246) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 1 5 6 3) (by decide))
  have h107 : PackedSat p (0, 2199191826972) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 3 1 5 6) (by decide))
  have h108 : PackedSat p (0, 2199125242396) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 3 1 6 5) (by decide))
  have h109 : PackedSat p (0, 8792581684) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 4 5 1 6 3) (by decide))
  have h110 : PackedSat p (0, 17349351462) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 5 1 3 6 4) (by decide))
  have h111 : PackedSat p (0, 17349481510) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 5 1 4 6 3) (by decide))
  have h112 : PackedSat p (0, 17282116140) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 5 3 1 6 4) (by decide))
  have h113 : PackedSat p (0, 8759289396) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 2 0 5 4 1 6 3) (by decide))
  have h114 : PackedSat p (0, 2224894772750) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 2 4 5 6) (by decide))
  have h115 : PackedSat p (0, 2224961357326) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 2 4 6 5) (by decide))
  have h116 : PackedSat p (0, 2224994649614) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 2 5 6 4) (by decide))
  have h117 : PackedSat p (0, 2216271940634) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 4 2 5 6) (by decide))
  have h118 : PackedSat p (0, 2207749114906) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 4 2 6 5) (by decide))
  have h119 : PackedSat p (0, 25905468458) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 1 5 2 6 4) (by decide))
  have h120 : PackedSat p (0, 2224893862414) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 1 4 5 6) (by decide))
  have h121 : PackedSat p (0, 2224960967182) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 1 4 6 5) (by decide))
  have h122 : PackedSat p (0, 2224994519566) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 1 5 6 4) (by decide))
  have h123 : PackedSat p (0, 2216270640156) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 4 1 5 6) (by decide))
  have h124 : PackedSat p (0, 2207747814428) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 4 1 6 5) (by decide))
  have h125 : PackedSat p (0, 25904688172) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 2 5 1 6 4) (by decide))
  have h126 : PackedSat p (0, 2199125633050) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 4 1 2 5 6) (by decide))
  have h127 : PackedSat p (0, 2199192737818) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 4 1 2 6 5) (by decide))
  have h128 : PackedSat p (0, 2199125242908) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 4 2 1 5 6) (by decide))
  have h129 : PackedSat p (0, 2199191827484) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 4 2 1 6 5) (by decide))
  have h130 : PackedSat p (0, 17382643754) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 5 1 2 6 4) (by decide))
  have h131 : PackedSat p (0, 17381993516) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 3 0 5 2 1 6 4) (by decide))
  have h132 : PackedSat p (0, 2207849122326) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 1 2 3 5 6) (by decide))
  have h133 : PackedSat p (0, 2216438532630) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 1 2 3 6 5) (by decide))
  have h134 : PackedSat p (0, 2207749245978) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 1 3 2 5 6) (by decide))
  have h135 : PackedSat p (0, 2216272071706) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 1 3 2 6 5) (by decide))
  have h136 : PackedSat p (0, 2207848342038) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 2 1 3 5 6) (by decide))
  have h137 : PackedSat p (0, 2216438272534) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 2 1 3 6 5) (by decide))
  have h138 : PackedSat p (0, 2207747815452) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 2 3 1 5 6) (by decide))
  have h139 : PackedSat p (0, 2216270641180) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 2 3 1 6 5) (by decide))
  have h140 : PackedSat p (0, 2207648588826) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 3 1 2 5 6) (by decide))
  have h141 : PackedSat p (0, 2216238519322) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 3 1 2 6 5) (by decide))
  have h142 : PackedSat p (0, 2207647938588) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 3 2 1 5 6) (by decide))
  have h143 : PackedSat p (0, 2216237348892) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 0 3 2 1 6 5) (by decide))
  have h144 : PackedSat p (0, 2224994650638) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 1 2 0 5 6 3) (by decide))
  have h145 : PackedSat p (0, 2224828189710) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 1 3 0 5 6 2) (by decide))
  have h146 : PackedSat p (0, 2224827019278) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 4 2 3 0 5 6 1) (by decide))
  have h147 : PackedSat p (0, 2224961360398) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 5 1 2 0 4 6 3) (by decide))
  have h148 : PackedSat p (0, 2224861484046) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 5 1 3 0 4 6 2) (by decide))
  have h149 : PackedSat p (0, 2224860833806) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 5 2 3 0 4 6 1) (by decide))
  have h150 : PackedSat p (0, 2224894779918) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 6 1 2 0 4 5 3) (by decide))
  have h151 : PackedSat p (0, 2224928072718) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 6 1 3 0 4 5 2) (by decide))
  have h152 : PackedSat p (0, 2224928462862) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.shape 6 2 3 0 4 5 1) (by decide))
  have h153 : PackedSat p (2, 4) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 1 2) (by decide))
  have h154 : PackedSat p (2, 8) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 1 3) (by decide))
  have h155 : PackedSat p (2, 16) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 1 4) (by decide))
  have h156 : PackedSat p (4, 8) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 2 3) (by decide))
  have h157 : PackedSat p (8, 16) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 3 4) (by decide))
  have h158 : PackedSat p (8, 32) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 3 5) (by decide))
  have h159 : PackedSat p (8, 64) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 3 6) (by decide))
  have h160 : PackedSat p (16, 32) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 4 5) (by decide))
  have h161 : PackedSat p (32, 64) :=
    sat_pack (sat_origin G h4Free h3Free hn hsp (.row 5 6) (by decide))
  have h162 : PackedSat p (24, 396800) :=
    sat_resolve (edgeKey (3, 4)) h5 h41
  have h163 : PackedSat p (28, 134656) :=
    sat_resolve (edgeKey (2, 4)) h4 h162
  have h164 : PackedSat p (30, 132608) :=
    sat_resolve (edgeKey (1, 4)) h2 h163
  have h165 : PackedSat p (14, 132608) :=
    sat_resolve (edgeKey (0, 4)) h164 h155
  have h166 : PackedSat p (14, 1536) :=
    sat_resolve (edgeKey (2, 3)) h3 h165
  have h167 : PackedSat p (14, 512) :=
    sat_resolve (edgeKey (1, 3)) h1 h166
  have h168 : PackedSat p (6, 512) :=
    sat_resolve (edgeKey (0, 3)) h167 h154
  have h169 : PackedSat p (6, 0) :=
    sat_resolve (edgeKey (1, 2)) h0 h168
  have h170 : PackedSat p (2, 0) :=
    sat_resolve (edgeKey (0, 2)) h169 h153
  have h171 : PackedSat p (96, 26004684800) :=
    sat_resolve (edgeKey (5, 6)) h10 h53
  have h172 : PackedSat p (112, 8824815616) :=
    sat_resolve (edgeKey (4, 6)) h9 h171
  have h173 : PackedSat p (120, 8690597888) :=
    sat_resolve (edgeKey (3, 6)) h7 h172
  have h174 : PackedSat p (56, 8690597888) :=
    sat_resolve (edgeKey (0, 6)) h173 h159
  have h175 : PackedSat p (56, 100663296) :=
    sat_resolve (edgeKey (4, 5)) h8 h174
  have h176 : PackedSat p (56, 33554432) :=
    sat_resolve (edgeKey (3, 5)) h6 h175
  have h177 : PackedSat p (24, 33554432) :=
    sat_resolve (edgeKey (0, 5)) h176 h158
  have h178 : PackedSat p (24, 0) :=
    sat_resolve (edgeKey (3, 4)) h5 h177
  have h179 : PackedSat p (8, 0) :=
    sat_resolve (edgeKey (0, 4)) h178 h157
  have h180 : PackedSat p (33816576, 1550) :=
    sat_resolve (edgeKey (2, 3)) h21 h31
  have h181 : PackedSat p (33818624, 526) :=
    sat_resolve (edgeKey (1, 3)) h15 h180
  have h182 : PackedSat p (17180131328, 2199023792640) :=
    sat_resolve (edgeKey (2, 6)) h25 h44
  have h183 : PackedSat p (17180133376, 2199023784448) :=
    sat_resolve (edgeKey (1, 6)) h19 h182
  have h184 : PackedSat p (135266304, 2216237216284) :=
    sat_resolve (edgeKey (2, 3)) h23 h101
  have h185 : PackedSat p (134217728, 2216237216284) :=
    sat_resolve (edgeKey (2, 6)) h184 h44
  have h186 : PackedSat p (134218752, 2216237208092) :=
    sat_resolve (edgeKey (1, 6)) h17 h185
  have h187 : PackedSat p (134348800, 2216237209114) :=
    sat_resolve (edgeKey (2, 6)) h23 h71
  have h188 : PackedSat p (134217728, 2216237209118) :=
    sat_resolve (edgeKey (2, 3)) h187 h31
  have h189 : PackedSat p (134217728, 2216237208094) :=
    sat_resolve (edgeKey (1, 3)) h186 h188
  have h190 : PackedSat p (0, 2216237208094) :=
    sat_resolve (edgeKey (3, 6)) h189 h54
  have h191 : PackedSat p (264192, 2199057338910) :=
    sat_resolve (edgeKey (4, 6)) h183 h190
  have h192 : PackedSat p (264192, 2199023784478) :=
    sat_resolve (edgeKey (3, 4)) h181 h191
  have h193 : PackedSat p (8590198784, 2199023260190) :=
    sat_resolve (edgeKey (2, 5)) h24 h192
  have h194 : PackedSat p (8590198784, 2199023259678) :=
    sat_resolve (edgeKey (1, 2)) h12 h193
  have h195 : PackedSat p (17213423616, 2199090377728) :=
    sat_resolve (edgeKey (3, 6)) h28 h47
  have h196 : PackedSat p (17213425664, 2199090369536) :=
    sat_resolve (edgeKey (1, 6)) h19 h195
  have h197 : PackedSat p (135266304, 2216270509084) :=
    sat_resolve (edgeKey (2, 3)) h23 h123
  have h198 : PackedSat p (1048576, 2216270509084) :=
    sat_resolve (edgeKey (3, 6)) h197 h47
  have h199 : PackedSat p (1049088, 2216270500892) :=
    sat_resolve (edgeKey (1, 6)) h14 h198
  have h200 : PackedSat p (1179648, 2216270501398) :=
    sat_resolve (edgeKey (3, 6)) h23 h63
  have h201 : PackedSat p (1048576, 2216270501406) :=
    sat_resolve (edgeKey (2, 3)) h200 h31
  have h202 : PackedSat p (1048576, 2216270500894) :=
    sat_resolve (edgeKey (1, 2)) h199 h201
  have h203 : PackedSat p (0, 2216270500894) :=
    sat_resolve (edgeKey (2, 6)) h202 h56
  have h204 : PackedSat p (33556480, 2199090631710) :=
    sat_resolve (edgeKey (4, 6)) h196 h203
  have h205 : PackedSat p (8623491072, 2199023522846) :=
    sat_resolve (edgeKey (3, 5)) h27 h204
  have h206 : PackedSat p (8623491072, 2199023521822) :=
    sat_resolve (edgeKey (1, 3)) h15 h205
  have h207 : PackedSat p (134348800, 2199124194332) :=
    sat_resolve (edgeKey (2, 6)) h23 h128
  have h208 : PackedSat p (131072, 2199124194332) :=
    sat_resolve (edgeKey (3, 6)) h207 h47
  have h209 : PackedSat p (655360, 2199057085468) :=
    sat_resolve (edgeKey (3, 5)) h22 h208
  have h210 : PackedSat p (1179648, 2199057609756) :=
    sat_resolve (edgeKey (3, 6)) h23 h129
  have h211 : PackedSat p (131072, 2199057609758) :=
    sat_resolve (edgeKey (2, 6)) h210 h73
  have h212 : PackedSat p (131072, 2199057085470) :=
    sat_resolve (edgeKey (2, 5)) h209 h211
  have h213 : PackedSat p (131584, 2199057084446) :=
    sat_resolve (edgeKey (1, 3)) h11 h212
  have h214 : PackedSat p (1179648, 2199057609244) :=
    sat_resolve (edgeKey (3, 6)) h23 h107
  have h215 : PackedSat p (131072, 2199057609244) :=
    sat_resolve (edgeKey (2, 6)) h214 h44
  have h216 : PackedSat p (67239936, 2199057084956) :=
    sat_resolve (edgeKey (2, 5)) h22 h215
  have h217 : PackedSat p (134348800, 2199124193820) :=
    sat_resolve (edgeKey (2, 6)) h23 h108
  have h218 : PackedSat p (131072, 2199124193822) :=
    sat_resolve (edgeKey (3, 6)) h217 h65
  have h219 : PackedSat p (131072, 2199057084958) :=
    sat_resolve (edgeKey (3, 5)) h216 h218
  have h220 : PackedSat p (131072, 2199057084446) :=
    sat_resolve (edgeKey (1, 2)) h213 h219
  have h221 : PackedSat p (17180002304, 2199057076254) :=
    sat_resolve (edgeKey (1, 6)) h19 h220
  have h222 : PackedSat p (67239936, 2216237995034) :=
    sat_resolve (edgeKey (2, 5)) h22 h141
  have h223 : PackedSat p (131072, 2216237995038) :=
    sat_resolve (edgeKey (3, 5)) h222 h56
  have h224 : PackedSat p (139776, 2216236946462) :=
    sat_resolve (edgeKey (2, 6)) h14 h223
  have h225 : PackedSat p (139776, 2216236945438) :=
    sat_resolve (edgeKey (1, 3)) h11 h224
  have h226 : PackedSat p (134348800, 2216270500894) :=
    sat_resolve (edgeKey (2, 6)) h23 h56
  have h227 : PackedSat p (134356992, 2216270499870) :=
    sat_resolve (edgeKey (1, 3)) h17 h226
  have h228 : PackedSat p (139264, 2216304054814) :=
    sat_resolve (edgeKey (3, 6)) h227 h137
  have h229 : PackedSat p (663552, 2216236945950) :=
    sat_resolve (edgeKey (3, 5)) h22 h228
  have h230 : PackedSat p (139264, 2216236945950) :=
    sat_resolve (edgeKey (2, 5)) h229 h190
  have h231 : PackedSat p (139264, 2216236945438) :=
    sat_resolve (edgeKey (1, 2)) h225 h230
  have h232 : PackedSat p (131072, 2216236945438) :=
    sat_resolve (edgeKey (1, 6)) h231 h220
  have h233 : PackedSat p (133120, 2199057076254) :=
    sat_resolve (edgeKey (4, 6)) h221 h232
  have h234 : PackedSat p (2048, 2199057076254) :=
    sat_resolve (edgeKey (2, 3)) h233 h37
  have h235 : PackedSat p (8589936640, 2199023521822) :=
    sat_resolve (edgeKey (3, 4)) h206 h234
  have h236 : PackedSat p (8589936640, 2199023259678) :=
    sat_resolve (edgeKey (2, 4)) h194 h235
  have h237 : PackedSat p (8589936640, 2199023255582) :=
    sat_resolve (edgeKey (1, 5)) h18 h236
  have h238 : PackedSat p (17213423616, 2199092068352) :=
    sat_resolve (edgeKey (3, 6)) h28 h51
  have h239 : PackedSat p (17213685760, 2199091019776) :=
    sat_resolve (edgeKey (2, 6)) h25 h238
  have h240 : PackedSat p (134225920, 2216271939610) :=
    sat_resolve (edgeKey (1, 3)) h17 h117
  have h241 : PackedSat p (8192, 2216271939610) :=
    sat_resolve (edgeKey (3, 6)) h240 h51
  have h242 : PackedSat p (8704, 2216270891034) :=
    sat_resolve (edgeKey (2, 6)) h14 h241
  have h243 : PackedSat p (9216, 2216270891542) :=
    sat_resolve (edgeKey (3, 6)) h17 h93
  have h244 : PackedSat p (8192, 2216270891550) :=
    sat_resolve (edgeKey (1, 3)) h243 h31
  have h245 : PackedSat p (8192, 2216270891038) :=
    sat_resolve (edgeKey (1, 2)) h242 h244
  have h246 : PackedSat p (0, 2216270891038) :=
    sat_resolve (edgeKey (1, 6)) h245 h59
  have h247 : PackedSat p (33816576, 2199091021854) :=
    sat_resolve (edgeKey (4, 6)) h239 h246
  have h248 : PackedSat p (8623751168, 2199023912990) :=
    sat_resolve (edgeKey (3, 5)) h27 h247
  have h249 : PackedSat p (8623751168, 2199023781918) :=
    sat_resolve (edgeKey (2, 3)) h21 h248
  have h250 : PackedSat p (134218752, 2199125624858) :=
    sat_resolve (edgeKey (1, 6)) h17 h126
  have h251 : PackedSat p (1024, 2199125624858) :=
    sat_resolve (edgeKey (3, 6)) h250 h51
  have h252 : PackedSat p (5120, 2199058515994) :=
    sat_resolve (edgeKey (3, 5)) h16 h251
  have h253 : PackedSat p (9216, 2199058520090) :=
    sat_resolve (edgeKey (3, 6)) h17 h127
  have h254 : PackedSat p (1024, 2199058520090) :=
    sat_resolve (edgeKey (1, 6)) h253 h81
  have h255 : PackedSat p (1024, 2199058515994) :=
    sat_resolve (edgeKey (1, 5)) h252 h254
  have h256 : PackedSat p (1536, 2199058384922) :=
    sat_resolve (edgeKey (2, 3)) h11 h255
  have h257 : PackedSat p (9216, 2199125494294) :=
    sat_resolve (edgeKey (3, 6)) h17 h95
  have h258 : PackedSat p (1024, 2199125494302) :=
    sat_resolve (edgeKey (1, 6)) h257 h80
  have h259 : PackedSat p (5120, 2199058385438) :=
    sat_resolve (edgeKey (3, 5)) h16 h258
  have h260 : PackedSat p (9216, 2199058389530) :=
    sat_resolve (edgeKey (3, 6)) h17 h79
  have h261 : PackedSat p (1024, 2199058389530) :=
    sat_resolve (edgeKey (1, 6)) h260 h44
  have h262 : PackedSat p (1024, 2199058385438) :=
    sat_resolve (edgeKey (1, 5)) h259 h261
  have h263 : PackedSat p (1024, 2199058384926) :=
    sat_resolve (edgeKey (1, 2)) h256 h262
  have h264 : PackedSat p (17180132352, 2199057336350) :=
    sat_resolve (edgeKey (2, 6)) h25 h263
  have h265 : PackedSat p (67109888, 2216237344796) :=
    sat_resolve (edgeKey (1, 5)) h16 h143
  have h266 : PackedSat p (1024, 2216237344798) :=
    sat_resolve (edgeKey (3, 5)) h265 h59
  have h267 : PackedSat p (1050112, 2216237336606) :=
    sat_resolve (edgeKey (1, 6)) h14 h266
  have h268 : PackedSat p (1050112, 2216237205534) :=
    sat_resolve (edgeKey (2, 3)) h11 h267
  have h269 : PackedSat p (135266304, 2216270768158) :=
    sat_resolve (edgeKey (2, 3)) h23 h59
  have h270 : PackedSat p (135267328, 2216270759966) :=
    sat_resolve (edgeKey (1, 6)) h17 h269
  have h271 : PackedSat p (1049600, 2216304314910) :=
    sat_resolve (edgeKey (3, 6)) h270 h133
  have h272 : PackedSat p (1053696, 2216237206046) :=
    sat_resolve (edgeKey (3, 5)) h16 h271
  have h273 : PackedSat p (1049600, 2216237206046) :=
    sat_resolve (edgeKey (1, 5)) h272 h190
  have h274 : PackedSat p (1049600, 2216237205534) :=
    sat_resolve (edgeKey (1, 2)) h268 h273
  have h275 : PackedSat p (1024, 2216237205534) :=
    sat_resolve (edgeKey (2, 6)) h274 h263
  have h276 : PackedSat p (263168, 2199057336350) :=
    sat_resolve (edgeKey (4, 6)) h264 h275
  have h277 : PackedSat p (262144, 2199057336350) :=
    sat_resolve (edgeKey (1, 3)) h276 h34
  have h278 : PackedSat p (8590196736, 2199023781918) :=
    sat_resolve (edgeKey (3, 4)) h249 h277
  have h279 : PackedSat p (8590196736, 2199023257630) :=
    sat_resolve (edgeKey (2, 5)) h24 h278
  have h280 : PackedSat p (1049088, 2199225501718) :=
    sat_resolve (edgeKey (1, 6)) h14 h104
  have h281 : PackedSat p (512, 2199225501718) :=
    sat_resolve (edgeKey (2, 6)) h280 h51
  have h282 : PackedSat p (4608, 2199224977430) :=
    sat_resolve (edgeKey (2, 5)) h13 h281
  have h283 : PackedSat p (8704, 2199224981526) :=
    sat_resolve (edgeKey (2, 6)) h14 h105
  have h284 : PackedSat p (512, 2199224981526) :=
    sat_resolve (edgeKey (1, 6)) h283 h78
  have h285 : PackedSat p (512, 2199224977430) :=
    sat_resolve (edgeKey (1, 5)) h282 h284
  have h286 : PackedSat p (1536, 2199224846358) :=
    sat_resolve (edgeKey (2, 3)) h11 h285
  have h287 : PackedSat p (8704, 2199225371670) :=
    sat_resolve (edgeKey (2, 6)) h14 h106
  have h288 : PackedSat p (512, 2199225371670) :=
    sat_resolve (edgeKey (1, 6)) h287 h77
  have h289 : PackedSat p (4608, 2199224847382) :=
    sat_resolve (edgeKey (2, 5)) h13 h288
  have h290 : PackedSat p (8704, 2199224851478) :=
    sat_resolve (edgeKey (2, 6)) h14 h76
  have h291 : PackedSat p (512, 2199224851478) :=
    sat_resolve (edgeKey (1, 6)) h290 h47
  have h292 : PackedSat p (512, 2199224847382) :=
    sat_resolve (edgeKey (1, 5)) h289 h291
  have h293 : PackedSat p (512, 2199224846358) :=
    sat_resolve (edgeKey (1, 3)) h286 h292
  have h294 : PackedSat p (17213424128, 2199090628630) :=
    sat_resolve (edgeKey (3, 6)) h28 h293
  have h295 : PackedSat p (524800, 2216270637084) :=
    sat_resolve (edgeKey (1, 5)) h13 h139
  have h296 : PackedSat p (512, 2216270637086) :=
    sat_resolve (edgeKey (2, 5)) h295 h59
  have h297 : PackedSat p (134219264, 2216270628894) :=
    sat_resolve (edgeKey (1, 6)) h17 h296
  have h298 : PackedSat p (134219264, 2216270497822) :=
    sat_resolve (edgeKey (2, 3)) h11 h297
  have h299 : PackedSat p (135266816, 2216270759966) :=
    sat_resolve (edgeKey (1, 6)) h14 h269
  have h300 : PackedSat p (134218240, 2216271023134) :=
    sat_resolve (edgeKey (2, 6)) h299 h135
  have h301 : PackedSat p (134222336, 2216270498846) :=
    sat_resolve (edgeKey (2, 5)) h13 h300
  have h302 : PackedSat p (134218240, 2216270498846) :=
    sat_resolve (edgeKey (1, 5)) h301 h203
  have h303 : PackedSat p (134218240, 2216270497822) :=
    sat_resolve (edgeKey (1, 3)) h298 h302
  have h304 : PackedSat p (512, 2216270497822) :=
    sat_resolve (edgeKey (3, 6)) h303 h293
  have h305 : PackedSat p (33554944, 2199090628638) :=
    sat_resolve (edgeKey (4, 6)) h294 h304
  have h306 : PackedSat p (8623489536, 2199023519774) :=
    sat_resolve (edgeKey (3, 5)) h27 h305
  have h307 : PackedSat p (1536, 33816604) :=
    sat_resolve (edgeKey (2, 3)) h11 h37
  have h308 : PackedSat p (512, 33818654) :=
    sat_resolve (edgeKey (1, 3)) h307 h34
  have h309 : PackedSat p (8589935104, 2199023519774) :=
    sat_resolve (edgeKey (3, 4)) h306 h308
  have h310 : PackedSat p (8589934592, 2199023519774) :=
    sat_resolve (edgeKey (1, 2)) h309 h32
  have h311 : PackedSat p (8589934592, 2199023257630) :=
    sat_resolve (edgeKey (2, 4)) h279 h310
  have h312 : PackedSat p (8589934592, 2199023255582) :=
    sat_resolve (edgeKey (1, 4)) h237 h311
  have h313 : PackedSat p (8589934624, 2199023255566) :=
    sat_resolve (edgeKey (0, 4)) h8 h312
  have h314 : PackedSat p (33556480, 131598) :=
    sat_resolve (edgeKey (1, 3)) h15 h31
  have h315 : PackedSat p (33818624, 131086) :=
    sat_resolve (edgeKey (1, 2)) h12 h314
  have h316 : PackedSat p (5120, 2207748590102) :=
    sat_resolve (edgeKey (3, 5)) h16 h94
  have h317 : PackedSat p (4096, 2207748590110) :=
    sat_resolve (edgeKey (1, 3)) h316 h31
  have h318 : PackedSat p (528384, 2207748589598) :=
    sat_resolve (edgeKey (1, 2)) h13 h317
  have h319 : PackedSat p (67112960, 2207749113882) :=
    sat_resolve (edgeKey (1, 3)) h16 h118
  have h320 : PackedSat p (4096, 2207749113882) :=
    sat_resolve (edgeKey (3, 5)) h319 h51
  have h321 : PackedSat p (4096, 2207748589598) :=
    sat_resolve (edgeKey (2, 5)) h318 h320
  have h322 : PackedSat p (0, 2207748589598) :=
    sat_resolve (edgeKey (1, 5)) h321 h58
  have h323 : PackedSat p (33816576, 2207748587550) :=
    sat_resolve (edgeKey (1, 4)) h315 h322
  have h324 : PackedSat p (17213685760, 2207614369822) :=
    sat_resolve (edgeKey (3, 6)) h28 h323
  have h325 : PackedSat p (17213685760, 2207614238750) :=
    sat_resolve (edgeKey (2, 3)) h21 h324
  have h326 : PackedSat p (67239936, 2207647802906) :=
    sat_resolve (edgeKey (2, 5)) h22 h72
  have h327 : PackedSat p (67108864, 2207647802910) :=
    sat_resolve (edgeKey (2, 3)) h326 h31
  have h328 : PackedSat p (67112960, 2207647801886) :=
    sat_resolve (edgeKey (1, 3)) h16 h327
  have h329 : PackedSat p (67633152, 2207647805980) :=
    sat_resolve (edgeKey (2, 3)) h22 h102
  have h330 : PackedSat p (67108864, 2207647805980) :=
    sat_resolve (edgeKey (2, 5)) h329 h44
  have h331 : PackedSat p (67108864, 2207647801886) :=
    sat_resolve (edgeKey (1, 5)) h328 h330
  have h332 : PackedSat p (0, 2207647801886) :=
    sat_resolve (edgeKey (3, 5)) h331 h55
  have h333 : PackedSat p (17179871232, 2207647793694) :=
    sat_resolve (edgeKey (1, 6)) h19 h332
  have h334 : PackedSat p (17180133376, 2207647793182) :=
    sat_resolve (edgeKey (1, 2)) h12 h333
  have h335 : PackedSat p (134218752, 2207647930396) :=
    sat_resolve (edgeKey (1, 6)) h17 h142
  have h336 : PackedSat p (1024, 2207647930398) :=
    sat_resolve (edgeKey (3, 6)) h335 h58
  have h337 : PackedSat p (525824, 2207647926302) :=
    sat_resolve (edgeKey (1, 5)) h13 h336
  have h338 : PackedSat p (525824, 2207647795230) :=
    sat_resolve (edgeKey (2, 3)) h11 h337
  have h339 : PackedSat p (67633152, 2207748462622) :=
    sat_resolve (edgeKey (2, 3)) h22 h58
  have h340 : PackedSat p (67634176, 2207748458526) :=
    sat_resolve (edgeKey (1, 5)) h16 h339
  have h341 : PackedSat p (525312, 2207782013470) :=
    sat_resolve (edgeKey (3, 5)) h340 h132
  have h342 : PackedSat p (533504, 2207647795742) :=
    sat_resolve (edgeKey (3, 6)) h17 h341
  have h343 : PackedSat p (525312, 2207647795742) :=
    sat_resolve (edgeKey (1, 6)) h342 h332
  have h344 : PackedSat p (525312, 2207647795230) :=
    sat_resolve (edgeKey (1, 2)) h338 h343
  have h345 : PackedSat p (1024, 2207647795230) :=
    sat_resolve (edgeKey (2, 5)) h344 h263
  have h346 : PackedSat p (0, 2207647795230) :=
    sat_resolve (edgeKey (1, 3)) h345 h34
  have h347 : PackedSat p (17180131328, 2207647793182) :=
    sat_resolve (edgeKey (1, 4)) h334 h346
  have h348 : PackedSat p (17180131328, 2207614238750) :=
    sat_resolve (edgeKey (3, 4)) h325 h347
  have h349 : PackedSat p (17180131328, 2207613190174) :=
    sat_resolve (edgeKey (2, 6)) h25 h348
  have h350 : PackedSat p (655360, 2207747679766) :=
    sat_resolve (edgeKey (3, 5)) h22 h64
  have h351 : PackedSat p (524288, 2207747679774) :=
    sat_resolve (edgeKey (2, 3)) h350 h31
  have h352 : PackedSat p (528384, 2207747679262) :=
    sat_resolve (edgeKey (1, 2)) h13 h351
  have h353 : PackedSat p (67633152, 2207747683356) :=
    sat_resolve (edgeKey (2, 3)) h22 h124
  have h354 : PackedSat p (524288, 2207747683356) :=
    sat_resolve (edgeKey (3, 5)) h353 h47
  have h355 : PackedSat p (524288, 2207747679262) :=
    sat_resolve (edgeKey (1, 5)) h352 h354
  have h356 : PackedSat p (0, 2207747679262) :=
    sat_resolve (edgeKey (2, 5)) h355 h57
  have h357 : PackedSat p (17179871232, 2207747671070) :=
    sat_resolve (edgeKey (1, 6)) h19 h356
  have h358 : PackedSat p (17213425664, 2207747670046) :=
    sat_resolve (edgeKey (1, 3)) h15 h357
  have h359 : PackedSat p (1049088, 2207747807260) :=
    sat_resolve (edgeKey (1, 6)) h14 h138
  have h360 : PackedSat p (512, 2207747807262) :=
    sat_resolve (edgeKey (2, 6)) h359 h58
  have h361 : PackedSat p (67633664, 2207747676190) :=
    sat_resolve (edgeKey (2, 3)) h22 h360
  have h362 : PackedSat p (67633664, 2207747672094) :=
    sat_resolve (edgeKey (1, 5)) h13 h361
  have h363 : PackedSat p (8704, 2207748197402) :=
    sat_resolve (edgeKey (2, 6)) h14 h134
  have h364 : PackedSat p (512, 2207748197406) :=
    sat_resolve (edgeKey (1, 6)) h363 h57
  have h365 : PackedSat p (131584, 2207748196382) :=
    sat_resolve (edgeKey (1, 3)) h11 h364
  have h366 : PackedSat p (67109888, 2207747811356) :=
    sat_resolve (edgeKey (1, 5)) h16 h138
  have h367 : PackedSat p (67108864, 2207748335646) :=
    sat_resolve (edgeKey (1, 3)) h366 h57
  have h368 : PackedSat p (68157952, 2207748327454) :=
    sat_resolve (edgeKey (1, 6)) h14 h367
  have h369 : PackedSat p (67109376, 2207748327454) :=
    sat_resolve (edgeKey (2, 6)) h368 h322
  have h370 : PackedSat p (67109376, 2207748196382) :=
    sat_resolve (edgeKey (2, 3)) h365 h369
  have h371 : PackedSat p (67109376, 2207747672094) :=
    sat_resolve (edgeKey (2, 5)) h362 h370
  have h372 : PackedSat p (512, 2207747672094) :=
    sat_resolve (edgeKey (3, 5)) h371 h293
  have h373 : PackedSat p (0, 2207747672094) :=
    sat_resolve (edgeKey (1, 2)) h372 h32
  have h374 : PackedSat p (17213423616, 2207747670046) :=
    sat_resolve (edgeKey (1, 4)) h358 h373
  have h375 : PackedSat p (17213423616, 2207613452318) :=
    sat_resolve (edgeKey (3, 6)) h28 h374
  have h376 : PackedSat p (134348800, 2207647540250) :=
    sat_resolve (edgeKey (2, 6)) h23 h140
  have h377 : PackedSat p (131072, 2207647540254) :=
    sat_resolve (edgeKey (3, 6)) h376 h57
  have h378 : PackedSat p (135680, 2207647015966) :=
    sat_resolve (edgeKey (2, 5)) h13 h377
  have h379 : PackedSat p (135680, 2207647014942) :=
    sat_resolve (edgeKey (1, 3)) h11 h378
  have h380 : PackedSat p (67239936, 2207747679262) :=
    sat_resolve (edgeKey (2, 5)) h22 h57
  have h381 : PackedSat p (67244032, 2207747678238) :=
    sat_resolve (edgeKey (1, 3)) h16 h380
  have h382 : PackedSat p (135168, 2207781233182) :=
    sat_resolve (edgeKey (3, 5)) h381 h136
  have h383 : PackedSat p (1183744, 2207647015454) :=
    sat_resolve (edgeKey (3, 6)) h23 h382
  have h384 : PackedSat p (135168, 2207647015454) :=
    sat_resolve (edgeKey (2, 6)) h383 h332
  have h385 : PackedSat p (135168, 2207647014942) :=
    sat_resolve (edgeKey (1, 2)) h379 h384
  have h386 : PackedSat p (131072, 2207647014942) :=
    sat_resolve (edgeKey (1, 5)) h385 h220
  have h387 : PackedSat p (17180002304, 2207647006750) :=
    sat_resolve (edgeKey (1, 6)) h19 h386
  have h388 : PackedSat p (131584, 33556506) :=
    sat_resolve (edgeKey (1, 3)) h11 h34
  have h389 : PackedSat p (131072, 33818654) :=
    sat_resolve (edgeKey (1, 2)) h388 h32
  have h390 : PackedSat p (17180000256, 2207647006750) :=
    sat_resolve (edgeKey (1, 4)) h387 h389
  have h391 : PackedSat p (17179869184, 2207647006750) :=
    sat_resolve (edgeKey (2, 3)) h390 h37
  have h392 : PackedSat p (17179869184, 2207613452318) :=
    sat_resolve (edgeKey (3, 4)) h375 h391
  have h393 : PackedSat p (17179869184, 2207613190174) :=
    sat_resolve (edgeKey (2, 4)) h349 h392
  have h394 : PackedSat p (17179869248, 2207613190158) :=
    sat_resolve (edgeKey (0, 4)) h9 h393
  have h395 : PackedSat p (9216, 2199092068352) :=
    sat_resolve (edgeKey (3, 6)) h17 h51
  have h396 : PackedSat p (9728, 2199091019776) :=
    sat_resolve (edgeKey (2, 6)) h14 h395
  have h397 : PackedSat p (1536, 2224860825614) :=
    sat_resolve (edgeKey (1, 6)) h396 h149
  have h398 : PackedSat p (5632, 2224793716750) :=
    sat_resolve (edgeKey (3, 5)) h16 h397
  have h399 : PackedSat p (8704, 2224793717774) :=
    sat_resolve (edgeKey (2, 6)) h14 h100
  have h400 : PackedSat p (512, 2224793717774) :=
    sat_resolve (edgeKey (1, 6)) h399 h69
  have h401 : PackedSat p (4608, 2224793716750) :=
    sat_resolve (edgeKey (1, 3)) h398 h400
  have h402 : PackedSat p (4608, 2224793192462) :=
    sat_resolve (edgeKey (2, 5)) h13 h401
  have h403 : PackedSat p (9216, 2224794245134) :=
    sat_resolve (edgeKey (3, 6)) h17 h152
  have h404 : PackedSat p (8192, 2224794245134) :=
    sat_resolve (edgeKey (1, 3)) h403 h68
  have h405 : PackedSat p (8704, 2224793196558) :=
    sat_resolve (edgeKey (2, 6)) h14 h404
  have h406 : PackedSat p (512, 2224793196558) :=
    sat_resolve (edgeKey (1, 6)) h405 h48
  have h407 : PackedSat p (512, 2224793192462) :=
    sat_resolve (edgeKey (1, 5)) h402 h406
  have h408 : PackedSat p (5120, 2224927410702) :=
    sat_resolve (edgeKey (3, 5)) h16 h122
  have h409 : PackedSat p (1024, 2224927410702) :=
    sat_resolve (edgeKey (1, 5)) h408 h60
  have h410 : PackedSat p (9216, 2224793192974) :=
    sat_resolve (edgeKey (3, 6)) h17 h409
  have h411 : PackedSat p (5120, 2224793201166) :=
    sat_resolve (edgeKey (3, 5)) h16 h61
  have h412 : PackedSat p (1024, 2224793201166) :=
    sat_resolve (edgeKey (1, 5)) h411 h48
  have h413 : PackedSat p (1024, 2224793192974) :=
    sat_resolve (edgeKey (1, 6)) h410 h412
  have h414 : PackedSat p (0, 2224793192974) :=
    sat_resolve (edgeKey (1, 3)) h413 h31
  have h415 : PackedSat p (0, 2224793192462) :=
    sat_resolve (edgeKey (1, 2)) h407 h414
  have h416 : PackedSat p (33816576, 2224793190414) :=
    sat_resolve (edgeKey (1, 4)) h315 h415
  have h417 : PackedSat p (33816576, 2224793059342) :=
    sat_resolve (edgeKey (2, 3)) h21 h416
  have h418 : PackedSat p (1179648, 2224793854990) :=
    sat_resolve (edgeKey (3, 6)) h23 h151
  have h419 : PackedSat p (1048576, 2224793854990) :=
    sat_resolve (edgeKey (2, 3)) h418 h98
  have h420 : PackedSat p (1049088, 2224793846798) :=
    sat_resolve (edgeKey (1, 6)) h14 h419
  have h421 : PackedSat p (512, 2224793846798) :=
    sat_resolve (edgeKey (2, 6)) h420 h52
  have h422 : PackedSat p (4608, 2224793322510) :=
    sat_resolve (edgeKey (2, 5)) h13 h421
  have h423 : PackedSat p (655360, 2224794371598) :=
    sat_resolve (edgeKey (3, 5)) h22 h91
  have h424 : PackedSat p (131072, 2224794371598) :=
    sat_resolve (edgeKey (2, 5)) h423 h52
  have h425 : PackedSat p (134348800, 2224793323022) :=
    sat_resolve (edgeKey (2, 6)) h23 h424
  have h426 : PackedSat p (655360, 2224927540750) :=
    sat_resolve (edgeKey (3, 5)) h22 h116
  have h427 : PackedSat p (131072, 2224927540750) :=
    sat_resolve (edgeKey (2, 5)) h426 h90
  have h428 : PackedSat p (131072, 2224793323022) :=
    sat_resolve (edgeKey (3, 6)) h425 h427
  have h429 : PackedSat p (0, 2224793323022) :=
    sat_resolve (edgeKey (2, 3)) h428 h31
  have h430 : PackedSat p (4096, 2224793322510) :=
    sat_resolve (edgeKey (1, 2)) h422 h429
  have h431 : PackedSat p (8704, 2224793457678) :=
    sat_resolve (edgeKey (2, 6)) h14 h99
  have h432 : PackedSat p (512, 2224793457678) :=
    sat_resolve (edgeKey (1, 6)) h431 h70
  have h433 : PackedSat p (67633664, 2224793326606) :=
    sat_resolve (edgeKey (2, 3)) h22 h432
  have h434 : PackedSat p (135266304, 2224793334798) :=
    sat_resolve (edgeKey (2, 3)) h23 h70
  have h435 : PackedSat p (1048576, 2224860443662) :=
    sat_resolve (edgeKey (3, 6)) h434 h47
  have h436 : PackedSat p (1049088, 2224860435470) :=
    sat_resolve (edgeKey (1, 6)) h14 h435
  have h437 : PackedSat p (512, 2224860435470) :=
    sat_resolve (edgeKey (2, 6)) h436 h148
  have h438 : PackedSat p (524800, 2224793326606) :=
    sat_resolve (edgeKey (3, 5)) h433 h437
  have h439 : PackedSat p (512, 2224793326606) :=
    sat_resolve (edgeKey (2, 5)) h438 h421
  have h440 : PackedSat p (0, 2224793326606) :=
    sat_resolve (edgeKey (1, 2)) h439 h429
  have h441 : PackedSat p (0, 2224793322510) :=
    sat_resolve (edgeKey (1, 5)) h430 h440
  have h442 : PackedSat p (33556480, 2224793321486) :=
    sat_resolve (edgeKey (1, 3)) h15 h441
  have h443 : PackedSat p (134348800, 17180142080) :=
    sat_resolve (edgeKey (2, 6)) h23 h43
  have h444 : PackedSat p (134349824, 17180133888) :=
    sat_resolve (edgeKey (1, 6)) h17 h443
  have h445 : PackedSat p (132096, 2224860432910) :=
    sat_resolve (edgeKey (3, 6)) h444 h144
  have h446 : PackedSat p (136192, 2224793324046) :=
    sat_resolve (edgeKey (3, 5)) h16 h445
  have h447 : PackedSat p (9216, 2224860432910) :=
    sat_resolve (edgeKey (3, 6)) h17 h144
  have h448 : PackedSat p (1024, 2224860437006) :=
    sat_resolve (edgeKey (1, 6)) h447 h48
  have h449 : PackedSat p (656384, 2224793328142) :=
    sat_resolve (edgeKey (3, 5)) h22 h448
  have h450 : PackedSat p (132096, 2224793328142) :=
    sat_resolve (edgeKey (2, 5)) h449 h42
  have h451 : PackedSat p (132096, 2224793324046) :=
    sat_resolve (edgeKey (1, 5)) h446 h450
  have h452 : PackedSat p (132096, 2224793323534) :=
    sat_resolve (edgeKey (1, 2)) h11 h451
  have h453 : PackedSat p (131072, 2224793323534) :=
    sat_resolve (edgeKey (1, 3)) h452 h441
  have h454 : PackedSat p (0, 2224793323534) :=
    sat_resolve (edgeKey (2, 3)) h453 h415
  have h455 : PackedSat p (33554432, 2224793321486) :=
    sat_resolve (edgeKey (1, 4)) h442 h454
  have h456 : PackedSat p (33554432, 2224793059342) :=
    sat_resolve (edgeKey (2, 4)) h417 h455
  have h457 : PackedSat p (1179648, 17213434880) :=
    sat_resolve (edgeKey (3, 6)) h23 h46
  have h458 : PackedSat p (1180160, 17213426688) :=
    sat_resolve (edgeKey (1, 6)) h14 h457
  have h459 : PackedSat p (131584, 2224827141134) :=
    sat_resolve (edgeKey (2, 6)) h458 h145
  have h460 : PackedSat p (67240448, 2224826616846) :=
    sat_resolve (edgeKey (2, 5)) h22 h459
  have h461 : PackedSat p (134348800, 2224827141134) :=
    sat_resolve (edgeKey (2, 6)) h23 h145
  have h462 : PackedSat p (131072, 2224894249998) :=
    sat_resolve (edgeKey (3, 6)) h461 h53
  have h463 : PackedSat p (135680, 2224893725710) :=
    sat_resolve (edgeKey (2, 5)) h13 h462
  have h464 : PackedSat p (131584, 2224893725710) :=
    sat_resolve (edgeKey (1, 5)) h463 h45
  have h465 : PackedSat p (131584, 2224826616846) :=
    sat_resolve (edgeKey (3, 5)) h460 h464
  have h466 : PackedSat p (131584, 2224826615822) :=
    sat_resolve (edgeKey (1, 3)) h11 h465
  have h467 : PackedSat p (512, 2224826615822) :=
    sat_resolve (edgeKey (2, 3)) h466 h407
  have h468 : PackedSat p (262656, 2224826613774) :=
    sat_resolve (edgeKey (1, 4)) h12 h467
  have h469 : PackedSat p (9216, 17214865408) :=
    sat_resolve (edgeKey (3, 6)) h17 h50
  have h470 : PackedSat p (9728, 17213816832) :=
    sat_resolve (edgeKey (2, 6)) h14 h469
  have h471 : PackedSat p (1536, 2224827011086) :=
    sat_resolve (edgeKey (1, 6)) h470 h146
  have h472 : PackedSat p (67110400, 2224827006990) :=
    sat_resolve (edgeKey (1, 5)) h16 h471
  have h473 : PackedSat p (134218752, 2224827011086) :=
    sat_resolve (edgeKey (1, 6)) h17 h146
  have h474 : PackedSat p (1024, 2224894119950) :=
    sat_resolve (edgeKey (3, 6)) h473 h53
  have h475 : PackedSat p (525824, 2224894115854) :=
    sat_resolve (edgeKey (1, 5)) h13 h474
  have h476 : PackedSat p (1536, 2224894115854) :=
    sat_resolve (edgeKey (2, 5)) h475 h49
  have h477 : PackedSat p (1536, 2224827006990) :=
    sat_resolve (edgeKey (3, 5)) h472 h476
  have h478 : PackedSat p (1536, 2224826875918) :=
    sat_resolve (edgeKey (2, 3)) h11 h477
  have h479 : PackedSat p (512, 2224826875918) :=
    sat_resolve (edgeKey (1, 3)) h478 h441
  have h480 : PackedSat p (512, 2224826613774) :=
    sat_resolve (edgeKey (2, 4)) h468 h479
  have h481 : PackedSat p (134348800, 2224893731342) :=
    sat_resolve (edgeKey (2, 6)) h23 h150
  have h482 : PackedSat p (134217728, 2224893731342) :=
    sat_resolve (edgeKey (2, 3)) h481 h120
  have h483 : PackedSat p (134218752, 2224893723150) :=
    sat_resolve (edgeKey (1, 6)) h17 h482
  have h484 : PackedSat p (1024, 2224893723150) :=
    sat_resolve (edgeKey (3, 6)) h483 h53
  have h485 : PackedSat p (5120, 2224826614286) :=
    sat_resolve (edgeKey (3, 5)) h16 h484
  have h486 : PackedSat p (134348800, 2199023792640) :=
    sat_resolve (edgeKey (2, 6)) h23 h44
  have h487 : PackedSat p (134349824, 2199023784448) :=
    sat_resolve (edgeKey (1, 6)) h17 h486
  have h488 : PackedSat p (132096, 2224827142670) :=
    sat_resolve (edgeKey (3, 6)) h487 h147
  have h489 : PackedSat p (67240960, 2224826618382) :=
    sat_resolve (edgeKey (2, 5)) h22 h488
  have h490 : PackedSat p (9216, 2224826749454) :=
    sat_resolve (edgeKey (3, 6)) h17 h121
  have h491 : PackedSat p (1024, 2224826749454) :=
    sat_resolve (edgeKey (1, 6)) h490 h62
  have h492 : PackedSat p (67109888, 2224826618382) :=
    sat_resolve (edgeKey (2, 3)) h489 h491
  have h493 : PackedSat p (1024, 2224826618382) :=
    sat_resolve (edgeKey (3, 5)) h492 h484
  have h494 : PackedSat p (1024, 2224826614286) :=
    sat_resolve (edgeKey (1, 5)) h485 h493
  have h495 : PackedSat p (134348800, 2224893724174) :=
    sat_resolve (edgeKey (2, 6)) h23 h114
  have h496 : PackedSat p (131072, 2224893724174) :=
    sat_resolve (edgeKey (3, 6)) h495 h53
  have h497 : PackedSat p (655360, 2224826615310) :=
    sat_resolve (edgeKey (3, 5)) h22 h496
  have h498 : PackedSat p (1179648, 2224827139598) :=
    sat_resolve (edgeKey (3, 6)) h23 h115
  have h499 : PackedSat p (131072, 2224827139598) :=
    sat_resolve (edgeKey (2, 6)) h498 h92
  have h500 : PackedSat p (131072, 2224826615310) :=
    sat_resolve (edgeKey (2, 5)) h497 h499
  have h501 : PackedSat p (0, 2224826615310) :=
    sat_resolve (edgeKey (2, 3)) h500 h31
  have h502 : PackedSat p (0, 2224826614286) :=
    sat_resolve (edgeKey (1, 3)) h494 h501
  have h503 : PackedSat p (0, 2224826613774) :=
    sat_resolve (edgeKey (1, 2)) h480 h502
  have h504 : PackedSat p (0, 2224793059342) :=
    sat_resolve (edgeKey (3, 4)) h456 h503
  have h505 : PackedSat p (64, 2207613190158) :=
    sat_resolve (edgeKey (4, 6)) h394 h504
  have h506 : PackedSat p (96, 2199023255566) :=
    sat_resolve (edgeKey (4, 5)) h313 h505
  have h507 : PackedSat p (96, 14) :=
    sat_resolve (edgeKey (5, 6)) h10 h506
  have h508 : PackedSat p (32, 14) :=
    sat_resolve (edgeKey (0, 6)) h507 h161
  have h509 : PackedSat p (33818624, 1038) :=
    sat_resolve (edgeKey (1, 2)) h12 h180
  have h510 : PackedSat p (8623489024, 5162) :=
    sat_resolve (edgeKey (3, 5)) h27 h35
  have h511 : PackedSat p (8623491072, 1066) :=
    sat_resolve (edgeKey (1, 5)) h18 h510
  have h512 : PackedSat p (17213423616, 8658363956) :=
    sat_resolve (edgeKey (3, 6)) h28 h109
  have h513 : PackedSat p (33554432, 8658363966) :=
    sat_resolve (edgeKey (4, 6)) h512 h74
  have h514 : PackedSat p (34209792, 8591255102) :=
    sat_resolve (edgeKey (3, 5)) h22 h513
  have h515 : PackedSat p (34078720, 8591255102) :=
    sat_resolve (edgeKey (2, 3)) h514 h31
  have h516 : PackedSat p (2199057338368, 8591246910) :=
    sat_resolve (edgeKey (1, 6)) h20 h515
  have h517 : PackedSat p (2199057338368, 8591246398) :=
    sat_resolve (edgeKey (1, 2)) h13 h516
  have h518 : PackedSat p (10240, 8725599274) :=
    sat_resolve (edgeKey (4, 6)) h19 h119
  have h519 : PackedSat p (2048, 8725599290) :=
    sat_resolve (edgeKey (1, 6)) h518 h89
  have h520 : PackedSat p (2199090366464, 8591381562) :=
    sat_resolve (edgeKey (3, 6)) h29 h519
  have h521 : PackedSat p (2199090890752, 8591250490) :=
    sat_resolve (edgeKey (2, 3)) h22 h520
  have h522 : PackedSat p (2199023781888, 8591250490) :=
    sat_resolve (edgeKey (3, 5)) h521 h35
  have h523 : PackedSat p (2199057336320, 8591246398) :=
    sat_resolve (edgeKey (1, 5)) h517 h522
  have h524 : PackedSat p (2199057336320, 8590197822) :=
    sat_resolve (edgeKey (2, 6)) h26 h523
  have h525 : PackedSat p (2199056812032, 8590197822) :=
    sat_resolve (edgeKey (2, 5)) h524 h39
  have h526 : PackedSat p (2199056812032, 263230) :=
    sat_resolve (edgeKey (4, 5)) h511 h525
  have h527 : PackedSat p (2199056812032, 1086) :=
    sat_resolve (edgeKey (2, 4)) h509 h526
  have h528 : PackedSat p (2199056812032, 62) :=
    sat_resolve (edgeKey (1, 3)) h15 h527
  have h529 : PackedSat p (8590196736, 67239980) :=
    sat_resolve (edgeKey (2, 5)) h24 h38
  have h530 : PackedSat p (8623751168, 67108908) :=
    sat_resolve (edgeKey (2, 3)) h21 h529
  have h531 : PackedSat p (9216, 17248426026) :=
    sat_resolve (edgeKey (3, 6)) h17 h130
  have h532 : PackedSat p (9728, 17248294954) :=
    sat_resolve (edgeKey (2, 3)) h11 h531
  have h533 : PackedSat p (8704, 17248294954) :=
    sat_resolve (edgeKey (1, 3)) h532 h35
  have h534 : PackedSat p (2199023264256, 17248290858) :=
    sat_resolve (edgeKey (1, 5)) h20 h533
  have h535 : PackedSat p (2199023264256, 17247242282) :=
    sat_resolve (edgeKey (2, 6)) h14 h534
  have h536 : PackedSat p (1536, 17248303146) :=
    sat_resolve (edgeKey (2, 3)) h11 h87
  have h537 : PackedSat p (512, 17248303146) :=
    sat_resolve (edgeKey (1, 3)) h536 h35
  have h538 : PackedSat p (2199023780352, 17247254570) :=
    sat_resolve (edgeKey (2, 6)) h26 h537
  have h539 : PackedSat p (2199023780352, 17247250474) :=
    sat_resolve (edgeKey (1, 5)) h13 h538
  have h540 : PackedSat p (1179648, 17247775788) :=
    sat_resolve (edgeKey (3, 6)) h23 h131
  have h541 : PackedSat p (131072, 17247775790) :=
    sat_resolve (edgeKey (2, 6)) h540 h75
  have h542 : PackedSat p (131584, 17247774766) :=
    sat_resolve (edgeKey (1, 3)) h11 h541
  have h543 : PackedSat p (512, 17247774766) :=
    sat_resolve (edgeKey (2, 3)) h542 h38
  have h544 : PackedSat p (2199023256064, 17247250478) :=
    sat_resolve (edgeKey (2, 5)) h539 h543
  have h545 : PackedSat p (2199023256064, 17247242286) :=
    sat_resolve (edgeKey (1, 6)) h535 h544
  have h546 : PackedSat p (2199023255552, 17247242302) :=
    sat_resolve (edgeKey (1, 2)) h545 h32
  have h547 : PackedSat p (2207646744576, 17246980158) :=
    sat_resolve (edgeKey (2, 4)) h530 h546
  have h548 : PackedSat p (2207646744576, 67110974) :=
    sat_resolve (edgeKey (4, 6)) h30 h547
  have h549 : PackedSat p (2207646744576, 2110) :=
    sat_resolve (edgeKey (3, 5)) h27 h548
  have h550 : PackedSat p (167772160, 8658233900) :=
    sat_resolve (edgeKey (4, 6)) h28 h103
  have h551 : PackedSat p (33554432, 8658233918) :=
    sat_resolve (edgeKey (3, 6)) h550 h82
  have h552 : PackedSat p (33559552, 8591125054) :=
    sat_resolve (edgeKey (3, 5)) h16 h551
  have h553 : PackedSat p (33558528, 8591125054) :=
    sat_resolve (edgeKey (1, 3)) h552 h31
  have h554 : PackedSat p (2199057338368, 8590076478) :=
    sat_resolve (edgeKey (2, 6)) h26 h553
  have h555 : PackedSat p (2199057338368, 8590075966) :=
    sat_resolve (edgeKey (1, 2)) h13 h554
  have h556 : PackedSat p (1310720, 8724818988) :=
    sat_resolve (edgeKey (4, 6)) h25 h125
  have h557 : PackedSat p (262144, 8724819006) :=
    sat_resolve (edgeKey (2, 6)) h556 h83
  have h558 : PackedSat p (2199090626560, 8590601278) :=
    sat_resolve (edgeKey (3, 6)) h29 h557
  have h559 : PackedSat p (2199090630656, 8590600254) :=
    sat_resolve (edgeKey (1, 3)) h16 h558
  have h560 : PackedSat p (2199023521792, 8590600254) :=
    sat_resolve (edgeKey (3, 5)) h559 h38
  have h561 : PackedSat p (2199057076224, 8590075966) :=
    sat_resolve (edgeKey (2, 5)) h555 h560
  have h562 : PackedSat p (2199057076224, 8589944894) :=
    sat_resolve (edgeKey (2, 3)) h21 h561
  have h563 : PackedSat p (4608, 8590196788) :=
    sat_resolve (edgeKey (2, 5)) h13 h39
  have h564 : PackedSat p (4096, 8590198838) :=
    sat_resolve (edgeKey (1, 2)) h563 h32
  have h565 : PackedSat p (2199056814080, 8589944894) :=
    sat_resolve (edgeKey (2, 4)) h562 h564
  have h566 : PackedSat p (2199056814080, 8589936702) :=
    sat_resolve (edgeKey (1, 6)) h20 h565
  have h567 : PackedSat p (2199056809984, 8589936702) :=
    sat_resolve (edgeKey (1, 5)) h566 h36
  have h568 : PackedSat p (2199056809984, 2110) :=
    sat_resolve (edgeKey (4, 5)) h549 h567
  have h569 : PackedSat p (2199056809984, 62) :=
    sat_resolve (edgeKey (1, 4)) h528 h568
  have h570 : PackedSat p (8589936640, 524838) :=
    sat_resolve (edgeKey (1, 5)) h18 h33
  have h571 : PackedSat p (8590198784, 524326) :=
    sat_resolve (edgeKey (1, 2)) h12 h570
  have h572 : PackedSat p (134348800, 17281067564) :=
    sat_resolve (edgeKey (2, 6)) h23 h112
  have h573 : PackedSat p (131072, 17281067566) :=
    sat_resolve (edgeKey (3, 6)) h572 h67
  have h574 : PackedSat p (2199023390720, 17281059374) :=
    sat_resolve (edgeKey (1, 6)) h20 h573
  have h575 : PackedSat p (2199023391744, 17213950510) :=
    sat_resolve (edgeKey (3, 5)) h16 h574
  have h576 : PackedSat p (2199023387648, 17213950510) :=
    sat_resolve (edgeKey (1, 5)) h575 h33
  have h577 : PackedSat p (2199023387648, 17213949998) :=
    sat_resolve (edgeKey (1, 2)) h11 h576
  have h578 : PackedSat p (8704, 17348302886) :=
    sat_resolve (edgeKey (2, 6)) h14 h110
  have h579 : PackedSat p (512, 17348302886) :=
    sat_resolve (edgeKey (1, 6)) h578 h85
  have h580 : PackedSat p (0, 17348302886) :=
    sat_resolve (edgeKey (1, 2)) h579 h33
  have h581 : PackedSat p (2199090364416, 17214085158) :=
    sat_resolve (edgeKey (3, 6)) h29 h580
  have h582 : PackedSat p (2199090365440, 17214081062) :=
    sat_resolve (edgeKey (1, 5)) h16 h581
  have h583 : PackedSat p (2199023256576, 17214081070) :=
    sat_resolve (edgeKey (3, 5)) h582 h38
  have h584 : PackedSat p (2199023256576, 17213949998) :=
    sat_resolve (edgeKey (2, 3)) h577 h583
  have h585 : PackedSat p (2199023255552, 17213950014) :=
    sat_resolve (edgeKey (1, 3)) h584 h34
  have h586 : PackedSat p (2207613452288, 17213947966) :=
    sat_resolve (edgeKey (1, 4)) h571 h585
  have h587 : PackedSat p (2207613452288, 34078782) :=
    sat_resolve (edgeKey (4, 6)) h30 h586
  have h588 : PackedSat p (2207613452288, 33554494) :=
    sat_resolve (edgeKey (2, 5)) h24 h587
  have h589 : PackedSat p (17180131328, 8758240820) :=
    sat_resolve (edgeKey (2, 6)) h25 h113
  have h590 : PackedSat p (262144, 8758240822) :=
    sat_resolve (edgeKey (4, 6)) h589 h66
  have h591 : PackedSat p (67502080, 8757716534) :=
    sat_resolve (edgeKey (2, 5)) h22 h590
  have h592 : PackedSat p (67371008, 8757716542) :=
    sat_resolve (edgeKey (2, 3)) h591 h31
  have h593 : PackedSat p (2199090630656, 8757708350) :=
    sat_resolve (edgeKey (1, 6)) h20 h592
  have h594 : PackedSat p (2199090630656, 8757707326) :=
    sat_resolve (edgeKey (1, 3)) h16 h593
  have h595 : PackedSat p (10240, 8758891046) :=
    sat_resolve (edgeKey (4, 6)) h19 h96
  have h596 : PackedSat p (2048, 8758891062) :=
    sat_resolve (edgeKey (1, 6)) h595 h88
  have h597 : PackedSat p (2199023781888, 8757842486) :=
    sat_resolve (edgeKey (2, 6)) h26 h596
  have h598 : PackedSat p (2199090890752, 8757711414) :=
    sat_resolve (edgeKey (2, 3)) h22 h597
  have h599 : PackedSat p (2199090366464, 8757711414) :=
    sat_resolve (edgeKey (2, 5)) h598 h33
  have h600 : PackedSat p (2199090628608, 8757707326) :=
    sat_resolve (edgeKey (1, 5)) h594 h599
  have h601 : PackedSat p (2199090628608, 8757706814) :=
    sat_resolve (edgeKey (1, 2)) h12 h600
  have h602 : PackedSat p (67109888, 8589936690) :=
    sat_resolve (edgeKey (1, 5)) h16 h36
  have h603 : PackedSat p (67108864, 8623491130) :=
    sat_resolve (edgeKey (1, 3)) h602 h34
  have h604 : PackedSat p (2199090626560, 8757706814) :=
    sat_resolve (edgeKey (1, 4)) h601 h603
  have h605 : PackedSat p (2199090626560, 8623489086) :=
    sat_resolve (edgeKey (3, 6)) h29 h604
  have h606 : PackedSat p (2199023517696, 8623489086) :=
    sat_resolve (edgeKey (3, 5)) h605 h40
  have h607 : PackedSat p (2199023517696, 33554494) :=
    sat_resolve (edgeKey (4, 5)) h588 h606
  have h608 : PackedSat p (8704, 17348432934) :=
    sat_resolve (edgeKey (2, 6)) h14 h111
  have h609 : PackedSat p (512, 17348432934) :=
    sat_resolve (edgeKey (1, 6)) h608 h84
  have h610 : PackedSat p (2199090364928, 17214215206) :=
    sat_resolve (edgeKey (3, 6)) h29 h609
  have h611 : PackedSat p (2199090496000, 17213690918) :=
    sat_resolve (edgeKey (2, 5)) h22 h610
  have h612 : PackedSat p (2199023387136, 17213690926) :=
    sat_resolve (edgeKey (3, 5)) h611 h35
  have h613 : PackedSat p (2199023387136, 17213689902) :=
    sat_resolve (edgeKey (1, 3)) h11 h612
  have h614 : PackedSat p (9216, 17281847846) :=
    sat_resolve (edgeKey (3, 6)) h17 h97
  have h615 : PackedSat p (1024, 17281847854) :=
    sat_resolve (edgeKey (1, 6)) h614 h86
  have h616 : PackedSat p (0, 17281847854) :=
    sat_resolve (edgeKey (1, 3)) h615 h35
  have h617 : PackedSat p (2199023779840, 17280799278) :=
    sat_resolve (edgeKey (2, 6)) h26 h616
  have h618 : PackedSat p (2199023910912, 17213690414) :=
    sat_resolve (edgeKey (3, 5)) h22 h617
  have h619 : PackedSat p (2199023386624, 17213690414) :=
    sat_resolve (edgeKey (2, 5)) h618 h33
  have h620 : PackedSat p (2199023386624, 17213689902) :=
    sat_resolve (edgeKey (1, 2)) h613 h619
  have h621 : PackedSat p (2207613321216, 33820718) :=
    sat_resolve (edgeKey (4, 6)) h30 h620
  have h622 : PackedSat p (2207613323264, 33816622) :=
    sat_resolve (edgeKey (1, 5)) h18 h621
  have h623 : PackedSat p (655360, 8623489080) :=
    sat_resolve (edgeKey (3, 5)) h22 h40
  have h624 : PackedSat p (131072, 8623751228) :=
    sat_resolve (edgeKey (2, 5)) h623 h39
  have h625 : PackedSat p (2199023388672, 33816638) :=
    sat_resolve (edgeKey (4, 5)) h622 h624
  have h626 : PackedSat p (2199023386624, 33816638) :=
    sat_resolve (edgeKey (1, 4)) h625 h389
  have h627 : PackedSat p (2199023255552, 33816638) :=
    sat_resolve (edgeKey (2, 3)) h626 h37
  have h628 : PackedSat p (2199023255552, 33554494) :=
    sat_resolve (edgeKey (2, 4)) h607 h627
  have h629 : PackedSat p (2199023255552, 62) :=
    sat_resolve (edgeKey (3, 4)) h569 h628
  have h630 : PackedSat p (67239936, 2224826615310) :=
    sat_resolve (edgeKey (2, 5)) h22 h499
  have h631 : PackedSat p (67108864, 2224826615310) :=
    sat_resolve (edgeKey (2, 3)) h630 h31
  have h632 : PackedSat p (67108864, 2224826614286) :=
    sat_resolve (edgeKey (1, 3)) h494 h631
  have h633 : PackedSat p (67108864, 2224826613774) :=
    sat_resolve (edgeKey (1, 2)) h480 h632
  have h634 : PackedSat p (0, 2224826613822) :=
    sat_resolve (edgeKey (3, 5)) h633 h40
  have h635 : PackedSat p (0, 2224793059390) :=
    sat_resolve (edgeKey (3, 4)) h456 h634
  have h636 : PackedSat p (0, 2207613190206) :=
    sat_resolve (edgeKey (4, 6)) h393 h635
  have h637 : PackedSat p (0, 2199023255614) :=
    sat_resolve (edgeKey (4, 5)) h312 h636
  have h638 : PackedSat p (0, 62) :=
    sat_resolve (edgeKey (5, 6)) h629 h637
  have h639 : PackedSat p (0, 46) :=
    sat_resolve (edgeKey (0, 4)) h160 h638
  have h640 : PackedSat p (0, 14) :=
    sat_resolve (edgeKey (0, 5)) h508 h639
  have h641 : PackedSat p (0, 10) :=
    sat_resolve (edgeKey (0, 2)) h156 h640
  have h642 : PackedSat p (0, 2) :=
    sat_resolve (edgeKey (0, 3)) h179 h641
  have h643 : PackedSat p (0, 0) :=
    sat_resolve (edgeKey (0, 1)) h170 h642
  simpa [PackedSat] using h643

private theorem exists_spindle (G : SimpleGraph (Fin 7))
    (h4 : G.CliqueFree 4) (h3 : Gᶜ.CliqueFree 3) (hn : SortedNeighbors G) :
    ∃ p : Equiv.Perm (Fin 7), ∀ e ∈ spindle p, edgeAdj G e := by
  classical
  by_contra h
  exact certificateContradiction G h4 h3 hn (fun p hp => h ⟨p, hp⟩)

private theorem cliqueFree_comap (G : SimpleGraph (Fin 7)) (p : Equiv.Perm (Fin 7))
    (k : ℕ) (hG : G.CliqueFree k) : (G.comap p).CliqueFree k := by
  intro s hs
  apply hG (s.map p.toEmbedding)
  refine ⟨?_, by rw [Finset.card_map, hs.card_eq]⟩
  intro x hx y hy hxy
  rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
  rcases Finset.mem_map.mp hy with ⟨v, hv, rfl⟩
  exact hs.isClique hu hv (fun he => hxy (congrArg p he))

private theorem compl_comap (G : SimpleGraph (Fin 7)) (p : Equiv.Perm (Fin 7)) :
    (G.comap p)ᶜ = Gᶜ.comap p := by
  ext a b
  simp [SimpleGraph.compl_adj, SimpleGraph.comap_adj]

private theorem sort_neighbors (G : SimpleGraph (Fin 7)) :
    ∃ p : Equiv.Perm (Fin 7), SortedNeighbors (G.comap p) := by
  classical
  let score (a : Fin 7) : ℕ := if a = 0 then 0 else if G.Adj 0 a then 1 else 2
  let p : Equiv.Perm (Fin 7) := Tuple.sort score
  have hsort : Monotone fun a => score (p a) := Tuple.monotone_sort score
  have hzero : p 0 = 0 := by
    have h := hsort (Fin.zero_le (p.symm 0))
    change score (p 0) ≤ score (p (p.symm 0)) at h
    rw [p.apply_symm_apply] at h
    by_contra hne
    by_cases ha : G.Adj 0 (p 0) <;> simp [score, hne, ha] at h
  refine ⟨p, ?_⟩
  intro i j hi hij hj
  change G.Adj (p 0) (p j) at hj
  change G.Adj (p 0) (p i)
  rw [hzero] at hj ⊢
  have hi' : p i ≠ 0 := fun h => hi (p.injective (h.trans hzero.symm))
  have hj' : p j ≠ 0 := fun h => by simp [h] at hj
  have h := hsort hij
  by_contra hn
  simp [score, hi', hj', hj, hn] at h

theorem finite_spindle (G : SimpleGraph (Fin 7))
    (h4 : G.CliqueFree 4) (h3 : Gᶜ.CliqueFree 3) :
    ∃ p : Equiv.Perm (Fin 7),
      G.Adj (p 0) (p 1) ∧ G.Adj (p 0) (p 2) ∧ G.Adj (p 1) (p 2) ∧
      G.Adj (p 1) (p 3) ∧ G.Adj (p 2) (p 3) ∧
      G.Adj (p 0) (p 4) ∧ G.Adj (p 0) (p 5) ∧ G.Adj (p 4) (p 5) ∧
      G.Adj (p 4) (p 6) ∧ G.Adj (p 5) (p 6) ∧ G.Adj (p 3) (p 6) := by
  obtain ⟨p, hsorted⟩ := sort_neighbors G
  have h4' := cliqueFree_comap G p 4 h4
  have h3' : (G.comap p)ᶜ.CliqueFree 3 := by
    rw [compl_comap]
    exact cliqueFree_comap Gᶜ p 3 h3
  obtain ⟨q, hq⟩ := exists_spindle (G.comap p) h4' h3' hsorted
  have hadj {i j : Fin 7} (hij : edge (q i) (q j) ∈ spindle q) :
      G.Adj ((q.trans p) i) ((q.trans p) j) :=
    (adj_edge (G.comap p) _ _).mp (hq _ hij)
  exact ⟨q.trans p, hadj (by simp [spindle]), hadj (by simp [spindle]), hadj (by simp [spindle]),
    hadj (by simp [spindle]), hadj (by simp [spindle]), hadj (by simp [spindle]),
    hadj (by simp [spindle]), hadj (by simp [spindle]), hadj (by simp [spindle]),
    hadj (by simp [spindle]), hadj (by simp [spindle])⟩

end MoserSpindle
