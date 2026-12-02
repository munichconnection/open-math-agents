import FormalConjectures.ErdosProblems.«23»
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Twenty-five edge-disjoint pentagons in the balanced blow-up of the five-cycle.
The Latin-square labeling follows the general blowupC5_tight proof by @steveDOTdigital. -/
namespace OMA.AffinePentagons

open SimpleGraph

abbrev Parameters := Fin 5 × Fin 5

def encode : Parameters ≃ Fin 25 := finProdFinEquiv

def layer (x : Fin 25) : Fin 5 := (encode.symm x).1

def pentagonGraph : SimpleGraph (Fin 25) :=
  fromRel fun x y => layer x + 1 = layer y

def vertex (p : Parameters) (i : Fin 5) : Fin 25 :=
  encode (i, ![p.1, p.2, p.1, p.2, p.1 + p.2] i)

lemma layers_triangleFree : pentagonGraph.CliqueFree 3 := by
  intro t ht
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ := is3Clique_iff.mp ht
  simp only [pentagonGraph, fromRel_adj] at hxy hxz hyz
  have incompatible : ∀ a b c : Fin 5,
      (a + 1 = b ∨ b + 1 = a) → (a + 1 = c ∨ c + 1 = a) →
      ¬ (b + 1 = c ∨ c + 1 = b) := by decide +kernel
  exact incompatible _ _ _ hxy.2 hxz.2 hyz.2

lemma adjacent : ∀ (p : Parameters) (i : Fin 5),
    pentagonGraph.Adj (vertex p i) (vertex p (i + 1)) := by
  simp only [pentagonGraph, fromRel_adj]
  decide +kernel

lemma recover {p q : Parameters} {i j : Fin 5}
    (h : s(vertex p i, vertex p (i + 1)) = s(vertex q j, vertex q (j + 1))) : p = q := by
  rcases Sym2.eq_iff.mp h with ⟨hx, hy⟩ | ⟨hx, hy⟩
  all_goals
    have h₁ := encode.injective hx
    have h₂ := encode.injective hy
    fin_cases i <;> fin_cases j <;> simp_all [vertex, Prod.ext_iff]

lemma oddCycle : ∀ c : Fin 5 → Fin 2, ∃ i, c i = c (i + 1) := by decide +kernel

end OMA.AffinePentagons

open SimpleGraph OMA.AffinePentagons

theorem OMA.solution : type_of% @Erdos23.erdos_23.variants.n5_tight := by
  classical
  refine ⟨pentagonGraph, layers_triangleFree, ?_⟩
  intro H _ hBip
  obtain ⟨c⟩ := hBip
  refine (show 25 ≤ (Finset.univ : Finset Parameters).card by decide).trans ?_
  apply Finset.card_le_card_of_forall_subsingleton fun p e =>
    ∃ i, e = s(vertex p i, vertex p (i + 1))
  · intro p _
    obtain ⟨i, hi⟩ := oddCycle (fun j => c (vertex p j))
    exact ⟨_, Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr (adjacent p i),
      fun h => c.valid (mem_edgeFinset.mp h) hi⟩, i, rfl⟩
  · rintro e _ p ⟨_, i, rfl⟩ q ⟨_, j, h⟩
    exact recover h
