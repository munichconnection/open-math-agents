import FormalConjectures.ErdosProblems.«1074»

/-!
Shorter version of the certificate proof by Riccardo Trezzi with OpenAI Codex
(original proof credit: Slayzkami). A bounded predicate and one finite
certificate give the membership and predecessor count at every index.
-/

open Nat Erdos1074

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @Erdos1074.erdos_1074.variants.PillaiPrimes_init := by
  let P := fun n : ℕ => n.Prime ∧ ∃ m < n, 1 ≤ m ∧ ¬ n % m = 1 % m ∧ n ∣ m ! + 1
  have e : PillaiPrimes = P := Set.ext fun _ => ⟨fun ⟨hp, m, hm, hne, hd⟩ => ⟨hp, m,
    lt_of_not_ge fun h => hp.not_dvd_one ((Nat.dvd_add_right (hp.dvd_factorial.2 h)).1 hd),
    hm, hne, hd⟩, fun ⟨hp, m, _, h⟩ => ⟨hp, m, h⟩⟩
  let v : Fin 6 → ℕ := ![23, 29, 59, 61, 67, 71]
  have c : ∀ i : Fin 6, P (v i) ∧ count P (v i) = i := by decide
  have h (i : Fin 6) : nth P i = v i := (c i).2 ▸ nth_count (c i).1
  rw [e, show Set.Icc 0 5 = {0,1,2,3,4,5} by ext; simp; omega]
  simp only [Set.image_insert_eq, Set.image_singleton]
  exact congrArg (fun f : Fin 6 → ℕ => ({f 0,f 1,f 2,f 3,f 4,f 5} : Set ℕ)) (funext h)
