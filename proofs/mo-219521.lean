import OMAStatements.S_mo_219521
import Mathlib

instance OMA.deBruijnDecidable219521 (n : ℕ) (b : ℕ → Bool) :
    Decidable (OMA.S_mo_219521.IsDeBruijn n b) := by
  unfold OMA.S_mo_219521.IsDeBruijn
  infer_instance

/-- A word of length 8, extended by `false`. -/
def OMA.ext219521 (w : Fin 8 → Bool) (k : ℕ) : Bool := if h : k < 8 then w ⟨k, h⟩ else false

/-- Whether `b` is De Bruijn of index `n` depends only on its first `2 ^ n` symbols. -/
theorem OMA.congr219521 {n : ℕ} {b b' : ℕ → Bool} (h : ∀ k < 2 ^ n, b k = b' k) :
    OMA.S_mo_219521.IsDeBruijn n b ↔ OMA.S_mo_219521.IsDeBruijn n b' := by
  unfold OMA.S_mo_219521.IsDeBruijn
  have e : (fun i : Fin (2 ^ n) => fun j : Fin n => b ((i.val + j.val) % 2 ^ n)) =
      (fun i : Fin (2 ^ n) => fun j : Fin n => b' ((i.val + j.val) % 2 ^ n)) := by
    funext i j
    exact h _ (Nat.mod_lt _ (by positivity))
  rw [e]

set_option maxRecDepth 100000 in
theorem OMA.noChain219521 : ∀ w : Fin 8 → Bool,
    ¬ (OMA.S_mo_219521.IsDeBruijn 1 (OMA.ext219521 w) ∧ OMA.S_mo_219521.IsDeBruijn 2 (OMA.ext219521 w) ∧
      OMA.S_mo_219521.IsDeBruijn 3 (OMA.ext219521 w)) := by
  decide +kernel

/-- The word `0110000100111101`. -/
def OMA.word219521 (k : ℕ) : Bool :=
  [false, true, true, false, false, false, false, true, false, false, true, true, true, true, false,
    true].getD k false

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_mo_219521.main := by
  refine ⟨?_, ⟨OMA.word219521, by decide +kernel⟩⟩
  rintro ⟨b, h1, h2, h3⟩
  have hb : ∀ n ≤ 3, ∀ k < 2 ^ n, b k = OMA.ext219521 (fun i => b i.val) k := by
    intro n hn k hk
    have h8 : 2 ^ n ≤ 8 := by interval_cases n <;> norm_num
    have hk8 : k < 8 := by omega
    simp [OMA.ext219521, hk8]
  exact OMA.noChain219521 (fun i => b i.val)
    ⟨(OMA.congr219521 (hb 1 (by norm_num))).mp h1, (OMA.congr219521 (hb 2 (by norm_num))).mp h2,
      (OMA.congr219521 (hb 3 (by norm_num))).mp h3⟩
