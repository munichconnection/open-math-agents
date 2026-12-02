import FormalConjectures.OEIS.«157237»

/-! The counterexample and its prime divisors come from the previous proof of
this theorem. Their product supplies a single Euclidean-algorithm certificate
for every admissible pair of positive exponents. -/
private def divisorProduct : ℕ :=
  55132003097926188030936636010265417476348464347819405256015276477799966482558994420165931273594900527019847982516609104786164423897158407790560375565903948762889669001668945804525950256837278490724623989830716402701595152374601425869818690453251374457981271701695789578173349584688591360319138349912177152819260405

private theorem certificate (x : Fin 50) (y : Fin 46) :
    let m := 667623212539751 - (2 ^ x.val + 11 * 2 ^ y.val)
    0 < x.val → 0 < y.val → m % 6 = 1 →
      1 < divisorProduct.gcd m ∧ divisorProduct.gcd m < m := by
  revert x y
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OeisA157237.conjecture) := by
  intro claim
  have hz : OeisA157237.a 333811606269876 = 0 := by
    unfold OeisA157237.a
    rw [if_neg (by decide)]
    refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => if_neg ?_
    rintro ⟨hlt, hp, hmod⟩
    change 2 ^ x + 11 * 2 ^ y < 667623212539751 at hlt
    have hx' : x < 50 := by
      by_contra! h
      have := Nat.pow_le_pow_right (by decide : 0 < 2) h
      omega
    have hy' : y < 46 := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp <|
      Nat.lt_of_mul_lt_mul_left (a := 11)
        (lt_of_lt_of_le (Nat.lt_of_add_left_lt hlt) (by decide : 667623212539751 ≤ 11 * 2 ^ 46))
    obtain ⟨h₁, h₂⟩ := certificate ⟨x, hx'⟩ ⟨y, hy'⟩
      (Finset.mem_Icc.mp hx).1 (Finset.mem_Icc.mp hy).1 hmod
    exact Nat.not_prime_of_dvd_of_lt (Nat.gcd_dvd_right _ _) h₁ h₂ hp
  have := (claim _ (by decide)).mp hz
  omega
