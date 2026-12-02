import OMAStatements.S_mo_217457

/-!
# The determinants of the three-seasonal risk model (MathOverflow 217457)

The first merged proof (pull request 28432) also proves a positive
result for independent claims. This version keeps only the counterexample.

The statement asks whether, for every joint law of three claims with
`0 < s 0 < 1`, the determinants `D n = α n * β (n + 1) - β n * α (n + 1)` are
strictly increasing. If the first claim is a fair coin and the other two
claims vanish, then `s 0 = 1/2` and `D 1 = D 0 = 1`.
-/

namespace OMA

open OMA.S_mo_217457

/-- the first claim is a fair coin, the other two claims vanish -/
noncomputable def coinLaw : PMF Claims :=
  (PMF.uniformOfFintype Bool).map fun x => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))

lemma coin_total : mass coinLaw total 0 = 2⁻¹ := by
  simp [mass, coinLaw, PMF.map_comp, PMF.map_apply, total, Function.comp_def, tsum_fintype]

lemma coin_snd : mass coinLaw (fun v => v.2.1) 0 = 1 := by
  have : (fun v : Claims => v.2.1) ∘ (fun x : Bool => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))) =
      Function.const Bool 0 := rfl
  simp [mass, coinLaw, PMF.map_comp, this]

lemma coin_thd : mass coinLaw (fun v => v.2.2) 0 = 1 := by
  have : (fun v : Claims => v.2.2) ∘ (fun x : Bool => ((if x then 1 else 0 : ℕ), ((0 : ℕ), (0 : ℕ)))) =
      Function.const Bool 0 := rfl
  simp [mass, coinLaw, PMF.map_comp, this]

lemma coin_det_zero : detAt coinLaw 1 0 = 1 := by
  simp [detAt, S_mo_217457.alpha, S_mo_217457.beta, seq]

lemma coin_det_one : detAt coinLaw 1 (0 + 1) = 1 := by
  simp [detAt, S_mo_217457.alpha, S_mo_217457.beta, seq, coin_snd, coin_thd]

end OMA

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_217457.main) := by
  intro h
  have hm := OMA.coin_total
  have key := (h OMA.coinLaw (by rw [hm]; norm_num) (by rw [hm]; norm_num) 0).1.2
  rw [OMA.coin_det_zero, OMA.coin_det_one] at key
  exact lt_irrefl _ key
