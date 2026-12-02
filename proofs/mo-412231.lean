import OMAStatements.S_mo_412231
import Mathlib
open OMA.S_mo_412231
open scoped MatrixGroups
private theorem impossible_rep {G K : Type} [Group G] [Countable G] [Field K] [Uncountable K]
    {n : ℕ} (hn : 0 < n) (rep : G →* GL (Fin n) K) : ¬ Works G K n rep := by
  intro h
  let s : Kˣ →* GL (Fin n) K := Units.map (Matrix.scalar (Fin n)).toMonoidHom
  have hs (k : Kˣ) : s k ∈ rep.range := by
    apply h.2.1
    refine ⟨1, fun x => ?_⟩
    simp only [one_mul, inv_one, mul_one]
    apply (mul_inv_eq_iff_eq_mul).2
    exact (Matrix.scalar_commute (k : K) (fun _ => mul_comm _ _) (rep x).val).units_of_val
  have hi : Function.Injective s := by
    intro a b hab
    have e := congrArg (fun M : GL (Fin n) K => (M.val) ⟨0, hn⟩ ⟨0, hn⟩) hab
    apply Units.ext
    simpa [s, Matrix.scalar_apply] using e
  let f (k : Kˣ) : rep.range := ⟨s k, hs k⟩
  haveI : Countable rep.range := rep.rangeRestrict_surjective.countable
  have hf : Function.Injective f := fun a b h => hi (congrArg Subtype.val h)
  haveI : Countable Kˣ := hf.countable
  have hsur : Function.Surjective (fun u : Option Kˣ => u.elim 0 Units.val) := by
    intro k
    by_cases hk : k = 0
    · exact ⟨none, hk.symm⟩
    · exact ⟨some (Units.mk0 k hk), rfl⟩
  haveI : Countable K := hsur.countable
  exact not_countable (α := K) inferInstance

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_412231.main) := by
  intro h
  haveI : Countable (Surface 2) := by
    unfold Surface PresentedGroup
    exact QuotientGroup.mk_surjective.countable
  haveI : Uncountable ℂ := Complex.ofReal_injective.uncountable
  obtain ⟨n, hn, hr | hc⟩ := h 2 le_rfl
  · obtain ⟨rep, hrep⟩ := hr
    exact impossible_rep hn rep hrep
  · obtain ⟨rep, hrep⟩ := hc
    exact impossible_rep hn rep hrep
