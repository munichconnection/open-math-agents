import OMAStatements.S_mo_238683
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Polynomial OMA.S_mo_238683

noncomputable section

private def centeredMoment (k : ℕ) (s : Multiset ℂ) : ℂ :=
  (s.map (fun z => ((s.card : ℂ) * z - s.sum) ^ k)).sum

private theorem centeredMoment_affine (k : ℕ) (s : Multiset ℂ) (a b : ℂ) :
    centeredMoment k (s.map (fun z => a * z + b)) = a ^ k * centeredMoment k s := by
  have hsum : (s.map (fun z => a * z + b)).sum = a * s.sum + (s.card : ℂ) * b := by
    rw [Multiset.sum_map_add, Multiset.sum_map_mul_left]
    simp [nsmul_eq_mul]
  unfold centeredMoment
  rw [Multiset.card_map, Multiset.map_map, hsum, ← Multiset.sum_map_mul_left]
  congr 1
  apply congrArg (fun f => s.map f)
  funext z
  simp only [Function.comp_apply, ← mul_pow]
  congr 1
  ring

/-- The square of the third moment divided by the cube of the second moment
is preserved by an invertible affine change. The equality is cross-multiplied
so it also applies when a second moment vanishes. -/
private theorem moment_constraint {s t : Multiset ℂ} {a b c d : ℂ} (ha : a ≠ 0)
    (h : s.map (fun z => a * z + b) = t.map (fun z => c * z + d)) :
    centeredMoment 3 s ^ 2 * centeredMoment 2 t ^ 3 =
      centeredMoment 3 t ^ 2 * centeredMoment 2 s ^ 3 := by
  have h2 := congrArg (centeredMoment 2) h
  have h3 := congrArg (centeredMoment 3) h
  rw [centeredMoment_affine, centeredMoment_affine] at h2 h3
  apply mul_left_cancel₀ (pow_ne_zero 6 ha)
  calc
    _ = (a ^ 3 * centeredMoment 3 s) ^ 2 * centeredMoment 2 t ^ 3 := by ring
    _ = (c ^ 3 * centeredMoment 3 t) ^ 2 * centeredMoment 2 t ^ 3 := by rw [h3]
    _ = centeredMoment 3 t ^ 2 * (c ^ 2 * centeredMoment 2 t) ^ 3 := by ring
    _ = centeredMoment 3 t ^ 2 * (a ^ 2 * centeredMoment 2 s) ^ 3 := by rw [← h2]
    _ = _ := by ring

private theorem roots_affine (s : Multiset ℂ) (a b : ℂ) :
    (s.map (fun z => X - C (a * z + b))).prod.roots = s.map (fun z => a * z + b) := by
  simpa only [Multiset.map_map, Function.comp_apply] using
    Polynomial.roots_multiset_prod_X_sub_C (s.map (fun z => a * z + b))

private def original (i : Fin 7) : ℂ :=
  match i.val with
  | 0 => 10368
  | 1 => 11232
  | 2 => -216
  | 3 => -1230
  | 4 => -143
  | 5 => 8
  | _ => 1

private def transformed (i : Fin 7) : ℂ :=
  match i.val with
  | 0 => 1
  | 1 => -8
  | 2 => -143
  | 3 => 1230
  | 4 => -216
  | 5 => -11232
  | _ => 10368

private def originalRoots (i : Fin 6) : ℂ :=
  match i.val with
  | 0 => -12
  | 1 => -6
  | 2 => -4
  | 3 => -1
  | 4 => 3
  | _ => 12

private def transformedRoots (i : Fin 6) : ℂ :=
  match i.val with
  | 0 => 1 / 12
  | 1 => 1 / 6
  | 2 => 1 / 4
  | 3 => 1
  | 4 => -(1 / 3)
  | _ => -(1 / 12)

private theorem original_hasRoots : HasRoots original originalRoots := by
  refine ⟨by norm_num [original], ?_⟩
  intro x y
  norm_num [binaryEval, original, originalRoots, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

private theorem transformed_hasRoots : HasRoots transformed transformedRoots := by
  refine ⟨by norm_num [transformed], ?_⟩
  intro x y
  norm_num [binaryEval, transformed, transformedRoots, Fin.sum_univ_succ, Fin.prod_univ_succ]
  ring

private theorem same_orbit (x y : ℂ) :
    binaryEval transformed x y = binaryEval original (-y) x := by
  norm_num [binaryEval, original, transformed, Fin.sum_univ_succ]
  ring

private theorem orbit_moment_constraint {n : ℕ} {R : (Fin 6 → ℂ) → Multiset ℂ}
    (h : HasInvariantTranslate n R) :
    centeredMoment 3 (R originalRoots) ^ 2 * centeredMoment 2 (R transformedRoots) ^ 3 =
      centeredMoment 3 (R transformedRoots) ^ 2 * centeredMoment 2 (R originalRoots) ^ 3 := by
  obtain ⟨I, hI, scale, shift, hf⟩ := h
  obtain ⟨ha, hp⟩ := hf original originalRoots original_hasRoots
  obtain ⟨_, hq⟩ := hf transformed transformedRoots transformed_hasRoots
  have hinv (i : Fin n) : MvPolynomial.eval original (I i) =
      MvPolynomial.eval transformed (I i) := by
    apply hI i 0 (-1) 1 0 (by norm_num) original transformed
    intro x y
    simpa using same_orbit x y
  have heq : monicFromCoeffs I original = monicFromCoeffs I transformed := by
    unfold monicFromCoeffs
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by rw [hinv i])
  apply moment_constraint ha (b := shift original) (c := scale transformed)
    (d := shift transformed)
  simpa only [roots_affine] using congrArg Polynomial.roots (hp.symm.trans (heq.trans hq))

/-- The degree 10 resolvent admits no invariant affine normalization. -/
theorem OMA.noDecicTranslate : ¬ HasInvariantTranslate 10 resolvent10Roots := by
  intro h
  have original2 : centeredMoment 2 (resolvent10Roots originalRoots) = 10552560 := by
    norm_num [centeredMoment, resolvent10Roots, originalRoots, Multiset.sum_coe]
  have original3 : centeredMoment 3 (resolvent10Roots originalRoots) = -9920461440 := by
    norm_num [centeredMoment, resolvent10Roots, originalRoots, Multiset.sum_coe]
  have transformed2 : centeredMoment 2 (resolvent10Roots transformedRoots) = 52415 / 864 := by
    norm_num [centeredMoment, resolvent10Roots, transformedRoots, Multiset.sum_coe]
  have transformed3 : centeredMoment 3 (resolvent10Roots transformedRoots) = -147565 / 1944 := by
    norm_num [centeredMoment, resolvent10Roots, transformedRoots, Multiset.sum_coe]
  have heq := orbit_moment_constraint h
  rw [original2, original3, transformed2, transformed3] at heq
  norm_num at heq

/-- The degree 15 resolvent admits no invariant affine normalization. -/
theorem OMA.noPentadecicTranslate : ¬ HasInvariantTranslate 15 resolvent15Roots := by
  intro h
  have original2 : centeredMoment 2 (resolvent15Roots originalRoots) = 23743260 := by
    norm_num [centeredMoment, resolvent15Roots, originalRoots, Multiset.sum_coe]
  have original3 : centeredMoment 3 (resolvent15Roots originalRoots) = 2342413080 := by
    norm_num [centeredMoment, resolvent15Roots, originalRoots, Multiset.sum_coe]
  have transformed2 : centeredMoment 2 (resolvent15Roots transformedRoots) = 52415 / 384 := by
    norm_num [centeredMoment, resolvent15Roots, transformedRoots, Multiset.sum_coe]
  have transformed3 : centeredMoment 3 (resolvent15Roots transformedRoots) = -295015 / 2048 := by
    norm_num [centeredMoment, resolvent15Roots, transformedRoots, Multiset.sum_coe]
  have heq := orbit_moment_constraint h
  rw [original2, original3, transformed2, transformed3] at heq
  norm_num at heq

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_238683.main) := by
  intro h
  exact OMA.noDecicTranslate h.1
