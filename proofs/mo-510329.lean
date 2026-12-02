import OMAStatements.S_mo_510329
import Mathlib

open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_510329.main := by
  intro A _ C _ _ F K
  let c := Presheaf.tautologicalCocone K
  let h := Presheaf.isColimitTautologicalCocone K
  let hc := colimit.isColimit (CostructuredArrow.proj yoneda K ⋙ yoneda ⋙ F)
  change IsIso (hc.desc (F.mapCocone c)) ↔ _
  constructor
  · intro hi
    letI := hi
    exact preservesColimit_of_preserves_colimit_cocone h (hc.ofPointIso)
  · intro hp
    letI := hp
    let q := isColimitOfPreserves F h
    change IsIso ((hc.coconePointUniqueUpToIso q).hom)
    infer_instance
