import OMAStatements.S_mo_250321
import Mathlib
open OMA.S_mo_250321
namespace MO250321
abbrev U := (Finset.univ : Finset (V 4))
def C : E 4 := {(0,1),(1,2),(2,3),(0,3)}
private theorem pos (A : E 4 → Prop) [DecidablePred A] (h : A C) : 0 < event (1/2) A := by
  unfold event
  apply Finset.sum_pos' (fun G _ => by unfold mass; positivity)
  refine ⟨C, Finset.mem_filter.mpr ⟨by decide, h⟩, ?_⟩
  unfold mass
  positivity
end MO250321
open MO250321
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_250321.main) := by
  intro h
  have hp : 0 < event (1/2) (fun G => core G = U) := pos _ (by decide)
  obtain ⟨q,hq,hq',law⟩ := h 4 (1/2) (by norm_num) (by norm_num) U hp
  have emptyLaw := law ∅ (by decide)
  have none : (graphs 4).filter (fun G => core G = U ∧ induced G U = ∅) = ∅ := by decide
  rw [event, none, Finset.sum_empty] at emptyLaw
  have ec : (edges U).card = 6 := by decide
  simp [mass, ec] at emptyLaw
  rcases emptyLaw with hz | hq1
  · exact (ne_of_gt hp) (by simpa using hz)
  · have h1 : q = 1 := by linarith
    have cy := law C (by decide)
    have pc : 0 < event (1/2) (fun G : E 4 => core G = U ∧ induced G U = C) := pos _ (by decide)
    have cc : C.card = 4 := by decide
    rw [h1] at cy
    norm_num [mass, ec, cc] at cy
    linarith
