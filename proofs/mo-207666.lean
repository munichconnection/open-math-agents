import OMAStatements.S_mo_207666

open OMA.S_mo_207666

theorem OMA.solution : type_of% @OMA.S_mo_207666.main := by
  intro D _ I p A B E hp ha hb he
  have h := hp (basisDiv 0 - basisDiv 3) (basisDiv 0 - basisDiv 4)
  have k := hp (basisDiv 0 - basisDiv 4) (basisDiv 4)
  rw [ha, hb] at h
  rw [hb, he, map_nsmul] at k
  have t : 5 * I B E = 25 := k.trans (by decide)
  exact ⟨h.trans (by decide), by omega⟩
