import OMAStatements.S_mo_476596
import Mathlib
 theorem OMA.solution : type_of% @OMA.S_mo_476596.main := by
  let e : ℚ → ℕ := @Encodable.encode ℚ (Primcodable.ofDenumerable ℚ).toEncodable
  have he : Computable e := (Primrec.encode (α := ℚ)).to_comp
  have hs : Function.Surjective e := fun n => ⟨Denumerable.ofNat ℚ n, Denumerable.encode_ofNat (α := ℚ) n⟩
  refine ⟨e, he, hs, ?_⟩
  intro f hf
  let t : ℚ × (ℚ × (ℚ × ℚ)) → ℕ × (ℕ × (ℕ × ℕ)) :=
    fun p => (e p.1, (e p.2.1, (e p.2.2.1, e p.2.2.2)))
  have ht : Computable t := by
    exact (he.comp Computable.fst).pair
      ((he.comp (Computable.fst.comp Computable.snd)).pair
       ((he.comp (Computable.fst.comp (Computable.snd.comp Computable.snd))).pair
        (he.comp (Computable.snd.comp (Computable.snd.comp Computable.snd)))))
  refine ⟨fun p => f (t p), hf.comp ht, ?_, ?_⟩
  · intros x y z w
    rfl
  · constructor
    · intro h x
      obtain ⟨y, hy⟩ := h (e x)
      obtain ⟨b, hb⟩ := hs y
      refine ⟨b, ?_⟩
      intro z
      obtain ⟨w, hw⟩ := hy (e z)
      obtain ⟨d, hd⟩ := hs w
      exact ⟨d, by simpa [t, hb, hd] using hw⟩
    · intro h x
      obtain ⟨a, ha⟩ := hs x
      obtain ⟨b, hb⟩ := h a
      refine ⟨e b, ?_⟩
      intro z
      obtain ⟨c, hc⟩ := hs z
      obtain ⟨d, hd⟩ := hb c
      exact ⟨e d, by simpa [t, ha, hc] using hd⟩
