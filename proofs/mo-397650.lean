import OMAStatements.S_mo_397650

open OMA.S_mo_397650

def profileCount {n k : ℕ} (f : Fin n → Profile k) (p : Profile k) : ℕ :=
  Fintype.card {x : Fin n // f x = p}

theorem sumProfiles {n k : ℕ} (f : Fin n → Profile k) (g : Profile k → ℕ) :
    (∑ x, g (f x)) = ∑ p, profileCount f p * g p := by
  calc
    (∑ x, g (f x)) = ∑ p, ∑ x : {x : Fin n // f x = p}, g (f x.1) :=
      (Fintype.sum_fiberwise f _).symm
    _ = ∑ p, profileCount f p * g p := by
      apply Finset.sum_congr rfl
      intro p _
      have h (x : {x : Fin n // f x = p}) : g (f x.1) = g p := congrArg g x.2
      simp_rw [h]
      simp [profileCount]

theorem profilesTotal {n k : ℕ} (f : Fin n → Profile k) :
    (∑ p, profileCount f p) = n := by
  simpa using (sumProfiles f (fun _ => 1)).symm

theorem profilesAttendance {n k : ℕ} (f : Fin n → Profile k) (d : Fin k) :
    attendance f d = countAttendance (profileCount f) d := by
  unfold attendance countAttendance
  rw [sumProfiles f (fun p => if p d then 1 else 0)]
  simp [mul_ite]

theorem profilesMeetings {n k : ℕ} (f : Fin n → Profile k) :
    meetingCount f = countMeetings (profileCount f) := by
  have hp :
      (∑ x : Fin n, ∑ y : Fin n, meets (f x) (f y)) =
        ∑ p, ∑ q, profileCount f p * profileCount f q * meets p q := by
    calc
      (∑ x : Fin n, ∑ y : Fin n, meets (f x) (f y)) =
          ∑ x : Fin n, ∑ q, profileCount f q * meets (f x) q := by
        apply Finset.sum_congr rfl
        intro x _
        exact sumProfiles f (meets (f x))
      _ = ∑ p, profileCount f p * (∑ q, profileCount f q * meets p q) :=
        sumProfiles f (fun p => ∑ q, profileCount f q * meets p q)
      _ = _ := by simp [Finset.mul_sum, mul_assoc]
  have hd :
      (∑ x : Fin n, ∑ y : Fin n, meets (f x) (f y)) =
        meetingCount f + ∑ x : Fin n, meets (f x) (f x) := by
    have hs (x y : Fin n) : meets (f x) (f y) =
        (if x = y then 0 else meets (f x) (f y)) +
          (if y = x then meets (f x) (f x) else 0) := by
      by_cases h : x = y <;> simp [h, eq_comm (a := y)]
    unfold meetingCount
    calc
      _ = ∑ x : Fin n, ∑ y : Fin n,
          ((if x = y then 0 else meets (f x) (f y)) +
            (if y = x then meets (f x) (f x) else 0)) := by
        apply Finset.sum_congr rfl
        intro x _
        exact Finset.sum_congr rfl fun y _ => hs x y
      _ = _ := by simp [Finset.sum_add_distrib]
  unfold countMeetings
  rw [← hp, hd, ← sumProfiles f (fun p => meets p p)]
  simp

theorem realizeProfiles {n k : ℕ} (C : Profile k → ℕ) (hn : (∑ p, C p) = n) :
    ∃ f : Fin n → Profile k, profileCount f = C := by
  have hc : Fintype.card (Fin n) = Fintype.card (Σ p : Profile k, Fin (C p)) := by
    simpa using hn.symm
  let e := Fintype.equivOfCardEq hc
  let f := fun x => (e x).1
  refine ⟨f, ?_⟩
  funext p
  let e₁ : {x : Fin n // f x = p} ≃ {z : (Σ q : Profile k, Fin (C q)) // z.1 = p} :=
    e.subtypeEquiv fun _ => Iff.rfl
  let e₂ : {z : (Σ q : Profile k, Fin (C q)) // z.1 = p} ≃ Fin (C p) := {
    toFun := fun z => z.2 ▸ z.1.2
    invFun := fun i => ⟨⟨p, i⟩, rfl⟩
    left_inv := by rintro ⟨⟨q, i⟩, h⟩; dsimp at h; cases h; rfl
    right_inv := fun _ => rfl }
  simpa [profileCount] using Fintype.card_congr (e₁.trans e₂)

theorem OMA.solution : type_of% @OMA.S_mo_397650.main := by
  intro n k m score
  constructor
  · rintro ⟨f, hd, hs⟩
    refine ⟨profileCount f, profilesTotal f, ?_, ?_⟩
    · intro d
      rw [← profilesAttendance, hd]
    · rw [← profilesMeetings, hs]
  · rintro ⟨C, hn, hd, hs⟩
    obtain ⟨f, hf⟩ := realizeProfiles C hn
    refine ⟨f, ?_, ?_⟩
    · intro d
      rw [profilesAttendance, hf, hd]
    · rw [profilesMeetings, hf, hs]
