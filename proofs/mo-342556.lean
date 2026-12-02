import OMAStatements.S_mo_342556
import Mathlib

open OMA.S_mo_342556 Finset

private def closedTerm (k n m s : ℕ) : ℚ :=
  ((n + (k + s) / 2).choose (n + s) : ℚ) *
    ((m + (k + s - 1) / 2).choose (m + s) : ℚ) *
    ((n + s).factorial : ℚ) * ((m + s).factorial : ℚ) /
    (s.factorial : ℚ)

private lemma closed_eq_sum (k n m : ℕ) :
    closed k n m = (k.factorial : ℚ) * ∑ s ∈ range k, closedTerm k n m s := by
  rfl

private lemma choose_mul_factorial_eq (u x s : ℕ) (hsx : s ≤ x) :
    (u + x).choose (u + s) * (u + s).factorial =
      (u + x).choose u * u.factorial * x.choose s * s.factorial := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Nat.cast_choose ℚ (show u + s ≤ u + x by omega),
    Nat.cast_choose ℚ (show u ≤ u + x by omega),
    Nat.cast_choose ℚ (show s ≤ x by omega),
    show u + x - (u + s) = x - s by omega, show u + x - u = x by omega]
  field_simp <;> ring

private lemma choose_succ_mul_eq (n x s : ℕ) (hsx : s ≤ x) :
    (n + x + 1).choose n * n.factorial * x.choose s * s.factorial * (x + 1) =
      (n + x + 1).choose (n + s + 1) * (n + s + 1).factorial := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Nat.cast_choose ℚ (show n ≤ n + x + 1 by omega),
    Nat.cast_choose ℚ (show s ≤ x by omega),
    Nat.cast_choose ℚ (show n + s + 1 ≤ n + x + 1 by omega),
    show n + x + 1 - n = x + 1 by omega, show n + x + 1 - (n + s + 1) = x - s by omega]
  rw [Nat.factorial_succ x]
  push_cast
  field_simp <;> ring

private lemma choose_pred_mul_eq (n x s : ℕ) (hsx : s ≤ x) :
    (n + x + 1).choose n * n.factorial * x.choose s * s.factorial * (x + 1) =
      (x + 1 - s) * (n + x + 1).choose (n + s) * (n + s).factorial := by
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [Nat.cast_choose ℚ (show n ≤ n + x + 1 by omega),
    Nat.cast_choose ℚ (show s ≤ x by omega),
    Nat.cast_choose ℚ (show n + s ≤ n + x + 1 by omega),
    show n + x + 1 - n = x + 1 by omega, show n + x + 1 - (n + s) = x + 1 - s by omega]
  rw [Nat.factorial_succ x, show x + 1 - s = (x - s) + 1 by omega, Nat.factorial_succ (x - s)]
  push_cast
  field_simp <;> ring

private lemma sum_choose_rat (n x s : ℕ) (hsx : s ≤ x) :
    (n.factorial : ℚ) *
        ∑ u ∈ range (n + 1),
          ((u + x).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ) =
      ((n + x + 1).choose n : ℚ) * (n.factorial : ℚ) * (x.choose s : ℚ) * (s.factorial : ℚ) := by
  have hterm : ∀ u : ℕ,
      ((u + x).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ) =
        ((u + x).choose x : ℚ) * (x.choose s : ℚ) * (s.factorial : ℚ) := by
    intro u
    have hnat := choose_mul_factorial_eq u x s hsx
    have hq : ((u + x).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) =
        ((u + x).choose u : ℚ) * (u.factorial : ℚ) * (x.choose s : ℚ) * (s.factorial : ℚ) := by
      exact_mod_cast hnat
    have hu : (u.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    rw [hq, Nat.choose_symm_add]
    field_simp [hu]
  simp_rw [hterm, ← Finset.sum_mul]
  have hsum : ∑ u ∈ range (n + 1), ((u + x).choose x : ℚ) = ((n + x + 1).choose n : ℚ) := by
    have hnat : ∑ u ∈ range (n + 1), (u + x).choose x = (n + x + 1).choose n := by
      rw [Nat.sum_range_add_choose]
      exact Nat.choose_symm_of_eq_add (by omega)
    exact_mod_cast hnat
  rw [hsum]
  ring

private lemma t1_identity (k n m s : ℕ) (hk : 0 < k) (hsk : s < k) :
    (((k + s) / 2 + 1 : ℕ) : ℚ) *
        ((n.factorial : ℚ) * ∑ u ∈ range (n + 1), closedTerm k u (m + 1) s / (u.factorial : ℚ)) =
      ((s + 1 : ℕ) : ℚ) * closedTerm (k + 1) n m (s + 1) := by
  set a := (k + s) / 2
  set b := (k + s - 1) / 2
  have hsa : s ≤ a := by omega
  have ha1 : (k + 1 + (s + 1)) / 2 = a + 1 := by omega
  have hb1 : (k + 1 + (s + 1) - 1) / 2 = b + 1 := by omega
  have hpull :
      ∑ u ∈ range (n + 1), closedTerm k u (m + 1) s / (u.factorial : ℚ) =
        (∑ u ∈ range (n + 1),
          ((u + a).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
          (((m + 1 + b).choose (m + 1 + s) : ℚ) * ((m + 1 + s).factorial : ℚ) / (s.factorial : ℚ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp only [closedTerm]
    ring
  rw [hpull]
  have hsum := sum_choose_rat n a s hsa
  have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have h1 : (((n + a + 1).choose n : ℚ) * (n.factorial : ℚ) * (a.choose s : ℚ) * (s.factorial : ℚ)) *
      ((a + 1 : ℕ) : ℚ) =
      ((n + a + 1).choose (n + s + 1) : ℚ) * ((n + s + 1).factorial : ℚ) := by
    exact_mod_cast choose_succ_mul_eq n a s hsa
  simp only [closedTerm, ha1, hb1, Nat.factorial_succ]
  calc
    ((a + 1 : ℕ) : ℚ) *
        ((n.factorial : ℚ) *
          ((∑ u ∈ range (n + 1),
              ((u + a).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
            (((m + 1 + b).choose (m + 1 + s) : ℚ) * ((m + 1 + s).factorial : ℚ) / (s.factorial : ℚ))))
      = ((a + 1 : ℕ) : ℚ) *
          (((n.factorial : ℚ) *
              ∑ u ∈ range (n + 1),
                ((u + a).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
            (((m + 1 + b).choose (m + 1 + s) : ℚ) * ((m + 1 + s).factorial : ℚ) / (s.factorial : ℚ))) := by
          ring
    _ = (((n + a + 1).choose n : ℚ) * (n.factorial : ℚ) * (a.choose s : ℚ) * (s.factorial : ℚ) *
          ((a + 1 : ℕ) : ℚ)) *
          (((m + 1 + b).choose (m + 1 + s) : ℚ) * ((m + 1 + s).factorial : ℚ) / (s.factorial : ℚ)) := by
          rw [hsum]
          ring
    _ = ((n + a + 1).choose (n + s + 1) : ℚ) * ((n + s + 1).factorial : ℚ) *
          (((m + 1 + b).choose (m + 1 + s) : ℚ) * ((m + 1 + s).factorial : ℚ) / (s.factorial : ℚ)) := by
          rw [h1]
    _ = ((s + 1 : ℕ) : ℚ) *
          (((n + (a + 1)).choose (n + (s + 1)) : ℚ) *
            ((m + (b + 1)).choose (m + (s + 1)) : ℚ) *
            ((n + (s + 1)).factorial : ℚ) * ((m + (s + 1)).factorial : ℚ) /
            (((s + 1) * s.factorial : ℕ) : ℚ)) := by
          rw [show n + (a + 1) = n + a + 1 by omega,
              show n + (s + 1) = n + s + 1 by omega,
              show m + (b + 1) = m + 1 + b by omega,
              show m + (s + 1) = m + 1 + s by omega]
          push_cast
          field_simp [hs0]

private lemma t2_identity (k n m s : ℕ) (hk : 0 < k) (hsk : s < k) :
    (((k + s - 1) / 2 + 1 : ℕ) : ℚ) *
        ((n.factorial : ℚ) * ∑ u ∈ range (n + 1), closedTerm k m u s / (u.factorial : ℚ)) =
      (((k + s - 1) / 2 + 1 - s : ℕ) : ℚ) * closedTerm (k + 1) n m s := by
  set a := (k + s) / 2
  set b := (k + s - 1) / 2
  have hsb : s ≤ b := by omega
  have ha1 : (k + 1 + s) / 2 = b + 1 := by omega
  have hb1 : (k + 1 + s - 1) / 2 = a := by omega
  have hpull :
      ∑ u ∈ range (n + 1), closedTerm k m u s / (u.factorial : ℚ) =
        (∑ u ∈ range (n + 1),
          ((u + b).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
          (((m + a).choose (m + s) : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro u _
    simp only [closedTerm]
    ring
  rw [hpull]
  have hsum := sum_choose_rat n b s hsb
  have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have h1 : (((n + b + 1).choose n : ℚ) * (n.factorial : ℚ) * (b.choose s : ℚ) * (s.factorial : ℚ)) *
      ((b + 1 : ℕ) : ℚ) =
      ((b + 1 - s : ℕ) : ℚ) * ((n + b + 1).choose (n + s) : ℚ) * ((n + s).factorial : ℚ) := by
    exact_mod_cast choose_pred_mul_eq n b s hsb
  simp only [closedTerm, ha1, hb1]
  calc
    ((b + 1 : ℕ) : ℚ) *
        ((n.factorial : ℚ) *
          ((∑ u ∈ range (n + 1),
              ((u + b).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
            (((m + a).choose (m + s) : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ))))
      = ((b + 1 : ℕ) : ℚ) *
          (((n.factorial : ℚ) *
              ∑ u ∈ range (n + 1),
                ((u + b).choose (u + s) : ℚ) * ((u + s).factorial : ℚ) / (u.factorial : ℚ)) *
            (((m + a).choose (m + s) : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ))) := by
          ring
    _ = (((n + b + 1).choose n : ℚ) * (n.factorial : ℚ) * (b.choose s : ℚ) * (s.factorial : ℚ) *
          ((b + 1 : ℕ) : ℚ)) *
          (((m + a).choose (m + s) : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ)) := by
          rw [hsum]
          ring
    _ = ((b + 1 - s : ℕ) : ℚ) * ((n + b + 1).choose (n + s) : ℚ) * ((n + s).factorial : ℚ) *
          (((m + a).choose (m + s) : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ)) := by
          rw [h1]
    _ = ((b + 1 - s : ℕ) : ℚ) *
          (((n + (b + 1)).choose (n + s) : ℚ) * ((m + a).choose (m + s) : ℚ) *
            ((n + s).factorial : ℚ) * ((m + s).factorial : ℚ) / (s.factorial : ℚ)) := by
          rw [show n + (b + 1) = n + b + 1 by omega]
          ring

private lemma p_one (n m : ℕ) : p 1 n m = closed 1 n m := by
  simp only [p, Nat.cast_one, one_mul, closed, Nat.factorial_one, range_one,
    sum_singleton, add_zero, Nat.factorial_zero, div_one]
  have hsum :
      ∑ s ∈ range (n + 1), ((if m + 1 = 0 then (s.factorial : ℚ) else 0) +
        (if s = 0 then (m.factorial : ℚ) else 0)) / (s.factorial : ℚ) = (m.factorial : ℚ) := by
    rw [Finset.sum_range_succ']
    have hrest : ∑ x ∈ range n, ((if m + 1 = 0 then ((x + 1).factorial : ℚ) else 0) +
        (if x + 1 = 0 then (m.factorial : ℚ) else 0)) / ((x + 1).factorial : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro x _
      simp
    rw [hrest, zero_add]
    simp
  rw [hsum]
  norm_num

private lemma p_succ_eq_closed (k : ℕ) (hk : 0 < k)
    (ih : ∀ n m : ℕ, p k n m = closed k n m) (n m : ℕ) :
    p (k + 1) n m = closed (k + 1) n m := by
  have hstep :
      p (k + 1) n m =
        (k + 1 : ℚ) * (k.factorial : ℚ) *
          ((n.factorial : ℚ) *
            ∑ u ∈ range (n + 1),
              ((∑ s ∈ range k, closedTerm k u (m + 1) s) +
                (∑ s ∈ range k, closedTerm k m u s)) / (u.factorial : ℚ)) := by
    rw [p]
    have hinner :
        ∑ u ∈ range (n + 1), (p k u (m + 1) + p k m u) / (u.factorial : ℚ) =
          (k.factorial : ℚ) *
            ∑ u ∈ range (n + 1),
              ((∑ s ∈ range k, closedTerm k u (m + 1) s) +
                (∑ s ∈ range k, closedTerm k m u s)) / (u.factorial : ℚ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      rw [ih u (m + 1), ih m u, closed_eq_sum, closed_eq_sum]
      ring
    rw [hinner]
    ring
  rw [hstep, closed_eq_sum, show ((k + 1).factorial : ℚ) = (k + 1 : ℚ) * (k.factorial : ℚ) by
    rw [Nat.factorial_succ]; push_cast; ring]
  congr 1
  set t1 : ℕ → ℚ := fun s =>
    (n.factorial : ℚ) * ∑ u ∈ range (n + 1), closedTerm k u (m + 1) s / (u.factorial : ℚ)
  set t2 : ℕ → ℚ := fun s =>
    (n.factorial : ℚ) * ∑ u ∈ range (n + 1), closedTerm k m u s / (u.factorial : ℚ)
  have hswap :
      (n.factorial : ℚ) *
          ∑ u ∈ range (n + 1),
            ((∑ s ∈ range k, closedTerm k u (m + 1) s) +
              (∑ s ∈ range k, closedTerm k m u s)) / (u.factorial : ℚ) =
        (∑ s ∈ range k, t1 s) + (∑ s ∈ range k, t2 s) := by
    have h1 :
        ∑ u ∈ range (n + 1),
          ((∑ s ∈ range k, closedTerm k u (m + 1) s) +
            (∑ s ∈ range k, closedTerm k m u s)) / (u.factorial : ℚ) =
          (∑ u ∈ range (n + 1), ∑ s ∈ range k, closedTerm k u (m + 1) s / (u.factorial : ℚ)) +
            (∑ u ∈ range (n + 1), ∑ s ∈ range k, closedTerm k m u s / (u.factorial : ℚ)) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro u _
      rw [add_div, Finset.sum_div, Finset.sum_div]
    have h2 : ∀ (g : ℕ → ℕ → ℚ),
        (n.factorial : ℚ) * ∑ u ∈ range (n + 1), ∑ s ∈ range k, g u s =
          ∑ s ∈ range k, (n.factorial : ℚ) * ∑ u ∈ range (n + 1), g u s := by
      intro g
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [h1, mul_add, h2, h2]
  rw [hswap]
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Finset.sum_range_succ t1 k', Finset.sum_range_succ' t2 k']
  rw [Finset.sum_range_succ (closedTerm (k' + 1 + 1) n m) (k' + 1),
    Finset.sum_range_succ' (closedTerm (k' + 1 + 1) n m) k']
  have hzero : t2 0 = closedTerm (k' + 1 + 1) n m 0 := by
    have ht2 := t2_identity (k' + 1) n m 0 hk hk
    have hpos : (((k' + 1 + 0 - 1) / 2 + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hsub : (k' + 1 + 0 - 1) / 2 + 1 - 0 = (k' + 1 + 0 - 1) / 2 + 1 := by omega
    rw [hsub] at ht2
    exact mul_left_cancel₀ hpos ht2
  have htop : t1 k' = closedTerm (k' + 1 + 1) n m (k' + 1) := by
    have ht1 := t1_identity (k' + 1) n m k' hk (Nat.lt_succ_self k')
    have heq : (k' + 1 + k') / 2 + 1 = k' + 1 := by omega
    rw [heq] at ht1
    have hpos : ((k' + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    exact mul_left_cancel₀ hpos ht1
  have hmid :
      ∑ s ∈ range k', (t1 s + t2 (s + 1)) =
        ∑ s ∈ range k', closedTerm (k' + 1 + 1) n m (s + 1) := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [Finset.mem_range] at hs
    have ht1 := t1_identity (k' + 1) n m s hk (by omega)
    have ht2 := t2_identity (k' + 1) n m (s + 1) hk (by omega)
    set d := (k' + 1 + (s + 1) - 1) / 2 + 1
    have ha : (k' + 1 + s) / 2 + 1 = d := by omega
    have hsd : s + 1 ≤ d := by omega
    have hsub : ((d - (s + 1) : ℕ) : ℚ) = (d : ℚ) - ((s + 1 : ℕ) : ℚ) := by
      rw [Nat.cast_sub hsd]
    have hd0 : (d : ℚ) ≠ 0 := by positivity
    rw [ha] at ht1
    change (d : ℚ) * t1 s = ((s + 1 : ℕ) : ℚ) * closedTerm (k' + 1 + 1) n m (s + 1) at ht1
    change (d : ℚ) * t2 (s + 1) = ((d - (s + 1) : ℕ) : ℚ) * closedTerm (k' + 1 + 1) n m (s + 1) at ht2
    apply mul_left_cancel₀ hd0
    calc
      (d : ℚ) * (t1 s + t2 (s + 1))
        = (d : ℚ) * t1 s + (d : ℚ) * t2 (s + 1) := by ring
      _ = ((s + 1 : ℕ) : ℚ) * closedTerm (k' + 1 + 1) n m (s + 1) +
            ((d - (s + 1) : ℕ) : ℚ) * closedTerm (k' + 1 + 1) n m (s + 1) := by
            rw [ht1, ht2]
      _ = (d : ℚ) * closedTerm (k' + 1 + 1) n m (s + 1) := by
            rw [hsub]
            ring
  calc
    (∑ x ∈ range k', t1 x) + t1 k' + ((∑ x ∈ range k', t2 (x + 1)) + t2 0)
      = t2 0 + (∑ x ∈ range k', (t1 x + t2 (x + 1))) + t1 k' := by
          rw [Finset.sum_add_distrib]
          ring
    _ = closedTerm (k' + 1 + 1) n m 0 +
          (∑ x ∈ range k', closedTerm (k' + 1 + 1) n m (x + 1)) +
          closedTerm (k' + 1 + 1) n m (k' + 1) := by
          rw [hzero, hmid, htop]
    _ = (∑ x ∈ range k', closedTerm (k' + 1 + 1) n m (x + 1)) +
          closedTerm (k' + 1 + 1) n m 0 +
          closedTerm (k' + 1 + 1) n m (k' + 1) := by
          ring

theorem OMA.solution : type_of% @OMA.S_mo_342556.main := by
  intro k n m hk
  induction k generalizing n m with
  | zero => exact (Nat.not_lt_zero 0 hk).elim
  | succ k ih =>
    cases k with
    | zero => exact p_one n m
    | succ k' => exact p_succ_eq_closed (k' + 1) (Nat.succ_pos k') (fun a b => ih a b (Nat.succ_pos k')) n m
