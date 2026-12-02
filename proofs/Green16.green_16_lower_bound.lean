import FormalConjectures.GreensOpenProblems.«16»
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset Filter

namespace OMA

lemma parabola_eq : ∀ x y z w : ZMod 5,
    x + 3 * y = 2 * z + 2 * w → x ^ 2 + 3 * y ^ 2 = 2 * z ^ 2 + 2 * w ^ 2 → x = y ∧ y = z ∧ z = w := by
  decide

def M (d : ℕ) : ℕ := 1 + 4 * (5 ^ d - 1)
lemma M_eq (d : ℕ) : M d = 4 * 5 ^ d - 3 := by rw [M, Nat.mul_sub]; have := Nat.one_le_pow d 5 (by decide); omega
lemma pow_le_M (d : ℕ) : 5 ^ d ≤ M d := by rw [M_eq]; have := Nat.one_le_pow d 5 (by decide); omega

def bv {d : ℕ} (f : Fin d → ℕ) : ℕ := ∑ j : Fin d, f j * 5 ^ (j : ℕ)

lemma bv_succ {d : ℕ} (f : Fin (d + 1) → ℕ) : bv f = f 0 + 5 * bv (fun j => f j.succ) := by
  rw [bv, bv, Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.val_zero, Fin.val_succ, pow_zero, mul_one]
  congr 1; exact Finset.sum_congr rfl fun j _ => by rw [pow_succ]; ring

lemma bv_le : ∀ {d : ℕ} {f : Fin d → ℕ}, (∀ j, f j ≤ 4) → bv f ≤ 5 ^ d - 1
  | 0, _, _ => by simp [bv]
  | d + 1, f, hf => by
    rw [bv_succ]
    have := bv_le (d := d) (fun j => hf j.succ)
    have := hf 0; have := Nat.one_le_pow d 5 (by decide); omega

lemma bv_inj : ∀ {d : ℕ} {f g : Fin d → ℕ}, (∀ j, f j < 5) → (∀ j, g j < 5) → bv f = bv g → f = g
  | 0, _, _, _, _, _ => Subsingleton.elim _ _
  | d + 1, f, g, hf, hg, h => by
    rw [bv_succ, bv_succ] at h
    have hm := congrArg (· % 5) h
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0), Nat.mod_eq_of_lt (hg 0)] at hm
    have hs := bv_inj (d := d) (fun j => hf j.succ) (fun j => hg j.succ) (by omega)
    ext j; induction j using Fin.cases with | zero => exact hm | succ k => exact congrFun hs k

def zcode (d : ℕ) (t : Fin d → Fin 5) : ℕ :=
  1 + bv (fun j => (t j).val) + M d * bv (fun j => (t j).val ^ 2 % 5)

lemma zcode_inj (d : ℕ) : Function.Injective (zcode d) := fun t u h => by
  have h1 : bv (fun j => (t j).val) < M d := (bv_le fun j => Nat.le_of_lt_succ (t j).isLt).trans_lt (by rw [M_eq]; have := Nat.one_le_pow d 5 (by decide); omega)
  have h2 : bv (fun j => (u j).val) < M d := (bv_le fun j => Nat.le_of_lt_succ (u j).isLt).trans_lt (by rw [M_eq]; have := Nat.one_le_pow d 5 (by decide); omega)
  have hlin : bv (fun j => (t j).val) + M d * bv (fun j => (t j).val ^ 2 % 5) =
      bv (fun j => (u j).val) + M d * bv (fun j => (u j).val ^ 2 % 5) := by
    simp only [zcode] at h; omega
  have hm := congrArg (· % M d) hlin
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hm
  have := bv_inj (fun j => (t j).isLt) (fun j => (u j).isLt) hm
  ext j; exact congrFun this j

lemma zcode_le_sq (d : ℕ) (t : Fin d → Fin 5) : zcode d t ≤ M d ^ 2 := by
  have h1 := bv_le (d := d) (f := fun j => (t j).val) (fun j => Nat.le_of_lt_succ (t j).isLt)
  have h2 := bv_le (d := d) (f := fun j => (t j).val ^ 2 % 5) (fun j => Nat.le_of_lt_succ (Nat.mod_lt _ (by decide)))
  have hp : 1 ≤ 5 ^ d := Nat.one_le_pow d 5 (by decide)
  have hM := M_eq d; unfold zcode
  have : 1 + bv (fun j => (t j).val) ≤ 5 ^ d := by omega
  have ha : 1 + bv (fun j => (t j).val) + M d * bv (fun j => (t j).val ^ 2 % 5) ≤ 5 ^ d + M d * (5 ^ d - 1) := by
    calc 1 + bv (fun j => (t j).val) + M d * bv (fun j => (t j).val ^ 2 % 5) ≤ 5 ^ d + M d * bv (fun j => (t j).val ^ 2 % 5) := by omega
      _ ≤ 5 ^ d + M d * (5 ^ d - 1) := by gcongr
  zify [hp, (by omega : 3 ≤ 4 * 5 ^ d), hM] at ha ⊢; nlinarith

lemma five_dvd_lin {d : ℕ} (a b c e : Fin d → ℕ) (ℓ : Fin d)
    (h0 : ∀ i : Fin d, (i : ℕ) < ℓ → a i = b i ∧ b i = c i ∧ c i = e i)
    (h : bv a + 3 * bv b = 2 * bv c + 2 * bv e) :
    (5 : ℤ) ∣ (a ℓ : ℤ) + 3 * b ℓ - 2 * c ℓ - 2 * e ℓ := by
  classical
  let δ : Fin d → ℤ := fun i => (a i : ℤ) + 3 * b i - 2 * c i - 2 * e i
  have hsum : ∑ i : Fin d, δ i * (5 : ℤ) ^ (i : ℕ) = 0 := by
    have hI := congrArg (Nat.cast : ℕ → ℤ) h
    simp only [bv, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, Nat.cast_pow, Nat.cast_ofNat, Finset.mul_sum] at hI
    rw [← sub_eq_zero.2 hI, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by dsimp [δ]; ring
  rw [← Finset.add_sum_erase univ (fun i => δ i * (5 : ℤ) ^ (i : ℕ)) (mem_univ ℓ)] at hsum
  have hdvd : (5 : ℤ) ^ ((ℓ : ℕ) + 1) ∣ ∑ i ∈ univ.erase ℓ, δ i * (5 : ℤ) ^ (i : ℕ) :=
    Finset.dvd_sum fun i hi => by
      have hne : (i : ℕ) ≠ ℓ := Fin.val_ne_of_ne (Finset.ne_of_mem_erase hi)
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨h1, h2, h3⟩ := h0 i hlt; simp [δ, h1, h2, h3]; ring_nf; exact dvd_zero _
      · exact dvd_mul_of_dvd_right (pow_dvd_pow (5 : ℤ) (by omega)) _
  have hm : (5 : ℤ) ^ ((ℓ : ℕ) + 1) ∣ δ ℓ * (5 : ℤ) ^ (ℓ : ℕ) := by
    rw [show δ ℓ * (5 : ℤ) ^ (ℓ : ℕ) = -(∑ i ∈ univ.erase ℓ, δ i * (5 : ℤ) ^ (i : ℕ)) by linarith]
    exact hdvd.neg_right
  rw [pow_succ'] at hm
  exact Int.dvd_of_mul_dvd_mul_right (pow_ne_zero (ℓ : ℕ) (by norm_num)) hm

def Aset (d : ℕ) : Finset ℕ := (univ : Finset (Fin d → Fin 5)).image (zcode d)

lemma Aset_free (d : ℕ) : Green16.SolutionFree (Aset d) := fun x hx y hy z hz w hw hnd heq => by
  obtain ⟨tx, -, rfl⟩ := mem_image.1 hx; obtain ⟨ty, -, rfl⟩ := mem_image.1 hy
  obtain ⟨tz, -, rfl⟩ := mem_image.1 hz; obtain ⟨tw, -, rfl⟩ := mem_image.1 hw
  have h1 : bv (fun j => (tx j).val) + 3 * bv (fun j => (ty j).val) =
      2 * bv (fun j => (tz j).val) + 2 * bv (fun j => (tw j).val) ∧
      bv (fun j => (tx j).val ^ 2 % 5) + 3 * bv (fun j => (ty j).val ^ 2 % 5) =
      2 * bv (fun j => (tz j).val ^ 2 % 5) + 2 * bv (fun j => (tw j).val ^ 2 % 5) := by
    have ha := bv_le (d := d) (f := fun j => (tx j).val) (fun j => Nat.le_of_lt_succ (tx j).isLt)
    have hb := bv_le (d := d) (f := fun j => (ty j).val) (fun j => Nat.le_of_lt_succ (ty j).isLt)
    have hc := bv_le (d := d) (f := fun j => (tz j).val) (fun j => Nat.le_of_lt_succ (tz j).isLt)
    have hd := bv_le (d := d) (f := fun j => (tw j).val) (fun j => Nat.le_of_lt_succ (tw j).isLt)
    have hM := M_eq d; have hp := Nat.one_le_pow d 5 (by decide)
    have hl : bv (fun j => (tx j).val) + 3 * bv (fun j => (ty j).val) < M d := by omega
    have hr : 2 * bv (fun j => (tz j).val) + 2 * bv (fun j => (tw j).val) < M d := by omega
    have hlin : bv (fun j => (tx j).val) + 3 * bv (fun j => (ty j).val) + M d * (bv (fun j => (tx j).val ^ 2 % 5) + 3 * bv (fun j => (ty j).val ^ 2 % 5)) =
        2 * bv (fun j => (tz j).val) + 2 * bv (fun j => (tw j).val) + M d * (2 * bv (fun j => (tz j).val ^ 2 % 5) + 2 * bv (fun j => (tw j).val ^ 2 % 5)) := by
      simp only [zcode] at heq; zify at heq ⊢; linear_combination heq
    have hm := congrArg (· % M d) hlin
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hl, Nat.mod_eq_of_lt hr] at hm
    exact ⟨hm, Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel (hm ▸ hlin))⟩
  have hsome : ∃ n, ∃ j : Fin d, (j : ℕ) = n ∧ ¬ (tx j = ty j ∧ ty j = tz j ∧ tz j = tw j) := by
    by_contra h; push Not at h
    have hxy : tx = ty := funext fun j => (h j j rfl).1
    simp only [hxy, List.nodup_cons, List.mem_cons, true_or, not_true_eq_false, false_and] at hnd
  obtain ⟨j0, hj0, hne⟩ := Nat.find_spec hsome
  have hbef : ∀ i : Fin d, (i : ℕ) < (j0 : ℕ) → tx i = ty i ∧ ty i = tz i ∧ tz i = tw i := fun i hi => by
    by_contra hb; exact Nat.find_min hsome (hj0 ▸ hi) ⟨i, rfl, hb⟩
  have hd1 := five_dvd_lin (fun i => (tx i).val) (fun i => (ty i).val) (fun i => (tz i).val) (fun i => (tw i).val) j0
    (fun i hi => by obtain ⟨e1, e2, e3⟩ := hbef i hi; exact ⟨congrArg Fin.val e1, congrArg Fin.val e2, congrArg Fin.val e3⟩) h1.1
  have hd2 := five_dvd_lin (fun i => (tx i).val ^ 2 % 5) (fun i => (ty i).val ^ 2 % 5) (fun i => (tz i).val ^ 2 % 5) (fun i => (tw i).val ^ 2 % 5) j0
    (fun i hi => by obtain ⟨e1, e2, e3⟩ := hbef i hi; exact ⟨by rw [e1], by rw [e2], by rw [e3]⟩) h1.2
  have hZ : ((tx j0).val : ZMod 5) + 3 * (ty j0).val = 2 * (tz j0).val + 2 * (tw j0).val := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 hd1
    push_cast at h0; linear_combination h0
  have hZ2 : ((tx j0).val : ZMod 5) ^ 2 + 3 * ((ty j0).val : ZMod 5) ^ 2 =
      2 * ((tz j0).val : ZMod 5) ^ 2 + 2 * ((tw j0).val : ZMod 5) ^ 2 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).2 hd2
    simp only [Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast,
      ZMod.natCast_mod, Nat.cast_pow] at h0
    linear_combination h0
  obtain ⟨e1, e2, e3⟩ := parabola_eq _ _ _ _ hZ hZ2
  have finE {a b : Fin 5} (h : (a.val : ZMod 5) = b.val) : a = b := by
    rw [ZMod.natCast_eq_natCast_iff] at h; exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt h a.isLt b.isLt)
  exact hne ⟨finE e1, finE e2, finE e3⟩

end OMA

theorem OMA.solution : type_of% @Green16.green_16_lower_bound := by
  refine Asymptotics.IsBigO.of_bound 20 ?_
  filter_upwards [eventually_ge_atTop (OMA.M 1 ^ 2)] with N hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  have hex : ∃ k, N < OMA.M k ^ 2 := ⟨N + 1, by
    have := Nat.lt_pow_self (by decide : 1 < 5) (n := N + 1); have := OMA.pow_le_M (N + 1); nlinarith⟩
  have hk0 : Nat.find hex ≠ 0 := fun hk => by
    have := Nat.find_spec hex
    rw [hk] at this
    simp [show OMA.M 0 = 1 by decide, show OMA.M 1 = 17 by decide] at hN this
    omega
  let d := Nat.find hex - 1
  have hle : OMA.M d ^ 2 ≤ N := not_lt.1 (Nat.find_min hex (by omega))
  have hltN : N < OMA.M (d + 1) ^ 2 := by rw [show d + 1 = Nat.find hex by omega]; exact Nat.find_spec hex
  have hsub : OMA.Aset d ⊆ Icc 1 N := fun n hn => by
    obtain ⟨t, _, rfl⟩ := mem_image.1 hn
    exact mem_Icc.2 ⟨by unfold OMA.zcode; omega, (OMA.zcode_le_sq d t).trans hle⟩
  have hcard : 5 ^ d ≤ Green16.f N := by
    have hbdd : BddAbove {k | ∃ B : Finset ℕ, B ⊆ Icc 1 N ∧ Green16.SolutionFree B ∧ B.card = k} :=
      ⟨N, by rintro k ⟨B, hB, -, rfl⟩; exact (card_le_card hB).trans (by rw [Nat.card_Icc]; omega)⟩
    have hc : (OMA.Aset d).card = 5 ^ d := by
      rw [OMA.Aset, card_image_of_injective _ (OMA.zcode_inj d), card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact hc ▸ le_csSup hbdd ⟨OMA.Aset d, hsub, OMA.Aset_free d, rfl⟩
  have hsqrt : (N : ℝ) ^ ((1 : ℝ) / 2) < OMA.M (d + 1) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ OMA.M (d + 1))]
    exact Real.sqrt_lt_sqrt (by positivity) (by exact_mod_cast hltN)
  have hMle : (OMA.M (d + 1) : ℝ) ≤ 20 * (5 : ℝ) ^ d := by
    have := OMA.M_eq (d + 1); exact_mod_cast (by rw [pow_succ'] at *; omega : OMA.M (d + 1) ≤ 20 * 5 ^ d)
  have hfive : (20 : ℝ) * (5 : ℝ) ^ d ≤ 20 * Green16.f N := by gcongr; exact_mod_cast hcard
  linarith
