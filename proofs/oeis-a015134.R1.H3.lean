import OMAReductions.R_oeis_a015134_R1

-- Credit: @munichconnection
/-! A cycle count for the Fibonacci map over every residue ring. Each reflection fixes
at least n points. Counting invariant functions shows that the square of the Fibonacci
map has at least n cycles. Passing from its square back to the original map uses the
fixed zero pair and yields the extra one in the numerator. -/

namespace A015134Cycles

open Equiv Equiv.Perm
variable {X : Type*} [Fintype X]

abbrev Classes (f : Perm X) := Quotient (SameCycle.setoid f)

noncomputable instance classesFintype (f : Perm X) : Fintype (Classes f) :=
  Fintype.ofFinite _

def cl (f : Perm X) (x : X) : Classes f := Quotient.mk _ x

omit [Fintype X] in
theorem cl_eq {f : Perm X} {x y : X} : cl f x = cl f y ↔ f.SameCycle x y :=
  Quotient.eq

noncomputable def count (f : Perm X) : ℕ := Fintype.card (Classes f)

abbrev Fixed (f : Perm X) := {x : X // f x = x}

theorem split_at_two (f : Perm X) (x y : X) (h : f.SameCycle x y) :
    (f ^ 2).SameCycle x y ∨ (f ^ 2).SameCycle (f x) y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  rcases Nat.even_or_odd k with ⟨t, ht⟩ | ⟨t, ht⟩
  · left
    have e : k = 2 * t := by omega
    rw [e, pow_mul]
    exact (SameCycle.refl _ _).pow_right
  · right
    have e : k = 2 * t + 1 := by omega
    rw [e, pow_succ f (2*t), pow_mul, mul_apply]
    exact (SameCycle.refl _ _).pow_right

/-- Squaring splits a cycle into at most two. Every fixed point saves a slot. -/
theorem square_count (f : Perm X) [DecidableEq X] :
    count (f ^ 2) + Fintype.card (Fixed f) ≤ 2 * count f := by
  classical
  let cover : Classes f × Bool → Classes (f ^ 2) ⊕ Fixed f := fun (c,b) =>
    if b then
      if h : f c.out = c.out then Sum.inr ⟨c.out,h⟩
      else Sum.inl (cl (f ^ 2) (f c.out))
    else Sum.inl (cl (f ^ 2) c.out)
  have hc : Function.Surjective cover := by
    rintro (c | ⟨x,hx⟩)
    · obtain ⟨x, rfl⟩ := Quotient.exists_rep c
      let d := cl f x
      have hd : f.SameCycle d.out x := cl_eq.mp (Quotient.out_eq d)
      rcases split_at_two f d.out x hd with he | ho
      · exact ⟨(d,false), by simpa [cover,cl] using (cl_eq.mpr he)⟩
      · by_cases hf : f d.out = d.out
        · rw [hf] at ho
          exact ⟨(d,false), by simpa [cover,cl] using (cl_eq.mpr ho)⟩
        · exact ⟨(d,true), by simpa [cover,hf,cl] using (cl_eq.mpr ho)⟩
    · let d := cl f x
      have hd : f.SameCycle d.out x := cl_eq.mp (Quotient.out_eq d)
      have e : d.out = x := hd.eq_of_right hx
      exact ⟨(d,true), by simp [cover,e,hx]⟩
  have h := Fintype.card_le_of_surjective cover hc
  simpa [count, Nat.mul_comm] using h

noncomputable def invariant (f : Perm X) : Submodule ℚ (X → ℚ) where
  carrier := {u | ∀ x, u (f x) = u x}
  zero_mem' := by simp
  add_mem' := by intro u v hu hv x; change u (f x) + v (f x) = _; rw [hu x,hv x]; rfl
  smul_mem' := by intro a u hu x; change a * u (f x) = _; rw [hu x]; rfl

theorem value_const {f : Perm X} {u : X → ℚ} (hu : u ∈ invariant f)
    {x y : X} (h : f.SameCycle x y) : u x = u y := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, hu]; exact ih

noncomputable def invEquiv (f : Perm X) : (Classes f → ℚ) ≃ₗ[ℚ] invariant f where
  toFun g := ⟨fun x => g (cl f x), fun x =>
    congrArg g (cl_eq.mpr (SameCycle.refl f x).apply_left)⟩
  invFun u := Quotient.lift (fun x => u.val x) (fun _ _ h => value_const u.property h)
  left_inv _ := funext fun c => Quotient.inductionOn c (fun _ => rfl)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dim_invariant (f : Perm X) : Module.finrank ℚ (invariant f) = count f := by
  rw [← (invEquiv f).finrank_eq]
  simp [count]

/-- The two spaces of invariant functions intersect in functions invariant under the product. -/
theorem product_count (s t : Perm X) :
    count s + count t ≤ Fintype.card X + count (t * s) := by
  have hi : invariant s ⊓ invariant t ≤ invariant (t * s) := by
    intro u hu x
    change u (t (s x)) = u x
    exact (hu.2 (s x)).trans (hu.1 x)
  have h₁ := Submodule.finrank_mono hi
  have h₂ := (invariant s ⊔ invariant t).finrank_le
  have h₃ := Submodule.finrank_sup_add_finrank_inf_eq (invariant s) (invariant t)
  rw [dim_invariant] at h₁
  rw [dim_invariant,dim_invariant] at h₃
  simp at h₂
  omega

theorem count_one : count (1 : Perm X) = Fintype.card X := by
  let e : Classes (1 : Perm X) ≃ X :=
    { toFun := Quotient.lift id (fun _ _ h => sameCycle_one.mp h)
      invFun := cl 1
      left_inv := fun c => Quotient.inductionOn c (fun _ => rfl)
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

end A015134Cycles

namespace A015134Nutt

open Equiv Equiv.Perm A015134Cycles
variable (n : ℕ)

abbrev Plane := ZMod n × ZMod n

def fib : Perm (Plane n) where
  toFun v := (v.2, v.1 + v.2)
  invFun v := (v.2 - v.1, v.1)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def first : Perm (Plane n) where
  toFun v := (v.1 + v.2, -v.2)
  invFun v := (v.1 + v.2, -v.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

def second : Perm (Plane n) where
  toFun v := (v.1, v.1 - v.2)
  invFun v := (v.1, v.1 - v.2)
  left_inv := by rintro ⟨x,y⟩; simp
  right_inv := by rintro ⟨x,y⟩; simp

/-- The square of the Fibonacci map is the product of two reflections. -/
theorem fib_square : fib n ^ 2 = second n * first n := by
  ext v <;> simp [fib,second,first,pow_two,add_left_comm,add_comm]

theorem first_square : first n ^ 2 = 1 := by
  ext v <;> simp [first,pow_two]

theorem second_square : second n ^ 2 = 1 := by
  ext v <;> simp [second,pow_two]

variable [NeZero n]

theorem first_fixed : n ≤ Fintype.card (Fixed (first n)) := by
  let e (x : ZMod n) : Fixed (first n) := ⟨(x,0), by simp [first]⟩
  have he : Function.Injective e := fun _ _ h => congrArg (fun v => v.val.1) h
  simpa using Fintype.card_le_of_injective e he

theorem second_fixed : n ≤ Fintype.card (Fixed (second n)) := by
  let e (y : ZMod n) : Fixed (second n) := ⟨(y+y,y), by simp [second]⟩
  have he : Function.Injective e := fun _ _ h => congrArg (fun v => v.val.2) h
  simpa using Fintype.card_le_of_injective e he

theorem fib_bound : n + 1 ≤ 2 * count (fib n) := by
  have h₁ := square_count (first n)
  have h₂ := square_count (second n)
  rw [first_square,count_one] at h₁
  rw [second_square,count_one] at h₂
  have h₃ := product_count (first n) (second n)
  rw [← fib_square] at h₃
  have h₄ := square_count (fib n)
  have h₅ := first_fixed n
  have h₆ := second_fixed n
  let q : Fixed (fib n) := ⟨(0,0), by simp [fib]⟩
  have h₇ := Fintype.card_pos_iff.mpr (Nonempty.intro q)
  omega

end A015134Nutt

namespace A015134Bound

open Equiv Equiv.Perm A015134Cycles A015134Nutt OMA.S_oeis_a015134

variable (n : ℕ) [NeZero n]

def repr (v : Plane n) : ℕ × ℕ := (v.1.val,v.2.val)

theorem repr_inj : Function.Injective (repr n) := by
  rintro ⟨x,y⟩ ⟨u,v⟩ h
  have hx : x.val = u.val := congrArg Prod.fst h
  have hy : y.val = v.val := congrArg Prod.snd h
  exact Prod.ext (ZMod.val_injective n hx) (ZMod.val_injective n hy)

theorem repr_step (v : Plane n) : repr n (fib n v) = step n (repr n v) := by
  simp [repr,fib,step,ZMod.val_add]

theorem repr_pow (v : Plane n) (k : ℕ) :
    repr n ((fib n ^ k) v) = (step n)^[k] (repr n v) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', mul_apply, repr_step, ih, Function.iterate_succ_apply']

theorem count_le_a : count (fib n) ≤ a n := by
  classical
  let grid := (Finset.range n ×ˢ Finset.range n).image (orbit n)
  let send (c : Classes (fib n)) : grid :=
    ⟨orbit n (repr n c.out), Finset.mem_image.mpr
      ⟨_, Finset.mem_product.mpr ⟨Finset.mem_range.mpr (ZMod.val_lt _),
        Finset.mem_range.mpr (ZMod.val_lt _)⟩,rfl⟩⟩
  have hinj : Function.Injective send := by
    intro c d h
    have e : orbit n (repr n c.out) = orbit n (repr n d.out) := congrArg Subtype.val h
    have hz : 0 < n * n := Nat.mul_pos (Nat.pos_of_ne_zero (NeZero.ne n))
      (Nat.pos_of_ne_zero (NeZero.ne n))
    have hm : repr n d.out ∈ orbit n (repr n d.out) := Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr hz,rfl⟩
    rw [← e] at hm
    obtain ⟨k,_,hk⟩ := Finset.mem_image.mp hm
    have he := repr_inj n ((repr_pow n c.out k).trans hk)
    have hc : (fib n).SameCycle c.out d.out := ⟨(k : ℤ), by simpa using he⟩
    exact (Quotient.out_eq c).symm.trans ((cl_eq.mpr hc).trans (Quotient.out_eq d))
  simpa [grid,a,count] using Fintype.card_le_of_injective send hinj

theorem nutt (m : ℕ) (hm : 1 ≤ m) : ((m : ℚ) + 1) / 2 ≤ a m := by
  let : NeZero m := ⟨by omega⟩
  have h₁ := fib_bound m
  have h₂ := count_le_a m
  have h : m + 1 ≤ 2 * a m := by omega
  have h' : (m : ℚ) + 1 ≤ 2 * (a m : ℚ) := by exact_mod_cast h
  linarith

end A015134Bound

theorem OMA.solution : OMA.R_oeis_a015134_R1.H3 := A015134Bound.nutt
