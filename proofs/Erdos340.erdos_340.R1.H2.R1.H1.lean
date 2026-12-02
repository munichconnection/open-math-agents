import OMAReductions.R_Erdos340_erdos_340_R1_H2_R1
import Mathlib.Data.Finset.Powerset

/-! Oriented certificates for the missing integers in the Mian–Chowla sequence.
The induction on the greedy algorithm follows the invariant from the project's
accepted proof of the cubic bound by @NoahPuckett-IO (PR 380), and records the witnesses at the stage
at which each integer was first skipped. -/

namespace Erdos340Certificates
open Finset

private lemma greedy_rejection (x : ℕ) (hx : 1 ≤ x) (notmem : x ∉ Set.range greedySidon) :
    ∃ c ∈ Set.range greedySidon, ∃ a ∈ Set.range greedySidon, ∃ b ∈ Set.range greedySidon,
      1 ≤ c ∧ c<a ∧ a≤b ∧ b<x ∧ x+c=a+b := by
  let A (k : ℕ) := (greedySidon.aux k).1.1
  let g := greedySidon
  have inv (k : ℕ) : g k ∈ A k ∧ (∀ a ∈ A k, 1 ≤ a ∧ a ≤ g k) ∧
      (A k : Set ℕ) ⊆ Set.range g ∧ k+1 ≤ g k ∧
      (∀ y : ℕ, 1 ≤ y → y < g k → y ∉ A k →
        ∃ c ∈ A k, ∃ a ∈ A k, ∃ b ∈ A k, c<a ∧ a≤b ∧ b<y ∧ y+c=a+b) := by
    induction k with
    | zero =>
      simp [A,g,greedySidon,greedySidon.aux]
      exact ⟨⟨0,rfl⟩,fun _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨hm,bound,sub,growth,reject⟩ := ih
      have ne : (A k).Nonempty := ⟨g k,hm⟩
      have max : (A k).max' ne = g k := le_antisymm (max'_le _ _ _ fun a ha => (bound a ha).2) (le_max' _ _ hm)
      have next : A (k+1)=A k ∪ {g (k+1)} := rfl
      let s := greedySidon.go (A k) (greedySidon.aux k).1.2 (g k+1)
      have gs : g (k+1)=s.val := by
        change (greedySidon.go _ _ (if h : (A k).Nonempty then (A k).max' h + 1 else g k)).1 = _
        rw [dif_pos ne,max]
      have go := s.property
      rw [←gs] at go
      have incl {d : ℕ} (h : d ∈ A k) : d ∈ A (k+1) := by rw [next]; exact mem_union_left _ h
      refine ⟨by rw [next]; simp,?_,?_,by omega,?_⟩
      · intro a ha
        rw [next,mem_union,mem_singleton] at ha
        rcases ha with ha|rfl
        · have := bound a ha; omega
        · omega
      · intro a ha
        change a ∈ A (k+1) at ha
        rw [next,mem_union,mem_singleton] at ha
        exact ha.elim (fun h => sub h) (fun h => ⟨k+1,h.symm⟩)
      · intro y hy low miss
        have miss0 : y ∉ A k := fun h => miss (incl h)
        rcases lt_or_ge y (g k) with earlier|later
        · obtain ⟨c,hc,a,ha,b,hb,order⟩ := reject y hy earlier miss0
          exact ⟨c,incl hc,a,incl ha,b,incl hb,order⟩
        · have later' : g k+1 ≤ y := lt_of_le_of_ne later (fun h => miss0 (h ▸ hm))
          have invalid : ¬ IsSidon ((A k : Set ℕ) ∪ {y}) := by
            intro ok
            simp only [gs,s,greedySidon.go,dif_pos ne] at low
            exact Nat.find_min _ low ⟨later',miss0,by simpa using ok⟩
          rw [Set.IsSidon.insert (greedySidon.aux k).1.2] at invalid
          push Not at invalid
          obtain ⟨_,c,hc,a,ha,h⟩ := invalid
          have cl := bound c hc
          have al := bound a ha
          obtain ⟨b,hb,eq⟩ := h (by omega)
          have bl := bound b hb
          rcases le_total a b with hab|hba
          · exact ⟨c,incl hc,a,incl ha,b,incl hb,by omega,hab,by omega,eq⟩
          · exact ⟨c,incl hc,b,incl hb,a,incl ha,by omega,hba,by omega,by omega⟩
  obtain ⟨_,bound,sub,large,reject⟩ := inv x
  obtain ⟨c,hc,a,ha,b,hb,ord⟩ := reject x hx (by omega) (fun h => notmem (sub h))
  exact ⟨c,sub hc,a,sub ha,b,sub hb,(bound c hc).1,ord⟩

private def smallest (S : Finset ℕ) : ℕ := if h : S.Nonempty then S.min' h else 0
private lemma smallest_cons (c : ℕ) (S : Finset ℕ) (h : ∀ a ∈ S, c ≤ a) : smallest (insert c S)=c := by
  have ne : (insert c S).Nonempty := ⟨c,mem_insert_self ..⟩
  rw [smallest,dif_pos ne]
  exact le_antisymm (min'_le _ _ (mem_insert_self ..))
    (le_min' _ _ _ (fun a ha => (mem_insert.mp ha).elim (fun e => e.ge) (h a)))

/-- Every skipped integer has an earlier ordered certificate, encoded either by
a two-element set (its larger element is repeated) or by a three-element set. -/
theorem prefix_bound (N : ℕ) :
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    N ≤ m + m.choose 2 + m.choose 3 := by
  classical
  let T := Set.range greedySidon ∩ Set.Icc 1 N
  let A := (Set.finite_Icc 1 N |>.subset (show T ⊆ Set.Icc 1 N from Set.inter_subset_right)).toFinset
  have mem (x : ℕ) : x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N := by simp [A,T]
  let pair (s : Finset ℕ) := 2*(∑ i ∈ s,i)-3*smallest s
  let triple (s : Finset ℕ) := (∑ i ∈ s,i)-2*smallest s
  have cover : Icc 1 N ⊆ (A ∪ (A.powersetCard 2).image pair) ∪ (A.powersetCard 3).image triple := by
    intro x hx
    obtain ⟨pos,lim⟩ := mem_Icc.mp hx
    by_cases keep : x ∈ Set.range greedySidon
    · exact mem_union_left _ (mem_union_left _ ((mem x).mpr ⟨keep,pos,lim⟩))
    obtain ⟨c,hc,a,ha,b,hb,cp,ca,ab,bx,eq⟩ := greedy_rejection x pos keep
    have hcA := (mem c).mpr ⟨hc,cp,by omega⟩
    have haA := (mem a).mpr ⟨ha,by omega,by omega⟩
    have hbA := (mem b).mpr ⟨hb,by omega,by omega⟩
    have cb : c ≠ b := by omega
    by_cases same : a=b
    · subst b
      apply mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨{c,a},?_,?_⟩))
      · apply mem_powersetCard.mpr
        exact ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hcA,haA],by simp [ca.ne]⟩
      · have mn : smallest {c,a}=c := smallest_cons _ _ (by simpa using ca.le)
        simp only [pair,mn,sum_insert (by simpa using ca.ne : c ∉ ({a} : Finset ℕ)),sum_singleton]
        omega
    · apply mem_union_right _ (mem_image.mpr ⟨{c,a,b},?_,?_⟩)
      · apply mem_powersetCard.mpr
        exact ⟨by simp [Finset.insert_subset_iff,Finset.singleton_subset_iff,hcA,haA,hbA],by simp [ca.ne,cb,same]⟩
      · have mn : smallest {c,a,b}=c := smallest_cons _ _ (by simp [ca.le,show c≤b by omega])
        simp only [triple,mn,sum_insert (by simp [ca.ne,cb] : c ∉ ({a,b} : Finset ℕ)),
          sum_insert (by simpa using same : a ∉ ({b} : Finset ℕ)),sum_singleton]
        omega
  have bound := (card_le_card cover).trans ((card_union_le ..).trans (Nat.add_le_add_right (card_union_le ..) _))
  have p := card_image_le (s:=A.powersetCard 2) (f:=pair)
  have q := card_image_le (s:=A.powersetCard 3) (f:=triple)
  rw [card_powersetCard] at p q
  have card : A.card=T.ncard := (Set.ncard_eq_toFinset_card T ((Set.finite_Icc 1 N).subset Set.inter_subset_right)).symm
  change N ≤ T.ncard + T.ncard.choose 2 + T.ncard.choose 3
  rw [←card]
  simp only [Nat.card_Icc,Nat.add_sub_cancel] at bound
  omega

/-- The oriented certificates give an exact polynomial version of the cubic
bound, with no unspecified constant or asymptotic error. -/
theorem six_prefix_bound (N : ℕ) :
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    6*N ≤ m^3 + 5*m := by
  have polynomial (m : ℕ) : 2*m.choose 2 + m = m^2 ∧
      6*(m+m.choose 2+m.choose 3) = m^3 + 5*m := by
    induction m with
    | zero => decide
    | succ m ih =>
      have two : (m+1).choose 2 = m+m.choose 2 := by rw [Nat.choose_succ_succ']; simp
      have three : (m+1).choose 3 = m.choose 2 + m.choose 3 := Nat.choose_succ_succ' m 2
      rw [two,three]
      constructor <;> nlinarith only [ih.1,ih.2]
  let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
  exact (Nat.mul_le_mul_left 6 (prefix_bound N)).trans_eq (polynomial m).2


end Erdos340Certificates

-- Credit: @Aranduil
theorem OMA.solution : OMA.R_Erdos340_erdos_340_R1_H2_R1.H1 := Erdos340Certificates.six_prefix_bound

namespace Erdos340Multiplicity
open Finset

noncomputable def initialSet (N : ℕ) : Finset ℕ :=
  ((Set.finite_Icc 1 N).subset
    (show Set.range greedySidon ∩ Set.Icc 1 N ⊆ Set.Icc 1 N from Set.inter_subset_right)).toFinset

def oriented (A : Finset ℕ) := (A ×ˢ A ×ˢ A).filter (fun t => t.1<t.2.1 ∧ t.2.1≤t.2.2)
def outval (t : ℕ × ℕ × ℕ) := t.2.1+t.2.2-t.1
def multiplicity (A : Finset ℕ) (x : ℕ) := ((oriented A).filter (fun t => outval t=x)).card

lemma greedy_is_sidon : IsSidon (Set.range greedySidon) := by
  let A (k : ℕ) := (greedySidon.aux k).1.1
  have own (i : ℕ) : greedySidon i ∈ A i := by
    cases i with
    | zero => simp [greedySidon,A,greedySidon.aux]
    | succ i =>
      change greedySidon (i+1) ∈ A i ∪ {greedySidon (i+1)}
      simp
  have inc : Monotone A := monotone_nat_of_le_succ (fun i => (show A i ⊆ A i ∪ {greedySidon (i+1)} from subset_union_left))
  intro a ha b hb c hc d hd eq
  obtain ⟨i,rfl⟩ := ha
  obtain ⟨j,rfl⟩ := hb
  obtain ⟨r,rfl⟩ := hc
  obtain ⟨s,rfl⟩ := hd
  let k := max (max i j) (max r s)
  have incl (n : ℕ) (h : n ≤ k) : greedySidon n ∈ A k := inc h (own n)
  exact (greedySidon.aux k).1.2 _ (incl i (by dsimp [k]; omega)) _ (incl j (by dsimp [k]; omega))
    _ (incl r (by dsimp [k]; omega)) _ (incl s (by dsimp [k]; omega)) eq

/-- At fixed output x, knowing the negative summand c determines the two
positive summands uniquely, by the Sidon property and their ordering. -/
theorem multiplicity_le_card (A : Finset ℕ) (sidon : IsSidon (A : Set ℕ)) (x : ℕ) :
    multiplicity A x ≤ A.card := by
  apply card_le_card_of_injOn (fun t : ℕ × ℕ × ℕ => t.1)
  · intro t h
    exact (mem_product.mp (mem_filter.mp (mem_filter.mp h).1).1).1
  · intro t ht u hu same
    rcases t with ⟨c,a,b⟩
    rcases u with ⟨k,d,e⟩
    change c=k at same
    subst k
    obtain ⟨to1,et⟩ := mem_filter.mp ht
    obtain ⟨uo1,eu⟩ := mem_filter.mp hu
    obtain ⟨tp,tc,tab⟩ := mem_filter.mp to1
    obtain ⟨up,uc,ude⟩ := mem_filter.mp uo1
    obtain ⟨_,hp⟩ := mem_product.mp tp
    obtain ⟨_,hq⟩ := mem_product.mp up
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    obtain ⟨hd,he⟩ := mem_product.mp hq
    change a+b-c=x at et
    change d+e-c=x at eu
    change c<a at tc
    change c<d at uc
    change a≤b at tab
    change d≤e at ude
    have eq : a+b=d+e := by omega
    rcases sidon a ha d hd b hb e he eq with ⟨rfl,rfl⟩|⟨h1,h2⟩
    · rfl
    · have ad : a=d := by omega
      have be : b=e := by omega
      simp [ad,be]

/-- Every triple in the initialSet has output in the doubled interval. -/
theorem total_mass (N : ℕ) :
    ∑ x ∈ Icc 1 (2*N), multiplicity (initialSet N) x = (oriented (initialSet N)).card := by
  symm
  apply Finset.card_eq_sum_card_fiberwise (f:=outval)
  intro t ht
  rcases t with ⟨c,a,b⟩
  obtain ⟨mem,ca,ab⟩ := mem_filter.mp ht
  obtain ⟨_,ha,hb⟩ : c ∈ initialSet N ∧ a ∈ initialSet N ∧ b ∈ initialSet N := by simpa only [mem_product] using mem
  have bound (z : ℕ) (hz : z ∈ initialSet N) : 1 ≤ z ∧ z ≤ N := by
    simpa [initialSet] using (show z ∈ Set.range greedySidon ∩ Set.Icc 1 N from by simpa [initialSet] using hz) |>.2
  obtain ⟨_,al⟩ := bound a ha
  obtain ⟨bp,bl⟩ := bound b hb
  change c<a at ca
  apply mem_Icc.mpr
  change 1 ≤ a+b-c ∧ a+b-c ≤ 2*N
  omega

/-- Choosing one element from each successive third of A gives disjoint
ordered triples, and hence a lower bound for the full multiplicity sum. -/
theorem many_triples (A : Finset ℕ) (big : 12 ≤ A.card) :
    A.card^3 ≤ 64*(oriented A).card := by
  let k := A.card/3
  have size : 3*k ≤ A.card := by dsimp [k]; omega
  let o := A.orderIsoOfFin rfl
  let g (i : Fin A.card) : ℕ := (o i).val
  have mem (i : Fin A.card) : g i ∈ A := (o i).property
  have mono : StrictMono g := fun i j h => o.strictMono h
  let b₀ (i : Fin k) : Fin A.card := ⟨i.val,by have := i.isLt; omega⟩
  let b₁ (i : Fin k) : Fin A.card := ⟨k+i.val,by have := i.isLt; omega⟩
  let b₂ (i : Fin k) : Fin A.card := ⟨2*k+i.val,by have := i.isLt; omega⟩
  let f (z : Fin k × Fin k × Fin k) : oriented A :=
    ⟨(g (b₀ z.1),g (b₁ z.2.1),g (b₂ z.2.2)),mem_filter.mpr
      ⟨mem_product.mpr ⟨mem _,mem_product.mpr ⟨mem _,mem _⟩⟩,
       mono (show b₀ z.1 < b₁ z.2.1 from Fin.mk_lt_mk.mpr (by have := z.1.isLt; omega)),
       (mono (show b₁ z.2.1 < b₂ z.2.2 from Fin.mk_lt_mk.mpr (by have := z.2.1.isLt; omega))).le⟩⟩
  have inj : Function.Injective f := by
    rintro ⟨i,j,r⟩ ⟨i',j',r'⟩ eq
    have hv := congrArg Subtype.val eq
    change (g (b₀ i),g (b₁ j),g (b₂ r))=(g (b₀ i'),g (b₁ j'),g (b₂ r')) at hv
    obtain ⟨hi,hp⟩ := Prod.mk.inj hv
    obtain ⟨hj,hr⟩ := Prod.mk.inj hp
    have hi' := congrArg Fin.val (mono.injective hi)
    have hj' := congrArg Fin.val (mono.injective hj)
    have hr' := congrArg Fin.val (mono.injective hr)
    simp only [b₀,b₁,b₂] at hi' hj' hr'
    have ieq : i=i' := Fin.ext hi'
    have jeq : j=j' := Fin.ext (by omega)
    have req : r=r' := Fin.ext (by omega)
    simp [ieq,jeq,req]
  have count : k^3 ≤ (oriented A).card := by
    simpa [Fintype.card_prod,pow_succ,Nat.mul_assoc] using Fintype.card_le_of_injective f inj
  have upper : A.card ≤ 4*k := by dsimp [k]; omega
  calc A.card^3 ≤ (4*k)^3 := Nat.pow_le_pow_left upper _
       _ = 64*k^3 := by ring
       _ ≤ _ := Nat.mul_le_mul_left _ count

end Erdos340Multiplicity
namespace Erdos340Multiplicity
open Finset

private lemma sparse_mass_impossible {j N m u C : ℕ} (hj : 1 ≤ j)
    (large : 256^(4*j)*C < m) (growth : N^(4*j) ≤ C*m^(8*j+2))
    (low : u^j ≤ m^(j-1)) : ¬ m^3 ≤ 256*N*u := by
  intro small
  have mp : 0 < m := by omega
  have eu : u^(4*j) ≤ m^(4*(j-1)) := calc
    _ = (u^j)^4 := by rw [←pow_mul]; congr 1; omega
    _ ≤ (m^(j-1))^4 := Nat.pow_le_pow_left low _
    _ = _ := by rw [←pow_mul]; congr 1; omega
  have bound : m^(12*j) ≤ (256^(4*j)*C)*m^(12*j-2) := calc
    _ = (m^3)^(4*j) := by rw [←pow_mul]; congr 1; omega
    _ ≤ (256*N*u)^(4*j) := Nat.pow_le_pow_left small _
    _ = 256^(4*j)*N^(4*j)*u^(4*j) := by simp only [mul_pow]
    _ ≤ (256^(4*j)*(C*m^(8*j+2)))*m^(4*(j-1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ growth) eu
    _ = (256^(4*j)*C)*(m^(8*j+2)*m^(4*(j-1))) := by ring
    _ = _ := by rw [←pow_add]; congr 2; omega
  have e : m^(12*j) = m^2*m^(12*j-2) := by rw [←pow_add]; congr 1; omega
  rw [e] at bound
  have cut := Nat.le_of_mul_le_mul_right bound (pow_pos mp _)
  have sq : m ≤ m^2 := by simpa using Nat.pow_le_pow_right mp (by decide : 1≤2)
  omega

private lemma enough_values {j N m w C : ℕ}
    (large : 256^(4*j)*C < m) (growth : N^(4*j) ≤ C*m^(8*j+2))
    (mass : m^2 ≤ 128*w) : N^j ≤ m*w^j := by
  have mp : 0 < m := by omega
  have const : 128^(4*j)*C ≤ m^2 :=
    (Nat.mul_le_mul_right C (Nat.pow_le_pow_left (by decide : 128≤256) _)).trans
      (large.le.trans (by simpa using Nat.pow_le_pow_right mp (by decide : 1≤2)))
  have cmp : 128^(4*j) * N^(4*j) ≤ 128^(4*j) * (m*w^j)^4 := calc
    _ ≤ 128^(4*j)*(C*m^(8*j+2)) := Nat.mul_le_mul_left _ growth
    _ = (128^(4*j)*C)*m^(8*j+2) := by ring
    _ ≤ m^2*m^(8*j+2) := Nat.mul_le_mul_right _ const
    _ = m^4*(m^2)^(4*j) := by rw [←pow_mul,←pow_add,←pow_add]; congr 1; omega
    _ ≤ m^4*(128*w)^(4*j) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left mass _)
    _ = _ := by rw [mul_pow,mul_pow,←pow_mul,show j*4=4*j by omega]; ring
  have c := Nat.le_of_mul_le_mul_left cmp (by positivity)
  have eq : N^(4*j)=(N^j)^4 := by rw [←pow_mul]; congr 1; omega
  rw [eq] at c
  by_contra! bad
  exact (Nat.pow_lt_pow_left bad (by decide : 4≠0)).not_ge c

/-- A distribution with cubic total mass and pointwise bound m must have
many frequently represented values whenever the ambient interval is
short enough compared with the support size m. -/
theorem rich_from_growth {j N m C : ℕ} (hj : 1 ≤ j)
    (large : 256^(4*j)*C < m) (growth : N^(4*j) ≤ C*m^(8*j+2))
    (R : ℕ → ℕ) (pointwise : ∀ x ∈ Icc 1 (2*N), R x ≤ m)
    (mass : m^3 ≤ 64*∑ x ∈ Icc 1 (2*N), R x) :
    ∃ h : ℕ, m^(j-1) ≤ h^j ∧ N^j ≤ m*(((Icc 1 (2*N)).filter (fun x => h ≤ R x)).card)^j := by
  classical
  have mp : 0 < m := by omega
  have ex : ∃ h : ℕ, m^(j-1) ≤ h^j :=
    ⟨m,Nat.pow_le_pow_right mp (Nat.sub_le ..)⟩
  let h := Nat.find ex
  have thresh : m^(j-1) ≤ h^j := Nat.find_spec ex
  have hp : h≠0 := by
    intro hz
    rw [hz,zero_pow (by omega : j≠0)] at thresh
    have := pow_pos mp (j-1)
    omega
  have poor : ¬ m^(j-1) ≤ (h-1)^j := Nat.find_min ex (by omega : h-1<h)
  let W := (Icc 1 (2*N)).filter (fun x => h ≤ R x)
  have tot : (∑ x ∈ Icc 1 (2*N), R x) ≤ 2*N*(h-1)+W.card*m := calc
    _ ≤ ∑ x ∈ Icc 1 (2*N), ((h-1)+(if h ≤ R x then m else 0)) := by
      apply sum_le_sum
      intro x hx
      split_ifs with high
      · have := pointwise x hx; omega
      · omega
    _ = _ := by rw [sum_add_distrib,←sum_filter]; simp [W]
  have alt : m^3 ≤ 256*N*(h-1) ∨ m^3 ≤ 128*(W.card*m) := by
    rw [show 256*N*(h-1)=128*(2*N*(h-1)) by ring]
    by_contra! bad
    omega
  rcases alt with a|b
  · exact (sparse_mass_impossible hj large growth (by omega) a).elim
  · have c : m^2*m ≤ (128*W.card)*m := by simpa only [←pow_succ,Nat.mul_assoc] using b
    exact ⟨h,thresh,enough_values large growth (Nat.le_of_mul_le_mul_right c mp)⟩

end Erdos340Multiplicity
namespace Erdos340Multiplicity
open Finset

/-- The arithmetic growth target also implies the multiplicity hypothesis.
Thus the remaining sieve on triples is equivalent to that growth target. -/
theorem converse (growth : OMA.R_Erdos340_erdos_340_R1.H2) :
    OMA.R_Erdos340_erdos_340_R1_H2_R1.H2 := by
  intro j hj
  obtain ⟨C,N₀,_,g⟩ := growth (4*j)
  let K := 256^(4*j)*C+12
  refine ⟨max N₀ (K^3+5*K+1),?_⟩
  intro N hn
  let A := initialSet N
  let m := A.card
  have card : m = (Set.range greedySidon ∩ Set.Icc 1 N).ncard :=
    (Set.ncard_eq_toFinset_card _ ((Set.finite_Icc 1 N).subset Set.inter_subset_right)).symm
  have poly := Erdos340Certificates.six_prefix_bound N
  change 6*N ≤ (Set.range greedySidon ∩ Set.Icc 1 N).ncard^3+
    5*(Set.range greedySidon ∩ Set.Icc 1 N).ncard at poly
  rw [←card] at poly
  have mk : K < m := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have big : 12 ≤ A.card := by change 12 ≤ m; dsimp [K] at mk; omega
  have large : 256^(4*j)*C < m := by dsimp [K] at mk; omega
  have sidon : IsSidon (A : Set ℕ) := Set.IsSidon.subset greedy_is_sidon (fun x mem => by
    have h : x ∈ Set.range greedySidon ∩ Set.Icc 1 N := by simpa [A,initialSet] using mem
    exact h.1)
  have gr := g N ((le_max_left ..).trans hn)
  rw [←card,show 2*(4*j)+2=8*j+2 by omega] at gr
  have total : m^3 ≤ 64*∑ x ∈ Icc 1 (2*N), multiplicity A x := by
    dsimp only [A]
    rw [total_mass]
    exact many_triples _ big
  exact rich_from_growth (by omega : 1≤j) large gr (multiplicity A)
    (fun x _ => multiplicity_le_card _ sidon x) total

end Erdos340Multiplicity
