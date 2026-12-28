import TripFaces
/-! The assigned trip actually leaves and returns, strictly between
the representative's first read and its first switch. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns
open Ant Window Windows Finset Filter Asymptotics
open scoped Classical
variable {d t s i j n : ℕ}

theorem clock_mono (d : ℕ) : Monotone (crossesRing d) := by
  apply monotone_nat_of_le_succ
  intro a;rw [cross_tick];omega

def Mark (d i n : ℕ) := ringAt i = d+1 ∧ switch i ∧ crossesRing d (i+1) = n

theorem mark (lo : crossesRing d s < n) (hi : n ≤ crossesRing d t) :
    ∃ i, s ≤ i ∧ i < t ∧ Mark d i n := by
  have p : ∃ u, n ≤ crossesRing d u := ⟨t,hi⟩
  have b := Nat.find_spec p
  have c := Nat.find_min' p hi
  have a : s < Nat.find p := by
    by_contra! u
    exact not_le_of_gt lo (b.trans (clock_mono d u))
  cases e : Nat.find p with
  | zero => omega
  | succ i =>
    have h : crossesRing d i < n := lt_of_not_ge (Nat.find_min p (show i < Nat.find p by omega))
    rw [e,cross_tick] at b
    split at b
    · next k =>
      refine ⟨i,by omega,by omega,k.1,k.2,?_⟩
      rw [cross_tick,ite_eq_left k];omega
    · omega

theorem complete_trip (lo : entries d s < n) (hi : n < entries d t) :
    ∃ i j, s ≤ i ∧ i < j ∧ j+1 < t ∧
      Mark d i (2*n-1) ∧ Mark d j (2*n) ∧
      row i = d ∧ row (i+1) = d+1 ∧ row j = d+1 ∧ row (j+1) = d := by
  unfold entries at lo hi
  obtain ⟨i,a,_,p⟩ := mark (s:=s) (d:=d) (n:=2*n-1) (t:=t) (by omega) (by omega)
  obtain ⟨j,b,h,q⟩ := mark (s:=i+1) (d:=d) (n:=2*n) (t:=t) (by have := p.2.2;omega) (by omega)
  have u := across p.2.1
  have v := across q.2.1
  have x := parity d (i+1)
  have y := parity d (j+1)
  rw [p.2.2] at x
  rw [q.2.2] at y
  have : j+1 < t := by
    have g := q.2.2
    by_contra! z
    have := clock_mono d z
    omega
  refine ⟨i,j,a,by omega,this,p,q,?_⟩
  have := p.1
  have := q.1
  split_ifs at x y <;> omega

def Returned (d t : ℕ) :=
    ∃ f : ↥(leaders d t) → ℕ, Function.Injective f ∧
      ∀ z, beginTrip d t z < f z ∧ f z < endTrip d t z

theorem physical (h : Returned d t) :
    ∃ f : ↥(leaders d t) → ℕ, Function.Injective f ∧
      ∀ z, ∃ i j, whenRead z.val 1 ≤ i ∧ i < j ∧ j+1 < whenRead z.val 3 ∧
        Mark d i (2*f z-1) ∧ Mark d j (2*f z) ∧
        row i = d ∧ row (i+1) = d+1 ∧ row j = d+1 ∧ row (j+1) = d := by
  obtain ⟨f,l,p⟩ := h
  exact ⟨f,l,fun z => complete_trip (p z).1 (p z).2⟩

theorem different_marks {m : ℕ} (a : Mark d i n) (b : Mark d j m) (p : n ≠ m) : i ≠ j :=
  fun e => p (a.2.2.symm.trans (e ▸ b.2.2 : crossesRing d (i+1) = m))

theorem returned_prefix (h : Returned d t) (l : s ≤ t) : Returned d s := by
  obtain ⟨f,i,p⟩ := h
  let up : ↥(leaders d s) → ↥(leaders d t) := fun z => ⟨z.val,leaders_mono d l z.property⟩
  have j : Function.Injective up :=
    fun _ _ e => Subtype.ext (congrArg (fun v : ↥(leaders d t) => v.val) e)
  exact ⟨f ∘ up,i.comp j,fun z => p (up z)⟩

theorem finished (h : Returned d t) :
    (leaders d t).card ≤ entries d t - 1 := by
  obtain ⟨f,i,p⟩ := h
  have sub : univ.image f ⊆ Ico 1 (entries d t) := by
    intro a k
    obtain ⟨z,_,rfl⟩ := mem_image.mp k
    have := dates z
    have := p z
    exact mem_Ico.mpr ⟨by omega,by omega⟩
  have := card_le_card sub
  simpa [card_image_of_injective _ i,Nat.card_Ico] using this

theorem returned_budget (h : Returned d t) : Budget.Paid 2 0 d t := by
  have a := thirds_upper d t
  have u := two_sites d t
  have w := finished h
  unfold Budget.Paid
  unfold entries at w
  omega

theorem returned_step (h : Returned d t) :
    70 * C (d+1) t ≤ 69 * C d t + 140 := by
  simpa [Budget.scale,Budget.floorCost] using Budget.paid_step (returned_budget h)

theorem to_grouped (h : Returned d t) : Grouped d t := by
  obtain ⟨f,i,p⟩ := h
  exact ⟨fun z => (f z,0),fun _ _ eq => i (congrArg Prod.fst eq),
    fun z => mem_product.mpr ⟨mem_Icc.mpr ⟨(p z).1.le,(p z).2.le⟩,mem_range.mpr (show 0 < 1 by decide)⟩⟩

theorem log_of_returned (p : ∀ t, First t → ∀ d < R t, Returned d t) :
    ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  log_of_grouped fun t ht d hd => to_grouped (p t ht d hd)

end TurmiteLean.Highways.PhaseOne.Returns
