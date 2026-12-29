import SixLast
/-! A weaker alternative to requiring no new two-height gaps.
The two allowed faces in A can be spent at a frontier where the entire
remaining demand is in sight. They cannot be spent again farther out. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d p t u : ℕ}

def LastCritical (d p t : ℕ) :=
  critical d p t ∧ ∀ u > t, critical d p u → (trips 3 d u).card ≠ (trips 3 d t).card

theorem final_critical (a : critical d p t) :
    ∃ u ≥ t, (trips 3 d u).card = (trips 3 d t).card ∧ LastCritical d p u := by
  classical
  let free := fun v => 12*(d+p)+36 - (activations 3 (d+p) v).card
  let P := fun n => ∃ u ≥ t, (trips 3 d u).card = (trips 3 d t).card ∧ critical d p u ∧ free u = n
  have ex : ∃ n, P n := ⟨_,t,le_rfl,rfl,a,rfl⟩
  obtain ⟨u,l,c,r,e⟩ := Nat.find_spec ex
  refine ⟨u,l,c,r,?_⟩
  intro v b w f
  have small := Nat.find_min' ex (show P (free v) from ⟨v,by omega,f.trans c,w,rfl⟩)
  have x := card_le_card (activations_mono 3 (d+p) (show u ≤ v-1 by omega))
  have y := w.2
  have z := band_limit (d+p) v
  unfold newOwner at y
  unfold free at small e
  omega

theorem first_two_fixed (l : t ≤ u) (c : (trips 3 d u).card = (trips 3 d t).card) :
    credits d u = credits d t := by
  have x := split_supply 3 d t
  have y := split_supply 3 d u
  have a := split_supply 2 d t
  have b := split_supply 2 d u
  have v := split_supply 1 (d+2) t
  have w := split_supply 1 (d+2) u
  have i := card_le_card (trips_mono 1 (d+2) l)
  have j := card_le_card (trips_mono 2 d l)
  rw [show d+2+1=d+3 by rfl] at v w
  unfold credits
  omega

theorem same_final
    (f : ∀ u, Gap d p u → Frontier d p u)
    (m : ∀ {u}, critical d p u → Aligned d p u) :
    LastCritical d p t ↔ exceptional d p t := by
  constructor
  · rintro ⟨g,a⟩
    obtain ⟨u,l,x,_,_,c⟩ := m g
    rcases l.eq_or_lt with e|v
    · exact e.symm ▸ x
    · exact (a u v ((critical_last f).mp x).1 c).elim
  intro y
  obtain ⟨z,b⟩ := (critical_last f).mp y
  exact ⟨z,fun u l e c => b u l e (first_two_fixed l.le c)⟩

theorem decisiveA (t : ℕ) : LastCritical 4 0 t ↔ t = 5340 :=
  (same_final (fun u g => (span5x0 u).2.2 ((span5x0 u).2.1.mp g)) alignedA).trans (lastA t)

theorem decisiveB (t : ℕ) : LastCritical 6 1 t ↔
    t = 46110 ∨ t = 46590 ∨ t = 51809 ∨ t = 56760 ∨ t = 59970 :=
  (same_final (fun u g => (span7x1 u).2.2 ((span7x1 u).2.1.mp g)) alignedB).trans (lastB t)

def Payment (p d t : ℕ) := OK 3 d p t ∨ (p = 0 ∧ Frontier d p t ∧
  (p+1) * (activations 3 (d+p) t).card ≤ (trips 3 d t).card + 2)

theorem earlier_payment (l : t ≤ u) (c : (trips 3 d u).card = (trips 3 d t).card)
    (h : Payment p d u) : Payment p d t := by
  have b := Nat.mul_le_mul_left (p+1) (card_le_card (activations_mono 3 (d+p) l))
  rcases h with x|⟨x,y,z⟩
  · left
    unfold OK PaidBand at *
    rw [← c]
    exact b.trans x
  · right
    refine ⟨x,(frontier _ _ _).mpr (fun i a => (frontier _ _ _).mp y i (a.trans l)),?_⟩
    rw [← c]
    exact b.trans z

theorem still_front (f : Frontier d p t) (a : ¬ newOwner d p (t+1)) :
    Frontier d p (t+1) := by
  have b : (activations 3 (d+p) (t+1)).card ≤ (activations 3 (d+p) t).card :=
    le_of_not_gt a
  have e := Finset.eq_of_subset_of_card_le (activations_mono 3 (d+p) (Nat.le_succ t)) b
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro z m
  obtain ⟨g,l,r⟩ := in_band.mp m
  have j : z ∈ activations 3 (d+p) (t+1) := in_band.mpr ⟨g,by omega,by omega⟩
  rw [← e] at j
  exact notMem_empty z ((card_eq_zero.mp f) ▸
    (show z ∈ activations 1 (d+p+2) t from in_band.mpr ⟨(in_band.mp j).1,l,r⟩))

theorem still_paying (f : Payment p d t) (a : ¬ newOwner d p (t+1)) :
    Payment p d (t+1) := by
  have b : (activations 3 (d+p) (t+1)).card ≤ (activations 3 (d+p) t).card :=
    le_of_not_gt a
  have c := Nat.mul_le_mul_left (p+1) b
  have m := card_le_card (trips_mono 3 d (Nat.le_succ t))
  rcases f with x|⟨x,y,z⟩
  · left
    exact c.trans (x.trans m)
  exact Or.inr ⟨x,still_front y a,c.trans (z.trans (Nat.add_le_add_right m _))⟩

theorem gap_rise (m : ¬ Gap d p t) (g : Gap d p (t+1)) : newOwner d p (t+1) := by
  have b := enters m g
  unfold newOwner
  simp only [Nat.add_sub_cancel]
  by_contra! a
  have e := Finset.eq_of_subset_of_card_le (activations_mono 3 (d+p) (Nat.le_succ t)) a
  apply b.not_ge
  apply card_le_card
  intro z v
  obtain ⟨h,l,r⟩ := in_band.mp v
  have j : z ∈ activations 3 (d+p) (t+1) := in_band.mpr ⟨h,l,by omega⟩
  rw [← e] at j
  exact in_band.mpr ⟨(in_band.mp j).1,l,r⟩

def RescueTest (p : ℕ) :=
  ∀ d ≥ 12, ∀ t > 2561920, LastCritical d p t →
    (trips 3 d t).card < Limit p (p+1) d → Payment p d t

theorem propagate (a : 12 ≤ d) (v : ∀ t ≤ 2561920, ¬ Gap d p t)
    (h : RescueTest p) (g : Gap d p t) : Payment p d t := by
  induction t with
  | zero => exact (v 0 (by decide) g).elim
  | succ t ih =>
    by_cases b : newOwner d p (t+1)
    · obtain ⟨u,l,c,r⟩ := final_critical (show critical d p (t+1) from ⟨g,b⟩)
      apply earlier_payment l c
      by_cases x : (trips 3 d u).card < Limit p (p+1) d
      · exact h d a u (lt_of_not_ge fun y => v u y r.1.1) r x
      exact Or.inl (forever le_rfl (le_of_not_gt x))
    · exact still_paying (ih (Classical.byContradiction fun m => b (gap_rise m g))) b

theorem paymentA (h : Payment 0 d t) (b : Allow 2 (d+3) t) : Allow 2 d t := by
  have s := split_supply 3 d t
  have a := split_faces 3 d t
  unfold Allow at *
  rcases h with x|⟨_,f,y⟩
  · unfold OK PaidBand at x
    simp only [Nat.add_zero] at x
    omega
  · rw [(total_demand f).2] at y
    simp only [Nat.add_zero] at y
    omega

theorem finishA (t : ℕ) (h : ∀ d, Gap d 0 t → Payment 0 d t) (d : ℕ) : Allow 2 d t := by
  let top := ∑ z ∈ leaders 0 t, shell z
  suffices ∀ n d, top ≤ d+n → Allow 2 d t from this top d (by omega)
  intro n
  induction n with
  | zero =>
    intro d b
    have e : leaders d t = ∅ := by
      refine eq_empty_of_forall_notMem fun z m => ?_
      obtain ⟨v,g⟩ := (lead_cut _).mp m
      have : shell z ≤ top := single_le_sum (f:=shell) (fun _ _ => Nat.zero_le _) v
      omega
    simp [Allow,e]
  | succ n ih =>
    intro d b
    by_cases g : Gap d 0 t
    · exact paymentA (h d g) (ih (d+3) (by omega))
    obtain ⟨w,l,_,c⟩ := easy_fit g (fun _ => 0)
    have y := ih (d+w) (by omega)
    have s := split_supply w d t
    have a := split_faces w d t
    unfold PaidBand at c
    simp only [Nat.add_zero] at c
    unfold Allow at *
    omega

theorem finishB (t : ℕ) (h : ∀ d ≥ 7, Gap d 1 t → Payment 1 d t) (d : ℕ) : Enough d t := by
  have a (i : ℕ) : Fits 1 2 i t (fun _ => 0) := by
    by_cases m : i < 7
    · exact ⟨3,by decide,le_rfl,sevenB m t⟩
    by_cases g : Gap i 1 t
    · rcases h i (by omega) g with c|⟨e,_⟩
      · exact ⟨3,by decide,le_rfl,c⟩
      · omega
    exact easy_fit g (fun _ => 0)
  exact telescope_fits (reserve:=fun _ => 0) (by simp) a d

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
