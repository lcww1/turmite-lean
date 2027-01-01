import FirstTwo
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! A reservation is made once per owner, on the first second read
of either port. No information about which port eventually wins. -/
noncomputable def saved (s t : ℕ) : Finset Frame :=
  (((range t).image point).filter (fun z => shell z = s ∧ 2 < pixel t z)).image owner

def Claim (s t : ℕ) :=
  shell (point t) = s ∧ pixel t (point t) = 2 ∧ owner (point t) ∉ saved s t

def Reserve (p c : ℕ) := ∀ d t, Claim (d+p+2) t →
  (saved (d+p+2) t).card + 1 ≤ c * fees d t

variable {p c d t s : ℕ}

theorem saved_step (s t : ℕ) :
    (saved s (t+1)).card = (saved s t).card + if Claim s t then 1 else 0 := by
  have old : saved s t ⊆ saved s (t+1) := by
    apply image_mono
    intro z m
    obtain ⟨r,k,b⟩ := mem_filter.mp m
    exact mem_filter.mpr ⟨image_mono point (range_mono (Nat.le_succ _)) r,
      k,b.trans_le (mono _ (Nat.le_succ _))⟩
  have fresh (u : Frame) (m : u ∈ saved s (t+1)) (a : u ∉ saved s t) :
      u = owner (point t) ∧ Claim s t := by
    obtain ⟨z,e,rfl⟩ := mem_image.mp m
    obtain ⟨_,v,k⟩ := mem_filter.mp e
    have l : pixel t z ≤ 2 := by
      by_contra! g
      obtain ⟨i,h,r,_⟩ := read_site (by decide) g
      have := (read_spec g).1
      exact a (mem_image.mpr ⟨z,mem_filter.mpr ⟨mem_image.mpr
        ⟨i,mem_range.mpr (by omega),r⟩,v,g⟩,rfl⟩)
    rw [tick] at k
    have eq : z = point t := by split at k <;> omega
    rw [ite_eq_left eq] at k
    subst z
    exact ⟨rfl,v,by omega,a⟩
  split
  next h =>
    have k : owner (point t) ∈ saved s (t+1) := by
      refine mem_image.mpr ⟨point t,mem_filter.mpr ⟨mem_image.mpr
        ⟨t,mem_range.mpr (by omega),rfl⟩,h.1,?_⟩,rfl⟩
      rw [tick,ite_eq_left rfl,h.2.1];omega
    have e : saved s (t+1) = insert (owner (point t)) (saved s t) := by
      apply Subset.antisymm _ (insert_subset k old)
      intro u a
      by_cases r : u ∈ saved s t
      · exact mem_insert.mpr (.inr r)
      exact mem_insert.mpr (.inl (fresh u a r).1)
    rw [e,card_insert_of_notMem h.2.2]
  next h =>
    have e : saved s (t+1) = saved s t := by
      apply Subset.antisymm _ old
      intro u m
      exact Classical.byContradiction fun k => h (fresh u m k).2
    rw [e,add_zero]

theorem saved_limit (z : Reserve p c) (d t : ℕ) :
    (saved (d+p+2) t).card ≤ c * fees d t := by
  induction t with
  | zero => simp [saved]
  | succ t ih =>
    have f := Nat.mul_le_mul_left c (card_le_card (trips_mono 1 d (Nat.le_succ t)))
    rw [saved_step]
    split
    next b => exact (z d t b).trans f
    next => exact ih.trans f

/-- All newly activated owners, including the one added on this step,
have already been reserved strictly before the step. -/
theorem booked (d t : ℕ) :
    (activations 1 d (t+1)).card ≤ (saved (d+2) t).card := by
  have sub : (activations 1 d (t+1)).image owner ⊆ saved (d+2) t := by
    apply image_mono
    intro z m
    obtain ⟨k,l,u⟩ := in_band.mp m
    have b := (mem_filter.mp (mem_filter.mp k).1).2
    rw [tick] at b
    have a : 2 < pixel t z := by split at b <;> omega
    obtain ⟨i,h,r,_⟩ := read_site (by decide) a
    have := (read_spec a).1
    exact mem_filter.mpr ⟨mem_image.mpr ⟨i,mem_range.mpr (by omega),r⟩,by omega,a⟩
  have inj : Set.InjOn owner ↑(activations 1 d (t+1)) := by
    intro z h v k e
    exact one_leader 0 _ (in_band.mp h).1 (in_band.mp k).1 e
  simpa only [card_image_of_injOn inj] using card_le_card sub

theorem reserve_per (h : Reserve p c) : PerBirth p c := by
  intro d t _
  exact (booked (d+p) t).trans (saved_limit h d t)

theorem reserved (h : Reserve 1 1) :
    ShiftedC 1 1 0 ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  result (reserve_per h)
#print axioms reserved
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
