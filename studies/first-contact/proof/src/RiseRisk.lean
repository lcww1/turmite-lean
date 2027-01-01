import FirstContact
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 58000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical
namespace PayAsRead

/-! An obstruction on the physical walk, prior to the next departure.
Index d corresponds to a peak cutoff k=d+1. At a clock with row > d+1
the current trip is tall. The older-trip counts are constant throughout
that trip. The first such clock on each trip therefore suffices. -/

def Ratio (d t : ℕ) :=
  3*((reached (d+1) t).card + 1) ≤ 2*((reached d t).card + 1)

def Threat (d t : ℕ) :=
  d+1 < row t ∧ ((reached d t).card = 0 ∨
    3*((reached (d+1) t).card + 1) = 2*((reached d t).card + 1))

def AtRise (d t : ℕ) :=
  Threat d t ∧ ∀ i < t, entries 0 i = entries 0 t → row i ≤ d+1

theorem same_trips {i t : ℕ} (l : i ≤ t) (e : entries 0 i = entries 0 t)
    (d : ℕ) : reached d i = reached d t := by
  apply Subset.antisymm (reaches_mono d l)
  intro u hu
  obtain ⟨r,m,rfl⟩ := mem_image.mp hu
  obtain ⟨_,z,q⟩ := mem_filter.mp m
  have lt : r < i := lt_of_not_ge fun w => (not_le_of_gt q) (e ▸ rising 0 w : entries 0 t ≤ entries 0 r)
  exact mem_image.mpr ⟨r,mem_filter.mpr ⟨mem_range.mpr (by omega), z,by omega⟩,rfl⟩

theorem first_rise {d t : ℕ} (h : Threat d t) : ∃ i ≤ t, AtRise d i := by
  have e : ∃ i, entries 0 i = entries 0 t ∧ d+1 < row i := ⟨t,rfl,h.1⟩
  have u := Nat.find_spec e
  have l := Nat.find_min' e (show entries 0 t = entries 0 t ∧ d+1 < row t from ⟨rfl,h.1⟩)
  refine ⟨_,l,⟨u.2,?_⟩,?_⟩
  · rw [same_trips l u.1, same_trips l u.1]
    exact h.2
  · intro j a b
    exact le_of_not_gt fun y => Nat.find_min e a ⟨b.trans u.1,y⟩

/-- Every new member is exactly the trip that just became eligible. -/
theorem added {d t : ℕ} (p : (reached d t).card < (reached d (t+1)).card) :
    (reached d (t+1)).card = (reached d t).card+1 ∧
    entries 0 t < entries 0 (t+1) ∧
    ∃ i ≤ t, entries 0 i = entries 0 t ∧ d < row i := by
  have e : entries 0 (t+1) ≤ entries 0 t + 1 := by rw [outward_step]; split <;> omega
  have aux (y : ℕ) (m : y ∈ reached d (t+1)) (o : y ∉ reached d t) :
      y = entries 0 t ∧ entries 0 t < entries 0 (t+1) ∧
      ∃ i ≤ t, entries 0 i = entries 0 t ∧ d < row i := by
    obtain ⟨i,b,rfl⟩ := mem_image.mp m
    obtain ⟨j,k,q⟩ := mem_filter.mp b
    have z := mem_range.mp j
    have l : i ≤ t := by
      by_contra! g
      have eq : i = t+1 := by omega
      subst i
      omega
    have ge : entries 0 t ≤ entries 0 i := le_of_not_gt fun h =>
      o (mem_image.mpr ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),k,h⟩,rfl⟩)
    exact ⟨by omega,by omega,i,l,by omega,k⟩
  have s : reached d (t+1) ⊆ insert (entries 0 t) (reached d t) := by
    intro y m
    by_cases o : y ∈ reached d t
    · exact mem_insert.mpr (.inr o)
    exact mem_insert.mpr (.inl (aux y m o).1)
  have v := (card_le_card s).trans (card_insert_le _ _)
  have ex : ¬ reached d (t+1) ⊆ reached d t := fun h => (not_le_of_gt p) (card_le_card h)
  obtain ⟨y,m,o⟩ := not_subset.mp ex
  exact ⟨by omega,(aux y m o).2⟩

theorem near_up {d t : ℕ}
    (p : (reached (d+1) t).card < (reached (d+1) (t+1)).card) :
    (reached d t).card < (reached d (t+1)).card := by
  obtain ⟨_,b,i,l,e,k⟩ := added p
  have m : entries 0 t ∈ reached d (t+1) := mem_image.mpr
    ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),by omega,by omega⟩,e⟩
  have q : entries 0 t ∉ reached d t := by
    intro r
    obtain ⟨v,u,g⟩ := mem_image.mp r
    exact (ne_of_lt (mem_filter.mp u).2.2) g
  exact card_lt_card ⟨reaches_mono d (Nat.le_succ t),fun h => q (h m)⟩

theorem funded {d t : ℕ} (h : ∀ u < t, ¬ AtRise d u) :
    (reached d t).card = 0 ∨ Ratio d t := by
  induction t with
  | zero => left;exact Nat.eq_zero_of_le_zero (previous d 0)
  | succ t ih =>
    have old := ih (fun u l => h u (by omega))
    have m : (reached d t).card ≤ (reached d (t+1)).card := card_le_card (reaches_mono d (Nat.le_succ t))
    have z := split_supply 1 d t
    unfold Ratio at *
    by_cases p : (reached (d+1) t).card < (reached (d+1) (t+1)).card
    · obtain ⟨v,_,i,l,e,k⟩ := added p
      have a := near_up p
      have safe : ¬ Threat d i := by
        intro x
        obtain ⟨r,g,w⟩ := first_rise x
        exact h r (by omega) w
      unfold Threat at safe
      rw [same_trips l e, same_trips l e] at safe
      omega
    · omega

theorem safe_high {d t : ℕ} (r : d+1 < row t) (h : ∀ u ≤ t, ¬ AtRise d u) :
    Ratio d t := by
  rcases funded (t:=t) (fun u l => h u l.le) with b|b
  · obtain ⟨i,l,e⟩ := first_rise (show Threat d t from ⟨r,Or.inl b⟩)
    exact (h i l e).elim
  exact b

#print axioms safe_high
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
