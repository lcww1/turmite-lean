import Closing
/-! Identify the exact trips at a specified peak, including their distinct
home numbers. Prove quantitative lower and upper bounds between snapshots. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d j p a b t : ℕ} {s f : Book}

theorem earns (l : b < t) (n : entries 0 b = j) (u : entries 0 b < entries 0 (b+1))
    (k : peakNow b = d+1) : j ∈ trips 1 d t := by
  subst j
  apply trips_mono 1 d l
  obtain ⟨i,a,c,g⟩ := (active_now d b).mpr (by omega)
  refine mem_sdiff.mpr ⟨mem_image.mpr ⟨i,mem_filter.mpr
    ⟨mem_range.mpr (by omega),c,g.trans_lt u⟩,g⟩,?_⟩
  intro h
  obtain ⟨x,m,e⟩ := mem_image.mp h
  obtain ⟨_,y,z⟩ := mem_filter.mp m
  have r : x ≤ b := by by_contra! v;exact z.not_ge (rising 0 v)
  have := (active_now (d+1) b).mp ⟨x,r,y,e⟩
  omega

def Closes (b j r : ℕ) := entries 0 b = j ∧ entries 0 (b+1) = j+1 ∧ peakNow b = r

theorem certified (u : book b = s)
    (x : idOf s.s = j ∧ idOf (Fast.advance s.s) = j+1 ∧
    max s.peak (level s.s) = d) : Closes b j d := by
  unfold Closes peakNow
  rw [← number,← next,u]; exact x

theorem carries (l : b < t) (e : Closes b j (d+1)) : j ∈ trips 1 d t := by
  unfold Closes at e
  exact earns l e.1 (by omega) e.2.2

def Margin (d p m t : ℕ) :=
  (p+1)*(activations 3 (d+p) t).card + m ≤ (trips 3 d t).card

theorem holds {m : ℕ} (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : (p+1)*demand f 3 (d+p) + m ≤ supply s 3 d) : Margin d p m t := by
  rw [← e, ← g, ← demand_eq, ← supply_eq] at h
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card
    (activations_mono 3 (d+p) hi))) _).trans (h.trans (card_le_card (trips_mono 3 d lo)))

theorem tight {m : ℕ} (lo : a ≤ t) (hi : t ≤ b) (e : book a = s) (g : book b = f)
    (h : supply f 3 d < (p+1)*demand s 3 (d+p) + m) : ¬ Margin d p m t := by
  rw [← e, ← g, ← demand_eq, ← supply_eq] at h
  intro v
  exact h.not_ge ((Nat.add_le_add_right (Nat.mul_le_mul_left _ (card_le_card
    (activations_mono 3 (d+p) lo))) _).trans (v.trans (card_le_card (trips_mono 3 d hi))))

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
