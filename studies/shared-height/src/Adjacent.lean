import Intervals
/-! One additional height can pay the exact shortage at the first.
Only increases in the first two shells need to be tested. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {p d t : ℕ}

noncomputable def bill (p d t : ℕ) := (p+1) * (activations 1 (d+p) t).card
noncomputable def fees (d t : ℕ) := (trips 1 d t).card

theorem add_demand (p d t : ℕ) :
    (p+1) * (activations 2 (d+p) t).card = bill p d t + bill p (d+1) t := by
  unfold bill
  rw [show d+1+p=d+p+1 by omega, ← Nat.mul_add]
  congr 1
  have := split_faces 1 (d+p) t
  have e := split_faces 1 (d+p+1) t
  rw [show d+p+1+1=d+p+2 by rfl] at e
  have := split_faces 2 (d+p) t
  omega

theorem add_fees (d t : ℕ) :
    (trips 2 d t).card = fees d t + fees (d+1) t := by
  unfold fees
  have := split_supply 1 d t
  have e := split_supply 1 (d+1) t
  rw [show d+1+1=d+2 by rfl] at e
  have := split_supply 2 d t
  omega

theorem first (d p t : ℕ) : OK 1 d p t ↔ bill p d t ≤ fees d t := by rfl
theorem second (d p t : ℕ) : OK 2 d p t ↔
    bill p d t + bill p (d+1) t ≤ fees d t + fees (d+1) t := by
  unfold OK PaidBand
  simp only [add_demand,add_fees,Nat.add_zero]

/-- Supply counts only earlier home-trip numbers. The extra height first
pays for its own shell, then covers the deficit on its inner neighbour. -/
def Helps (p d t : ℕ) :=
  bill p (d+1) t + (bill p d t - fees d t) ≤ fees (d+1) t

def AtRisk (p d t : ℕ) :=
  fees d t < bill p d t ∧
  (activations 2 (d+p) (t-1)).card < (activations 2 (d+p) t).card ∧
  (trips 2 d t).card < (p+1) * (4*(d+p+2)+4*(d+p+3))

theorem exact_shortage (h : fees d t < bill p d t) :
    OK 2 d p t ↔ Helps p d t := by
  rw [second]; unfold Helps; omega

theorem peak_limit (p d t : ℕ) :
    (p+1) * (activations 2 (d+p) t).card ≤ (p+1) * (4*(d+p+2)+4*(d+p+3)) := by
  rw [add_demand, Nat.mul_add]
  unfold bill
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (single_limit _ _))
    (Nat.mul_le_mul_left _ (by have := single_limit (d+1+p) t;omega))

theorem adequate (h : ∀ i ≤ t, AtRisk p d i → Helps p d i) :
    OK 1 d p t ∨ OK 2 d p t := by
  induction t with
  | zero =>
    left
    have e : (activations 1 (d+p) 0).card = 0 := by
      suffices h : activations 1 (d+p) 0 = ∅ by simp [h]
      apply eq_empty_of_forall_notMem
      intro z m
      obtain ⟨i,y,_⟩ := mem_image.mp
        (mem_filter.mp (mem_filter.mp (mem_filter.mp (in_band.mp m).1).1).1).1
      exact Nat.not_lt_zero i (mem_range.mp y)
    simp [OK,PaidBand,e]
  | succ t ih =>
    by_cases one : OK 1 d p (t+1)
    · exact Or.inl one
    right
    have deficit := lt_of_not_ge (mt (first d p _).mpr one)
    by_cases full : (p+1) * (4*(d+p+2)+4*(d+p+3)) ≤ (trips 2 d (t+1)).card
    · exact (peak_limit p d (t+1)).trans full
    by_cases change : (activations 2 (d+p) t).card < (activations 2 (d+p) (t+1)).card
    · exact (exact_shortage deficit).mpr (h _ le_rfl ⟨deficit,change,lt_of_not_ge full⟩)
    have eq := le_antisymm (card_le_card (activations_mono 2 (d+p) (Nat.le_succ t)))
       (le_of_not_gt change)
    rcases ih (fun i g => h i (by omega)) with a|b
    · have m : activations 1 (d+p) (t+1) ⊆ activations 1 (d+p) t := by
        intro z v
        have j := in_band.mp v
        have l : z ∈ activations 2 (d+p) (t+1) :=
          in_band.mpr ⟨j.1,j.2.1,by have := j.2.2;omega⟩
        rw [← Finset.eq_of_subset_of_card_le (activations_mono 2 (d+p) (Nat.le_succ t)) eq.ge] at l
        exact in_band.mpr ⟨(in_band.mp l).1,j.2⟩
      exact (one ((Nat.mul_le_mul_left _ (card_le_card m)).trans
        (a.trans (card_le_card (trips_mono 1 d (Nat.le_succ t)))))).elim
    · unfold OK PaidBand at *
      rw [← eq]
      exact b.trans (card_le_card (trips_mono 2 d (Nat.le_succ t)))

def Neighbours (p : ℕ) := ∀ d ≥ 7, ∀ t, AtRisk p d t → Helps p d t

theorem no_gaps (p : ℕ) :
    Neighbours p ↔ ∀ d ≥ 7, ∀ t, ¬ Gap d p t := by
  constructor
  · intro h d hd t g
    exact not_or.mpr g (adequate fun s _ => h d hd s)
  intro h d hd t x
  apply (exact_shortage x.1).mp
  by_contra a
  exact h d hd t ⟨mt (first d p t).mp (not_le_of_gt x.1),a⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
