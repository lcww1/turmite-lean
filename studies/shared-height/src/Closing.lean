import FrontierCases
/-! A shortage can close only when a new home departure certifies the
right kind of previous trip. Repeated climbs within that trip do not add
more than one. -/
set_option autoImplicit false
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
variable {d w p t : ℕ}

def peakNow (t : ℕ) := max (book t).peak (level (book t).s)

theorem active_now (d t : ℕ) : Active d t ↔ d < peakNow t := by
  rw [peakNow,altitude,active_spec]

theorem run_out (before : ¬ OK w d p t) (after : OK w d p (t+1)) :
    (trips w d t).card < (trips w d (t+1)).card := by
  by_contra! h
  exact before ((Nat.mul_le_mul_left (p+1)
    (card_le_card (activations_mono w (d+p) (Nat.le_succ t)))).trans (after.trans h))

theorem closes (h : (trips w d t).card < (trips w d (t+1)).card) :
    entries 0 t < entries 0 (t+1) ∧ d < peakNow t ∧ peakNow t ≤ d+w ∧
    (trips w d (t+1)).card = (trips w d t).card + 1 := by
  have a := split_supply w d t
  have b := split_supply w d (t+1)
  have j : entries 0 t < entries 0 (t+1) := by
    by_contra! m
    have x := le_antisymm (rising 0 (Nat.le_succ t)) m
    rw [← same_supply d (Nat.le_succ t) x, ← same_supply (d+w) (Nat.le_succ t) x] at b
    omega
  rw [depart (d:=d) j,depart (d:=d+w) j,active_now,active_now] at b
  split_ifs at b <;> omega

theorem end_of_gap (g : Gap d p t) (v : ¬ Gap d p (t+1)) :
    entries 0 t < entries 0 (t+1) ∧ d < peakNow t ∧ peakNow t ≤ d+2 := by
  by_cases m : OK 1 d p (t+1)
  · obtain ⟨a,b,c,_⟩ := closes (run_out g.1 m)
    exact ⟨a,b,by omega⟩
  have y : OK 2 d p (t+1) := Classical.byContradiction fun z => v ⟨m,z⟩
  obtain ⟨a,b,c,_⟩ := closes (run_out g.2 y)
  exact ⟨a,b,c⟩

theorem enters (m : ¬ Gap d p t) (g : Gap d p (t+1)) :
    (activations 2 (d+p) t).card < (activations 2 (d+p) (t+1)).card := by
  by_contra! a
  apply m
  have sub : activations 2 (d+p) (t+1) ⊆ activations 2 (d+p) t := by
    rw [Finset.eq_of_subset_of_card_le (activations_mono 2 (d+p) (Nat.le_succ t)) a]
  have one : activations 1 (d+p) (t+1) ⊆ activations 1 (d+p) t := by
    intro z h
    obtain ⟨l,u,k⟩ := in_band.mp h
    have e := sub (in_band.mpr ⟨l,u,by omega⟩)
    exact in_band.mpr ⟨(in_band.mp e).1,u,k⟩
  exact ⟨fun b => g.1 ((Nat.mul_le_mul_left _ (card_le_card one)).trans
     (b.trans (card_le_card (trips_mono 1 _ (Nat.le_succ t))))),
    fun b => g.2 ((Nat.mul_le_mul_left _ (card_le_card sub)).trans
     (b.trans (card_le_card (trips_mono 2 _ (Nat.le_succ t)))))⟩

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
