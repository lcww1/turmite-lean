import TurmiteLean.Parity.SignedCutSurplus

/-! What the LLRR rotor alone forces between laps, and an obstruction to
bounding line drift by a charge on each site independently. -/
namespace TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges

/-- Two successive laps that use a site cannot leave the same rotor available
there at all three boundaries. Each lap advances its phase by one or two. -/
theorem rotor_changes_across_two_visited_laps (σ : SymbolField) (i : Nat) (c : Cell)
    (first : 0 < visitCount (lapIter i σ) c)
    (second : 0 < visitCount (lapIter (i+1) σ) c) :
    let r := fun j => rotorOf ((lapIter j σ) c)
    r i ≠ r (i+1) ∨ r (i+1) ≠ r (i+2) := by
  let s := (lapIter i σ) c
  let u := visitCount (lapIter i σ) c
  let v := visitCount (lapIter (i+1) σ) c
  have phase₁ : (lapIter (i+1) σ) c = s + increment u := by rw [lapIter_succ']; rfl
  have phase₂ : (lapIter (i+2) σ) c = (lapIter (i+1) σ) c + increment v := by
    rw [lapIter_succ' (i+1)]; rfl
  have hu : u = 1 ∨ u = 2 := by have := visitCount_le_two (lapIter i σ) c; dsimp [u]; omega
  have hv : v = 1 ∨ v = 2 := by have := visitCount_le_two (lapIter (i+1) σ) c; dsimp [v]; omega
  have finite (x : Symbol) (a b : Nat) (ha : a = 1 ∨ a = 2) (hb : b = 1 ∨ b = 2) :
      rotorOf x ≠ rotorOf (x+increment a) ∨ rotorOf (x+increment a) ≠ rotorOf (x+increment a+increment b) := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> revert x <;> decide
  dsimp only
  rw [phase₂,phase₁]
  exact finite s u v hu hv

/-- Local test schedule, with two single north arrivals followed by a double
north/south arrival. The four reads start at phase zero and restore that phase.
The list specifies only what happens at the selected site. -/
def localCycle : List Event :=
  let c : Cell := (0,0)
  [(c,turn (rotorOf 0) .north),(c,turn (rotorOf 1) .north),
   (c,turn (rotorOf 2) .north),(c,turn (rotorOf 3) .south)]

/-- This locally admissible schedule has unbounded column drift. There is no
claim that the blank walk realizes the concatenation of these local reads. -/
theorem local_cycle_drift (k : Nat) :
    net (.horizontal,0) (List.replicate k localCycle).flatten = -2*(k : Int) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.flatten_cons]
    have add (t : List Event) : net (.horizontal,0) (localCycle++t) =
        net (.horizontal,0) localCycle + net (.horizontal,0) t := by simp [net]
    rw [add,show net (.horizontal,0) localCycle = -2 by decide,ih]
    omega

end TurmiteLean.Parity.PairedDepartureBudget.CutSurplus.LapRanges
