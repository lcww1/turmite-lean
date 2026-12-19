import TurmiteLean.Highways.LLRLL.Geometry
import TurmiteLean.Highways.LeftLaps

/-! Consecutive square laps of the literal five-colour walker. The prescribed
boundary state is built from the finite templates alone, in physical coordinates. -/
namespace TurmiteLean.Highways.LLRLL
open SquareAtlas SquareCircuit DetourAtlas

/-- The board is the departure count in the geometric prefix, reduced modulo five. -/
def northState (odd : Bool) (n : Nat) : State :=
  let m := mark odd .north
  let pose := m.corner.atStage n
  let cells := (SideCuts.cutPrefix circuit m.cut n).map (fun e => e.pose.cell)
  ⟨pose.cell, pose.dir, fun z => cells.count z % 5⟩

theorem north_state_from_blank (odd : Bool) (n : Nat) :
    orbit rule ((mark odd .north).time n) = northState odd n := by
  have loc := landmarks odd .north n
  apply State.mk.injEq _ _ _ _ _ _ |>.mpr
  exact ⟨congrArg Pose.cell loc,congrArg Pose.dir loc,funext (tape_at_landmark odd .north n)⟩

theorem blank_entry : WideningFamily.fromState rule 2108 blank = northState false 0 := by
  exact (WideningFamily.fromState_orbit rule 2108 0).trans (north_state_from_blank false 0)

def lapDuration (odd : Bool) (n : Nat) : Nat := (if odd then 462 else 374) + 96*n

theorem lap_clocks (n : Nat) :
    (mark false .north).time n + lapDuration false n = (mark true .north).time n ∧
    (mark true .north).time n + lapDuration true n = (mark false .north).time (n+1) := by
  simp [mark,Mark.time,evenNorthTime,lapDuration,Nat.mul_succ,Nat.add_mul]; omega

/-- A physical run on the prescribed infinite board constructs the next entire
boundary state in exactly the stated number of moves, on each parity. -/
theorem lap_restoration (n : Nat) :
    WideningFamily.fromState rule (lapDuration false n) (northState false n) = northState true n ∧
    WideningFamily.fromState rule (lapDuration true n) (northState true n) = northState false (n+1) := by
  constructor
  · rw [←north_state_from_blank, WideningFamily.fromState_orbit, (lap_clocks n).1, north_state_from_blank]
  · rw [←north_state_from_blank, WideningFamily.fromState_orbit, (lap_clocks n).2, north_state_from_blank]

/-- The atlas stride-two second difference of the absolute first-hit time is 192
on each cardinal frontier and both level parities. -/
theorem stride_two (odd : Bool) (s : Side) (n : Nat) :
    let T := (mark odd s).time
    (extent s (orbit rule (T n)).cell = level odd s + 2*n ∧
      ∀ t<T n, extent s (orbit rule t).cell < level odd s + 2*n) ∧
    T (n+2) + T n = 2*T (n+1) + 192 := by
  refine ⟨first_records odd s n,?_⟩
  simp only [Mark.time,evenNorthTime,Nat.mul_add,Nat.add_mul,Nat.mul_one]
  omega

end TurmiteLean.Highways.LLRLL
