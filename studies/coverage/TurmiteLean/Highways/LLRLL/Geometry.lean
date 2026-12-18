import TurmiteLean.Highways.LLRLL.Circuit
import TurmiteLean.Highways.SquareAtlas.SideCuts

/-! The five-colour word LLRLL on the blank lattice. Parameter n labels two
consecutive laps, starting at the first north hits at levels 8+2n and 9+2n. -/
namespace TurmiteLean.Highways.LLRLL
open SquareAtlas SquareCircuit GrowingStrips DetourAtlas

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000

def rule : Word := ⟨[.left,.left,.right,.left,.left],by decide⟩

private theorem agrees : Agrees circuit.opening rule := agrees_original rule 42

/-- The complete position and incoming heading at every departure of every double lap. -/
theorem follows_square : ClockSquares.Follows (ClockSquares.oldCourse circuit) rule := by
  intro n xs e ys eqn
  have same := SquareAtlas.state_law certified agrees
  have model := SquareAtlas.state_law certified (self_agrees circuit.opening)
  have hit := ClockSquares.follows_old certified n xs e ys eqn
  rw [(same _).1,(same _).2.1,←(model _).1,←(model _).2.1]
  exact hit

structure Mark where
  cut : Nat
  offset : Nat
  growth : Nat
  corner : Anchor
  deriving DecidableEq, Repr

/-- Offsets count physical moves from the even north hit. -/
def mark : Bool → Side → Mark
  | false, .north => ⟨0,0,0,⟨⟨(-4,8),.north⟩,(-2,2)⟩⟩
  | false, .east => ⟨3,85,24,⟨⟨(11,6),.east⟩,(2,2)⟩⟩
  | false, .south => ⟨6,188,48,⟨⟨(4,-10),.south⟩,(2,-2)⟩⟩
  | false, .west => ⟨8,269,72,⟨⟨(-9,-8),.west⟩,(-2,-2)⟩⟩
  | true, .north => ⟨11,374,96,⟨⟨(-7,9),.north⟩,(-2,2)⟩⟩
  | true, .east => ⟨14,499,120,⟨⟨(12,7),.east⟩,(2,2)⟩⟩
  | true, .south => ⟨17,598,144,⟨⟨(9,-11),.south⟩,(2,-2)⟩⟩
  | true, .west => ⟨20,727,168,⟨⟨(-10,-7),.west⟩,(-2,-2)⟩⟩

def evenNorthTime (n : Nat) := 2108+740*n+96*n*n
def Mark.time (m : Mark) (n : Nat) := evenNorthTime n + m.offset + m.growth*n

private theorem clock (odd : Bool) (s : Side) (n : Nat) :
    SideCuts.boundary circuit (mark odd s).cut n = (mark odd s).time n := by
  have costs :
      fixedCost ((SideCuts.sides circuit).take (mark odd s).cut)=(mark odd s).offset ∧
      growthCost ((SideCuts.sides circuit).take (mark odd s).cut)=(mark odd s).growth := by
    cases odd <;> cases s <;> decide +kernel
  simp only [SideCuts.boundary,costs.1,costs.2]
  rfl

/-- Exact time, physical coordinates and incoming heading for all four frontier records on both laps. -/
theorem landmarks (odd : Bool) (s : Side) (n : Nat) :
    let m := mark odd s
    (⟨(orbit rule (m.time n)).cell,(orbit rule (m.time n)).heading⟩ : Pose) = m.corner.atStage n := by
  dsimp only
  rw [←clock]
  apply SideCuts.at_cut certified agrees
  cases odd <;> cases s <;> decide +kernel

theorem tape_at_landmark (odd : Bool) (s : Side) (n : Nat) (z : Cell) :
    (orbit rule ((mark odd s).time n)).symbols z =
      ((SideCuts.cutPrefix circuit (mark odd s).cut n).map (fun e => e.pose.cell)).count z % 5 := by
  rw [←clock]
  exact SideCuts.tape_at_cut certified agrees _ _ z

def level (odd : Bool) (s : Side) : Int :=
  (if odd then 9 else 8) + (match s with | .north => 0 | .east => 3 | .south => 2 | .west => 1)

/-- The first time since blank that the corresponding signed coordinate reaches this level. -/
theorem first_records (odd : Bool) (s : Side) (n : Nat) :
    let T := (mark odd s).time n
    extent s (orbit rule T).cell = level odd s + 2*n ∧
    ∀ t<T, extent s (orbit rule t).cell < level odd s + 2*n := by
  dsimp only
  constructor
  · have h := congrArg (fun q : Pose => extent s q.cell) (landmarks odd s n)
    cases odd <;> cases s <;>
      simp [level,mark,extent,Anchor.atStage,moved] at h ⊢ <;> omega
  · intro t ht
    rw [←clock] at ht
    apply SideCuts.before_record certified agrees _ _ _ _ _ ht <;> cases odd <;> cases s <;> decide +kernel

def sideSegments : Bool → Side → Nat
  | false, .north => 3
  | false, .east => 3
  | false, .south => 2
  | false, .west => 3
  | true, .north => 3
  | true, .east => 3
  | true, .south => 3
  | true, .west => 2

def baseLength : Bool → Side → Nat
  | false, .north => 85
  | false, .east => 103
  | false, .south => 81
  | false, .west => 105
  | true, .north => 125
  | true, .east => 99
  | true, .south => 129
  | true, .west => 109

def innerLevel : Bool → Side → Int
  | false, .north => 6
  | false, .east => 4
  | false, .south => 8
  | false, .west => 7
  | true, .north => 7
  | true, .east => 9
  | true, .south => 7
  | true, .west => 6

def nextCut (odd : Bool) (s : Side) (n : Nat) := match s with
  | .north => (mark odd .east).time n
  | .east => (mark odd .south).time n
  | .south => (mark odd .west).time n
  | .west => if odd then evenNorthTime (n+1) else (mark true .north).time n

theorem side_clocks (odd : Bool) (s : Side) (n : Nat) :
    (mark odd s).time n + baseLength odd s + 24*n = nextCut odd s n := by
  cases odd <;> cases s <;>
    simp [mark,Mark.time,baseLength,nextCut,evenNorthTime,Nat.mul_succ,Nat.add_mul] <;> omega

/-- Each clockwise side stays between two parallel lines at fixed separation. -/
theorem square_side_strips (odd : Bool) (s : Side) (n t : Nat)
    (lo : (mark odd s).time n ≤ t) (hi : t < nextCut odd s n) :
    innerLevel odd s + 2*n ≤ extent s (orbit rule t).cell ∧
    extent s (orbit rule t).cell ≤ level odd s + 2*n := by
  let i := (mark odd s).cut
  let ss := ((SideCuts.sides circuit).drop i).take (sideSegments odd s)
  have inner : SideCuts.ceiling ss s.opposite (-(innerLevel odd s)) true = true := by
    cases odd <;> cases s <;> decide +kernel
  have outer : SideCuts.ceiling ss s (level odd s) false = true := by
    cases odd <;> cases s <;> decide +kernel
  have lens : fixedCost ss=baseLength odd s ∧ growthCost ss=24 := by
    cases odd <;> cases s <;> decide +kernel
  rw [←clock] at lo
  have top : t < SideCuts.boundary circuit i n + fixedCost ss + growthCost ss*n := by
    rw [lens.1,lens.2,clock,side_clocks]; exact hi
  have a := SideCuts.on_interval certified agrees i (sideSegments odd s) n inner lo top
  have b := SideCuts.on_interval certified agrees i (sideSegments odd s) n outer lo top
  have neg : extent s.opposite (orbit rule t).cell = -extent s (orbit rule t).cell := by
    cases s <;> simp [Side.opposite,extent]
  rw [neg] at a
  change -extent s _ ≤ -(innerLevel odd s)+(-2)*n at a
  change extent s _ ≤ level odd s+2*n at b
  omega

theorem four_frontiers : FourFrontiers (fun t => (orbit rule t).cell) :=
  SquareAtlas.four_frontiers certified agrees

/-- No positive period and nonzero displacement translate even the head path on a tail. -/
theorem no_highway : ¬ TranslatedTail (fun t => (orbit rule t).cell) :=
  SquareAtlas.no_highway certified agrees

theorem departure_bound (t : Nat) (z : Cell) : physicalDepartures rule t z ≤ 43 :=
  SquareAtlas.departure_bound certified agrees t z

theorem departure_bound_attained : physicalDepartures rule 1169 (0,0) = 43 := by
  rw [physical_count (global_bound certified) _ agrees,← (SquareCaptures.replay_sound circuit.opening 1169).2.2.2]
  decide +kernel


end TurmiteLean.Highways.LLRLL
