import TurmiteLean.Highways.ClockSquares.Comparisons

/-! Physical turn words and their placement relative to a recurring north visit.
The cursor for each pose is resolved against the certified full itinerary. -/
namespace TurmiteLean.Highways.DetourAtlas
open SquareCircuit SquareAtlas ClockSquares GrowingStrips

inductive Motif where
  | steps7 | steps8 | steps13
  deriving DecidableEq, Repr

private def word (s : String) := s.toList.map (fun c => if c='L' then Rotor.left else Rotor.right)

def Motif.moves : Motif → Bool → List Rotor
  | .steps7, false => word "LLLLLRR"
  | .steps7, true => word "RLLRLLL"
  | .steps8, false => word "LRLLLLRL"
  | .steps8, true => word "RLLLLLLR"
  | .steps13, false => word "LLLLRLLLLLLRR"
  | .steps13, true => word "RLLRLLLLRLLLL"

inductive Site where
  | frontier (side : Side)
  | detour (motif : Motif) (rightFirst : Bool)
  deriving DecidableEq, Repr

def Site.turns : Site → List Rotor
  | .frontier _ => []
  | .detour m b => m.moves b

def afterTurns (p : Pose) (rs : List Rotor) (i : Nat) : Pose :=
  (rs.take i).foldl (fun q r => let dir := Parity.turn r q.dir; ⟨neighbour q.cell dir,dir⟩) p

structure Fragment where
  site : Site
  offset : Nat
  growth : Nat
  base : Pose
  drift : Cell
  cursors : List Cursor

structure Lap where
  level : Nat
  northCursor : Cursor
  north : Law
  sites : List Fragment

def Fragment.atTick (k : Lap) (f : Fragment) (i : Nat) : Law :=
  ⟨k.north.start+f.offset+i,k.north.linear+f.growth,64,afterTurns f.base f.site.turns i,f.drift⟩

def Fragment.ok (l : Layout) (k : Lap) (f : Fragment) : Bool :=
  decide (f.cursors.length=f.site.turns.length+1) &&
  (List.range f.cursors.length).all (fun i => f.cursors[i]?.any (fun q =>
    decide (measure (originCourse l) q=some (f.atTick k i))))

def Lap.ok (l : Layout) (k : Lap) : Bool :=
  decide (measure (originCourse l) k.northCursor=some k.north ∧ k.north.quadratic=64 ∧
    k.north.base.cell.2=(k.level : Int) ∧ k.north.base.dir=.north ∧ k.north.drift=(-2,2)) &&
  k.sites.all (Fragment.ok l k)

def physicalPose (w : Word) (t : Nat) : Pose := ⟨(orbit w t).cell,(orbit w t).heading⟩

theorem realize {l : Layout} {d : Entry} (v : l.Valid) (readyD : ready l d=true)
    {w : Word} (a : Agrees d.opening w) {k : Lap} (ok : k.ok l=true)
    {f : Fragment} (hf : f∈k.sites) (n i : Nat) (hi : i≤f.site.turns.length) :
    let t := d.start+k.north.time n
    physicalPose w t=k.north.pose n ∧
    physicalPose w (t+f.offset+f.growth*n+i)=moved (afterTurns f.base f.site.turns i) (f.drift.1*n,f.drift.2*n) := by
  simp only [Lap.ok,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨north,quad,_⟩,all⟩ := ok
  have one := List.all_eq_true.mp all f hf
  simp only [Fragment.ok,Bool.and_eq_true,decide_eq_true_eq] at one
  have lt : i<f.cursors.length := by omega
  have found := List.all_eq_true.mp one.2 i (List.mem_range.mpr lt)
  rw [List.getElem?_eq_getElem lt] at found
  have path : measure (originCourse l) f.cursors[i]=some (f.atTick k i) := of_decide_eq_true found
  refine ⟨measured_new v readyD a north n,?_⟩
  have clock : d.start+(f.atTick k i).time n=d.start+k.north.time n+f.offset+f.growth*n+i := by
    simp [Fragment.atTick,Law.time,quad,Nat.add_mul]; omega
  rw [←clock]
  exact measured_new v readyD a path n

def Lap.switches (k : Lap) : List (Nat × Nat × Motif × Bool) :=
  k.sites.filterMap fun f => match f.site with
    | .detour m b => some (f.offset,f.growth,m,b)
    | .frontier _ => none

def Lap.frontiers (k : Lap) : List (Side × Nat × Nat) :=
  k.sites.filterMap fun f => match f.site with
    | .frontier s => some (s,f.offset,f.growth)
    | .detour .. => none

end TurmiteLean.Highways.DetourAtlas
