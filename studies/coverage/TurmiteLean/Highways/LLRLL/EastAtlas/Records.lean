import TurmiteLean.Highways.SquareAtlas.SideCuts
import TurmiteLean.Highways.ClockSquares.Landmarks

/-! Absolute first records on stride-two circuits. Level parity always refers to
the physical coordinate (x in the east, -y in the south), independently of which
lap runs first in a particular certificate. -/
namespace TurmiteLean.Highways.LLRLL.EastAtlas
open SquareAtlas SquareCircuit DetourAtlas
open SquareAtlas.SideCuts

inductive RecordSide where
  | east | south | west
  deriving DecidableEq, Repr

def RecordSide.side : RecordSide → Side
  | .east => .east
  | .south => .south
  | .west => .west

def transverse (level gap : Int) (flip : Bool) := if flip then gap-level else level-gap

def RecordSide.cell (s : RecordSide) (level gap : Int) (flip : Bool) : Cell :=
  match s with
  | .east => (level,transverse level gap flip)
  | .south => (transverse level gap flip,-level)
  | .west => (-level,-transverse level gap flip)

def RecordSide.corner (s : RecordSide) (level gap : Int) (flip : Bool) : Anchor :=
  let rate : Int := if flip then -2 else 2
  let z := s.cell level gap flip
  match s with
  | .east => ⟨⟨z,.east⟩,(2,rate)⟩
  | .south => ⟨⟨z,.south⟩,(rate,-2)⟩
  | .west => ⟨⟨z,.west⟩,(-2,-rate)⟩

structure FirstCut where
  halfLevel : Nat
  gap : Int
  cut : Nat
  offset : Nat
  growth : Nat
  flip : Bool := false
  deriving Repr

def FirstCut.level (m : FirstCut) (odd : Bool) : Int := 2*(m.halfLevel:Int)+odd.toNat

def FirstCut.time (m : FirstCut) (c : Circuit) (n : Nat) :=
  c.northTime n + m.offset + m.growth*n

def FirstCut.check (m : FirstCut) (c : Circuit) (s : RecordSide) (odd : Bool) : Bool :=
  let h := m.level odd
  let pre := (sides c).take m.cut
  segmentsOK c.opening pre c.north (s.corner h m.gap m.flip) &&
    decide (fixedCost pre=m.offset ∧ growthCost pre=m.growth) &&
    (itinerary c.plan 1).all (fun e => decide (extent s.side e.pose.cell < h)) &&
    ceiling (sides c) s.side (h+1) false && ceiling pre s.side (h-1) false

theorem first_hit {m : FirstCut} {c : Circuit} {w : Word} {s : RecordSide} {odd : Bool}
    (v : Certified c) (ag : GrowingStrips.Agrees c.opening w) (ck : m.check c s odd=true) (n : Nat) :
    (orbit w (m.time c n)).cell = s.cell (m.level odd + 2*n) m.gap m.flip ∧
    ∀ t<m.time c n, extent s.side (orbit w t).cell < m.level odd + 2*n := by
  simp only [FirstCut.check,Bool.and_eq_true,decide_eq_true_eq] at ck
  obtain ⟨⟨⟨⟨pos,cost⟩,seed⟩,prior⟩,pre⟩ := ck
  have clock : boundary c m.cut n=m.time c n := by simp only [boundary,FirstCut.time,cost.1,cost.2]
  rw [←clock]
  constructor
  · have loc := congrArg Pose.cell (at_cut v ag pos n)
    refine loc.trans ?_
    cases s <;> cases m.flip <;> simp [RecordSide.cell,RecordSide.corner,transverse,Anchor.atStage,moved] <;> omega
  · exact fun t ht => before_record v ag m.cut n seed prior pre ht

/-- Equal absolute tails must have the same first-hit cell at any new level
reached after both starting times. -/
private theorem common_first {p q : Nat → Cell} {a b t u : Nat} {f : Cell → Int} {h : Int}
    (same : ∀ k, p (a+k)=q (b+k)) (lo : a≤t) (lo' : b≤u)
    (hit : f (p t)=h) (hit' : f (q u)=h)
    (early : ∀ j<t, f (p j)<h) (early' : ∀ j<u, f (q j)<h) : p t=q u := by
  have left := same (t-a)
  have right := same (u-b)
  rw [show a+(t-a)=t by omega] at left
  rw [show b+(u-b)=u by omega] at right
  rcases Nat.lt_trichotomy (t-a) (u-b) with lt|eqn|gt
  · have bad := early' (b+(t-a)) (by omega)
    rw [←left,hit] at bad; omega
  · rwa [show b+(t-a)=u by omega] at left
  · have bad := early (a+(u-b)) (by omega)
    rw [right,hit'] at bad; omega

theorem distinct_gaps {c d : Circuit} {w z : Word} {s : RecordSide} {odd : Bool}
    {m r : FirstCut} (v : Certified c) (v' : Certified d)
    (ag : GrowingStrips.Agrees c.opening w) (ag' : GrowingStrips.Agrees d.opening z)
    (ok : m.check c s odd=true) (ok' : r.check d s odd=true) (ne : (m.flip,m.gap) ≠ (r.flip,r.gap))
    (a b : Nat) : ¬∀ k, (orbit w (a+k)).cell=(orbit z (b+k)).cell := by
  intro same
  let base := m.level odd + 2*((r.halfLevel+a+b:Nat):Int)
  have equalAt (k : Nat) : s.cell (base+2*k) m.gap m.flip = s.cell (base+2*k) r.gap r.flip := by
    let i := r.halfLevel+a+b+k
    let j := m.halfLevel+a+b+k
    have hl : m.level odd+2*i=base+2*k := by simp only [base,i]; omega
    have hr : r.level odd+2*j=base+2*k := by simp only [FirstCut.level,base,j]; omega
    have left := first_hit v ag ok i
    have right := first_hit v' ag' ok' j
    rw [hl] at left
    rw [hr] at right
    have lo : a≤m.time c i := by
      have := north_ge v.toValid i
      unfold FirstCut.time; dsimp [i] at *; omega
    have hi : b≤r.time d j := by
      have := north_ge v'.toValid j
      unfold FirstCut.time; dsimp [j] at *; omega
    have extent_cell (gap : Int) (flip : Bool) : extent s.side (s.cell (base+2*k) gap flip)=base+2*k := by
      cases s <;> simp [RecordSide.side,RecordSide.cell,extent]
    have eqPos := common_first (p:=fun t => (orbit w t).cell) (q:=fun t => (orbit z t).cell)
      same lo hi ((congrArg (extent s.side) left.1).trans (extent_cell _ _))
      ((congrArg (extent s.side) right.1).trans (extent_cell _ _)) left.2 right.2
    rwa [left.1,right.1] at eqPos
  have p := equalAt 0
  have q := equalAt 1
  apply ne
  cases hm : m.flip <;> cases hr : r.flip <;> cases s <;>
    simp [RecordSide.cell,transverse,hm,hr] at p q ⊢ <;> omega

theorem follows_of_agrees {c : Circuit} {w : Word} (v : Certified c)
    (ag : GrowingStrips.Agrees c.opening w) : ClockSquares.Follows (ClockSquares.oldCourse c) w := by
  intro n xs e ys eqn
  have hit := ClockSquares.follows_old v n xs e ys eqn
  have a := state_law v ag
  have b := state_law v (self_agrees c.opening)
  rw [(a _).1,(a _).2.1,←(b _).1,←(b _).2.1]
  exact hit

/-- The eight sheets are ordered by physical side across two successive laps. -/
def sheetWords (c : Circuit) : List (List Rotor) :=
  ((sides c).filter (fun s => match s.group.mode with | .sheet .. => true | _ => false)).map
    (fun s => s.group.atoms.map (fun a => c.opening.turns[a.old]?.getD .left))

def tile : List Rotor := [.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,
  .left,.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.right]

def tileRotations := (List.range tile.length).map (fun j => tile.drop j ++ tile.take j)

def tilesOK (c : Circuit) : Bool :=
  decide ((sheetWords c).length=8) && (sheetWords c).all (fun w => decide (w∈tileRotations))

end TurmiteLean.Highways.LLRLL.EastAtlas
