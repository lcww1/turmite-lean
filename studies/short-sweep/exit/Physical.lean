import Std

/-!
# Standalone declarations for the public WordWalker model

The same proof modules also compile with this file replaced in full by
an import of TurmiteLean.Highways.WordWalker. See the upstream build.
-/
namespace TurmiteLean

abbrev Cell := Int × Int

inductive Side where
  | north | east | south | west
  deriving DecidableEq, Repr

inductive Rotor where
  | left | right
  deriving DecidableEq, Repr

def neighbour (c : Cell) : Side → Cell
  | .north => (c.1, c.2+1) | .east => (c.1+1, c.2)
  | .south => (c.1, c.2-1) | .west => (c.1-1, c.2)

namespace Parity

def turnLeft : Side → Side
  | .north => .west | .west => .south | .south => .east | .east => .north

def turnRight : Side → Side
  | .north => .east | .east => .south | .south => .west | .west => .north

def turn : Rotor → Side → Side
  | .left, h => turnLeft h
  | .right, h => turnRight h

end Parity
namespace Highways

structure Word where
  turns : List Rotor
  nonempty : turns ≠ []

structure State where
  cell : Cell
  heading : Side
  symbols : Cell → Nat

def State.read (s : State) : Nat := s.symbols s.cell

structure Reading where
  cell : Cell
  heading : Side
  symbol : Nat
  deriving DecidableEq, Repr

def State.observe (s : State) : Reading := ⟨s.cell, s.heading, s.read⟩

def step (w : Word) (s : State) : State :=
  let old := s.read
  let h := Parity.turn (w.turns[old]?.getD .left) s.heading
  { cell := neighbour s.cell h, heading := h,
    symbols := fun c => if c = s.cell then (old+1) % w.turns.length else s.symbols c }

def blank : State := ⟨(0,0), .north, fun _ => 0⟩

def orbit (w : Word) : Nat → State
  | 0 => blank
  | t+1 => step w (orbit w t)

end Highways
end TurmiteLean
