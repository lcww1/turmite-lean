import West

/-! Finite test of the freely driven exterior. No assumption that the inputs
are attainable on the blank walk. We reuse its actual turn and movement maps. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16384
namespace TurmiteLean.Highways.Drive
open Memory Short

-- Eight rows in each of two columns, base five, low row first.
def atIndex (b i : Nat) := b / 5^i % 5

def flight : Nat → Cell → Side → Nat → Option Nat
  | 0, _, _, _ => none
  | n+1, (x,y), d, b =>
    if x < 0 then (if x = -1 ∧ d = .west then some b else none)
    else if x ≥ 2 ∨ y < 0 ∨ y ≥ 8 then none
    else
      let i := 8*x.toNat+y.toNat
      let a := atIndex b i
      let e := Parity.turn (letter LLRRL a) d
      let c := b - a*5^i + ((a+1)%5)*5^i
      flight n (neighbour (x,y) e) e c

def drive : List Nat → Nat → Option Nat
  | [], b => some b
  | j::js, b => (flight 11 (0,2*(j:Int)+1) .east b).bind (drive js)

def inputs : List Nat := [0,0,0,0,0,0,1,0,0,0,0,1,2,2,1,1,2,2,2,2,1,3,2,2,2,2]

def result : Nat := 91551859374

theorem closed : drive inputs 0 = some result := by decide +kernel

def charge (a : Nat) : Int :=
  if a=4 then 2 else if a=3 then -1 else -2*(a:Int)
def total (b start : Nat) (f : Int → Int) :=
  ((List.range 8).map (fun i => f (charge (atIndex b (start+i))))).sum

theorem shortfall :
    total result 8 id = 4 ∧ total result 0 (fun w => min 0 w) = -2 ∧
    0 < total result 8 id + total result 0 (fun w => min 0 w) := by decide +kernel

theorem repeat_shortfall (B : Nat) :
    (B:Int) < ((B:Int)+1) * (total result 8 id + total result 0 (fun w => min 0 w)) := by
  rw [shortfall.1,shortfall.2.1]
  omega

end TurmiteLean.Highways.Drive
