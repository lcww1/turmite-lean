import TurmiteLean.Highways.SingleRight.Classification

/-!
# A kernel-reducible square walker

Each row is a base-4096 integer. A digit records the number of left
departures remaining, XOR m, so that unvisited rows are simply zero.
The two focused rows straddle the square that four left turns would
traverse. The stacks extend indefinitely by implicit zero rows. If a move
would shift past column zero the calculation stops with a failure flag.
-/

namespace TurmiteLean.Highways.SingleRight.KernelMachine

structure Grid where
  x : Nat
  y : Int
  h : Side
  low : Nat
  high : Nat
  below : List Nat
  above : List Nat
  clock : Nat
  ok : Bool
  deriving Repr

def start (offset : Nat) : Grid := ⟨offset,-1,.north,0,0,[],[],0,true⟩

def digit (r x : Nat) := Nat.mod (Nat.shiftRight r (Nat.mul 12 x)) 4096

def read (m r x : Nat) := Nat.xor (digit r x) m

def write (m r x a b : Nat) :=
  let k := Nat.mul 12 x
  Nat.add (Nat.mod r (Nat.shiftLeft 1 k))
    (Nat.shiftLeft (Nat.add (Nat.xor a m) (Nat.shiftLeft
      (Nat.add (Nat.xor b m) (Nat.shiftLeft (Nat.shiftRight r (Nat.add k 24)) 12)) 12)) k)

structure Four where
  a : Nat
  b : Nat
  c : Nat
  d : Nat

-- Physical order NE, NW, SW, SE. Re-index to start at the head.
def order (h : Side) (v : Four) : Four :=
  match h with
  | .north => v
  | .west => ⟨v.b,v.c,v.d,v.a⟩
  | .south => ⟨v.c,v.d,v.a,v.b⟩
  | .east => ⟨v.d,v.a,v.b,v.c⟩

def unorder (h : Side) (v : Four) : Four :=
  match h with
  | .north => v
  | .west => ⟨v.d,v.a,v.b,v.c⟩
  | .south => ⟨v.c,v.d,v.a,v.b⟩
  | .east => ⟨v.b,v.c,v.d,v.a⟩

def corners (m : Nat) (z : Grid) : Four :=
  ⟨read m z.high (Nat.succ z.x),read m z.high z.x,
   read m z.low z.x,read m z.low (Nat.succ z.x)⟩

def smaller (a b : Nat) := bif Nat.ble a b then a else b

structure Result where
  heading : Side
  vals : Four
  moves : Nat

-- The winning corner is reset to the supplied value. When stopping
-- just before R use zero. Otherwise use m+1 and take the R separately.
def sweep (reset : Nat) (h : Side) (v : Four) : Result :=
  let q := smaller (smaller v.a v.b) (smaller v.c v.d)
  let a := Nat.sub v.a q
  let b := Nat.sub v.b q
  let c := Nat.sub v.c q
  let d := Nat.sub v.d q
  let t := Nat.mul 4 q
  bif Nat.beq a 0 then ⟨h,⟨reset,b,c,d⟩,t⟩
  else bif Nat.beq b 0 then ⟨Parity.turnLeft h,⟨Nat.pred a,reset,c,d⟩,Nat.add t 1⟩
  else bif Nat.beq c 0 then ⟨Parity.turnLeft (Parity.turnLeft h),
    ⟨Nat.pred a,Nat.pred b,reset,d⟩,Nat.add t 2⟩
  else ⟨Parity.turnLeft (Parity.turnLeft (Parity.turnLeft h)),
    ⟨Nat.pred a,Nat.pred b,Nat.pred c,reset⟩,Nat.add t 3⟩

def place (m : Nat) (z : Grid) (r : Result) : Grid :=
  let v := unorder z.h r.vals
  ⟨z.x,z.y,r.heading,write m z.low z.x v.c v.d,write m z.high z.x v.b v.a,
   z.below,z.above,Nat.add z.clock r.moves,z.ok⟩

def paint (m reset : Nat) (z : Grid) : Grid :=
  place m z (sweep reset z.h (order z.h (corners m z)))

def top : List Nat → Nat
  | [] => 0
  | a::_ => a

def pop : List Nat → List Nat
  | [] => []
  | _::l => l

def hop (z : Grid) : Grid :=
  match z.h with
  | .north => ⟨Nat.succ z.x,z.y+1,.east,z.high,top z.above,z.low::z.below,pop z.above,
               Nat.succ z.clock,z.ok⟩
  | .west => ⟨Nat.pred z.x,z.y+1,.north,z.high,top z.above,z.low::z.below,pop z.above,
              Nat.succ z.clock,z.ok && Nat.ble 1 z.x⟩
  | .south => ⟨Nat.pred z.x,z.y-1,.west,top z.below,z.low,pop z.below,z.high::z.above,
               Nat.succ z.clock,z.ok && Nat.ble 1 z.x⟩
  | .east => ⟨Nat.succ z.x,z.y-1,.south,top z.below,z.low,pop z.below,z.high::z.above,
              Nat.succ z.clock,z.ok⟩

def advance (m : Nat) (z : Grid) : Grid := hop (paint m (Nat.succ m) z)
def finish (m : Nat) (z : Grid) : Grid := paint m 0 z

def iterate (m : Nat) : Nat → Grid → Grid
  | 0, z => z
  | i+1, z => iterate m i (advance m z)

end TurmiteLean.Highways.SingleRight.KernelMachine
