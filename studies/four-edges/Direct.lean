import Times

/- A pure, bounded replay. Each byte holds the low and high nibble of
neighbouring cells. Coordinates are biased into nonnegative offsets.
No foreign calls, imported snapshots or initial annotations. -/
namespace TurmiteLean.Highways.Islands.Edge.Direct

def width : Nat := 49438
def bytes : Nat := 4886402482

def fill : Nat → ByteArray → ByteArray
  | 0, a => a
  | n+1, a => fill n (a.push 0)

structure Frame where
  x : UInt64
  y : UInt64
  d : UInt8
  a : ByteArray

def seed (size : Nat) : Frame :=
  ⟨49444,49418,0,fill size (ByteArray.emptyWithCapacity size)⟩

@[inline] def nib (b : UInt8) (k : UInt64) : UInt8 :=
  (b >>> ((k.toUInt8 % 2)*4)) % 16

@[inline] def writeNib (b c : UInt8) (k : UInt64) : UInt8 :=
  b ^^^ ((c ^^^ ((c+1)%16)) <<< ((k.toUInt8 % 2)*4))

@[inline] def turn (c d : UInt8) : UInt8 :=
  (d + (if (((0xB07E : UInt16) >>> c.toUInt16) % 2) == 1 then 1 else 3))%4

@[inline] def nextX (x : UInt64) (d : UInt8) :=
  if d==1 then x+1 else if d==3 then x-1 else x

@[inline] def nextY (y : UInt64) (d : UInt8) :=
  if d==0 then y+1 else if d==2 then y-1 else y

@[inline] def index (x y : UInt64) : Nat := (49438*y+x/2).toNat

@[inline] def prior (x y : UInt64) : Bool :=
  2 ≤ x && x ≤ 98872 && 2 ≤ y && y ≤ 98836

@[inline] def allowed (x y : UInt64) : Bool :=
  0 < x && x < 98875 && 0 < y && y < 98838

/-- The hot loop. No intermediate board or trace is retained. -/
def run : Nat → UInt64 → UInt64 → UInt8 → ByteArray → Option Frame
  | 0,x,y,d,a => some ⟨x,y,d,a⟩
  | n+1,x,y,d,a =>
    if prior x y then
      let i := index x y
      let b := a[i]!
      let c := nib b x
      let t := turn c d
      run n (nextX x t) (nextY y t) t (a.set! i (writeNib b c x))
    else none

def advance (n : Nat) (p : Frame) := run n p.x p.y p.d p.a

def loc (p : Frame) : Cell := ((p.x.toNat : Int)-49444,(p.y.toNat : Int)-49418)
def aim (d : UInt8) : Cell :=
  if d==0 then (0,1) else if d==1 then (1,0) else if d==2 then (0,-1) else (-1,0)
def pose (p : Frame) : StripMotion.Pose := ⟨loc p,aim p.d⟩

def inside (z : Cell) : Prop :=
  -49444≤z.1 ∧ z.1≤49431 ∧ -49418≤z.2 ∧ z.2≤49420
instance (z : Cell) : Decidable (inside z) := by unfold inside; infer_instance

def paint (a : ByteArray) (z : Cell) : Nat :=
  if inside z then
    let x := (z.1+49444).toNat.toUInt64
    let y := (z.2+49418).toNat.toUInt64
    (nib (a[index x y]!) x).toNat
  else 0

def one (p : Frame) : Frame :=
  let b := p.a[index p.x p.y]!
  let c := nib b p.x
  let t := turn c p.d
  ⟨nextX p.x t,nextY p.y t,t,p.a.set! (index p.x p.y) (writeNib b c p.x)⟩

def trail : Nat → Frame → Array StripMotion.Pose → Option (Frame × Array StripMotion.Pose)
  | 0,p,v => some (p,v.push (pose p))
  | n+1,p,v =>
    if allowed p.x p.y then
      -- Observe first so the update can take unique ownership of the board.
      let old := pose p
      let poses := v.push old
      trail n (one p) poses
    else none

def observe (p : Frame) : Option Trace := do
  let (q,v) ← trail (proposal.stop-proposal.start) p #[]
  return ⟨fun i => v[i-proposal.start]?.getD (pose p),paint p.a,paint q.a⟩

def markers (v : Trace) (s : Side) (t : Nat) (r : Int) :=
  (decide (level s (v.atTime t).loc=r)) &&
  Lap.every (fun i =>
    let j := proposal.start+i
    decide (level s (v.atTime j).loc ≤ if j<t then r-1 else r))
    (proposal.stop-proposal.start)

def assess (v : Trace) :=
  proposal.check v &&
  markers v .east 99998365041 49429 &&
  markers v .north 99998599394 49419 &&
  markers v .west 99998760589 49443 &&
  markers v .south 99998997638 49417

def bank (p : Frame) : Option Frame := do
  let a ← advance 99997574127 p
  guard (level .east (loc a) == 49428)
  let b ← advance (99997808476-99997574127) a
  guard (level .north (loc b) == 49418)
  let c ← advance (99997969667-99997808476) b
  guard (level .west (loc c) == 49442)
  let d ← advance (99998206712-99997969667) c
  guard (level .south (loc d) == 49416)
  advance (proposal.start-99998206712) d

def test (size : Nat) : Bool :=
  match bank (seed size) with
  | none => false
  | some p =>
    match observe p with
    | none => false
    | some v => assess v

end TurmiteLean.Highways.Islands.Edge.Direct
