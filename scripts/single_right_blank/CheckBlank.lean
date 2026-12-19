import TurmiteLean.Highways.SingleRight.SecondHighway

/-!
Independent executable replay. This is a computation, not a proof tactic.
Each counter stores twice the constant term plus the slope (0 or 1).
At the symbolic length n = 690+k it represents the number of L departures
remaining before an R, as an affine function of the arbitrary natural k.
-/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def width : Nat := 4096
def centre : Nat := width / 2
def indexCell (p : Nat) : Cell :=
  (Int.ofNat (p % width) - centre, Int.ofNat (p / width) - centre)

@[inline] def move (p h : Nat) : Nat :=
  if h == 0 then p + width else if h == 1 then p + 1 else
    if h == 2 then p - width else p - 1

def direction (h : Nat) : Side :=
  if h == 0 then .north else if h == 1 then .east else
    if h == 2 then .south else .west

structure Snapshot where
  p : Nat
  h : Nat
  tape : Array Nat
  slope : Nat
  rights : Nat

def replay (n slope target : Nat) : IO Snapshot := do
  let m := n-2
  let mut tape := Array.replicate (width*width) (2*m+slope)
  let mut p := centre * width + centre
  let mut h := 0
  let mut t := 0
  let mut dt := 0
  let mut r := 0
  repeat
    if p % width == 0 || p % width == width-1 || p < width || p >= width*(width-1) then
      throw (IO.userError "Insufficient replay window")
    let p1 := move p ((h+3)%4)
    let p2 := move p1 ((h+2)%4)
    let p3 := move p2 ((h+1)%4)
    let a := tape[p]!
    let b := tape[p1]!
    let c := tape[p2]!
    let d := tape[p3]!
    -- Independent minima. Failure to attain both at the same earliest
    -- corner means the affine prefix has not been established.
    let laps := min (min (a/2) (b/2)) (min (c/2) (d/2))
    let gain := (a &&& b &&& c &&& d) % 2
    let q := 2*laps + gain
    tape := tape.set! p (a-q)
    tape := tape.set! p1 (b-q)
    tape := tape.set! p2 (c-q)
    tape := tape.set! p3 (d-q)
    t := t + 4*laps
    dt := dt + 4*gain
    for _ in [0:3] do
      let v := tape[p]!
      if v/2 == 0 then break
      tape := tape.set! p (v-2)
      h := (h+3)%4
      p := move p h
      t := t+1
    if tape[p]! != 0 then throw (IO.userError s!"No uniform right turn at {r}")
    if t == target then return ⟨p,h,tape,dt,r⟩
    if t > target then throw (IO.userError s!"Target is not a right turn at {target}")
    tape := tape.set! p (2*(n-1)+slope)
    h := (h+1)%4
    p := move p h
    t := t+1
    r := r+1
  throw (IO.userError "Unreachable")

def decode (m packed k : Nat) : Nat :=
  let distance := packed / 2 + (packed % 2)*k
  if distance == m+1 then m+1 else m-distance

def Snapshot.physical (s : Snapshot) (m k : Nat) : State :=
  ⟨indexCell s.p, direction s.h, fun z =>
    let x := z.1 + centre
    let y := z.2 + centre
    if 0 ≤ x ∧ x < width ∧ 0 ≤ y ∧ y < width then
      decode m s.tape[y.toNat * width + x.toNat]! k
    else 0⟩

-- Every cell whose packed value differs from blank. Extra zeros are harmless.
def Snapshot.cover (s : Snapshot) (initial : Nat) : List Cell := Id.run do
  let mut cells := []
  for i in [0:s.tape.size] do
    if s.tape[i]! != initial then cells := indexCell i :: cells
  return cells

def exceptionCase {m : Nat} (d : Second.Split m) (F : Frame) (t : Nat) : IO Unit := do
  let s ← replay (m+2) 0 t
  let cover := s.cover (2*m)
  unless Second.checkEntry d F (s.physical m 0) cover do
    throw (IO.userError s!"Failed entrance at n={m+2} t={t}")
  IO.println s!"n={m+2} t={t} R={s.rights} head={repr (indexCell s.p)} h={s.h} support={cover.length} second OK"

def tailCase : IO Unit := do
  let s ← replay 690 1 47448890655
  let cover := s.cover (2*688+1)
  unless s.slope == 68768320 && s.rights == 68214400 do
    throw (IO.userError "Affine clock mismatch")
  for k in [0:2] do
    let m := 688+k
    let d : Split m := ⟨2,0,684+k,686+k,686+k,0,by omega,by omega,by omega⟩
    unless checkEntry d ⟨(-486,-9),.south⟩ (s.physical m k) cover do
      throw (IO.userError s!"Affine entrance mismatch at k={k}")
  IO.println s!"n=690+k t=47448890655+{s.slope}k R={s.rights} head={repr (indexCell s.p)} h={s.h} affine OK"

def main : IO Unit := do
  exceptionCase (m := 63) ⟨60,58,3,0,3,60,rfl,rfl,rfl⟩ ⟨(-55,281),.west⟩ 535619822
  exceptionCase (m := 141) ⟨0,138,140,138,1,1,rfl,rfl,rfl⟩ ⟨(614,502),.east⟩ 12885009212
  exceptionCase (m := 281) ⟨275,0,281,3,279,0,rfl,rfl,rfl⟩ ⟨(-745,252),.south⟩ 52119439389
  tailCase
