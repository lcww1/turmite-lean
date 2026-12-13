import TurmiteLean.Highways.SingleRight.Classification

/-!
Read the independent verifier's output. Its sparse projection retains
all nonzero cells with local x ≥ -5 and -6 ≤ y-x ≤ 6. This contains
both protected regions. No assumption is made about the rest of the tape.
-/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

def side (h : Nat) : Side :=
  if h == 0 then .north else if h == 1 then .east else
    if h == 2 then .south else .west

def number (s : String) : IO Nat := do
  let some n := s.toNat? | throw (IO.userError s!"Bad natural {s}")
  return n

def integer (s : String) : IO Int := do
  let some n := s.toInt? | throw (IO.userError s!"Bad integer {s}")
  return n

def readProjection (F : Frame) (n : Nat) (data : List String) : IO (Tape × List Cell) := do
  let v := data.toArray
  unless v.size % 3 == 0 do throw (IO.userError "Truncated projection")
  let mut f : Tape := fun _ => 0
  let mut support := []
  for i in [0:v.size:3] do
    let x ← integer v[i]!
    let y ← integer v[i+1]!
    let c ← number v[i+2]!
    let p := F.place (x,y)
    unless 0 < c && c < n && f p == 0 do throw (IO.userError "Duplicate or invalid colour")
    support := p :: support
    f := put f p c
  return (f,support)

def validateRow (row line : String) : IO Nat := do
  let [len,code,t,r,x,y,h,a,b,c,A,B,C,p,dx,dy] := row.splitOn ","
    | throw (IO.userError "Invalid catalogue row")
  let n ← number len
  let bad := IO.userError s!"Invalid data or failed entrance at n={n}"
  let family ← number code
  let m := n-2
  let time ← number t
  let rights ← number r
  let dir ← number h
  let drift := (← integer dx, ← integer dy)
  let base := (← integer x, ← integer y)
  let [a,b,c,A,B,C] ← [a,b,c,A,B,C].mapM number | throw bad
  let second := Compression.exceptional n
  unless family == (if second then 29 else 21) && dir < 4 && rights < time &&
      (← number p) == Compression.predicted n do throw bad
  let F : Frame := ⟨base,side ((dir + (if second then 3 else 1))%4)⟩
  unless twice F.unit == drift do throw bad
  let key :: data := line.splitOn " " | throw bad
  unless key == len do throw bad
  let (tape,support) ← readProjection F n data
  let s : State := ⟨base,side dir,tape⟩
  if second then
    if h : a+A+3 = m ∧ b+B+2 = m ∧ c+C = m then
      let d : Second.Split m := ⟨a,b,c,A,B,C,h.1,h.2.1,h.2.2⟩
      unless Second.checkEntry d F s support do throw bad
    else throw bad
  else
    if h : a+A = m ∧ b+B+2 = m ∧ c+C+4 = m then
      let d : Split m := ⟨a,b,c,A,B,C,h.1,h.2.1,h.2.2⟩
      unless (a != A || b != B || c != C) && checkEntry d F s support do throw bad
    else throw bad
  return family

def main (args : List String) : IO Unit := do
  let [csv,path] := args | throw (IO.userError "Expected entrances.csv and sorted projections")
  let rows ← IO.FS.lines csv
  let projections ← IO.FS.lines path
  unless rows.size == 684 && projections.size == 683 do throw (IO.userError "Incomplete coverage")
  let mut count := 0
  for i in [0:683] do
    unless projections[i]!.startsWith s!"{i+7} " do throw (IO.userError "Missing or duplicate n")
    if (← validateRow rows[i+1]! projections[i]!) == 29 then
      count := count + 1
      IO.println s!"n={i+7} second entrance passed"
  IO.println s!"All 683 blank projections passed. {683-count} first, {count} second."
