import Lean.Data.Json
import TurmiteLean.Highways.SingleRight.Theorem

/-!
Offline comparison against the v1.8.0 physical CSV traces. Each fixed
anchor is a departure already in that file. Only the wrapped rows
advance by the published signed drift. No phase or symmetry search.

With --seeds, print physical input and output states for independent
endpoint checks of the short rules. This script is outside the proof.
-/

open TurmiteLean TurmiteLean.Highways TurmiteLean.Highways.SingleRight

structure Sample where
  m : Nat
  split : Split m
  phase : Nat
  frame : Frame
  drift : Cell

def samples : List Sample := [
  ⟨5, ⟨4,1,0,1,2,1,rfl,rfl,rfl⟩, 17, ⟨(209,998),.north⟩, (2,2)⟩,
  ⟨6, ⟨0,0,2,6,4,0,rfl,rfl,rfl⟩, 126, ⟨(-1008,913),.south⟩, (-2,-2)⟩,
  ⟨7, ⟨7,1,3,0,4,0,rfl,rfl,rfl⟩, 10, ⟨(-311,567),.west⟩, (-2,2)⟩,
  ⟨8, ⟨8,6,4,0,0,0,rfl,rfl,rfl⟩, 118, ⟨(-815,105),.west⟩, (-2,2)⟩,
  ⟨9, ⟨0,7,2,9,0,3,rfl,rfl,rfl⟩, 2, ⟨(-108,-189),.south⟩, (-2,-2)⟩,
  ⟨10, twelve, 1, ⟨(172,713),.north⟩, (2,2)⟩,
  ⟨11, ⟨1,8,7,10,1,0,rfl,rfl,rfl⟩, 162, ⟨(19,-43),.east⟩, (2,-2)⟩,
  ⟨12, ⟨1,1,0,11,9,8,rfl,rfl,rfl⟩, 2, ⟨(-36,-378),.east⟩, (2,-2)⟩,
  ⟨13, ⟨13,8,8,0,3,1,rfl,rfl,rfl⟩, 2, ⟨(471,382),.north⟩, (2,2)⟩,
  ⟨14, ⟨14,0,0,0,12,10,rfl,rfl,rfl⟩, 2, ⟨(170,1297),.north⟩, (2,2)⟩]

def letters (m : Nat) := String.ofList (List.replicate m 'L') ++ "RL"

def headingNumber : Side → Nat
  | .north => 0 | .east => 1 | .south => 2 | .west => 3

def compareTrace (dir : System.FilePath) (a : Sample) : IO Nat := do
  let name := letters a.m
  let rows ← IO.FS.lines (dir / (name ++ ".csv"))
  let p := 56*(a.m+2)-52
  unless rows.size = p+1 && rows[0]? == some "phase,x,y,incoming_heading,read" do
    throw (IO.userError s!"{name} bad row count or header")
  unless a.drift == twice a.frame.unit do throw (IO.userError s!"{name} drift mismatch")
  let mut state := seed a.split
  for j in [0:p+1] do
    let phase := (j + a.phase) % p
    let (x,y) := a.frame.place state.cell
    let (dx,dy) := if p ≤ j + a.phase then a.drift else (0,0)
    let h := headingNumber (a.frame.dir state.heading)
    let row := s!"{phase},{x-dx},{y-dy},{h},{state.read}"
    unless rows[phase+1]? == some row do
      throw (IO.userError s!"{name} expected {rows[phase+1]?}, got {row}")
    state := step (word a.m) state
  IO.println s!"{name}  {p} departures + translated endpoint OK"
  return p

def stateJson (m t : Nat) (s : State) (cells : List Cell) : String :=
  let cells := cells.filterMap fun p =>
    let c := s.symbols p
    if c = 0 then none else some s!"[{p.1},{p.2},{c}]"
  let head := s!"[{s.cell.1},{s.cell.2},{headingNumber s.heading},1]"
  "{\"format\":\"turmite-golly-state-v1\",\"rule\":\"" ++ letters m ++
    "\",\"step\":" ++ toString t ++ ",\"head\":" ++ head ++
    ",\"cells\":[" ++ String.intercalate "," cells ++ "]}"

def emitPair {m : Nat} (d : Split m) (k : Nat) : IO Unit := do
  let mut state := seed d
  let mut cells := patch
  IO.println (stateJson m 0 state cells)
  for _ in [0:k] do
    if !cells.contains state.cell then cells := state.cell :: cells
    state := step (word m) state
  IO.println (stateJson m k state cells)

/-- Treat the published 65 × 65 crop as an independent finite seed.
This checks a nontrivial entrance without asserting a complete blank replay. -/
def checkCrop (file : System.FilePath) : IO Unit := do
  let json ← IO.ofExcept (Lean.Json.parse (← IO.FS.readFile file))
  let rule : String ← IO.ofExcept (json.getObjValAs? String "rule")
  let head ← IO.ofExcept (json.getObjValAs? (List Int) "head")
  let clock ← IO.ofExcept (json.getObjValAs? Nat "step")
  let cells ← IO.ofExcept (json.getObjValAs? (List (List Int)) "cells")
  unless rule == "LLLLLLRL" && head == [-1005,911,0,1] && clock == 5731780242 do
    throw (IO.userError "Expected the atlas eight-letter Golly seed")
  let mut cover : List Cell := []
  let mut tape : Tape := fun _ => 0
  for row in cells do
    let [x,y,c] := row | throw (IO.userError "Bad cell")
    unless 0 < c && c < 8 && tape (x,y) == 0 do throw (IO.userError "Bad colour or duplicate")
    tape := put tape (x,y) c.toNat
    cover := (x,y) :: cover
  let mut state : State := ⟨(-1005,911),.north,tape⟩
  for _ in [0:297] do
    cover := state.cell :: cover
    state := step (word 6) state
  let F : Frame := ⟨(-1008,913),.south⟩
  let d : Split 6 := ⟨0,0,2,6,4,0,rfl,rfl,rfl⟩
  unless checkEntry d F state cover do throw (IO.userError "Crop did not enter")
  -- A single obstruction far ahead must invalidate the same check.
  let z := F.place (100,100)
  let altered := {state with symbols := put state.symbols z 1}
  if checkEntry d F altered (z :: cover) then throw (IO.userError "Missed obstruction")
  IO.println "Eight-letter crop entered after 297 steps. Obstructed control rejected."

def main (args : List String) : IO Unit := do
  match args with
  | ["--crop", file] => checkCrop file
  | ["--seeds"] =>
    for a in samples.take 2 do
      emitPair a.split (56*(a.m+2)-52)
    emitPair (equalShares 6 (by decide) rfl) 198
  | [dir] =>
    let mut total := 0
    for a in samples do total := total + (← compareTrace dir a)
    IO.println s!"{total} departure rows matched"
  | _ => throw (IO.userError "Expected a trace directory, --crop FILE or --seeds")
