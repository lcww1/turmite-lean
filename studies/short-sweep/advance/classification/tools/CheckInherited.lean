import Lake.Build.Trace

open Lake
open System

def main (args : List String) : IO Unit := do
  let [repo, cache, manifest] := args | throw (IO.userError "source, mirror and manifest arguments required")
  let rows := ((← IO.FS.readFile manifest).splitOn "\n").drop 1
  let mut checked := 0
  for row in rows do
    if row == "" then continue
    let [name, _, text, object, _, _] := row.splitOn "," | throw (IO.userError "unexpected manifest")
    let stem := name.replace "." "/"
    let src := FilePath.mk repo / (stem ++ ".lean")
    let art := FilePath.mk cache / (stem ++ ".olean")
    let hs ← computeTextFileHash src
    unless hs.hex == text do throw (IO.userError s!"source hash mismatch at {name}, {hs.hex} expected {text}")
    let ho ← computeBinFileHash art
    unless ho.hex == object do throw (IO.userError s!"object hash mismatch at {name}, {ho.hex} expected {object}")
    checked := checked+1
    if checked % 50 == 0 then IO.println s!"matched {checked} source and object pairs"
  IO.println s!"Matched all {checked} source and object pairs"
