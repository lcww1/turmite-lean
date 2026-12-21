import Scan
open Sweeper.Memory.Affine.Census
def output : IO Unit := do
  for q in [:3] do
    let x := recovered q
    IO.println s!"{q} {x.length}"
    let file ← IO.FS.Handle.mk s!"Recover{q}.lean" .write
    file.putStrLn s!"import Scan\nnamespace Sweeper.Memory.Affine.Census\nset_option maxRecDepth 300000\nset_option maxHeartbeats 200000000"
    file.putStrLn s!"def long{q} : List Arc := ["
    let l := x.map fun a => s!"  ⟨⟨{a.l.s},{a.l.c}⟩,⟨{a.r.s},{a.r.c}⟩⟩"
    file.putStrLn (String.intercalate ",\n" l ++ "]")
    file.putStrLn s!"theorem fromWalk{q} : recovered {q} = long{q} := by decide +kernel"
    file.putStrLn "end Sweeper.Memory.Affine.Census"
#eval output
