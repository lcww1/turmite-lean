import PlaneForever
open Sweeper

#print axioms Sweeper.forever
#eval clockQ 1 1
#eval tsum 1 1 106
#eval asum 1 106

def dumpWindow (q n : Nat) : IO Unit := do
  let w := initQ q n
  let file ← IO.FS.Handle.mk s!"q{q}-n{n}.txt" .write
  file.putStrLn s!"{w.x} {w.y} {w.h} {w.g.length}"
  for row in w.g do
    file.putStrLn (String.join (row.map toString))

#eval dumpWindow 0 0
#eval dumpWindow 2 107
