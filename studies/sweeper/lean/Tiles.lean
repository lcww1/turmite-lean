import L4Data
open Sweeper

def trace (f : IO.FS.Handle) (q : Nat) (name : String) (r : Int) (len : Nat) (start : St) : IO Unit := do
  let mut s := start
  for i in [:len] do
    let some c := cell? s.g s.x s.y | throw (IO.userError "bad read")
    f.putStrLn s!"{q},{name},{i},{s.x},{s.y-r},{s.h},{c}"
    let some s' := step s | throw (IO.userError "outside")
    s := s'

def writeTiles : IO Unit := do
  let f ← IO.FS.Handle.mk "tiles.csv" .write
  f.putStrLn "phase,stage,offset,x,z,h,c"
  trace f 0 "start" 43 387 ({ g := List.replicate 14 blank ++ top0 ++ [bulk0], x := 0, y := 20, h := 3 } : St)
  trace f 0 "down" 0 20 ({ g := [A0, bulk0, bulk0], x := -1, y := 1, h := 2 } : St)
  trace f 0 "bottom" 0 216 ({ g := [A0, bulk0] ++ bottom0 ++ List.replicate 14 blank, x := -1, y := 1, h := 2 } : St)
  trace f 0 "up" 0 4 ({ g := rp0 ++ [Ap0], x := 1, y := 1, h := 0 } : St)
  trace f 0 "finish" 43 355 ({ g := U0 ++ [Ap0], x := 1, y := 42, h := 0 } : St)
  trace f 1 "start" 44 383 ({ g := List.replicate 14 blank ++ top1 ++ [bulk1], x := 0, y := 21, h := 3 } : St)
  trace f 1 "down" 0 20 ({ g := [A1, bulk1, bulk1], x := -1, y := 1, h := 2 } : St)
  trace f 1 "bottom" 0 216 ({ g := [A1, bulk1] ++ bottom1 ++ List.replicate 14 blank, x := -1, y := 1, h := 2 } : St)
  trace f 1 "up" 0 4 ({ g := rp1 ++ [Ap1], x := 1, y := 1, h := 0 } : St)
  trace f 1 "finish" 44 483 ({ g := U1 ++ [Ap1], x := 1, y := 43, h := 0 } : St)
  trace f 2 "start" 43 383 ({ g := List.replicate 14 blank ++ top2 ++ [bulk2], x := 0, y := 20, h := 3 } : St)
  trace f 2 "down" 0 20 ({ g := [A2, bulk2, bulk2], x := -1, y := 1, h := 2 } : St)
  trace f 2 "bottom" 0 216 ({ g := [A2, bulk2] ++ bottom2 ++ List.replicate 14 blank, x := -1, y := 1, h := 2 } : St)
  trace f 2 "up" 0 4 ({ g := rp2 ++ [Ap2], x := 1, y := 1, h := 0 } : St)
  trace f 2 "finish" 43 323 ({ g := U2 ++ [Ap2], x := 1, y := 42, h := 0 } : St)

#eval writeTiles
