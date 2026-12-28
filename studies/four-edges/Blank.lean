import Direct
open TurmiteLean.Highways.Islands.Edge.Direct
def main (args : List String) : IO Unit := do
  let cap := args.headD "0" |>.toNat!
  if cap != bytes then throw (IO.userError "expected 4886402482 bytes")
  if let some s := args[1]? then
    let n := s.toNat!
    let p := seed cap
    let t ← IO.monoMsNow
    let some q := advance n p | throw (IO.userError "left earlier box")
    let fin ← IO.monoMsNow
    IO.println s!"{n} head {repr (pose q)}, elapsed {fin-t} ms, bytes {q.a.size}"
  else
    let ok := test cap
    IO.println s!"Direct.test {cap} = {ok}"
    unless ok do throw (IO.userError "rejected")
