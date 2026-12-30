import Lean
import EvenDilation

/- Read the imported environment. This check is separate from the theorem modules. -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`EvenDilation).isPrefixOf mod do continue
    for ci in data.constants do
      let n := ci.name
      if n.isInternal then continue
      match ci with
      | .thmInfo _ | .defnInfo _ | .opaqueInfo _ | .axiomInfo _ =>
        if (← findDeclarationRanges? n).isSome then
          let tag := match ci with
            | .thmInfo _ => if env.isProjectionFn n then "projection " else "theorem "
            | _ => "other "
          names := names.push (tag ++ n.toString)
      | _ => pure ()
  for n in names.qsort (· < ·) do IO.println n
