import Lean
import MirrorProbability
import Companion
import GridComparison

/- Read the imported environment. This check is separate from the theorem modules. -/
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  -- Positive control for the absence check in Standalone.lean.
  unless env.header.moduleNames.contains `GridComparison do throwError "comparison missing"
  for n in [`TurmiteLean.Redraw.Probability.Harris,
            `TurmiteLean.Redraw.Probability.Square.Nonpercolation,
            `TurmiteLean.Redraw.Probability.Square.recurrence_on_grid] do
    unless env.contains n do throwError "missing comparison declaration {n}"
  let mut names := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless ((`MirrorProbability).isPrefixOf mod || (`Companion).isPrefixOf mod || mod == `GridComparison) do continue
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

