import TurmiteLean.Phase2.All
import Lean

-- Include the old namespace too, to check preservation in the extended environment.
open Lean Elab Command in
run_cmd do
  let names := (← getEnv).constants.toList.map Prod.fst |>.filter (fun n => (`TurmiteLean).isPrefixOf n)
  let names := names.toArray.qsort (fun a b => a.toString < b.toString)
  for name in names do
    let used ← collectAxioms name
    if used.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      let dependencies := String.intercalate ", " (used.qsort Name.lt |>.map Name.toString |>.toList)
      logInfo m!"'{name}' depends on axioms: [{dependencies}]"
