import TurmiteLean.Parity.All
import Lean

-- Kernel dependency audit of every declaration of the parity-certificate milestone, including generated
-- auxiliary constants. Any axiom-level (unproved) project declaration aborts the audit.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let names := env.constants.toList.map Prod.fst |>.filter (fun n => (`TurmiteLean.Parity).isPrefixOf n)
  let names := names.toArray.qsort (fun a b => a.toString < b.toString)
  for name in names do
    if let some (.axiomInfo _) := env.find? name then
      throwError "Unproved project declaration: {name}"
    let used ← collectAxioms name
    if used.isEmpty then
      logInfo m!"'{name}' does not depend on any axioms"
    else
      let dependencies := String.intercalate ", " (used.qsort Name.lt |>.map Name.toString |>.toList)
      logInfo m!"'{name}' depends on axioms: [{dependencies}]"
