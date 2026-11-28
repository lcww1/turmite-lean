import TurmiteLean.Highways.PlateauTerminalSliding.Terminal
import Lean

-- Kernel dependency audit of every constant whose defining module is one of the plateau terminal-sliding modules under
-- TurmiteLean/Highways/PlateauTerminalSliding, private and generated auxiliary constants included. Any axiom-level (unproved)
-- declaration in those modules aborts the audit.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let inPlateauTerminalSliding (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let names := env.constants.toList.map Prod.fst |>.filter inPlateauTerminalSliding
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
