import TurmiteLean.Highways.PlateauTerminalSliding.Terminal
import Lean

-- The encoding of the identity stream written below: a name is the number of its components followed, root first, by
-- `/s:` and the lower-case hexadecimal of the UTF-8 bytes of each string component or `/n:` and the decimal of each
-- numeric one (`0` alone is the anonymous name), so that no character of a name can reach a separator of the stream.
def kernelIdentityHex (s : String) : String :=
  String.join (s.toUTF8.data.toList.map fun b =>
    String.ofList (if b.toNat < 16 then '0' :: Nat.toDigits 16 b.toNat else Nat.toDigits 16 b.toNat))

def kernelIdentityComponents : Lean.Name -> List String
  | .anonymous => []
  | .str p s => kernelIdentityComponents p ++ ["s:" ++ kernelIdentityHex s]
  | .num p n => kernelIdentityComponents p ++ ["n:" ++ toString n]

def kernelIdentity (n : Lean.Name) : String :=
  String.intercalate "/" (toString (kernelIdentityComponents n).length :: kernelIdentityComponents n)

-- Kernel dependency audit of every constant whose defining module is one of the plateau terminal-sliding modules under
-- TurmiteLean/Highways/PlateauTerminalSliding, private and generated auxiliary constants included. Any axiom-level (unproved)
-- declaration in those modules aborts the audit.
-- One traversal, in the order of Name.toString with Name.lt deciding between different names that print alike, builds
-- each record's text once and logs exactly that text (the human-readable transcript: lean prints it with one LF) and,
-- when TURMITE_LEAN_KERNEL_IDENTITIES names a file, writes there the identity stream that scripts/verify_parity.sh
-- checks: `turmite-lean-kernel-identities 1 plateau_terminal_sliding N`, then for i = 0 ... N-1 the record
-- `D i NAME d DEP_1 ... DEP_d TEXT` (the declaration, the d dependencies that collectAxioms returned, sorted by
-- Name.lt, and the lower-case hexadecimal of the UTF-8 bytes of the record's text), then `end N SUM_d SUM_TEXT_BYTES`.
-- Beyond the abort above, this script judges nothing: the verifier checks the stream, every identity and the
-- transcript's bytes.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let inPlateauTerminalSliding (n : Name) : Bool :=
    match env.getModuleIdxFor? n with
    | some idx => (`TurmiteLean.Highways.PlateauTerminalSliding).isPrefixOf env.header.moduleNames[idx.toNat]!
    | none => false
  let names := env.constants.toList.map Prod.fst |>.filter inPlateauTerminalSliding
  let names := names.toArray.qsort (fun a b => decide (a.toString < b.toString) || (a.toString == b.toString && Name.lt a b))
  let mut records : Array String := #[]
  let mut dependencyTotal := 0
  let mut textTotal := 0
  for name in names do
    if let some (.axiomInfo _) := env.find? name then
      throwError "Unproved project declaration: {name}"
    let used ← collectAxioms name
    let used := used.qsort Name.lt
    let text := if used.isEmpty then "'" ++ name.toString ++ "' does not depend on any axioms"
      else "'" ++ name.toString ++ "' depends on axioms: [" ++ String.intercalate ", " (used.map Name.toString).toList ++ "]"
    logInfo text
    records := records.push (String.intercalate " " (["D", toString records.size, kernelIdentity name,
      toString used.size] ++ (used.map kernelIdentity).toList ++ [kernelIdentityHex text]))
    dependencyTotal := dependencyTotal + used.size
    textTotal := textTotal + text.toUTF8.size
  if let some path ← IO.getEnv "TURMITE_LEAN_KERNEL_IDENTITIES" then
    IO.FS.writeFile path (String.intercalate "\n" ([s!"turmite-lean-kernel-identities 1 plateau_terminal_sliding {records.size}"]
      ++ records.toList ++ [s!"end {records.size} {dependencyTotal} {textTotal}"]) ++ "\n")
