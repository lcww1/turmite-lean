import TurmiteLean.Highways.PlateauFirstContactVisitCount.VisitCount
import TurmiteLean.Highways.PlateauFirstContactVisitCount.ShortestGap
import Lean

-- The encoding of the identity stream written below: a name is the number of its components followed, root first, by
-- `/s:` and the lower-case hexadecimal of the UTF-8 bytes of each string component or `/n:` and the decimal of each
-- numeric one (`0` alone is the anonymous name), so that no character of a name can reach a separator of the stream.
-- The three helpers are taken unchanged from scripts/plateau_south_support_side/KernelAudit.lean.
def kernelIdentityHex (s : String) : String :=
  String.join (s.toUTF8.data.toList.map fun b =>
    String.ofList (if b.toNat < 16 then '0' :: Nat.toDigits 16 b.toNat else Nat.toDigits 16 b.toNat))

def kernelIdentityComponents : Lean.Name -> List String
  | .anonymous => []
  | .str p s => kernelIdentityComponents p ++ ["s:" ++ kernelIdentityHex s]
  | .num p n => kernelIdentityComponents p ++ ["n:" ++ toString n]

def kernelIdentity (n : Lean.Name) : String :=
  String.intercalate "/" (toString (kernelIdentityComponents n).length :: kernelIdentityComponents n)

-- Kernel dependency audit of every constant whose defining module has the prefix
-- TurmiteLean.Highways.PlateauFirstContactVisitCount (the plateau first-contact-visit-count modules under
-- TurmiteLean/Highways/PlateauFirstContactVisitCount), private and generated auxiliary constants included. Membership is
-- decided by the defining module (`env.getModuleIdxFor?`), never by the spelling of a name. Any axiom-level (unproved)
-- declaration in those modules aborts the audit.
-- One traversal, in the order of Name.toString with Name.lt deciding between different names that print alike (the
-- order of the terminal-sliding model), builds each record's text once and logs exactly that text (the human-readable
-- transcript: lean prints it with one LF) and writes, when the environment variables name files:
-- * TURMITE_LEAN_KERNEL_IDENTITIES: the identity stream `turmite-lean-kernel-identities 1 plateau_first_contact_visit_count N`,
--   then for i = 0 ... N-1 the record `D i NAME d DEP_1 ... DEP_d TEXT` (the declaration, the d dependencies that
--   collectAxioms returned, sorted by Name.lt, and the lower-case hexadecimal of the UTF-8 bytes of the record's
--   text), then `end N SUM_d SUM_TEXT_BYTES`;
-- * TURMITE_LEAN_KERNEL_DECLARATIONS: the declarations table `turmite-lean-kernel-declarations 1 plateau_first_contact_visit_count N`,
--   then for i = 0 ... N-1 the row `I i KIND MODULE NAME` (KIND one of thm, def, opaque, quot, inductive, ctor, rec;
--   MODULE the defining module and NAME the declaration, both encoded as names of the stream), then `end N`.
-- Beyond the abort above, this script judges nothing: scripts/plateau_first_contact_visit_count/check_outputs.py checks the
-- stream, the table, every identity and the transcript's bytes.
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let definingModule? (n : Name) : Option Name :=
    match env.getModuleIdxFor? n with
    | some idx => some env.header.moduleNames[idx.toNat]!
    | none => none
  let inPlateauFirstContactVisitCount (n : Name) : Bool :=
    match definingModule? n with
    | some m => (`TurmiteLean.Highways.PlateauFirstContactVisitCount).isPrefixOf m
    | none => false
  let names := env.constants.toList.map Prod.fst |>.filter inPlateauFirstContactVisitCount
  let names := names.toArray.qsort (fun a b => decide (a.toString < b.toString) || (a.toString == b.toString && Name.lt a b))
  let mut records : Array String := #[]
  let mut rows : Array String := #[]
  let mut dependencyTotal := 0
  let mut textTotal := 0
  for name in names do
    let kind ← match env.find? name with
      | some (.thmInfo _) => pure "thm"
      | some (.defnInfo _) => pure "def"
      | some (.opaqueInfo _) => pure "opaque"
      | some (.quotInfo _) => pure "quot"
      | some (.inductInfo _) => pure "inductive"
      | some (.ctorInfo _) => pure "ctor"
      | some (.recInfo _) => pure "rec"
      | some (.axiomInfo _) => throwError "Unproved project declaration: {name}"
      | none => throwError "Constant without a declaration: {name}"
    let module := (definingModule? name).getD .anonymous
    let used ← collectAxioms name
    let used := used.qsort Name.lt
    let text := if used.isEmpty then "'" ++ name.toString ++ "' does not depend on any axioms"
      else "'" ++ name.toString ++ "' depends on axioms: [" ++ String.intercalate ", " (used.map Name.toString).toList ++ "]"
    logInfo text
    records := records.push (String.intercalate " " (["D", toString records.size, kernelIdentity name,
      toString used.size] ++ (used.map kernelIdentity).toList ++ [kernelIdentityHex text]))
    rows := rows.push (String.intercalate " " ["I", toString rows.size, kind, kernelIdentity module, kernelIdentity name])
    dependencyTotal := dependencyTotal + used.size
    textTotal := textTotal + text.toUTF8.size
  if let some path ← IO.getEnv "TURMITE_LEAN_KERNEL_IDENTITIES" then
    IO.FS.writeFile path (String.intercalate "\n" ([s!"turmite-lean-kernel-identities 1 plateau_first_contact_visit_count {records.size}"]
      ++ records.toList ++ [s!"end {records.size} {dependencyTotal} {textTotal}"]) ++ "\n")
  if let some path ← IO.getEnv "TURMITE_LEAN_KERNEL_DECLARATIONS" then
    IO.FS.writeFile path (String.intercalate "\n" ([s!"turmite-lean-kernel-declarations 1 plateau_first_contact_visit_count {rows.size}"]
      ++ rows.toList ++ [s!"end {rows.size}"]) ++ "\n")
