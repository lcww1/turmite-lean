import TurmiteLean.Phase3.All
import TurmiteLean.Phase2.All
import Lean

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option autoImplicit false
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.universes true

open Lean Meta Elab Command

run_cmd liftTermElabM do
  let env ← getEnv
  let mut names : Array Name := #[]
  for (n, _) in env.constants.toList do
    let byName := (`TurmiteLean).isPrefixOf n || n.toString.startsWith "_private.TurmiteLean"
    let byModule := match env.getModuleIdxFor? n with
      | some idx => (`TurmiteLean).isPrefixOf env.header.moduleNames[idx.toNat]!
      | none => false
    if byName || byModule then names := names.push n
  names := names.qsort (fun a b => a.toString < b.toString)
  let mut pending := names
  let mut seen : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | continue
    let moduleName := match env.getModuleIdxFor? n with
      | some idx => env.header.moduleNames[idx.toNat]!.toString
      | none => "CURRENT"
    let project := (`TurmiteLean).isPrefixOf n || moduleName.startsWith "TurmiteLean."
      || n.toString.startsWith "_private.TurmiteLean"
    let typeDeps := ci.type.getUsedConstants.map Name.toString
    let valueDeps := (ci.value? (allowOpaque := true)).map (fun e => e.getUsedConstants.map Name.toString) |>.getD #[]
    for d in ci.type.getUsedConstants do
      unless seen.contains d do pending := pending.push d
    if let some value := ci.value? (allowOpaque := true) then
      for d in value.getUsedConstants do
        unless seen.contains d do pending := pending.push d
    let phase3 := (`TurmiteLean.Phase3).isPrefixOf n || moduleName.startsWith "TurmiteLean.Phase3."
    let kind := match ci with
      | .thmInfo _ => "theorem"
      | .defnInfo _ => "definition"
      | .axiomInfo _ => "primitiveDecl"
      | .opaqueInfo _ => "opaque"
      | .inductInfo _ => "inductive"
      | .ctorInfo _ => "constructor"
      | .recInfo _ => "recursor"
      | .quotInfo _ => "quotient"
    let (binders, body) ← if project then
      forallTelescope ci.type fun xs result => do
        let mut binders : Array Json := #[]
        for x in xs do
          let d ← x.fvarId!.getDecl
          let bi := match d.binderInfo with
            | .default => "explicit"
            | .implicit => "implicit"
            | .strictImplicit => "strictImplicit"
            | .instImplicit => "instance"
          let ty ← ppExpr d.type
          binders := binders.push (Json.mkObj [("name",toJson d.userName.toString),
            ("info",toJson bi),("type",toJson ty.pretty),("proof",toJson (← isProp d.type)),
            ("proposition_parameter",toJson (d.type == mkSort Level.zero))])
        return (binders, (← ppExpr result).pretty)
      else pure (#[], "")
    let type ← if project then pure (← ppExpr ci.type).pretty else pure ""
    let foundations ← if project then collectAxioms n else pure #[]
    if project then
      if let .axiomInfo _ := ci then throwError "Unproved project declaration {n}"
      for ax in foundations do
        unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
          throwError "Unapproved foundation {ax} in {n}"
    IO.println ("AUDIT_DECL " ++ (Json.mkObj [("name",toJson n.toString),("kind",toJson kind),
      ("module",toJson moduleName),("project",toJson project),
      ("type_hash",toJson (toString ci.type.hash)),
      ("value_hash",toJson ((ci.value? (allowOpaque := true)).map (fun e => toString e.hash) |>.getD "")),
      ("foundations",toJson (foundations.qsort Name.lt |>.map Name.toString)),("phase3",toJson phase3),("type",toJson type),
      ("binders",toJson binders),("result",toJson body),
      ("type_dependencies",toJson typeDeps),("value_dependencies",toJson valueDeps)]).compress)
