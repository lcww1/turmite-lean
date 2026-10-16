import TurmiteLean.Phase3.All
import Lean

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 0

namespace TurmiteLean.Maintenance.AdjacentBox

-- This contract was copied from the approved M1 specification before editing the source.
def ExpectedType : Prop :=
∀ (i : Fin 4)
  (hi : Eq.{1} (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaFlag i) Bool.true),
  Eq.{1}
    (TurmiteLean.Phase3.gammaReturnBox
      TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (TurmiteLean.Phase3.gammaReturnClass
        TurmiteLean.GeometricExamples.blank TurmiteLean.GeometricExamples.adjacent
        (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
        (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (TurmiteLean.Phase3.GammaReturnExamples.adjacentGammaInterval i hi)))
    TurmiteLean.BoundingBoxExamples.adjacentBox

-- The @ prevents insertion of an unmentioned implicit STAR argument.
theorem exact_signature : ExpectedType :=
  @TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box

theorem closed_star :
    TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 0) :=
  TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive

theorem negative_marking :
    ¬ TurmiteLean.Phase3.Star TurmiteLean.GeometricExamples.blank
      TurmiteLean.GeometricExamples.adjacent
      (TurmiteLean.GeometricExamples.blank_terminates TurmiteLean.GeometricExamples.adjacent)
      (TurmiteLean.Phase3.GammaStarExamples.adjacentGamma 1) :=
  TurmiteLean.Phase3.GammaStarExamples.adjacent_star_negative

open Lean Meta Elab Command in
run_cmd liftTermElabM do
  let env ← getEnv
  let some actual := env.find? ``TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box
    | throwError "Missing repaired declaration"
  let some (.defnInfo expected) := env.find? ``TurmiteLean.Maintenance.AdjacentBox.ExpectedType
    | throwError "Missing independent contract"
  unless (← isDefEq actual.type expected.value) do
    throwError "The declaration type differs from the independent contract"
  forallTelescope actual.type fun xs _ => do
    unless xs.size == 2 do
      throwError "Expected exactly two outer binders"
    for i in [:xs.size] do
      let d ← xs[i]!.fvarId!.getDecl
      unless d.binderInfo == BinderInfo.default do
        throwError "Unexpected implicit or instance binder"
      unless d.userName.toString == (if i == 0 then "i" else "hi") do
        throwError "Unexpected binder name"
  let some positive := env.find? ``TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
    | throwError "Missing independent positive certificate"
  forallTelescope positive.type fun xs _ => do
    unless xs.isEmpty do
      throwError "The positive certificate unexpectedly has outer parameters"
  IO.println "SIGNATURE_PASS: definitionally equal to the independent contract; two explicit binders i, hi; positive certificate closed"

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := env.constants.toList.map Prod.fst |>.filter
    (fun n => (`TurmiteLean.Maintenance.AdjacentBox).isPrefixOf n)
  for n in ns.toArray.qsort Name.lt do
    let used ← collectAxioms n
    for ax in used do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unapproved foundation {ax} in {n}"
    IO.println ("REGRESSION_KERNEL " ++ (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (used.qsort Name.lt |>.map Name.toString))]).compress)

end TurmiteLean.Maintenance.AdjacentBox
