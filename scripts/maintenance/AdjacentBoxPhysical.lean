import TurmiteLean.Phase3.All
import Lean

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace TurmiteLean.Maintenance.AdjacentBoxPhysical
open TurmiteLean Phase2 Phase3 GeometricExamples BoundingBoxExamples
open GammaStarExamples GammaReturnExamples

-- A finite check fixes the admitted labels independently of the repaired theorem.
theorem admitted_labels : ∀ i : Fin 4, adjacentGammaFlag i = true ↔ i = 0 ∨ i = 3 := by
  decide

-- This proof uses the physical bridge and the original geometric computation directly.
theorem all_admitted_boxes (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (gammaReturnClass blank adjacent (blank_terminates adjacent) (adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (adjacentGammaInterval i hi)) = adjacentBox := by
  rw [gamma_return_box_at_entry]
  exact TurmiteLean.BoundingBoxExamples.adjacent_boxes _

theorem repaired_all_admitted (i : Fin 4) (hi : adjacentGammaFlag i = true) :
    gammaReturnBox blank adjacent (blank_terminates adjacent) (adjacentGamma 0)
      TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
      (gammaReturnClass blank adjacent (blank_terminates adjacent) (adjacentGamma 0)
        TurmiteLean.Phase3.GammaStarExamples.adjacent_star_positive
        (adjacentGammaInterval i hi)) = adjacentBox :=
  TurmiteLean.Phase3.GammaReturnBoxExamples.adjacent_box i hi

theorem all_physical_ports (p : adjacent.Port) :
    BoundingBoxReconstruction.curveBox blank adjacent (blank_terminates adjacent)
      (Reconstruction.newComponent blank adjacent p) = adjacentBox :=
  TurmiteLean.BoundingBoxExamples.adjacent_boxes p

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let ns := env.constants.toList.map Prod.fst |>.filter
    (fun n => (`TurmiteLean.Maintenance.AdjacentBoxPhysical).isPrefixOf n)
  for n in ns.toArray.qsort Name.lt do
    let used ← collectAxioms n
    for ax in used do
      unless ax == ``propext || ax == ``Classical.choice || ax == ``Quot.sound do
        throwError "Unapproved foundation {ax} in {n}"
    IO.println ("REGRESSION_KERNEL " ++ (Json.mkObj [("name",toJson n.toString),
      ("axioms",toJson (used.qsort Name.lt |>.map Name.toString))]).compress)
  IO.println "PHYSICAL_PASS: all admitted labels and all physical ports"

end TurmiteLean.Maintenance.AdjacentBoxPhysical
