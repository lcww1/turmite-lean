import Transfer

/-!
# A short check for missing paint

Compare the two LRLL starts at the same physical clock. The head reads different
indices after one move, even though the first 18 poses (times 0 to 17) agree.
This finite calculation makes no assertion about the fate of the blank start.
-/
namespace TurmiteLean.Highways.PreparedLRLL

abbrev blankPath := Memory.walk lrll blank

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Omitting the paint changes the read at time 1 and the pose first at time 18. -/
theorem seedControl :
    (∀ t : Fin 18, (path t.val).cell = (blankPath t.val).cell ∧
                   (path t.val).heading = (blankPath t.val).heading) ∧
    (path 1).cell = (-1,0) ∧ (path 1).read = 3 ∧ (blankPath 1).read = 0 ∧
    physicalTurn 1 = .left ∧ Memory.letter lrll (blankPath 1).read = .left ∧
    (path 17).cell = (-1,0) ∧ (path 17).read = 0 ∧ (blankPath 17).read = 1 ∧
    (path 18).cell = (-1,-1) ∧ (blankPath 18).cell = (-1,1) ∧
    (path 18).heading = .south ∧ (blankPath 18).heading = .north := by
  decide +kernel

end TurmiteLean.Highways.PreparedLRLL
