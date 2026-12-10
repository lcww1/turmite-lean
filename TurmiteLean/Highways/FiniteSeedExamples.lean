import TurmiteLean.Highways.FiniteSeedEdits
import TurmiteLean.Highways.LLRLLR

namespace TurmiteLean.Highways.FiniteSeedEdits.Examples
open FiniteSeedEdits

private def highway := ofPrefix LLRLLR.checked []

set_option maxRecDepth 8192

/-- The changed colour is read, but it prescribes the same turn. -/
theorem colour_one_preserves : Preserved (LLRLLR.rule []) [((-1,-2),1)] :=
  (preserved_iff highway _).mp (by decide +kernel)

/-- After 69 common moves, the turn on the next read changes the pose. -/
theorem colour_two_first_difference : FirstDifference (LLRLLR.rule []) [((-1,-2),2)] 70 :=
  (firstDifference_iff highway _ 70).mp (by decide +kernel)

/-- A transient mismatch at the origin takes precedence over a later tail mismatch. -/
theorem earliest_of_two : FirstDifference (LLRLLR.rule []) [((-1,-2),2), ((0,0),2)] 1 :=
  (firstDifference_iff highway _ 1).mp (by decide +kernel)

/-- Initially the origin still turns left. Its second read selects a different turn. -/
theorem second_origin_read : FirstDifference (LLRLLR.rule []) [((0,0),1)] 5 :=
  (firstDifference_iff highway _ 5).mp (by decide +kernel)

/-- An edit outside the reference path preserves every pose. -/
theorem untouched_site : Preserved (LLRLLR.rule []) [((100,100),2)] :=
  (preserved_iff highway _).mp (by decide +kernel)

/-- The same finite phase table decides a first mismatch a million periods farther along. -/
theorem distant_read : FirstDifference (LLRLLR.rule []) [((-1000001,-1000002),2)] 18000070 :=
  (firstDifference_iff highway _ 18000070).mp (by decide +kernel)

end TurmiteLean.Highways.FiniteSeedEdits.Examples
