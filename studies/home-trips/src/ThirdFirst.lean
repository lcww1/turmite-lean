import BandSchedule
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Third
open Fast

theorem paid0 : 0 ≤ (trips 3 2 0).card := by
  exact Nat.zero_le _
theorem covered532 : 1 * Fast.owners (2+0) 532 ≤ 0 := by
  decide +kernel

theorem paid533 : 4 ≤ (trips 3 2 533).card := by
  apply payStart (a:=533) (u:=4) (d:=2) [263,367,437,488]
  decide +kernel
theorem covered856 : 1 * Fast.owners (2+0) 856 ≤ 4 := by
  decide +kernel

theorem paid857 : 10 ≤ (trips 3 2 857).card := by
  apply payStart (a:=857) (u:=10) (d:=2) [263,367,437,488,532,647,727,774,788,842]
  decide +kernel
theorem covered1451 : 1 * Fast.owners (2+0) 1451 ≤ 10 := by
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.Third
