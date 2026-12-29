import BandSchedule
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.ShiftThree
open Fast

theorem paid0 : 0 ≤ (trips 3 2 0).card := by
  exact Nat.zero_le _
theorem covered1136 : 2 * Fast.owners (2+1) 1136 ≤ 0 := by
  decide +kernel

theorem paid1137 : 16 ≤ (trips 3 2 1137).card := by
  apply payStart (a:=1137) (u:=16) (d:=2) [263,367,437,488,532,647,727,774,788,842,856,907,931,997,1040,1126]
  decide +kernel
theorem covered2721 : 2 * Fast.owners (2+1) 2721 ≤ 16 := by
  decide +kernel

theorem paid2722 : 53 ≤ (trips 3 2 2722).card := by
  apply payStart (a:=2722) (u:=53) (d:=2) [263,367,437,488,532,647,727,774,788,842,856,907,931,997,1040,1126,1148,1195,1243,1284,1326,1368,1408,1428,1448,1481,1606,1697,1717,1746,1777,1790,1907,1932,1973,2000,2084,2097,2145,2174,2222,2259,2276,2294,2337,2396,2435,2466,2549,2595,2603,2652,2706]
  decide +kernel
theorem covered4684 : 2 * Fast.owners (2+1) 4684 ≤ 53 := by
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.ShiftThree
