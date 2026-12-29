import BandSchedule
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.ShiftTwo
open Fast

theorem paid0 : 0 ≤ (trips 3 1 0).card := by
  exact Nat.zero_le _
theorem covered521 : 2 * Fast.owners (1+1) 521 ≤ 0 := by
  decide +kernel

theorem paid522 : 17 ≤ (trips 3 1 522).card := by
  apply payStart (a:=522) (u:=17) (d:=1) [74,78,83,129,202,206,227,249,261,366,386,395,417,435,473,486,513]
  decide +kernel
theorem covered1136 : 2 * Fast.owners (1+1) 1136 ≤ 17 := by
  decide +kernel

theorem paid1137 : 42 ≤ (trips 3 1 1137).card := by
  apply payStart (a:=1137) (u:=42) (d:=1) [74,78,83,129,202,206,227,249,261,366,386,395,417,435,473,486,513,525,550,575,597,607,614,645,686,717,726,772,785,840,853,891,930,968,979,989,1029,1038,1068,1082,1092,1124]
  decide +kernel
theorem covered1583 : 2 * Fast.owners (1+1) 1583 ≤ 42 := by
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.ShiftTwo
