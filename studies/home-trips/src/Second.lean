import Fast
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Second
open Ant Window Finset
open scoped Classical

theorem budget0 : 0 ≤ (trips 3 1 0).card + grant 1 := by
  omega

theorem cap262 : 1 * ownersIn (1+0) 262 ≤ 0 := by
  rw [Fast.owners_eq]
  decide +kernel

theorem budget263 : 10 ≤ (trips 3 1 263).card + grant 1 := by
  apply source (bonus:=grant) (d:=1) (a:=263) [74,78,83,129,202,206,227,249]
  rw [Fast.chosen_eq,show crossesRing (1+3) 263 = _ from (Fast.count 263).2.2]
  decide +kernel

theorem cap487 : 1 * ownersIn (1+0) 487 ≤ 10 := by
  rw [Fast.owners_eq]
  decide +kernel

theorem budget488 : 17 ≤ (trips 3 1 488).card + grant 1 := by
  apply source (bonus:=grant) (d:=1) (a:=488) [74,78,83,129,202,206,227,249,261,366,386,395,417,435,473]
  rw [Fast.chosen_eq,show crossesRing (1+3) 488 = _ from (Fast.count 488).2.2]
  decide +kernel

theorem cap997 : 1 * ownersIn (1+0) 997 ≤ 17 := by
  rw [Fast.owners_eq]
  decide +kernel

theorem budget998 : 37 ≤ (trips 3 1 998).card + grant 1 := by
  apply source (bonus:=grant) (d:=1) (a:=998) [74,78,83,129,202,206,227,249,261,366,386,395,417,435,473,486,513,525,550,575,597,607,614,645,686,717,726,772,785,840,853,891,930,968,979]
  rw [Fast.chosen_eq,show crossesRing (1+3) 998 = _ from (Fast.count 998).2.2]
  decide +kernel

theorem cap1444 : 1 * ownersIn (1+0) 1444 ≤ 37 := by
  rw [Fast.owners_eq]
  decide +kernel

theorem budget1445 : 48 ≤ (trips 3 1 1445).card + grant 1 := by
  apply source (bonus:=grant) (d:=1) (a:=1445) [74,78,83,129,202,206,227,249,261,366,386,395,417,435,473,486,513,525,550,575,597,607,614,645,686,717,726,772,785,840,853,891,930,968,979,989,1029,1038,1068,1082,1092,1124,1145,1193,1226,1242,1281,1319,1366,1407,1426]
  rw [Fast.chosen_eq,show crossesRing (1+3) 1445 = _ from (Fast.count 1445).2.2]
  decide +kernel

theorem always (t : ℕ) : PaidBand 0 1 3 1 t grant := by
  by_cases h4 : 1445 ≤ t
  · exact forever (p:=0) (q:=1) (d:=1) (bonus:=grant) (s:=1445) h4 budget1445
  by_cases h3 : 998 ≤ t
  · exact portion (p:=0) (q:=1) (d:=1) (bonus:=grant) (a:=998) (b:=1444) (u:=37) h3 (by omega) budget998 cap1444
  by_cases h2 : 488 ≤ t
  · exact portion (p:=0) (q:=1) (d:=1) (bonus:=grant) (a:=488) (b:=997) (u:=17) h2 (by omega) budget488 cap997
  by_cases h1 : 263 ≤ t
  · exact portion (p:=0) (q:=1) (d:=1) (bonus:=grant) (a:=263) (b:=487) (u:=10) h1 (by omega) budget263 cap487
  exact portion (p:=0) (q:=1) (d:=1) (bonus:=grant) (a:=0) (b:=262) (u:=0) (Nat.zero_le _) (by omega) budget0 cap262
end TurmiteLean.Highways.PhaseOne.Returns.Home.Second
