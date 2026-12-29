import EarlyOffset
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 100000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
open Ant Window Finset
open scoped Classical

theorem cap1627 : 2 * ownersIn (0+1) 1627 ≤ 68 := by
  apply narrow (a:=1627)
  decide +kernel

theorem budget1628 : 72 ≤ (trips 3 0 1628).card + 0 := by
  apply simplified (a:=1628)
  decide +kernel

theorem cap2058 : 2 * ownersIn (0+1) 2058 ≤ 72 := by
  apply narrow (a:=2058)
  decide +kernel

theorem budget2059 : 96 ≤ (trips 3 0 2059).card + 0 := by
  apply simplified (a:=2059)
  decide +kernel

end TurmiteLean.Highways.PhaseOne.Returns.Home.Offset
