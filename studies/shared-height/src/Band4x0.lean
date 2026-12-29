import Step004
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span4x0 (t : ℕ) : WindowOK 3 0 t False := by
  by_cases m1150 : t ≤ 1150
  · exact ordinary (a:=0) (by omega) m1150 at0 at1150 (fun h => h) (by decide +kernel)
  by_cases m1627 : t ≤ 1627
  · exact ordinary (a:=1151) (by omega) m1627 at1151 at1627 (fun h => h) (by decide +kernel)
  by_cases m2928 : t ≤ 2928
  · exact ordinary (a:=1628) (by omega) m2928 at1628 at2928 (fun h => h) (by decide +kernel)
  by_cases m4719 : t ≤ 4719
  · exact ordinary (a:=2929) (by omega) m4719 at2929 at4719 (fun h => h) (by decide +kernel)
  by_cases m7728 : t ≤ 7728
  · exact ordinary (a:=4720) (by omega) m7728 at4720 at7728 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=7729) (by omega) at7729 (fun h => h) (by decide +kernel)

theorem events4x0 (t : ℕ) : critical 3 0 t ↔ False := by
  simp only [critical,(span4x0 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
