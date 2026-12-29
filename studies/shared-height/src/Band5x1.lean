import Step015
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span5x1 (t : ℕ) : WindowOK 4 1 t False := by
  by_cases m4710 : t ≤ 4710
  · exact ordinary (a:=0) (by omega) m4710 at0 at4710 (fun h => h) (by decide +kernel)
  by_cases m9693 : t ≤ 9693
  · exact ordinary (a:=4711) (by omega) m9693 at4711 at9693 (fun h => h) (by decide +kernel)
  by_cases m12491 : t ≤ 12491
  · exact ordinary (a:=9694) (by omega) m12491 at9694 at12491 (fun h => h) (by decide +kernel)
  by_cases m14549 : t ≤ 14549
  · exact ordinary (a:=12492) (by omega) m14549 at12492 at14549 (fun h => h) (by decide +kernel)
  by_cases m16970 : t ≤ 16970
  · exact ordinary (a:=14550) (by omega) m16970 at14550 at16970 (fun h => h) (by decide +kernel)
  by_cases m17744 : t ≤ 17744
  · exact ordinary (a:=16971) (by omega) m17744 at16971 at17744 (fun h => h) (by decide +kernel)
  by_cases m19783 : t ≤ 19783
  · exact ordinary (a:=17745) (by omega) m19783 at17745 at19783 (fun h => h) (by decide +kernel)
  by_cases m28580 : t ≤ 28580
  · exact ordinary (a:=19784) (by omega) m28580 at19784 at28580 (fun h => h) (by decide +kernel)
  by_cases m38669 : t ≤ 38669
  · exact ordinary (a:=28581) (by omega) m38669 at28581 at38669 (fun h => h) (by decide +kernel)
  by_cases m40650 : t ≤ 40650
  · exact ordinary (a:=38670) (by omega) m40650 at38670 at40650 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=40651) (by omega) at40651 (fun h => h) (by decide +kernel)

theorem events5x1 (t : ℕ) : critical 4 1 t ↔ False := by
  simp only [critical,(span5x1 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
