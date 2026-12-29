import Step012
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span6x0 (t : ℕ) : WindowOK 5 0 t False := by
  by_cases m4710 : t ≤ 4710
  · exact ordinary (a:=0) (by omega) m4710 at0 at4710 (fun h => h) (by decide +kernel)
  by_cases m8356 : t ≤ 8356
  · exact ordinary (a:=4711) (by omega) m8356 at4711 at8356 (fun h => h) (by decide +kernel)
  by_cases m10186 : t ≤ 10186
  · exact ordinary (a:=8357) (by omega) m10186 at8357 at10186 (fun h => h) (by decide +kernel)
  by_cases m12495 : t ≤ 12495
  · exact ordinary (a:=10187) (by omega) m12495 at10187 at12495 (fun h => h) (by decide +kernel)
  by_cases m16970 : t ≤ 16970
  · exact ordinary (a:=12496) (by omega) m16970 at12496 at16970 (fun h => h) (by decide +kernel)
  by_cases m28580 : t ≤ 28580
  · exact ordinary (a:=16971) (by omega) m28580 at16971 at28580 (fun h => h) (by decide +kernel)
  by_cases m32018 : t ≤ 32018
  · exact ordinary (a:=28581) (by omega) m32018 at28581 at32018 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=32019) (by omega) at32019 (fun h => h) (by decide +kernel)

theorem events6x0 (t : ℕ) : critical 5 0 t ↔ False := by
  simp only [critical,(span6x0 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
