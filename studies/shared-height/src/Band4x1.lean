import Step008
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span4x1 (t : ℕ) : WindowOK 3 1 t False := by
  by_cases m2756 : t ≤ 2756
  · exact ordinary (a:=0) (by omega) m2756 at0 at2756 (fun h => h) (by decide +kernel)
  by_cases m5174 : t ≤ 5174
  · exact ordinary (a:=2757) (by omega) m5174 at2757 at5174 (fun h => h) (by decide +kernel)
  by_cases m8365 : t ≤ 8365
  · exact ordinary (a:=5175) (by omega) m8365 at5175 at8365 (fun h => h) (by decide +kernel)
  by_cases m10190 : t ≤ 10190
  · exact ordinary (a:=8366) (by omega) m10190 at8366 at10190 (fun h => h) (by decide +kernel)
  by_cases m14122 : t ≤ 14122
  · exact ordinary (a:=10191) (by omega) m14122 at10191 at14122 (fun h => h) (by decide +kernel)
  by_cases m18626 : t ≤ 18626
  · exact ordinary (a:=14123) (by omega) m18626 at14123 at18626 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=18627) (by omega) at18627 (fun h => h) (by decide +kernel)

theorem events4x1 (t : ℕ) : critical 3 1 t ↔ False := by
  simp only [critical,(span4x1 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
