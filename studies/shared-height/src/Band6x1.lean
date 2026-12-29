import Step025
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span6x1 (t : ℕ) : WindowOK 5 1 t False := by
  by_cases m9684 : t ≤ 9684
  · exact ordinary (a:=0) (by omega) m9684 at0 at9684 (fun h => h) (by decide +kernel)
  by_cases m16966 : t ≤ 16966
  · exact ordinary (a:=9685) (by omega) m16966 at9685 at16966 (fun h => h) (by decide +kernel)
  by_cases m26609 : t ≤ 26609
  · exact ordinary (a:=16967) (by omega) m26609 at16967 at26609 (fun h => h) (by decide +kernel)
  by_cases m32868 : t ≤ 32868
  · exact ordinary (a:=26610) (by omega) m32868 at26610 at32868 (fun h => h) (by decide +kernel)
  by_cases m45637 : t ≤ 45637
  · exact ordinary (a:=32869) (by omega) m45637 at32869 at45637 (fun h => h) (by decide +kernel)
  by_cases m56746 : t ≤ 56746
  · exact ordinary (a:=45638) (by omega) m56746 at45638 at56746 (fun h => h) (by decide +kernel)
  by_cases m69966 : t ≤ 69966
  · exact ordinary (a:=56747) (by omega) m69966 at56747 at69966 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=69967) (by omega) at69967 (fun h => h) (by decide +kernel)

theorem events6x1 (t : ℕ) : critical 5 1 t ↔ False := by
  simp only [critical,(span6x1 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
