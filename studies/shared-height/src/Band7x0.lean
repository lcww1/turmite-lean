import Step023
import Intervals
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
theorem span7x0 (t : ℕ) : WindowOK 6 0 t False := by
  by_cases m9684 : t ≤ 9684
  · exact ordinary (a:=0) (by omega) m9684 at0 at9684 (fun h => h) (by decide +kernel)
  by_cases m14127 : t ≤ 14127
  · exact ordinary (a:=9685) (by omega) m14127 at9685 at14127 (fun h => h) (by decide +kernel)
  by_cases m19783 : t ≤ 19783
  · exact ordinary (a:=14128) (by omega) m19783 at14128 at19783 (fun h => h) (by decide +kernel)
  by_cases m30485 : t ≤ 30485
  · exact ordinary (a:=19784) (by omega) m30485 at19784 at30485 (fun h => h) (by decide +kernel)
  by_cases m38641 : t ≤ 38641
  · exact ordinary (a:=30486) (by omega) m38641 at30486 at38641 (fun h => h) (by decide +kernel)
  by_cases m48655 : t ≤ 48655
  · exact ordinary (a:=38642) (by omega) m48655 at38642 at48655 (fun h => h) (by decide +kernel)
  by_cases m64063 : t ≤ 64063
  · exact ordinary (a:=48656) (by omega) m64063 at48656 at64063 (fun h => h) (by decide +kernel)
  exact finalSpan (a:=64064) (by omega) at64064 (fun h => h) (by decide +kernel)

theorem events7x0 (t : ℕ) : critical 6 0 t ↔ False := by
  simp only [critical,(span7x0 t).2.1,false_and]

end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
