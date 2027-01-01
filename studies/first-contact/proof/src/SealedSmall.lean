import Lasting3
import Lasting4
import Lasting5
import Lasting6
import Lasting7
import Lasting8
import Lasting9
import Lasting10
import Lasting11
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 600000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset
open scoped Classical
namespace PayAsRead
open Filter Asymptotics
theorem sealed_small (d : ℕ) (b : d < 9) (t : ℕ) : Covered d t := by
  interval_cases d
  · exact lasting3 t
  · exact lasting4 t
  · exact lasting5 t
  · exact lasting6 t
  · exact lasting7 t
  · exact lasting8 t
  · exact lasting9 t
  · exact lasting10 t
  · exact lasting11 t
theorem remaining (later : ∀ d ≥ 9, ∀ t, Claim (d+3) t →
    (saved (d+3) t).card + 1 ≤ fees d t) :
    ShiftedC 1 1 0 ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) :=
  reserved (reducible_from sealed_small later)
#print axioms sealed_small
#print axioms remaining
end PayAsRead
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
