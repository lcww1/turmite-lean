import Cleared
import ReachMore3
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 60000000
namespace TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
open Ant Window Finset Filter Asymptotics
open scoped Classical

namespace FirstShell

theorem seal19 : Cleared 13 := certify_open at17118000 (by decide +kernel)
theorem seal20 : Cleared 14 := certify_open at36500408 (by decide +kernel)

theorem cleared20 (i : ℕ) (b : i < 15) : Cleared i := by
  by_cases e : i < 13
  · exact cleared18 i e
  interval_cases i
  · exact seal19
  · exact seal20

theorem from21 (h : ∀ i ≥ 15, Cleared i) :
    Shifted 4 ∧ Renew ∧ ((fun t : ℕ => (R t:ℝ)) =Θ[atTop] fun t : ℕ => Real.log t) := by
  apply one_test
  intro d
  by_cases e : d < 15
  · exact cleared20 d e
  exact h d (by omega)
end FirstShell
#print axioms FirstShell.cleared20
#print axioms FirstShell.from21
end TurmiteLean.Highways.PhaseOne.Returns.Home.TripReplay
