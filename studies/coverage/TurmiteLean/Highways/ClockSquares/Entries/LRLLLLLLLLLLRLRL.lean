import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLLLLLLRLRL

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLLLLLLRLRL

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLLLLLLRLRL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.left],by decide⟩,40,1756⟩
theorem readyLRLLLLLLLLLLRLRL : ready layout ruleLRLLLLLLLLLLRLRL=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLLLLLLRLRL
