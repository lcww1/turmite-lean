import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLLRRLLLLRL

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLLRRLLLLRL

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLLLLLLRRRL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.right,.right,.left],by decide⟩,497,12278⟩
theorem readyLRLLLLLLLLLLRRRL : ready layout ruleLRLLLLLLLLLLRRRL=true := by decide +kernel

def ruleLRLLLLLLRRLLLLRL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.left,.right,.left],by decide⟩,232,5630⟩
theorem readyLRLLLLLLRRLLLLRL : ready layout ruleLRLLLLLLRRLLLLRL=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLLRRLLLLRL
