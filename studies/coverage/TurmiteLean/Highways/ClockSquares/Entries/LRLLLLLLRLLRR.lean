import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLLRLLRR

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLLRLLRR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLLRLLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right],by decide⟩,55,3252⟩
theorem readyLRLLLLLLRLLRR : ready layout ruleLRLLLLLLRLLRR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLLRLLRR
