import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLRLLLLRLLLLR

namespace TurmiteLean.Highways.ClockSquares.LRLLLRLLLLRLLLLR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLRLLLLRLLLLR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.right],by decide⟩,31,1930⟩
theorem readyLRLLLRLLLLRLLLLR : ready layout ruleLRLLLRLLLLRLLLLR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLRLLLLRLLLLR
