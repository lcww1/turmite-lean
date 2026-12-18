import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLRRLLLRRRR

namespace TurmiteLean.Highways.ClockSquares.LRLLLLRRLLLRRRR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLRRLLLRRRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right,.right,.right],by decide⟩,39,1592⟩
theorem readyLRLLLLRRLLLRRRR : ready layout ruleLRLLLLRRLLLRRRR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLRRLLLRRRR
