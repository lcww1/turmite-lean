import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLRRLLLRR

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLRRLLLRR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLRRLLLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.left,.right,.right],by decide⟩,47,1952⟩
theorem readyLRLLLLLRRLLLRR : ready layout ruleLRLLLLLRRLLLRR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLRRLLLRR
