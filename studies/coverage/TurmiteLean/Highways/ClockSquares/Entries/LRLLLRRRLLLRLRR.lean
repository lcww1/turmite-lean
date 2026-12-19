import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLRRRLLLRLRR

namespace TurmiteLean.Highways.ClockSquares.LRLLLRRRLLLRLRR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLRRRRRLRLLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.right,.right,.right,.right,.left,.right,.left,.left,.left],by decide⟩,27,1540⟩
theorem readyLRLLLLRRRRRLRLLL : ready layout ruleLRLLLLRRRRRLRLLL=true := by decide +kernel

def ruleLRLLLRRRLLLRLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.right,.left,.left,.left,.right,.left,.right,.right],by decide⟩,20,1256⟩
theorem readyLRLLLRRRLLLRLRR : ready layout ruleLRLLLRRRLLLRLRR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLRRRLLLRLRR
