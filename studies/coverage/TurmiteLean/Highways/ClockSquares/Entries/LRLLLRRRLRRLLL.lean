import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLRRRLRRLLL

namespace TurmiteLean.Highways.ClockSquares.LRLLLRRRLRRLLL

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLRRRRLLLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.right,.right,.left,.left,.left,.left],by decide⟩,35,1006⟩
theorem readyLRLLLLLRRRRLLLL : ready layout ruleLRLLLLLRRRRLLLL=true := by decide +kernel

def ruleLRLLLRRRLRRLLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.right,.left,.right,.right,.left,.left,.left],by decide⟩,26,626⟩
theorem readyLRLLLRRRLRRLLL : ready layout ruleLRLLLRRRLRRLLL=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLRRRLRRLLL
