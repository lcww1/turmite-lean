import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLRRLLRLLL

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLRRLLRLLL

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLRRLLRLLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left,.left],by decide⟩,19,712⟩
theorem readyLRLLLLLRRLLRLLL : ready layout ruleLRLLLLLRRLLRLLL=true := by decide +kernel

def ruleLRLLLRRLRRRL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left],by decide⟩,19,728⟩
theorem readyLRLLLRRLRRRL : ready layout ruleLRLLLRRLRRRL=true := by decide +kernel

def ruleLRLLLRRLRRRLLR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.right,.right,.right,.left,.left,.right],by decide⟩,18,712⟩
theorem readyLRLLLRRLRRRLLR : ready layout ruleLRLLLRRLRRRLLR=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLRRLLRLLL
