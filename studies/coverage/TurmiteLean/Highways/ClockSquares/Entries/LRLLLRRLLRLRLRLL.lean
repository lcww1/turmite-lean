import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLRRLLRLRLRLL

namespace TurmiteLean.Highways.ClockSquares.LRLLLRRLLRLRLRLL

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLLLLLRLLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.left,.left,.right,.left,.left,.right,.right],by decide⟩,70,1598⟩
theorem readyLRLLLLLLLLLRLLRR : ready layout ruleLRLLLLLLLLLRLLRR=true := by decide +kernel

def ruleLRLLLLLLLRLRRRLR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.left,.left,.right,.left,.right,.right,.right,.left,.right],by decide⟩,44,1414⟩
theorem readyLRLLLLLLLRLRRRLR : ready layout ruleLRLLLLLLLRLRRRLR=true := by decide +kernel

def ruleLRLLLRLLLLLLRRLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right,.left,.left],by decide⟩,64,1706⟩
theorem readyLRLLLRLLLLLLRRLL : ready layout ruleLRLLLRLLLLLLRRLL=true := by decide +kernel

def ruleLRLLLRRLLRLRLRLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.left,.right,.left,.right,.left,.left],by decide⟩,32,930⟩
theorem readyLRLLLRRLLRLRLRLL : ready layout ruleLRLLLRRLLRLRLRLL=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLRRLLRLRLRLL
