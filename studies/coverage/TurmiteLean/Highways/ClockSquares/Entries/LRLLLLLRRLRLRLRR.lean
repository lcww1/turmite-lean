import TurmiteLean.Highways.ClockSquares.Layouts.LRLLLLLRRLRLRLRR

namespace TurmiteLean.Highways.ClockSquares.LRLLLLLRRLRLRLRR

set_option maxRecDepth 262144
set_option maxHeartbeats 40000000

def ruleLRLLLLLRRLLRLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.left,.right,.left,.left],by decide⟩,29,1390⟩
theorem readyLRLLLLLRRLLRLL : ready layout ruleLRLLLLLRRLLRLL=true := by decide +kernel

def ruleLRLLLLLRRLRLRLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.left,.right,.right,.left,.right,.left,.right,.left,.right,.right],by decide⟩,29,1038⟩
theorem readyLRLLLLLRRLRLRLRR : ready layout ruleLRLLLLLRRLRLRLRR=true := by decide +kernel

def ruleLRLLLLRLLLLLLRR : Entry := ⟨⟨[.left,.right,.left,.left,.left,.left,.right,.left,.left,.left,.left,.left,.left,.right,.right],by decide⟩,39,1258⟩
theorem readyLRLLLLRLLLLLLRR : ready layout ruleLRLLLLRLLLLLLRR=true := by decide +kernel

def ruleLRLLLRRLLRRRLLL : Entry := ⟨⟨[.left,.right,.left,.left,.left,.right,.right,.left,.left,.right,.right,.right,.left,.left,.left],by decide⟩,31,1038⟩
theorem readyLRLLLRRLLRRRLLL : ready layout ruleLRLLLRRLLRRRLLL=true := by decide +kernel

end TurmiteLean.Highways.ClockSquares.LRLLLLLRRLRLRLRR
