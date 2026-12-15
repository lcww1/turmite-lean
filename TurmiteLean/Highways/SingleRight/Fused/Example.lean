import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Fused.Part000
import TurmiteLean.Highways.SingleRight.Fused.Part001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srDeltaWhole13 srDelta13p 2

namespace TurmiteLean.Highways.SingleRight.Blank.DeltaExample

open KernelMachine

def reading : Compression.Reading :=
  ⟨13,250768,⟨(34,-58),.east⟩,.north,false,[11,6,7,7,9,11,9,8,8,9,0,10,10,12,0,1,0,12,9,11,0,1,0,9,9,11,11,11,0,0,10,10,0,0,0,0,0,0],10,1,0,1,8,7,676,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srDeltaWhole13
  exact confirm reading 40 12 17920 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 11) (250768+i)) 676 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.DeltaExample
