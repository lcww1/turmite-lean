import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite118.Part000

set_option maxRecDepth 200000
set_option maxHeartbeats 0



namespace TurmiteLean.Highways.SingleRight.Blank.Checked118

open KernelMachine

def reading : Compression.Reading :=
  ⟨118,68839331,⟨(-218,-75),.south⟩,.east,false,[116,117,0,112,114,116,2,1,113,114,0,115,115,117,117,0,0,117,114,116,117,0,0,114,114,116,116,116,0,0,115,115,0,0,0,0,0,0],116,1,112,0,113,0,6556,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srFinite118p0
  exact Horizontal.confirm reading 224 8 563456 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 116) (68839331+i)) 6556 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked118
