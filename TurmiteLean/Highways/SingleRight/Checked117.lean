import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite117.Part000

set_option maxRecDepth 200000
set_option maxHeartbeats 0



namespace TurmiteLean.Highways.SingleRight.Blank.Checked117

open KernelMachine

def reading : Compression.Reading :=
  ⟨117,68255539,⟨(-218,-75),.south⟩,.east,false,[115,116,0,111,113,115,2,1,112,113,0,114,114,116,116,0,0,116,113,115,116,0,0,113,113,115,115,115,0,0,114,114,0,0,0,0,0,0],115,1,111,0,112,0,6500,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srFinite117p0
  exact Horizontal.confirm reading 224 8 563456 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 115) (68255539+i)) 6500 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked117
