import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite116.Part000

set_option maxRecDepth 200000
set_option maxHeartbeats 0



namespace TurmiteLean.Highways.SingleRight.Blank.Checked116

open KernelMachine

def reading : Compression.Reading :=
  ⟨116,58454051,⟨(-146,-3),.south⟩,.east,false,[114,115,0,110,112,114,2,1,111,112,0,113,113,115,115,0,0,115,112,114,115,0,0,112,112,114,114,114,0,0,113,113,0,0,0,0,0,0],114,1,110,0,111,0,6444,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srFinite116p0
  exact Horizontal.confirm reading 152 8 486656 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 114) (58454051+i)) 6444 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked116
