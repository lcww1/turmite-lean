import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite285.Part000
import TurmiteLean.Highways.SingleRight.Finite285.Part001
import TurmiteLean.Highways.SingleRight.Finite285.Part002
import TurmiteLean.Highways.SingleRight.Finite285.Part003
import TurmiteLean.Highways.SingleRight.Finite285.Part004
import TurmiteLean.Highways.SingleRight.Finite285.Part005
import TurmiteLean.Highways.SingleRight.Finite285.Part006
import TurmiteLean.Highways.SingleRight.Finite285.Part007
import TurmiteLean.Highways.SingleRight.Finite285.Part008
import TurmiteLean.Highways.SingleRight.Finite285.Part009
import TurmiteLean.Highways.SingleRight.Finite285.Part010

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole285 srFinite285p 11 290

namespace TurmiteLean.Highways.SingleRight.Blank.Checked285

open KernelMachine

def reading : Compression.Reading :=
  ⟨285,3013531975,⟨(-228,217),.south⟩,.east,false,[283,274,275,284,1,283,277,276,0,1,0,282,282,284,0,1,0,284,281,283,0,1,0,281,281,283,283,283,0,0,282,282,0,0,0,0,0,0],282,281,4,1,0,275,15908,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole285
  exact Horizontal.confirm reading 290 64 10409856 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 283) (3013531975+i)) 15908 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked285
