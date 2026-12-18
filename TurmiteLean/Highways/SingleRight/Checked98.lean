import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite98.Part000
import TurmiteLean.Highways.SingleRight.Finite98.Part001
import TurmiteLean.Highways.SingleRight.Finite98.Part002
import TurmiteLean.Highways.SingleRight.Finite98.Part003
import TurmiteLean.Highways.SingleRight.Finite98.Part004
import TurmiteLean.Highways.SingleRight.Finite98.Part005
import TurmiteLean.Highways.SingleRight.Finite98.Part006
import TurmiteLean.Highways.SingleRight.Finite98.Part007
import TurmiteLean.Highways.SingleRight.Finite98.Part008
import TurmiteLean.Highways.SingleRight.Finite98.Part009
import TurmiteLean.Highways.SingleRight.Finite98.Part010
import TurmiteLean.Highways.SingleRight.Finite98.Part011

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole98 srFinite98p 12 295

namespace TurmiteLean.Highways.SingleRight.Blank.Checked98

open KernelMachine

def reading : Compression.Reading :=
  ⟨98,1106515885,⟨(445,162),.north⟩,.west,false,[96,91,92,0,2,96,94,93,1,2,0,95,95,97,0,1,0,97,94,96,0,1,0,94,94,96,96,96,0,0,95,95,0,0,0,0,0,0],95,93,0,1,1,92,5436,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole98
  exact Horizontal.confirm reading 295 8 11133568 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 96) (1106515885+i)) 5436 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked98
