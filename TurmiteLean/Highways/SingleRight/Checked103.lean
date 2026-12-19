import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite103.Part000
import TurmiteLean.Highways.SingleRight.Finite103.Part001
import TurmiteLean.Highways.SingleRight.Finite103.Part002
import TurmiteLean.Highways.SingleRight.Finite103.Part003
import TurmiteLean.Highways.SingleRight.Finite103.Part004
import TurmiteLean.Highways.SingleRight.Finite103.Part005
import TurmiteLean.Highways.SingleRight.Finite103.Part006
import TurmiteLean.Highways.SingleRight.Finite103.Part007

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole103 srFinite103p 8 325

namespace TurmiteLean.Highways.SingleRight.Blank.Checked103

open KernelMachine

def reading : Compression.Reading :=
  ⟨103,786180013,⟨(305,70),.north⟩,.west,false,[101,93,94,0,2,101,96,95,1,2,0,100,100,102,0,1,0,102,99,101,0,1,0,99,99,101,101,101,0,0,100,100,0,0,0,0,0,0],100,98,3,1,1,94,5716,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole103
  exact Horizontal.confirm reading 325 8 7514752 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 101) (786180013+i)) 5716 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked103
