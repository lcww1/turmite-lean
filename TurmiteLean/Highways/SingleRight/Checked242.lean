import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite242.Part000
import TurmiteLean.Highways.SingleRight.Finite242.Part001
import TurmiteLean.Highways.SingleRight.Finite242.Part002
import TurmiteLean.Highways.SingleRight.Finite242.Part003
import TurmiteLean.Highways.SingleRight.Finite242.Part004
import TurmiteLean.Highways.SingleRight.Finite242.Part005

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole242 srFinite242p 6 246

namespace TurmiteLean.Highways.SingleRight.Blank.Checked242

open KernelMachine

def reading : Compression.Reading :=
  ⟨242,1247550769,⟨(151,428),.north⟩,.west,false,[240,241,0,0,2,240,2,1,1,2,0,239,239,241,238,239,0,241,238,240,238,239,0,238,238,240,240,240,0,0,239,239,0,0,0,0,0,0],1,237,236,239,1,0,13500,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole242
  exact confirm reading 246 12 5062528 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 240) (1247550769+i)) 13500 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked242
