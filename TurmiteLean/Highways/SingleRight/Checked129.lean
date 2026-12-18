import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite129.Part000
import TurmiteLean.Highways.SingleRight.Finite129.Part001
import TurmiteLean.Highways.SingleRight.Finite129.Part002
import TurmiteLean.Highways.SingleRight.Finite129.Part003
import TurmiteLean.Highways.SingleRight.Finite129.Part004
import TurmiteLean.Highways.SingleRight.Finite129.Part005
import TurmiteLean.Highways.SingleRight.Finite129.Part006
import TurmiteLean.Highways.SingleRight.Finite129.Part007
import TurmiteLean.Highways.SingleRight.Finite129.Part008
import TurmiteLean.Highways.SingleRight.Finite129.Part009
import TurmiteLean.Highways.SingleRight.Finite129.Part010

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole129 srFinite129p 11 369

namespace TurmiteLean.Highways.SingleRight.Blank.Checked129

open KernelMachine

def reading : Compression.Reading :=
  ⟨129,1347565097,⟨(247,384),.north⟩,.west,false,[127,128,0,128,1,127,2,1,0,1,0,126,126,128,128,0,0,128,125,127,128,0,0,125,125,127,127,127,0,0,126,126,0,0,0,0,0,0],127,125,123,0,0,0,7172,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole129
  exact confirm reading 369 33 10295552 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 127) (1347565097+i)) 7172 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked129
