import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite177.Part000
import TurmiteLean.Highways.SingleRight.Finite177.Part001
import TurmiteLean.Highways.SingleRight.Finite177.Part002
import TurmiteLean.Highways.SingleRight.Finite177.Part003
import TurmiteLean.Highways.SingleRight.Finite177.Part004
import TurmiteLean.Highways.SingleRight.Finite177.Part005
import TurmiteLean.Highways.SingleRight.Finite177.Part006
import TurmiteLean.Highways.SingleRight.Finite177.Part007
import TurmiteLean.Highways.SingleRight.Finite177.Part008

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole177 srFinite177p 9 307

namespace TurmiteLean.Highways.SingleRight.Blank.Checked177

open KernelMachine

def reading : Compression.Reading :=
  ⟨177,1511488304,⟨(312,40),.east⟩,.north,false,[175,176,0,176,1,175,2,1,0,1,0,174,174,176,176,0,0,176,173,175,176,0,0,173,173,175,175,175,0,0,174,174,0,0,0,0,0,0],175,173,171,0,0,0,9860,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole177
  exact Horizontal.confirm reading 307 13 8412416 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 175) (1511488304+i)) 9860 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked177
