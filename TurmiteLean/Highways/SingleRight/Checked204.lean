import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite204.Part000
import TurmiteLean.Highways.SingleRight.Finite204.Part001
import TurmiteLean.Highways.SingleRight.Finite204.Part002
import TurmiteLean.Highways.SingleRight.Finite204.Part003
import TurmiteLean.Highways.SingleRight.Finite204.Part004
import TurmiteLean.Highways.SingleRight.Finite204.Part005
import TurmiteLean.Highways.SingleRight.Finite204.Part006

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole204 srFinite204p 7 240

namespace TurmiteLean.Highways.SingleRight.Blank.Checked204

open KernelMachine

def reading : Compression.Reading :=
  ⟨204,1405184021,⟨(319,200),.north⟩,.west,false,[202,196,197,203,1,202,199,198,0,1,0,201,201,203,201,202,0,203,200,202,201,202,0,200,200,202,202,202,0,0,201,201,0,0,0,0,0,0],0,200,1,202,0,197,11372,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole204
  exact Horizontal.confirm reading 240 8 6772480 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 202) (1405184021+i)) 11372 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked204
