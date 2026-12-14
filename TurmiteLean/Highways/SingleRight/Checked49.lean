import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite49.Part000
import TurmiteLean.Highways.SingleRight.Finite49.Part001
import TurmiteLean.Highways.SingleRight.Finite49.Part002
import TurmiteLean.Highways.SingleRight.Finite49.Part003
import TurmiteLean.Highways.SingleRight.Finite49.Part004
import TurmiteLean.Highways.SingleRight.Finite49.Part005
import TurmiteLean.Highways.SingleRight.Finite49.Part006
import TurmiteLean.Highways.SingleRight.Finite49.Part007

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole49 srFinite49p 8 418

namespace TurmiteLean.Highways.SingleRight.Blank.Checked49

open KernelMachine

def reading : Compression.Reading :=
  ⟨49,350759683,⟨(-412,-113),.south⟩,.east,false,[47,0,1,48,1,47,3,2,0,1,0,46,46,48,45,46,0,48,45,47,45,46,0,45,45,47,47,47,0,0,46,46,0,0,0,0,0,0],1,45,42,46,0,1,2692,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole49
  exact Horizontal.confirm reading 418 8 7054464 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 47) (350759683+i)) 2692 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked49
