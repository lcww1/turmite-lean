import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite33.Part000
import TurmiteLean.Highways.SingleRight.Finite33.Part001
import TurmiteLean.Highways.SingleRight.Finite33.Part002
import TurmiteLean.Highways.SingleRight.Finite33.Part003
import TurmiteLean.Highways.SingleRight.Finite33.Part004
import TurmiteLean.Highways.SingleRight.Finite33.Part005
import TurmiteLean.Highways.SingleRight.Finite33.Part006
import TurmiteLean.Highways.SingleRight.Finite33.Part007
import TurmiteLean.Highways.SingleRight.Finite33.Part008
import TurmiteLean.Highways.SingleRight.Finite33.Part009
import TurmiteLean.Highways.SingleRight.Finite33.Part010

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole33 srFinite33p 11 356

namespace TurmiteLean.Highways.SingleRight.Blank.Checked33

open KernelMachine

def reading : Compression.Reading :=
  ⟨33,359571426,⟨(-349,87),.west⟩,.south,false,[31,26,27,28,30,31,29,28,29,30,0,30,30,32,30,31,0,32,29,31,30,31,0,29,29,31,31,31,0,0,30,30,0,0,0,0,0,0],0,0,0,31,29,27,1796,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole33
  exact Horizontal.confirm reading 356 15 10759552 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 31) (359571426+i)) 1796 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked33
