import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite275.Part000
import TurmiteLean.Highways.SingleRight.Finite275.Part001
import TurmiteLean.Highways.SingleRight.Finite275.Part002
import TurmiteLean.Highways.SingleRight.Finite275.Part003
import TurmiteLean.Highways.SingleRight.Finite275.Part004
import TurmiteLean.Highways.SingleRight.Finite275.Part005
import TurmiteLean.Highways.SingleRight.Finite275.Part006
import TurmiteLean.Highways.SingleRight.Finite275.Part007
import TurmiteLean.Highways.SingleRight.Finite275.Part008
import TurmiteLean.Highways.SingleRight.Finite275.Part009
import TurmiteLean.Highways.SingleRight.Finite275.Part010

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole275 srFinite275p 11 308

namespace TurmiteLean.Highways.SingleRight.Blank.Checked275

open KernelMachine

def reading : Compression.Reading :=
  ⟨275,2842130302,⟨(-301,45),.west⟩,.south,false,[273,266,267,270,272,273,269,268,271,272,0,272,272,274,272,273,0,274,271,273,272,273,0,271,271,273,273,273,0,0,272,272,0,0,0,0,0,0],0,0,2,273,271,267,15348,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole275
  exact Horizontal.confirm reading 308 15 10183552 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 273) (2842130302+i)) 15348 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked275
