import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite311.Part000
import TurmiteLean.Highways.SingleRight.Finite311.Part001
import TurmiteLean.Highways.SingleRight.Finite311.Part002
import TurmiteLean.Highways.SingleRight.Finite311.Part003
import TurmiteLean.Highways.SingleRight.Finite311.Part004
import TurmiteLean.Highways.SingleRight.Finite311.Part005
import TurmiteLean.Highways.SingleRight.Finite311.Part006
import TurmiteLean.Highways.SingleRight.Finite311.Part007
import TurmiteLean.Highways.SingleRight.Finite311.Part008
import TurmiteLean.Highways.SingleRight.Finite311.Part009
import TurmiteLean.Highways.SingleRight.Finite311.Part010
import TurmiteLean.Highways.SingleRight.Finite311.Part011

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole311 srFinite311p 12 318

namespace TurmiteLean.Highways.SingleRight.Blank.Checked311

open KernelMachine

def reading : Compression.Reading :=
  ⟨311,3658911708,⟨(42,-380),.east⟩,.north,false,[309,304,305,0,2,309,307,306,1,2,0,308,308,310,1,2,0,310,307,309,1,2,0,307,307,309,309,309,0,0,308,308,0,0,0,0,0,0],307,306,0,2,1,305,17364,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole311
  exact confirm reading 318 8 11598720 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 309) (3658911708+i)) 17364 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked311
