import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite131.Part000
import TurmiteLean.Highways.SingleRight.Finite131.Part001
import TurmiteLean.Highways.SingleRight.Finite131.Part002
import TurmiteLean.Highways.SingleRight.Finite131.Part003

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole131 srFinite131p 4

namespace TurmiteLean.Highways.SingleRight.Blank.Checked131

open KernelMachine

def reading : Compression.Reading :=
  ⟨131,496945844,⟨(268,-8),.east⟩,.north,false,[129,1,2,126,128,129,4,3,127,128,0,128,128,130,128,129,0,130,127,129,128,129,0,127,127,129,129,129,0,0,128,128,0,0,0,0,0,0],0,0,123,129,127,2,7284,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole131
  exact Horizontal.confirm reading 207 13 3725824 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 129) (496945844+i)) 7284 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked131
