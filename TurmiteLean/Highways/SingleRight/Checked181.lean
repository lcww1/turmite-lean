import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite181.Part000
import TurmiteLean.Highways.SingleRight.Finite181.Part001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole181 srFinite181p 2

namespace TurmiteLean.Highways.SingleRight.Blank.Checked181

open KernelMachine

def reading : Compression.Reading :=
  ⟨181,281306960,⟨(42,-206),.east⟩,.north,false,[179,180,0,176,178,179,2,1,177,178,0,178,178,180,180,0,0,180,177,179,180,0,0,177,177,179,179,179,0,0,178,178,0,0,0,0,0,0],179,0,175,0,177,0,10084,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole181
  exact confirm reading 150 8 1515264 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 179) (281306960+i)) 10084 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked181
