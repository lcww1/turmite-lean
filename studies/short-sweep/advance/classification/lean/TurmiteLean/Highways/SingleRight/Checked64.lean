import TurmiteLean.Highways.SingleRight.Rolling64.Part0036
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked64

open KernelMachine

def reading : Compression.Reading :=
  ⟨64,2349031300,⟨(508,-60),.east⟩,.north,false,[62,56,57,58,60,62,59,58,59,60,0,61,61,63,60,61,0,63,60,62,60,61,0,60,60,62,62,62,0,0,61,61,0,0,0,0,0,0],1,1,1,61,59,57,3532,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll64p36
  exact Horizontal.confirm reading 449 116 36364288 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 62) (2349031300+i)) 3532 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked64
