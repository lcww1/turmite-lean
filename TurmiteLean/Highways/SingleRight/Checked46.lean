import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite46.Part000
import TurmiteLean.Highways.SingleRight.Finite46.Part001

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole46 srFinite46p 2

namespace TurmiteLean.Highways.SingleRight.Blank.Checked46

open KernelMachine

def reading : Compression.Reading :=
  ⟨46,81912788,⟨(82,-160),.east⟩,.north,false,[44,45,0,45,1,44,2,1,0,1,0,43,43,45,45,0,0,45,42,44,45,0,0,42,42,44,44,44,0,0,43,43,0,0,0,0,0,0],44,42,40,0,0,0,2524,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole46
  exact confirm reading 214 26 1738624 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 44) (81912788+i)) 2524 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked46
