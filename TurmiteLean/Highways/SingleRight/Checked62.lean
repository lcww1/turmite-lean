import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite62.Part000
import TurmiteLean.Highways.SingleRight.Finite62.Part001
import TurmiteLean.Highways.SingleRight.Finite62.Part002
import TurmiteLean.Highways.SingleRight.Finite62.Part003

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole62 srFinite62p 4

namespace TurmiteLean.Highways.SingleRight.Blank.Checked62

open KernelMachine

def reading : Compression.Reading :=
  ⟨62,220034543,⟨(-2,-203),.south⟩,.east,false,[60,0,1,57,59,60,3,2,58,59,0,59,59,61,61,0,0,61,58,60,61,0,0,58,58,60,60,60,0,0,59,59,0,0,0,0,0,0],60,0,55,0,58,1,3420,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole62
  exact confirm reading 258 12 3480960 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 60) (220034543+i)) 3420 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked62
