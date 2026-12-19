import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite137.Part000
import TurmiteLean.Highways.SingleRight.Finite137.Part001
import TurmiteLean.Highways.SingleRight.Finite137.Part002
import TurmiteLean.Highways.SingleRight.Finite137.Part003
import TurmiteLean.Highways.SingleRight.Finite137.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole137 srFinite137p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked137

open KernelMachine

def reading : Compression.Reading :=
  ⟨137,606221222,⟨(-163,157),.west⟩,.south,false,[135,6,7,132,134,135,9,8,133,134,0,134,134,136,136,0,0,136,133,135,136,0,0,133,133,135,135,135,0,0,134,134,0,0,0,0,0,0],135,0,124,0,133,7,7620,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole137
  exact Horizontal.confirm reading 208 53 4345728 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 135) (606221222+i)) 7620 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked137
