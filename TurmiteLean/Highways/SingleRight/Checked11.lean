import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite11.Part000
import TurmiteLean.Highways.SingleRight.Finite11.Part001
import TurmiteLean.Highways.SingleRight.Finite11.Part002
import TurmiteLean.Highways.SingleRight.Finite11.Part003
import TurmiteLean.Highways.SingleRight.Finite11.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole11 srFinite11p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked11

open KernelMachine

def reading : Compression.Reading :=
  ⟨11,51912231,⟨(-134,-215),.south⟩,.east,false,[9,2,3,10,1,9,5,4,0,1,0,8,8,10,8,9,0,10,7,9,8,9,0,7,7,9,9,9,0,0,8,8,0,0,0,0,0,0],0,7,2,9,0,3,564,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole11
  exact confirm reading 230 33 4657536 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 9) (51912231+i)) 564 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked11
