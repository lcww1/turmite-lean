import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite135.Part000
import TurmiteLean.Highways.SingleRight.Finite135.Part001
import TurmiteLean.Highways.SingleRight.Finite135.Part002
import TurmiteLean.Highways.SingleRight.Finite135.Part003
import TurmiteLean.Highways.SingleRight.Finite135.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole135 srFinite135p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked135

open KernelMachine

def reading : Compression.Reading :=
  ⟨135,667277012,⟨(198,-388),.east⟩,.north,false,[133,127,128,134,1,133,130,129,0,1,0,132,132,134,132,133,0,134,131,133,132,133,0,131,131,133,133,133,0,0,132,132,0,0,0,0,0,0],0,131,1,133,0,128,7508,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole135
  exact confirm reading 223 8 4858752 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 133) (667277012+i)) 7508 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked135
