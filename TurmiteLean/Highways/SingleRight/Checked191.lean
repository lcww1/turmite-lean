import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite191.Part000
import TurmiteLean.Highways.SingleRight.Finite191.Part001
import TurmiteLean.Highways.SingleRight.Finite191.Part002

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole191 srFinite191p 3

namespace TurmiteLean.Highways.SingleRight.Blank.Checked191

open KernelMachine

def reading : Compression.Reading :=
  ⟨191,466668496,⟨(112,-172),.east⟩,.north,false,[189,2,3,0,2,189,5,4,1,2,0,188,188,190,0,1,0,190,187,189,0,1,0,187,187,189,189,189,0,0,188,188,0,0,0,0,0,0],188,186,182,1,1,3,10644,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole191
  exact confirm reading 176 36 2390528 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 189) (466668496+i)) 10644 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked191
