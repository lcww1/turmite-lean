import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite190.Part000
import TurmiteLean.Highways.SingleRight.Finite190.Part001
import TurmiteLean.Highways.SingleRight.Finite190.Part002

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole190 srFinite190p 3

namespace TurmiteLean.Highways.SingleRight.Blank.Checked190

open KernelMachine

def reading : Compression.Reading :=
  ⟨190,464224484,⟨(112,-172),.east⟩,.north,false,[188,2,3,0,2,188,5,4,1,2,0,187,187,189,0,1,0,189,186,188,0,1,0,186,186,188,188,188,0,0,187,187,0,0,0,0,0,0],187,185,181,1,1,3,10588,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole190
  exact confirm reading 176 36 2390528 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 188) (464224484+i)) 10588 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked190
