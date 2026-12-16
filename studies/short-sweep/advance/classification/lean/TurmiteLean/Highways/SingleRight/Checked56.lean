import TurmiteLean.Highways.SingleRight.Rolling56.Part0046
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked56

open KernelMachine

def reading : Compression.Reading :=
  ⟨56,2558608914,⟨(107,665),.west⟩,.south,false,[54,48,49,55,1,54,51,50,0,1,0,53,53,55,53,54,0,55,52,54,53,54,0,52,52,54,54,54,0,0,53,53,0,0,0,0,0,0],0,52,1,54,0,49,3084,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll56p46
  exact confirm reading 626 8 45273344 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 54) (2558608914+i)) 3084 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked56
