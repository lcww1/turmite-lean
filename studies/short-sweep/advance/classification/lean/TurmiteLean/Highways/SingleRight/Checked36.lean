import TurmiteLean.Highways.SingleRight.Rolling36.Part0029
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked36

open KernelMachine

def reading : Compression.Reading :=
  ⟨36,1036613314,⟨(-393,393),.west⟩,.south,false,[34,2,3,31,33,34,5,4,32,33,0,33,33,35,0,1,0,35,32,34,0,1,0,32,32,34,34,34,0,0,33,33,0,0,0,0,0,0],33,0,27,1,32,3,1964,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll36p29
  exact confirm reading 548 121 28519552 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 34) (1036613314+i)) 1964 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked36
