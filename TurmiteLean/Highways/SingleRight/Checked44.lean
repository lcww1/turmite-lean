import TurmiteLean.Highways.SingleRight.Rolling44.Part0024
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked44

open KernelMachine

def reading : Compression.Reading :=
  ⟨44,1060465133,⟨(11,438),.north⟩,.west,false,[42,36,37,43,1,42,39,38,0,1,0,41,41,43,41,42,0,43,40,42,41,42,0,40,40,42,42,42,0,0,41,41,0,0,0,0,0,0],0,40,1,42,0,37,2412,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll44p24
  exact confirm reading 424 12 23848448 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 42) (1060465133+i)) 2412 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked44
