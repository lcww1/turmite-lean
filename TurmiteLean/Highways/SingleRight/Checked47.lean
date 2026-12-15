import TurmiteLean.Highways.SingleRight.Rolling47.Part0034
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked47

open KernelMachine

def reading : Compression.Reading :=
  ⟨47,1601324508,⟨(200,-578),.east⟩,.north,false,[45,39,40,46,1,45,42,41,0,1,0,44,44,46,44,45,0,46,43,45,44,45,0,43,43,45,45,45,0,0,44,44,0,0,0,0,0,0],0,43,1,45,0,40,2580,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll47p34
  exact confirm reading 427 8 33760512 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 45) (1601324508+i)) 2580 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked47
