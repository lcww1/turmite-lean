import TurmiteLean.Highways.SingleRight.Rolling35.Part0022
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked35

open KernelMachine

def reading : Compression.Reading :=
  ⟨35,792976122,⟨(-225,449),.west⟩,.south,false,[33,34,0,34,1,33,2,1,0,1,0,32,32,34,31,32,0,34,31,33,31,32,0,31,31,33,33,33,0,0,32,32,0,0,0,0,0,0],1,31,29,32,0,0,1908,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll35p22
  exact confirm reading 460 8 22433024 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 33) (792976122+i)) 1908 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked35
