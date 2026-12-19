import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite21.Part000

set_option maxRecDepth 200000
set_option maxHeartbeats 0



namespace TurmiteLean.Highways.SingleRight.Blank.Checked21

open KernelMachine

def reading : Compression.Reading :=
  ⟨21,17431901,⟨(83,160),.north⟩,.west,false,[19,20,0,20,1,19,2,1,0,1,0,18,18,20,20,0,0,20,17,19,20,0,0,17,17,19,19,19,0,0,18,18,0,0,0,0,0,0],19,17,15,0,0,0,1124,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srFinite21p0
  exact confirm reading 136 12 809088 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 19) (17431901+i)) 1124 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked21
