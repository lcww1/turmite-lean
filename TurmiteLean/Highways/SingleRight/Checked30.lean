import TurmiteLean.Highways.SingleRight.Rolling30.Part0011
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked30

open KernelMachine

def reading : Compression.Reading :=
  ⟨30,350553697,⟨(411,58),.north⟩,.west,false,[28,3,4,25,27,28,6,5,26,27,0,27,27,29,29,0,0,29,26,28,29,0,0,26,26,28,28,28,0,0,27,27,0,0,0,0,0,0],28,0,20,0,26,4,1628,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll30p11
  exact Horizontal.confirm reading 352 8 11536896 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 28) (350553697+i)) 1628 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked30
