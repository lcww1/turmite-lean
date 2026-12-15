import TurmiteLean.Highways.SingleRight.Rolling29.Part0068
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked29

open KernelMachine

def reading : Compression.Reading :=
  ⟨29,1958462414,⟨(-367,581),.west⟩,.south,false,[27,28,0,28,1,27,2,1,0,1,0,26,26,28,28,0,0,28,25,27,28,0,0,25,25,27,27,27,0,0,26,26,0,0,0,0,0,0],27,25,23,0,0,0,1572,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll29p68
  exact confirm reading 680 119 67031552 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 27) (1958462414+i)) 1572 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked29
