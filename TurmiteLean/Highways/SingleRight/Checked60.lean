import TurmiteLean.Highways.SingleRight.Rolling60.Part0041
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked60

open KernelMachine

def reading : Compression.Reading :=
  ⟨60,2442816821,⟨(467,-136),.north⟩,.west,false,[58,51,52,55,57,58,54,53,56,57,0,57,57,59,59,0,0,59,56,58,59,0,0,56,56,58,58,58,0,0,57,57,0,0,0,0,0,0],58,0,2,0,56,52,3308,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll60p41
  exact Horizontal.confirm reading 509 107 40328320 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 58) (2442816821+i)) 3308 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked60
