import TurmiteLean.Highways.SingleRight.Rolling15.Part0056
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked15

open KernelMachine

def reading : Compression.Reading :=
  ⟨15,841442357,⟨(575,486),.north⟩,.west,false,[13,0,1,2,4,13,3,2,3,4,0,12,12,14,14,0,0,14,11,13,14,0,0,11,11,13,13,13,0,0,12,12,0,0,0,0,0,0],13,8,8,0,3,1,788,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll15p56
  exact Horizontal.confirm reading 639 26 55700864 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 13) (841442357+i)) 788 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked15
