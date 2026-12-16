import TurmiteLean.Highways.SingleRight.Rolling63.Part0020
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe

set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked63

open KernelMachine

def reading : Compression.Reading :=
  ⟨63,1290720627,⟨(-182,-281),.south⟩,.east,false,[61,0,1,58,60,61,3,2,59,60,0,60,60,62,62,0,0,62,59,61,62,0,0,59,59,61,61,61,0,0,60,60,0,0,0,0,0,0],61,0,56,0,59,1,3476,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srRoll63p20
  exact confirm reading 396 145 20265856 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 61) (1290720627+i)) 3476 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked63
