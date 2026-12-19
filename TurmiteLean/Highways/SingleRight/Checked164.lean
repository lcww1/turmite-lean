import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite164.Part000
import TurmiteLean.Highways.SingleRight.Finite164.Part001
import TurmiteLean.Highways.SingleRight.Finite164.Part002
import TurmiteLean.Highways.SingleRight.Finite164.Part003

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole164 srFinite164p 4

namespace TurmiteLean.Highways.SingleRight.Blank.Checked164

open KernelMachine

def reading : Compression.Reading :=
  ⟨164,610088557,⟨(221,206),.north⟩,.west,false,[162,156,157,163,1,162,159,158,0,1,0,161,161,163,161,162,0,163,160,162,161,162,0,160,160,162,162,162,0,0,161,161,0,0,0,0,0,0],0,160,1,162,0,157,9132,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole164
  exact Horizontal.confirm reading 203 8 3646336 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 162) (610088557+i)) 9132 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked164
