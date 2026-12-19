import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite27.Part000
import TurmiteLean.Highways.SingleRight.Finite27.Part001
import TurmiteLean.Highways.SingleRight.Finite27.Part002
import TurmiteLean.Highways.SingleRight.Finite27.Part003
import TurmiteLean.Highways.SingleRight.Finite27.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole27 srFinite27p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked27

open KernelMachine

def reading : Compression.Reading :=
  ⟨27,133137554,⟨(-243,-157),.west⟩,.south,false,[25,3,4,22,24,25,6,5,23,24,0,24,24,26,1,2,0,26,23,25,1,2,0,23,23,25,25,25,0,0,24,24,0,0,0,0,0,0],23,0,17,2,23,4,1460,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole27
  exact Horizontal.confirm reading 293 58 4854016 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 25) (133137554+i)) 1460 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked27
