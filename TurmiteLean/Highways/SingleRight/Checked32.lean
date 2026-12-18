import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite32.Part000
import TurmiteLean.Highways.SingleRight.Finite32.Part001
import TurmiteLean.Highways.SingleRight.Finite32.Part002
import TurmiteLean.Highways.SingleRight.Finite32.Part003
import TurmiteLean.Highways.SingleRight.Finite32.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole32 srFinite32p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked32

open KernelMachine

def reading : Compression.Reading :=
  ⟨32,145653138,⟨(-251,319),.west⟩,.south,false,[30,1,2,26,28,30,4,3,27,28,0,29,29,31,27,28,0,31,28,30,27,28,0,28,28,30,30,30,0,0,29,29,0,0,0,0,0,0],2,1,24,28,27,2,1740,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole32
  exact Horizontal.confirm reading 258 15 4467200 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 30) (145653138+i)) 1740 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked32
