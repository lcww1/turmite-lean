import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite175.Part000
import TurmiteLean.Highways.SingleRight.Finite175.Part001
import TurmiteLean.Highways.SingleRight.Finite175.Part002
import TurmiteLean.Highways.SingleRight.Finite175.Part003
import TurmiteLean.Highways.SingleRight.Finite175.Part004
import TurmiteLean.Highways.SingleRight.Finite175.Part005
import TurmiteLean.Highways.SingleRight.Finite175.Part006
import TurmiteLean.Highways.SingleRight.Finite175.Part007
import TurmiteLean.Highways.SingleRight.Finite175.Part008
import TurmiteLean.Highways.SingleRight.Finite175.Part009
import TurmiteLean.Highways.SingleRight.Finite175.Part010
import TurmiteLean.Highways.SingleRight.Finite175.Part011

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole175 srFinite175p 12 333

namespace TurmiteLean.Highways.SingleRight.Blank.Checked175

open KernelMachine

def reading : Compression.Reading :=
  ⟨175,2078567414,⟨(-75,397),.west⟩,.south,false,[173,168,169,1,3,173,171,170,2,3,0,172,172,174,0,1,0,174,171,173,0,1,0,171,171,173,173,173,0,0,172,172,0,0,0,0,0,0],172,169,0,1,2,169,9748,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole175
  exact confirm reading 333 8 11716096 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 173) (2078567414+i)) 9748 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked175
