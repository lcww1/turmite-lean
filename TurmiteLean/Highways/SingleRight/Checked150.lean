import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite150.Part000
import TurmiteLean.Highways.SingleRight.Finite150.Part001
import TurmiteLean.Highways.SingleRight.Finite150.Part002
import TurmiteLean.Highways.SingleRight.Finite150.Part003
import TurmiteLean.Highways.SingleRight.Finite150.Part004
import TurmiteLean.Highways.SingleRight.Finite150.Part005
import TurmiteLean.Highways.SingleRight.Finite150.Part006

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole150 srFinite150p 7 345

namespace TurmiteLean.Highways.SingleRight.Blank.Checked150

open KernelMachine

def reading : Compression.Reading :=
  ⟨150,1011391765,⟨(173,246),.north⟩,.west,false,[148,0,1,144,146,148,3,2,145,146,0,147,147,149,146,147,0,149,146,148,146,147,0,146,146,148,148,148,0,0,147,147,0,0,0,0,0,0],1,1,143,147,145,1,8348,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole150
  exact Horizontal.confirm reading 345 58 6629888 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 148) (1011391765+i)) 8348 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked150
