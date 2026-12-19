import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite71.Part000
import TurmiteLean.Highways.SingleRight.Finite71.Part001
import TurmiteLean.Highways.SingleRight.Finite71.Part002

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole71 srFinite71p 3

namespace TurmiteLean.Highways.SingleRight.Blank.Checked71

open KernelMachine

def reading : Compression.Reading :=
  ⟨71,213515046,⟨(-185,301),.west⟩,.south,false,[69,64,65,0,2,69,67,66,1,2,0,68,68,70,68,69,0,70,67,69,68,69,0,67,67,69,69,69,0,0,68,68,0,0,0,0,0,0],0,66,0,69,1,65,3924,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole71
  exact confirm reading 209 8 2947840 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 69) (213515046+i)) 3924 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked71
