import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite185.Part000
import TurmiteLean.Highways.SingleRight.Finite185.Part001
import TurmiteLean.Highways.SingleRight.Finite185.Part002
import TurmiteLean.Highways.SingleRight.Finite185.Part003
import TurmiteLean.Highways.SingleRight.Finite185.Part004
import TurmiteLean.Highways.SingleRight.Finite185.Part005
import TurmiteLean.Highways.SingleRight.Finite185.Part006

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole185 srFinite185p 7 283

namespace TurmiteLean.Highways.SingleRight.Blank.Checked185

open KernelMachine

def reading : Compression.Reading :=
  ⟨185,1271547156,⟨(112,-228),.east⟩,.north,false,[183,175,176,0,2,183,178,177,1,2,0,182,182,184,184,0,0,184,181,183,184,0,0,181,181,183,183,183,0,0,182,182,0,0,0,0,0,0],183,180,3,0,1,176,10308,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole185
  exact confirm reading 283 29 6761856 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 183) (1271547156+i)) 10308 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked185
