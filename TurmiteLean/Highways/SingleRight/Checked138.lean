import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite138.Part000
import TurmiteLean.Highways.SingleRight.Finite138.Part001
import TurmiteLean.Highways.SingleRight.Finite138.Part002
import TurmiteLean.Highways.SingleRight.Finite138.Part003
import TurmiteLean.Highways.SingleRight.Finite138.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole138 srFinite138p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked138

open KernelMachine

def reading : Compression.Reading :=
  ⟨138,686242438,⟨(-155,249),.west⟩,.south,false,[136,1,2,133,135,136,4,3,134,135,0,135,135,137,131,132,0,137,134,136,131,132,0,134,134,136,136,136,0,0,135,135,0,0,0,0,0,0],4,0,130,132,134,2,7676,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole138
  exact confirm reading 272 58 4883840 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 136) (686242438+i)) 7676 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked138
