import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite53.Part000
import TurmiteLean.Highways.SingleRight.Finite53.Part001
import TurmiteLean.Highways.SingleRight.Finite53.Part002
import TurmiteLean.Highways.SingleRight.Finite53.Part003
import TurmiteLean.Highways.SingleRight.Finite53.Part004
import TurmiteLean.Highways.SingleRight.Finite53.Part005
import TurmiteLean.Highways.SingleRight.Finite53.Part006
import TurmiteLean.Highways.SingleRight.Finite53.Part007

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole53 srFinite53p 8 331

namespace TurmiteLean.Highways.SingleRight.Blank.Checked53

open KernelMachine

def reading : Compression.Reading :=
  ⟨53,408173433,⟨(183,308),.north⟩,.west,false,[51,46,47,52,1,51,49,48,0,1,0,50,50,52,50,51,0,52,49,51,50,51,0,49,49,51,51,51,0,0,50,50,0,0,0,0,0,0],0,49,0,51,0,47,2916,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole53
  exact confirm reading 331 12 7584640 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 51) (408173433+i)) 2916 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked53
