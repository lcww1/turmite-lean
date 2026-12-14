import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite50.Part000
import TurmiteLean.Highways.SingleRight.Finite50.Part001
import TurmiteLean.Highways.SingleRight.Finite50.Part002
import TurmiteLean.Highways.SingleRight.Finite50.Part003
import TurmiteLean.Highways.SingleRight.Finite50.Part004
import TurmiteLean.Highways.SingleRight.Finite50.Part005
import TurmiteLean.Highways.SingleRight.Finite50.Part006
import TurmiteLean.Highways.SingleRight.Finite50.Part007
import TurmiteLean.Highways.SingleRight.Finite50.Part008
import TurmiteLean.Highways.SingleRight.Finite50.Part009

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole50 srFinite50p 10 300

namespace TurmiteLean.Highways.SingleRight.Blank.Checked50

open KernelMachine

def reading : Compression.Reading :=
  ⟨50,457302371,⟨(-294,-263),.south⟩,.east,false,[48,0,1,45,47,48,3,2,46,47,0,47,47,49,49,0,0,49,46,48,49,0,0,46,46,48,48,48,0,0,47,47,0,0,0,0,0,0],48,0,43,0,46,1,2748,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole50
  exact Horizontal.confirm reading 300 8 9011584 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 48) (457302371+i)) 2748 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked50
