import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite225.Part000
import TurmiteLean.Highways.SingleRight.Finite225.Part001
import TurmiteLean.Highways.SingleRight.Finite225.Part002
import TurmiteLean.Highways.SingleRight.Finite225.Part003
import TurmiteLean.Highways.SingleRight.Finite225.Part004
import TurmiteLean.Highways.SingleRight.Finite225.Part005
import TurmiteLean.Highways.SingleRight.Finite225.Part006
import TurmiteLean.Highways.SingleRight.Finite225.Part007
import TurmiteLean.Highways.SingleRight.Finite225.Part008

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole225 srFinite225p 9 313

namespace TurmiteLean.Highways.SingleRight.Blank.Checked225

open KernelMachine

def reading : Compression.Reading :=
  ⟨225,1947771975,⟨(-16,-431),.south⟩,.east,false,[223,218,219,0,2,223,221,220,1,2,0,222,222,224,222,223,0,224,221,223,222,223,0,221,221,223,223,223,0,0,222,222,0,0,0,0,0,0],0,220,0,223,1,219,12548,(-2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole225
  exact confirm reading 313 12 8523264 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 223) (1947771975+i)) 12548 (-2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked225
