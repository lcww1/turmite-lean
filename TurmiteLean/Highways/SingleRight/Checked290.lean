import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite290.Part000
import TurmiteLean.Highways.SingleRight.Finite290.Part001
import TurmiteLean.Highways.SingleRight.Finite290.Part002
import TurmiteLean.Highways.SingleRight.Finite290.Part003
import TurmiteLean.Highways.SingleRight.Finite290.Part004
import TurmiteLean.Highways.SingleRight.Finite290.Part005
import TurmiteLean.Highways.SingleRight.Finite290.Part006
import TurmiteLean.Highways.SingleRight.Finite290.Part007
import TurmiteLean.Highways.SingleRight.Finite290.Part008

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole290 srFinite290p 9 303

namespace TurmiteLean.Highways.SingleRight.Blank.Checked290

open KernelMachine

def reading : Compression.Reading :=
  ⟨290,2406292070,⟨(-207,197),.west⟩,.south,false,[288,289,0,289,1,288,2,1,0,1,0,287,287,289,0,1,0,289,286,288,0,1,0,286,286,288,288,288,0,0,287,287,0,0,0,0,0,0],287,286,284,1,0,0,16188,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole290
  exact Horizontal.confirm reading 303 104 8167808 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 288) (2406292070+i)) 16188 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked290
