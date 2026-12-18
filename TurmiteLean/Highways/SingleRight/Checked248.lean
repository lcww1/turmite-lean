import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite248.Part000
import TurmiteLean.Highways.SingleRight.Finite248.Part001
import TurmiteLean.Highways.SingleRight.Finite248.Part002
import TurmiteLean.Highways.SingleRight.Finite248.Part003
import TurmiteLean.Highways.SingleRight.Finite248.Part004
import TurmiteLean.Highways.SingleRight.Finite248.Part005

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole248 srFinite248p 6 264

namespace TurmiteLean.Highways.SingleRight.Blank.Checked248

open KernelMachine

def reading : Compression.Reading :=
  ⟨248,1417060434,⟨(-117,341),.west⟩,.south,false,[246,235,236,247,1,246,238,237,0,1,0,245,245,247,247,0,0,247,244,246,247,0,0,244,244,246,246,246,0,0,245,245,0,0,0,0,0,0],246,244,6,0,0,236,13836,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole248
  exact confirm reading 264 8 5614208 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 246) (1417060434+i)) 13836 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked248
