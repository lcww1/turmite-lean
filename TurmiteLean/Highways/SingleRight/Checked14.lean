import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite14.Part000
import TurmiteLean.Highways.SingleRight.Finite14.Part001
import TurmiteLean.Highways.SingleRight.Finite14.Part002
import TurmiteLean.Highways.SingleRight.Finite14.Part003
import TurmiteLean.Highways.SingleRight.Finite14.Part004
import TurmiteLean.Highways.SingleRight.Finite14.Part005
import TurmiteLean.Highways.SingleRight.Finite14.Part006
import TurmiteLean.Highways.SingleRight.Finite14.Part007
import TurmiteLean.Highways.SingleRight.Finite14.Part008
import TurmiteLean.Highways.SingleRight.Finite14.Part009
import TurmiteLean.Highways.SingleRight.Finite14.Part010

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole14 srFinite14p 11 291

namespace TurmiteLean.Highways.SingleRight.Blank.Checked14

open KernelMachine

def reading : Compression.Reading :=
  ⟨14,149080268,⟨(-4,-410),.east⟩,.north,false,[12,7,8,8,10,12,10,9,9,10,0,11,11,13,10,11,0,13,10,12,10,11,0,10,10,12,12,12,0,0,11,11,0,0,0,0,0,0],1,1,0,11,9,8,732,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole14
  exact confirm reading 291 8 10526976 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 12) (149080268+i)) 732 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked14
