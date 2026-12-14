import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite158.Part000
import TurmiteLean.Highways.SingleRight.Finite158.Part001
import TurmiteLean.Highways.SingleRight.Finite158.Part002
import TurmiteLean.Highways.SingleRight.Finite158.Part003
import TurmiteLean.Highways.SingleRight.Finite158.Part004
import TurmiteLean.Highways.SingleRight.Finite158.Part005

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole158 srFinite158p 6 239

namespace TurmiteLean.Highways.SingleRight.Blank.Checked158

open KernelMachine

def reading : Compression.Reading :=
  ⟨158,842745145,⟨(305,206),.north⟩,.west,false,[156,2,3,152,154,156,5,4,153,154,0,155,155,157,155,156,0,157,154,156,155,156,0,154,154,156,156,156,0,0,155,155,0,0,0,0,0,0],0,1,149,156,153,3,8796,(2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole158
  exact Horizontal.confirm reading 239 8 5236096 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 156) (842745145+i)) 8796 (2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked158
