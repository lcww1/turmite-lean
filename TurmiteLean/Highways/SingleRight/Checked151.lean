import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite151.Part000
import TurmiteLean.Highways.SingleRight.Finite151.Part001
import TurmiteLean.Highways.SingleRight.Finite151.Part002
import TurmiteLean.Highways.SingleRight.Finite151.Part003
import TurmiteLean.Highways.SingleRight.Finite151.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole151 srFinite151p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked151

open KernelMachine

def reading : Compression.Reading :=
  ⟨151,612450552,⟨(264,-366),.east⟩,.north,false,[149,0,1,3,5,149,3,2,4,5,0,148,148,150,0,1,0,150,147,149,0,1,0,147,147,149,149,149,0,0,148,148,0,0,0,0,0,0],148,143,144,1,4,1,8404,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole151
  exact confirm reading 183 8 3982720 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 149) (612450552+i)) 8404 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked151
