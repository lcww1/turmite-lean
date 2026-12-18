import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite222.Part000
import TurmiteLean.Highways.SingleRight.Finite222.Part001
import TurmiteLean.Highways.SingleRight.Finite222.Part002
import TurmiteLean.Highways.SingleRight.Finite222.Part003

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole222 srFinite222p 4

namespace TurmiteLean.Highways.SingleRight.Blank.Checked222

open KernelMachine

def reading : Compression.Reading :=
  ⟨222,882041520,⟨(182,148),.east⟩,.north,false,[220,221,0,0,2,220,2,1,1,2,0,219,219,221,221,0,0,221,218,220,221,0,0,218,218,220,220,220,0,0,219,219,0,0,0,0,0,0],220,217,216,0,1,0,12380,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole222
  exact Horizontal.confirm reading 237 48 3897088 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 220) (882041520+i)) 12380 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked222
