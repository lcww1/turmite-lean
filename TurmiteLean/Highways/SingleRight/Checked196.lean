import TurmiteLean.Highways.SingleRight.JoinFinite
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Finite196.Part000
import TurmiteLean.Highways.SingleRight.Finite196.Part001
import TurmiteLean.Highways.SingleRight.Finite196.Part002
import TurmiteLean.Highways.SingleRight.Finite196.Part003
import TurmiteLean.Highways.SingleRight.Finite196.Part004

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_finite srWhole196 srFinite196p 5

namespace TurmiteLean.Highways.SingleRight.Blank.Checked196

open KernelMachine

def reading : Compression.Reading :=
  ⟨196,911600330,⟨(-37,403),.west⟩,.south,false,[194,1,2,195,1,194,4,3,0,1,0,193,193,195,195,0,0,195,192,194,195,0,0,192,192,194,194,194,0,0,193,193,0,0,0,0,0,0],194,192,188,0,0,2,10924,(-2,2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole196
  exact confirm reading 224 8 4565120 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 194) (911600330+i)) 10924 (-2,2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked196
