import TurmiteLean.Highways.SingleRight.QuickChunks
import TurmiteLean.Highways.SingleRight.Ledger
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Finite208.Part000
import TurmiteLean.Highways.SingleRight.Finite208.Part001
import TurmiteLean.Highways.SingleRight.Finite208.Part002
import TurmiteLean.Highways.SingleRight.Finite208.Part003
import TurmiteLean.Highways.SingleRight.Finite208.Part004
import TurmiteLean.Highways.SingleRight.Finite208.Part005

set_option maxRecDepth 200000
set_option maxHeartbeats 0

#join_quick srWhole208 srFinite208p 6 223

namespace TurmiteLean.Highways.SingleRight.Blank.Checked208

open KernelMachine

def reading : Compression.Reading :=
  ⟨208,1186156484,⟨(272,-126),.east⟩,.north,false,[206,6,7,203,205,206,9,8,204,205,0,205,205,207,207,0,0,207,204,206,207,0,0,204,204,206,206,206,0,0,205,205,0,0,0,0,0,0],206,0,195,0,204,7,11596,(2,-2)⟩

theorem recorded : reading.Recorded := by
  have joined := srWhole208
  exact Horizontal.confirm reading 223 13 5604992 (by decide)
    joined (by decide +kernel) (by decide +kernel)

theorem least :
    Highway (fun i => orbit (word 206) (1186156484+i)) 11596 (2,-2) :=
  (reading.sound (by decide +kernel) recorded).2

end TurmiteLean.Highways.SingleRight.Blank.Checked208
