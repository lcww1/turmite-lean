import TurmiteLean.Highways.SingleRight.Finite52.Part150
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked52
open KernelMachine
def reading : Compression.Reading :=
  ⟨52,7738725493,⟨(381,722),.north⟩,.west,false,[50,39,40,45,47,50,42,41,46,47,0,49,49,51,2,3,0,51,48,50,2,3,0,48,48,50,50,50,0,0,49,49,0,0,0,0,0,0],47,2,6,3,46,40,2860,(2,2)⟩
theorem grid_ok : srNamed52p150._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 63 760 (finish 50 srNamed52p150._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked52
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked52.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked52.strip_ok
