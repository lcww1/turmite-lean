import TurmiteLean.Highways.SingleRight.Finite43.Part129
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked43
open KernelMachine
def reading : Compression.Reading :=
  ⟨43,5525001557,⟨(589,584),.north⟩,.west,false,[41,34,35,42,1,41,37,36,0,1,0,40,40,42,40,41,0,42,39,41,40,41,0,39,39,41,41,41,0,0,40,40,0,0,0,0,0,0],0,39,2,41,0,35,2356,(2,2)⟩
theorem grid_ok : srNamed43p129._end.ok = true := by decide +kernel
theorem strip_ok :
    Horizontal.observe reading 156 834 (finish 41 srNamed43p129._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked43
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked43.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked43.strip_ok
