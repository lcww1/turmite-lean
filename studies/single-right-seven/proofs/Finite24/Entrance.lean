import TurmiteLean.Highways.SingleRight.Finite24.Part114
import TurmiteLean.Highways.SingleRight.Horizontal
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked24
open KernelMachine
def reading : Compression.Reading :=
  ⟨24,2722648391,⟨(-734,-57),.south⟩,.east,false,[22,14,15,23,1,22,17,16,0,1,0,21,21,23,21,22,0,23,20,22,21,22,0,20,20,22,22,22,0,0,21,21,0,0,0,0,0,0],0,20,3,22,0,15,1292,(-2,-2)⟩
theorem grid_ok : srNamed24p114._end.ok = true := by decide +kernel
theorem strip_ok :
    Horizontal.observe reading 33 765 (finish 22 srNamed24p114._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked24
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked24.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked24.strip_ok
