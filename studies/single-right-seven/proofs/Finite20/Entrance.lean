import TurmiteLean.Highways.SingleRight.Finite20.Part168
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked20
open KernelMachine
def reading : Compression.Reading :=
  ⟨20,3328326738,⟨(-31,857),.west⟩,.south,false,[18,13,14,14,16,18,16,15,15,16,0,17,17,19,17,18,0,19,16,18,17,18,0,16,16,18,18,18,0,0,17,17,0,0,0,0,0,0],0,1,0,18,15,14,1068,(-2,2)⟩
theorem grid_ok : srNamed20p168._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 9 804 (finish 18 srNamed20p168._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked20
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked20.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked20.strip_ok
