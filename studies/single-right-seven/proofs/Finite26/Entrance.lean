import TurmiteLean.Highways.SingleRight.Finite26.Part152
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked26
open KernelMachine
def reading : Compression.Reading :=
  ⟨26,3907239662,⟨(105,931),.west⟩,.south,false,[24,18,19,25,1,24,21,20,0,1,0,23,23,25,25,0,0,25,22,24,25,0,0,22,22,24,24,24,0,0,23,23,0,0,0,0,0,0],24,22,1,0,0,19,1404,(-2,2)⟩
theorem grid_ok : srNamed26p152._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 8 708 (finish 24 srNamed26p152._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked26
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked26.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked26.strip_ok
