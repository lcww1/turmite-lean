import TurmiteLean.Highways.SingleRight.Finite31.Part145
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked31
open KernelMachine
def reading : Compression.Reading :=
  ⟨31,4465046678,⟨(427,697),.west⟩,.south,false,[29,22,23,1,3,29,25,24,2,3,0,28,28,30,30,0,0,30,27,29,30,0,0,27,27,29,29,29,0,0,28,28,0,0,0,0,0,0],29,25,2,0,2,23,1684,(-2,2)⟩
theorem grid_ok : srNamed31p145._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 105 898 (finish 29 srNamed31p145._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked31
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked31.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked31.strip_ok
