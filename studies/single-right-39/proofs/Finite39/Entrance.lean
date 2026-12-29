import TurmiteLean.Highways.SingleRight.Finite39.Part161
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked39
open KernelMachine
def reading : Compression.Reading :=
  ⟨39,6222103544,⟨(436,-672),.east⟩,.north,false,[37,38,0,33,35,37,2,1,34,35,0,36,36,38,35,36,0,38,35,37,35,36,0,35,35,37,37,37,0,0,36,36,0,0,0,0,0,0],1,1,33,36,34,0,2132,(2,-2)⟩
theorem grid_ok : srNamed39p161._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 108 847 (finish 37 srNamed39p161._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked39
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked39.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked39.strip_ok
