import TurmiteLean.Highways.SingleRight.Finite51.Part139
import TurmiteLean.Highways.SingleRight.Observe
import TurmiteLean.Highways.SingleRight.Ledger
set_option maxHeartbeats 0
set_option maxRecDepth 200000

namespace TurmiteLean.Highways.SingleRight.Blank.Checked51
open KernelMachine
def reading : Compression.Reading :=
  ⟨51,7049711375,⟨(420,-719),.south⟩,.east,false,[49,50,0,46,48,49,2,1,47,48,0,48,48,50,50,0,0,50,47,49,50,0,0,47,47,49,49,49,0,0,48,48,0,0,0,0,0,0],49,0,45,0,47,0,2804,(-2,-2)⟩
theorem grid_ok : srNamed51p139._end.ok = true := by decide +kernel
theorem strip_ok :
    observe reading 101 787 (finish 49 srNamed51p139._end) = true := by
  decide +kernel
end TurmiteLean.Highways.SingleRight.Blank.Checked51
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked51.grid_ok
#print axioms TurmiteLean.Highways.SingleRight.Blank.Checked51.strip_ok
