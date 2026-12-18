import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range574

open KernelMachine.Interval

def profile : Family where
  m := 572
  width := 6
  frame := ⟨(409,500),.north⟩
  clock := fun j => 25291723517+44063976*j
  shape := fun j => ⟨1,570+j,2,571+j,0,566+j,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range574
