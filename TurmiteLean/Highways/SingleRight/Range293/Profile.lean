import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range293

open KernelMachine.Interval

def profile : Family where
  m := 291
  width := 1
  frame := ⟨(331,112),.north⟩
  clock := fun j => 2328805957+7949168*j
  shape := fun j => ⟨291+j,0,287+j,0,289+j,0,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range293
