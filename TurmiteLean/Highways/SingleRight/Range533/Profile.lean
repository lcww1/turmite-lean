import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range533

open KernelMachine.Interval

def profile : Family where
  m := 531
  width := 2
  frame := ⟨(-339,405),.west⟩
  clock := fun j => 19948371846+37428240*j
  shape := fun j => ⟨1,1,0,530+j,528+j,527+j,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range533
