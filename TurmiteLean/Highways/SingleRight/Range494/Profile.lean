import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range494

open KernelMachine.Interval

def profile : Family where
  m := 492
  width := 2
  frame := ⟨(-458,125),.south⟩
  clock := fun j => 18997678303+38458532*j
  shape := fun j => ⟨489+j,0,486+j,3,490+j,2,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range494
