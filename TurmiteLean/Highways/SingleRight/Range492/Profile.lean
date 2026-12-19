import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range492

open KernelMachine.Interval

def profile : Family where
  m := 490
  width := 1
  frame := ⟨(-458,125),.south⟩
  clock := fun j => 18920760599+38458524*j
  shape := fun j => ⟨487+j,0,484+j,3,488+j,2,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range492
