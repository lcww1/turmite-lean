import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range558

open KernelMachine.Interval

def profile : Family where
  m := 556
  width := 4
  frame := ⟨(487,-430),.north⟩
  clock := fun j => 29963094033+53699196*j
  shape := fun j => ⟨556+j,0,551+j,0,554+j,1,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range558
