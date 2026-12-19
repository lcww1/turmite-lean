import TurmiteLean.Highways.SingleRight.IntervalFamily

namespace TurmiteLean.Highways.SingleRight.Blank.Range507

open KernelMachine.Interval

def profile : Family where
  m := 505
  width := 1
  frame := ⟨(434,-318),.east⟩
  clock := fun j => 24070128856+47477124*j
  shape := fun j => ⟨505+j,0,0,0,503+j,501+j,by omega,by omega,by omega⟩

set_option maxHeartbeats 5000000 in
theorem good : profile.check = true := by decide +kernel

end TurmiteLean.Highways.SingleRight.Blank.Range507
