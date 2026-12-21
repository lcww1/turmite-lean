import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsU1 : List Slot := [⟨mid,232,44,19⟩,
⟨mid,231,43,20⟩,
⟨mid,230,42,21⟩,
⟨mid,229,43,20⟩]
theorem okU1 : verify (uSpec (northB 1).length (northP 1)) (riseTile) (upPre) (upPost) positionsU1 := by decide +kernel

end Sweeper.Memory.Back
