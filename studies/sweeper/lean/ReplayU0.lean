import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsU0 : List Slot := [⟨mid,237,45,19⟩,
⟨mid,236,44,20⟩,
⟨mid,235,43,21⟩,
⟨mid,234,44,20⟩]
theorem okU0 : verify (uSpec (northB 0).length (northP 0)) (riseTile) (upPre) (upPost) positionsU0 := by decide +kernel

end Sweeper.Memory.Back
