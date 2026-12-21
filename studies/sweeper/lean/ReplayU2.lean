import Sites
namespace Sweeper.Memory.Back
open Shape Band
set_option maxRecDepth 300000
set_option maxHeartbeats 500000000
def positionsU2 : List Slot := [⟨mid,217,43,19⟩,
⟨mid,216,42,20⟩,
⟨mid,215,41,21⟩,
⟨mid,214,42,20⟩]
theorem okU2 : verify (uSpec (northB 2).length (northP 2)) (riseTile) (upPre) (upPost) positionsU2 := by decide +kernel

end Sweeper.Memory.Back
